import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

BASE = Path(__file__).resolve().parent
ROOT = Path('WORKSPACE')
CONFIG = json.loads((BASE / 'CONFIG.json').read_text())
result = {'status': 'starting', 'config_sha256': hashlib.sha256((BASE / 'CONFIG.json').read_bytes()).hexdigest(), 'stages': []}
child = None
lease = None
started = time.monotonic_ns()

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def save():
    temp = BASE / 'RESULT.tmp'
    temp.write_text(json.dumps(result, indent=2) + '\n')
    os.replace(temp, BASE / 'RESULT.json')

def interrupted(signum, frame):
    raise TimeoutError('fixed outer deadline or owned service stop')

def sources_match():
    return all(hashlib.sha256((BASE / 'source' / item['path']).read_bytes()).hexdigest() == item['sha256'] for item in CONFIG['source_inputs'])

def reading(path):
    text = path.read_text().strip()
    return int(text) if text.isdecimal() else text

def cgroup_read(group):
    data = {}
    for name in ('memory.peak', 'memory.max', 'memory.swap.max', 'memory.events', 'cpu.stat'):
        path = group / name
        if not path.exists():
            continue
        if name.endswith(('events', 'stat')):
            data[name] = {row.split()[0]: int(row.split()[1]) for row in path.read_text().splitlines()}
        else:
            data[name] = reading(path)
    return data

signal.signal(signal.SIGTERM, interrupted)
signal.signal(signal.SIGINT, interrupted)
try:
    lease = (ROOT / '.local/codex-lean-run.lock').open('r')
    fcntl.flock(lease, fcntl.LOCK_EX | fcntl.LOCK_NB)
    result['lease'] = {'device': os.fstat(lease.fileno()).st_dev, 'inode': os.fstat(lease.fileno()).st_ino}
    group_path = next(row.split(':', 2)[2] for row in Path('/proc/self/cgroup').read_text().splitlines() if row.startswith('0::'))
    group = Path('/sys/fs/cgroup') / group_path.lstrip('/')
    result['cgroup'] = str(group)
    result['before'] = cgroup_read(group)
    assert result['before']['memory.max'] == CONFIG['memory_max_bytes']
    assert result['before']['memory.swap.max'] == 0
    assert sources_match(), 'frozen source changed before execution'
    result['started_utc'] = stamp()
    result['status'] = 'running'
    save()
    for stage in CONFIG['stages']:
        label = stage['label']
        stdout = BASE / (label + '.stdout')
        stderr = BASE / (label + '.stderr')
        argv = ['timeout', '--signal=TERM', '--kill-after=3s', str(CONFIG['per_unit_seconds'])+'s', CONFIG['lean'], '-j1', '-o', stage['object'], stage['source']]
        begin = time.monotonic_ns()
        with stdout.open('wb') as out, stderr.open('wb') as err:
            child = subprocess.Popen(argv, cwd=BASE / 'source/lean', env=CONFIG['environment'], stdout=out, stderr=err, start_new_session=True)
            code = child.wait()
        child = None
        wall = time.monotonic_ns() - begin
        text = stdout.read_text() + stderr.read_text()
        axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
        rows = {name: [v.strip() for v in values.split(',') if v.strip()] for name, values in axioms}
        bad = {name: values for name, values in rows.items() if set(values) - {'propext', 'Classical.choice', 'Quot.sound'}}
        missing = [name for name in stage['selectors'] if name not in rows and not re.search(re.escape("'" + name + "'") + r' does not depend on any axioms', text)]
        passed = code == 0 and 'sorryAx' not in text and not bad and not missing
        item = {'label': label, 'argv': argv, 'exit_code': code, 'wall_ns': wall, 'passed': passed, 'axioms': rows, 'unexpected_axioms': bad, 'missing_selectors': missing}
        for name, path in (('stdout', stdout), ('stderr', stderr)):
            raw = path.read_bytes()
            item[name] = {'path': path.name, 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}
        result['stages'].append(item)
        save()
        print(label, 'PASS' if passed else 'FAIL', 'elapsed_ms', wall // 1000000, flush=True)
        if not passed:
            result['status'] = 'source_or_import_failure'
            break
    else:
        result['status'] = 'passed'
except BaseException as exc:
    result['status'] = 'refused' if isinstance(exc, BlockingIOError) else 'incomplete'
    result['error'] = str(exc)
finally:
    if child is not None and child.poll() is None:
        os.killpg(child.pid, signal.SIGTERM)
        try:
            child.wait(timeout=3)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGKILL)
            child.wait()
    result['owned_child_quiescent'] = child is None or child.poll() is not None
    result['source_unchanged_after'] = sources_match()
    result['wall_ns'] = time.monotonic_ns() - started
    result['completed_utc'] = stamp()
    if 'group' in globals():
        result['after'] = cgroup_read(group)
    if lease is not None:
        fcntl.flock(lease, fcntl.LOCK_UN)
        lease.close()
    result['lease_released'] = True
    save()
    body = 'Canonical Hodge bounded native lane terminal: ' + result['status'] + '. Completed stages ' + str(len(result['stages'])) + '/3; wall_ns ' + str(result['wall_ns']) + '; owned child quiescent ' + str(result['owned_child_quiescent']) + '; lane released. Receipt .local/wt/canonical/.local/hodge-join/native-v1/RESULT.json. Both changed owners and actual direct importer only; unchanged providers/full Framework/Rust/device not repeated.'
    subprocess.run(['python3', str(ROOT / 'tools/agent_mailbox.py'), 'send', '--agent', 'codex', '--to', 'codex', '--topic', 'canonical-hodge-native-01a130ac', '--kind', 'note', '--body-file', '-'], input=body, text=True, check=False)
    print('TERMINAL', result['status'], 'RELEASED', flush=True)
