from pathlib import Path
import fcntl
import hashlib
import json
import os
import resource
import subprocess
import time

D = Path(__file__).resolve().parent
W = D / 'source'
C = json.loads((D / 'CONFIG.json').read_text())
START = time.monotonic_ns()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def extent():
    return {name: digest(W / name) for name in C['source_inventory']}

lock = (D.parent / 'combined-native.lock').open('a+')
try:
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
except BlockingIOError:
    result = {'exit': 75, 'native_started': False,
              'classification': 'preparation-only: own combined lane occupied'}
    (D / 'RESULT.json').write_text(json.dumps(result, indent=2) + '\n')
    raise SystemExit(75)

cg = Path('/sys/fs/cgroup' + Path('/proc/self/cgroup').read_text().strip().split('::', 1)[1])
assert int((cg / 'memory.max').read_text()) == C['memory_max_bytes']
assert all((W / name).is_file() and digest(W / name) == binding["sha256"]
           for name, binding in C.get("required_fixtures", {}).items())
subprocess.run(["bash", "tools/gate.sh", "fixture-preflight"], cwd=W, check=True)
before = extent()
assert before == C['source_inventory']
env = dict(os.environ, CARGO_TARGET_DIR=C['target'],
           CARGO_BUILD_JOBS=str(C['threads']), RUST_TEST_THREADS=str(C['threads']),
           RAYON_NUM_THREADS=str(C['threads']))
stages = []
rc = 0

with (D / 'check.log').open('x') as log:
    for command, expected in zip(C['commands'], C['expected_tests']):
        remaining = (C['outer_guard_seconds'] * 1_000_000_000
                     - (time.monotonic_ns() - START)) // 1_000_000_000
        if remaining <= 0:
            rc = 124
            break
        mark = log.tell()
        log.write('stage ' + json.dumps(command) + '\n')
        log.flush()
        started = time.monotonic_ns()
        process = subprocess.Popen(
            ['/usr/bin/timeout', '--kill-after=5', str(remaining), *command],
            cwd=W, env=env, stdout=log, stderr=subprocess.STDOUT)
        rc = process.wait()
        log.flush()
        stage = {'command': command, 'exit': rc,
                 'wall_ns': time.monotonic_ns() - started}
        stages.append(stage)
        print('stage_complete ' + json.dumps(stage), flush=True)
        if rc:
            break
        output = (D / 'check.log').read_text()[mark:]
        if command[0] == 'cargo' and expected:
            passed = (all('test ' + name + ' ... ok' in output for name in expected)
                      and f'{len(expected)} passed; 0 failed' in output)
        elif command[0] == 'cargo':
            passed = True
        else:
            passed = all(marker in output for marker in (
                'gate check: ok', 'gate guard-lints: ok',
                'gate guard-doctests: ok', '77 passed; 0 failed'))
        stage['declared_controls_executed'] = passed
        if not passed:
            rc = 66
            break

after = extent()
result = {key: value for key, value in C.items() if key != 'source_inventory'}
result.update(exit=rc, native_started=True, stages=stages,
              source_unchanged=(before == after),
              wall_ns=time.monotonic_ns() - START,
              peak_bytes=int((cg / 'memory.peak').read_text()),
              children_maxrss_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
              memory_events=(cg / 'memory.events').read_text(),
              log_sha256=digest(D / 'check.log'))
if rc in (124, 137, -9):
    result['classification'] = 'incomplete: overall resource termination'
elif rc:
    result['classification'] = 'failed: original diagnostic retained'
else:
    result['classification'] = 'terminal declared scope complete'
(D / 'RESULT.json').write_text(json.dumps(result, indent=2) + '\n')
fcntl.flock(lock, fcntl.LOCK_UN)
lock.close()
print(json.dumps(result), flush=True)

notice = (C['purpose'] + ': terminal exit=' + str(rc)
          + ', wall_ns=' + str(result['wall_ns'])
          + ', unchanged=' + str(result['source_unchanged'])
          + ', logSHA=' + result['log_sha256']
          + ', receipt=' + str(D / 'RESULT.json')
          + '. Own CPU2/8GiB reservation released; no broader grade.')
subprocess.run(
    ['python3', str(C['mailbox_tool']), 'send',
     '--agent', 'task01a130a8-d83c-71fe-a42d-2c4e570f502c',
     '--to', 'task01a11863-55c8-76c0-9e04-e12f658610cd',
     '--topic', 'precision-generation-combined-terminal', '--body', notice],
    capture_output=True, text=True)
raise SystemExit(rc)
