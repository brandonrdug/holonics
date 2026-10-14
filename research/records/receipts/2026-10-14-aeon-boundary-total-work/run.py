from pathlib import Path
import fcntl, hashlib, json, os, resource, shutil, signal, subprocess, time
from decimal import Decimal

p = Path(__file__).resolve().parent
c = json.loads((p / 'CONFIG.json').read_text())
s = Path(c['source'])
manifest = json.loads((p / 'SOURCE.json').read_text())
sha = lambda b: hashlib.sha256(b).hexdigest()
def binding():
    return all(sha((s / f).read_bytes()) == h for f, h in manifest.items())
assert binding()
available = next(int(x.split()[1]) * 1024 for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:'))
required = c['resident_reservation_bytes'] + c['conservative_other_reservation_bytes']
if available < required:
    (p / 'BLOCKED.json').write_text(json.dumps({'action':'compile and measure','status':'unstarted','available_bytes':available,'required_bytes':required,'reason':'actual headroom below conservative two-reservation budget'}) + '\n')
    raise SystemExit(75)
lock = (p / 'cpu.lock').open('a+')
fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
reservation = {'status':'running','threads':c['CPU_threads'],'affinity':c['CPU_affinity'],'resident_reservation_bytes':c['resident_reservation_bytes'],'per_child_AS_bytes':c['per_child_AS_bytes'],'headroom_bytes':available,'other_reservation_budget_bytes':c['conservative_other_reservation_bytes'],'native_consumer_coordination':[c['native_agreement'],c['consumer_agreement']],'GPU':False}
(p / 'CPU_RESERVATION.json').write_text(json.dumps(reservation, indent=2) + '\n')
os.sched_setaffinity(0, c['CPU_affinity'])
env = dict(os.environ, **c['environment'], CARGO_TARGET_DIR=c['target'])
def cap():
    resource.setrlimit(resource.RLIMIT_AS, (c['per_child_AS_bytes'], c['per_child_AS_bytes']))
start = time.monotonic_ns()
result = {'canonical_base':c['canonical_base'],'source_manifest_sha256':c['source_manifest_sha256'],'baseline':c['baseline'],'cases':[],'matched_pairs':[],'status':'incomplete','source_unchanged':False}
try:
    cmd = ['/usr/bin/timeout','--kill-after=5',str(c['compile_deadline_seconds']),'cargo','build','--locked','--offline','-p','holonics','--bin','aeon_boundary_cost','--message-format=json']
    print('compile_begin', flush=True)
    t = time.monotonic_ns()
    with (p / 'compile.log').open('x') as log:
        completed = subprocess.run(cmd, cwd=s, env=env, preexec_fn=cap, stdout=log, stderr=subprocess.STDOUT)
    result['compile'] = {'exit':completed.returncode,'wall_ns':time.monotonic_ns()-t,'peak_child_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'command':cmd}
    print('compile_terminal ' + json.dumps(result['compile']), flush=True)
    if completed.returncode:
        raise RuntimeError('compile failed; no case executed')
    artifacts = []
    for line in (p / 'compile.log').read_text().splitlines():
        try: a = json.loads(line)
        except ValueError: continue
        if a.get('reason') == 'compiler-artifact' and a.get('target', {}).get('name') == 'aeon_boundary_cost' and a.get('executable'):
            artifacts.append(a)
    assert len(artifacts) == 1
    artifact = artifacts[0]
    (p / 'CUSTODY').mkdir()
    binary = p / 'CUSTODY/aeon_boundary_cost'
    shutil.copy2(artifact['executable'], binary)
    result['binary'] = {'sha256':sha(binary.read_bytes()),'bytes':binary.stat().st_size,'build_path':artifact['executable'],'executed_path':str(binary),'fresh':artifact['fresh'],'source_manifest_sha256':c['source_manifest_sha256']}
    (p / 'BINARY_BINDING.json').write_text(json.dumps(result['binary'], indent=2)+'\n')
    def horizon_expired(_signal, _frame):
        raise TimeoutError('fixed outer horizon deadline reached')
    signal.signal(signal.SIGALRM, horizon_expired)
    signal.alarm(c['horizon_deadline_seconds'])
    horizon_start = time.monotonic_ns()
    (p / 'cases').mkdir()
    for position, ticks in enumerate(c['horizons']):
        pair = {}
        order = ['immediate','deferred'] if position % 2 == 0 else ['deferred','immediate']
        for arm in order:
            if time.monotonic_ns() - horizon_start >= c['horizon_deadline_seconds'] * 10**9:
                raise TimeoutError('fixed horizon job deadline reached')
            key = str(ticks)+'-'+arm
            command = ['/usr/bin/timeout','--kill-after=1',str(c['per_arm_deadline_seconds']),str(binary),arm,str(ticks)]
            t = time.monotonic_ns()
            with (p/'cases'/(key+'.json')).open('x') as output, (p/'cases'/(key+'.stderr')).open('x') as errors:
                proc = subprocess.Popen(command, cwd=s, env=env, preexec_fn=cap, stdout=output, stderr=errors)
                _, status, usage = os.wait4(proc.pid, 0)
                proc.returncode = os.waitstatus_to_exitcode(status)
            wall_ns = time.monotonic_ns() - t
            entry = {'arm':arm,'horizon':ticks,'exit':proc.returncode,'process_wall_ns':wall_ns,'peak_subtree_KiB':usage.ru_maxrss,'child_user_cpu_us':int(Decimal(str(usage.ru_utime))*10**6),'child_system_cpu_us':int(Decimal(str(usage.ru_stime))*10**6),'CPU_time_extent':'foreign OS timeval at microsecond precision, not arbitrary precision process wall time','process_extent':'timeout wrapper plus executed binary through termination; captured before parent parsing/hash/postflight; peak is maximum child-subtree resident, not native heap alone'}
            result['cases'].append(entry)
            print('case_terminal ' + json.dumps({k:entry[k] for k in ['arm','horizon','exit','process_wall_ns','peak_subtree_KiB']}), flush=True)
            if proc.returncode:
                raise RuntimeError('bounded case failed: '+key)
            data = json.loads((p/'cases'/(key+'.json')).read_text())
            assert data['arm'] == arm and data['horizon'] == ticks
            assert data['cold_state_and_arrival_parity']
            pair[arm] = data
            (p / 'PROGRESS.json').write_text(json.dumps(result, indent=2)+'\n')
        different = [k for k in pair['immediate']['signature'] if pair['immediate']['signature'][k] != pair['deferred']['signature'][k]]
        if different:
            result['parity_failure'] = {'horizon':ticks,'signature_fields':different}
            raise AssertionError('full matched signature difference: '+str(different))
        sig = json.dumps(pair['immediate']['signature'], sort_keys=True).encode()
        summary = {'horizon':ticks,'all_signature_fields_equal':True,'signature_sha256':sha(sig),'immediate_primary_ns':pair['immediate']['primary_stage_sum_ns'],'deferred_primary_ns':pair['deferred']['primary_stage_sum_ns'],'immediate_cold_ns':pair['immediate']['cold_stage_sum_ns'],'deferred_cold_ns':pair['deferred']['cold_stage_sum_ns'],'immediate_after_quiet_bits':pair['immediate']['state_bits']['after_quiet'],'deferred_after_quiet_bits':pair['deferred']['state_bits']['after_quiet'],'rational_peak_bits':pair['immediate']['rational_peak_bits']}
        result['matched_pairs'].append(summary)
        print('pair_terminal ' + json.dumps(summary), flush=True)
    signal.alarm(0)
    result['horizon_read_through_last_pair_ns'] = time.monotonic_ns()-horizon_start
    result['status'] = 'completed'
except BaseException as error:
    result['error'] = {'type':type(error).__name__,'message':str(error)}
    raise
finally:
    signal.alarm(0)
    if 'proc' in locals() and proc.returncode is None:
        proc.kill()
        _, status, _ = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    result['runner_read_before_final_postflight_ns'] = time.monotonic_ns()-start
    result['source_unchanged'] = binding()
    result['logs'] = {'compile':sha((p/'compile.log').read_bytes())} if (p/'compile.log').exists() else {}
    result['case_payloads'] = {f.name:sha(f.read_bytes()) for f in sorted((p/'cases').glob('*'))} if (p/'cases').exists() else {}
    (p/'RESULT.json').write_text(json.dumps(result, indent=2)+'\n')
    reservation['status'] = 'released'
    (p/'CPU_RESERVATION.json').write_text(json.dumps(reservation, indent=2)+'\n')
    print('runner_terminal '+json.dumps({'status':result['status'],'source_unchanged':result['source_unchanged'],'matched_pairs':len(result['matched_pairs'])}), flush=True)
