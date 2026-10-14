from pathlib import Path
import fcntl, hashlib, json, os, resource, subprocess, time

d = Path(__file__).resolve().parent
c = json.loads((d / 'CONFIG.json').read_text())
source = Path(c['source'])
manifest = json.loads((d / 'SOURCE.json').read_text())
started = time.monotonic_ns()
available = next(int(line.split()[1])*1024 for line in Path('/proc/meminfo').read_text().splitlines() if line.startswith('MemAvailable:'))
if available < c['reservation_bytes']:
    (d / 'BLOCKED.json').write_text(json.dumps({'status':'unstarted','reason':'CPU memory headroom below declared reservation','available_bytes':available})+'\n')
    raise SystemExit(75)
(d / 'CPU_RESERVATION.json').write_text(json.dumps({'threads':c['threads'],'reservation_bytes':c['reservation_bytes'],'available_bytes':available,'gpu_lease':False,'source':c['base'],'status':'CPU-only independent reservation; no shared GPU lease acquired'})+'\n')
def binding():
    return all(hashlib.sha256((source / p).read_bytes()).hexdigest() == digest for p, digest in manifest.items())
assert binding()
env = dict(os.environ, CARGO_TARGET_DIR=c['target'], CARGO_BUILD_JOBS=str(c['threads']),
           RAYON_NUM_THREADS=str(c['threads']), CARGO_NET_OFFLINE='true')
def cap():
    resource.setrlimit(resource.RLIMIT_AS, (c['reservation_bytes'], c['reservation_bytes']))
results = []
with (d / 'check.log').open('x') as log:
    for command in c['commands']:
        unit_start = time.monotonic_ns()
        log.write('command ' + json.dumps(command) + '\n'); log.flush()
        result = subprocess.run(['/usr/bin/timeout', '--kill-after=5', str(c['deadline_seconds']), *command],
                                cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, preexec_fn=cap)
        results.append({'command': command, 'exit': result.returncode, 'elapsed_ns': time.monotonic_ns() - unit_start})
        log.write('unit_completed ' + json.dumps(results[-1]) + '\n'); log.flush()
        if result.returncode:
            break
receipt = {'base': c['base'], 'source_manifest_sha256': c['source_sha256'], 'projection': c['projection'],
           'fixed_deadline_seconds': c['deadline_seconds'], 'threads': c['threads'],
           'memory_reservation_bytes': c['reservation_bytes'], 'memory_guard': 'per-child RLIMIT_AS',
           'peak_child_resident_KiB': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
           'wall_ns': time.monotonic_ns() - started, 'commands': results, 'source_unchanged': binding(),
           'log_sha256': hashlib.sha256((d / 'check.log').read_bytes()).hexdigest()}
(d / 'RESULT.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt), flush=True)
