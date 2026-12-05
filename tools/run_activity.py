#!/usr/bin/env python3
"""A run's activity lap by lap, kept whole (a ruler; the level-0 lead, December 5).

`python3 tools/run_activity.py RUN.out GPU.csv [every=50]` aligns each lap's TRACE line of `hnn live` (its wall clock `t=`, the
host's CPU time `host_cpu_ms`, the lap's wall time `wall_ms`, its flow of charge) with the card's samples taken every 100 ms
(`nvidia-smi --query-gpu=timestamp,utilization.gpu,utilization.memory,power.draw --format=csv,noheader -lms 100`). For every
`every`-th lap it prints the lap's wall and host times, the host's busy threads (CPU time over wall time), the card's samples in the
lap as they fell (each one, not their mean), and the lap's flow. Nothing is averaged across laps."""
import sys, datetime
run, csv = sys.argv[1], sys.argv[2]
every = int(dict(a.split('=') for a in sys.argv[3:]).get('every', 50))
samples = []
for line in open(csv):
    f = [x.strip() for x in line.split(',')]
    if len(f) < 4 or not f[1].endswith('%'):
        continue
    t = datetime.datetime.strptime(f[0], '%Y/%m/%d %H:%M:%S.%f').timestamp() * 1000
    samples.append((t, int(f[1].rstrip(' %')), int(f[2].rstrip(' %')), f[3]))
samples.sort()
print('lap | wall ms | host cpu ms | host busy threads | card samples in the lap (gpu%/mem%) | flow')
last_t = None
for line in open(run, errors='replace'):
    if not line.startswith('TRACE '):
        continue
    f = line.split()
    lap = int(f[1])
    kv = dict(x.split('=', 1) for x in f[2:] if '=' in x and not x.startswith(('reach', 'holding')))
    t = int(kv['t'])
    # a run from before the trace carried its wall time: the gap from the lap before
    wall = int(kv['wall_ms']) if 'wall_ms' in kv else (t - last_t if last_t else 0)
    cpu = int(kv.get('host_cpu_ms', 0))
    last_t = t
    if lap % every:
        continue
    inside = [f'{g}/{m}' for (ts, g, m, _) in samples if t - wall <= ts <= t]
    print(f"{lap} | {wall} | {cpu} | {cpu / max(wall, 1):.2f} | {' '.join(inside)} | {kv.get('flow', '')}")
