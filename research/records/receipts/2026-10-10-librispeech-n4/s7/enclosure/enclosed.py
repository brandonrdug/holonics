"""The controller of one enclosed job (S6), run by enclose.sh as its own service INSIDE the slice. It admits itself
first (its own cgroup's parent is the slice, whose memory cap is the shared aggregate and swap cap 0), then launches
the job as a transient oneshot service in the same slice; the job admits itself before native work (admit.py). After
the job it reads back the unit and the slice, stops the unit and records quiescence.
Usage: enclosed.py <name> <job cap bytes> <deadline s> <log path> -- <command...>"""
import json
import os
import subprocess
import sys
import time
import uuid

SLICE = 'holonics-dev-opus.slice'
AGGREGATE = 8589934592
name, job_max, deadline, log = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
cmd = sys.argv[sys.argv.index('--') + 1:]


def cg(p, f):
    return open(f'/sys/fs/cgroup{p}/{f}').read().strip()


def show(unit, *props):
    out = subprocess.run(['systemctl', '--user', 'show', unit] + [a for p in props for a in ('-p', p)],
                         capture_output=True, text=True).stdout
    return dict(l.split('=', 1) for l in out.splitlines() if '=' in l)


own = [l.split('::', 1)[1] for l in open('/proc/self/cgroup').read().splitlines() if l.startswith('0::')][0]
own_parent = os.path.dirname(own)
controller = {'cgroup': own, 'parent': own_parent, 'parent_memory_max': cg(own_parent, 'memory.max'),
              'parent_swap_max': cg(own_parent, 'memory.swap.max'), 'own_memory_max': cg(own, 'memory.max')}
if (os.path.basename(own_parent) != SLICE or controller['parent_memory_max'] != str(AGGREGATE)
        or controller['parent_swap_max'] != '0'):
    open(log + '.enclosure.json', 'w').write(json.dumps({'controller_refused': controller}, indent=1))
    sys.exit(f'controller admission refused before any job: {controller}')
unit = f'holonics-opus-{name}-{uuid.uuid4().hex[:8]}.service'
here = os.path.dirname(os.path.abspath(__file__))
inner = ['/usr/bin/python3', os.path.join(here, 'admit.py'), log + '.admission.json', SLICE, str(job_max), str(AGGREGATE),
         str(deadline)] + cmd
argv = ['systemd-run', '--user', '--quiet', f'--unit={unit}', f'--slice={SLICE}', '--service-type=oneshot',
        '--remain-after-exit', '-p', f'MemoryMax={job_max}', '-p', 'MemorySwapMax=0', '-p', f'WorkingDirectory={os.getcwd()}',
        '-p', f'StandardOutput=file:{log}', '-p', f'StandardError=file:{log}.err'] + inner
t = time.monotonic_ns()
run = subprocess.run(argv, capture_output=True, text=True)
wall = time.monotonic_ns() - t
u = show(unit, 'ControlGroup', 'MemoryMax', 'MemorySwapMax', 'MemoryPeak', 'MemoryCurrent', 'Result', 'ExecMainStatus', 'Slice')
sl = show(SLICE, 'ControlGroup', 'MemoryMax', 'MemorySwapMax', 'MemoryPeak', 'MemoryCurrent')


def events(path):
    try:
        return dict(l.split() for l in cg(path, 'memory.events').splitlines())
    except (OSError, ValueError):
        return {}


memory_events = {'unit': events(u.get('ControlGroup', '')) if u.get('ControlGroup') else {},
                 'slice': events(own_parent), 'controller': events(own)}
try:
    admission = json.load(open(log + '.admission.json'))
except (OSError, ValueError):
    admission = {}
evidence = {
    'unit': unit,
    'admitted_before_native_work': admission.get('admitted'),
    'admission': admission,
    'controller': controller,
    # A finished oneshot unit's ControlGroup reads empty, so membership is the admission's own cgroup, read inside the
    # child before native work, equal to the slice's path joined with this unit's name.
    'job_inside_its_unit': admission.get('cgroup') == f"{sl.get('ControlGroup')}/{unit}",
    'unit_readback': u,
    'slice_readback': sl,
    'memory_events': memory_events,
    'outside_the_slice': 'only the systemd-run --wait client of enclose.sh, which computes nothing and waits on the controller unit',
    'encloses': 'the slice holds the controller service (this readback and the systemd-run client) and the job service '
                '(the pre-exec admission, the timeout, the native command and its descendants)',
    'exit': u.get('ExecMainStatus'),
    'result': u.get('Result'),
    'wall_ns': wall,
    'systemd_run_rc': run.returncode,
    'systemd_run_stderr': run.stderr.strip(),
}
subprocess.run(['systemctl', '--user', 'stop', unit], capture_output=True)
after = show(unit, 'ActiveState', 'ControlGroup')
# Quiescent: the unit holds no cgroup (no process left), whether it ended inactive or failed; a failed unit is then
# reset so nothing of it remains loaded.
evidence['unit_after_stop'] = after
evidence['quiescent_after_stop'] = after.get('ActiveState') in ('inactive', 'failed') and not after.get('ControlGroup')
subprocess.run(['systemctl', '--user', 'reset-failed', unit], capture_output=True)
open(log + '.enclosure.json', 'w').write(json.dumps(evidence, indent=1))
print(json.dumps(evidence), flush=True)
