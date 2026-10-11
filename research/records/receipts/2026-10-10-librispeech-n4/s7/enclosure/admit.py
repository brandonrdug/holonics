"""Pre-exec admission inside the job service (S6): read this process's own cgroup and the effective memory and swap
limits before any native work; exec the command only if the cgroup's parent is the declared slice, the unit's
memory.max is the declared job cap, the slice's is the shared aggregate, and both swap limits are 0. Otherwise exit 97
before native work. Usage: admit.py <evidence path> <slice name> <job cap> <aggregate cap> <deadline s> <command...>"""
import json
import os
import sys

evidence, slice_name, job_cap, aggregate, deadline = sys.argv[1:6]
cmd = sys.argv[6:]
path = [l.split('::', 1)[1] for l in open('/proc/self/cgroup').read().splitlines() if l.startswith('0::')][0]


def read(p, f):
    return open(f'/sys/fs/cgroup{p}/{f}').read().strip()


parent = os.path.dirname(path)
record = {
    'cgroup': path,
    'unit_memory_max': read(path, 'memory.max'),
    'unit_swap_max': read(path, 'memory.swap.max'),
    'parent': parent,
    'parent_memory_max': read(parent, 'memory.max'),
    'parent_swap_max': read(parent, 'memory.swap.max'),
    'parent_is_slice': os.path.basename(parent) == slice_name,
    'pid': os.getpid(),
}
record['admitted'] = (
    record['parent_is_slice']
    and record['unit_memory_max'] == job_cap
    and record['parent_memory_max'] == aggregate
    and record['unit_swap_max'] == '0'
    and record['parent_swap_max'] == '0'
)
open(evidence, 'w').write(json.dumps(record, indent=1))
if not record['admitted']:
    print(f'ADMISSION REFUSED before native work: {record}', flush=True)
    sys.exit(97)
os.execv('/usr/bin/timeout', ['/usr/bin/timeout', '-k', '2', deadline] + cmd)
