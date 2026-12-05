#!/usr/bin/env python3
"""Where the card's warps wait, instruction by instruction (a ruler; the level-0 lead, December 5).

`python3 tools/card_stalls.py OUT -- COMMAND...` runs COMMAND (an `hnn` run, a few laps are enough) under CUPTI's continuous PC
sampling and prints, for the section kernel `level_section`, every stall reason's share of the samples and, for the samples that
wait on a load (`long_scoreboard`), what the waiting instruction waits on: a load from the stores or a table (`LDG`, `LD`), the
kernel's own spilled arrays (`LDL`), shared memory (`LDS`), or an atomic. Each sample is one warp's state at one cycle, so the
shares are the card's own time, not an estimate from a model.

The sampler and its reader are CUPTI's own samples (`/opt/cuda/extras/CUPTI/samples/pc_sampling_continuous` and
`pc_sampling_utility`), built once into `OUT/cupti`. The instruction a sampled offset names is read from the kernel compiled the
way the card's driver compiles its PTX (`nvcc -cubin -O3 -arch=sm_89`), so the attribution holds while the driver's compiler and
the toolkit's are one version. The run's own outputs go where its command sends them; OUT holds the samples and their reading."""
import collections, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CUPTI = '/opt/cuda/extras/CUPTI/samples'
KERNEL = os.path.join(HERE, 'crates/hnn-card/kernels/level.cu')
LOADS = re.compile(r'(LD|LDG|LDL|LDS|ATOM|ATOMS)(\.|$)')


def build(out):
    root = os.path.join(out, 'cupti')
    lib = os.path.join(root, 'pc_sampling_continuous', 'libpc_sampling_continuous.so')
    util = os.path.join(root, 'pc_sampling_utility', 'pc_sampling_utility')
    if not (os.path.exists(lib) and os.path.exists(util)):
        os.makedirs(root, exist_ok=True)
        for d in ('pc_sampling_continuous', 'pc_sampling_utility', 'common', 'extensions'):
            if not os.path.exists(os.path.join(root, d)):
                shutil.copytree(os.path.join(CUPTI, d), os.path.join(root, d))
        env = dict(os.environ, PATH='/opt/cuda/bin:' + os.environ.get('PATH', ''))
        for d in ('pc_sampling_continuous', 'pc_sampling_utility'):
            subprocess.run(['make', 'CUDA_INSTALL_PATH=/opt/cuda'], cwd=os.path.join(root, d), env=env, check=True,
                           stdout=subprocess.DEVNULL)
    return root, util


def sass(out):
    cubin = os.path.join(out, 'level.cubin')
    subprocess.run(['/opt/cuda/bin/nvcc', '-cubin', '-O3', '--std=c++17', '-arch=sm_89', '-o', cubin, KERNEL], check=True)
    text = subprocess.run(['/opt/cuda/bin/cuobjdump', '-sass', '-fun', 'level_section', cubin], check=True,
                          capture_output=True, text=True).stdout
    ins, order = {}, []
    for line in text.splitlines():
        m = re.match(r'\s+/\*([0-9a-f]{4,})\*/\s+(.*?);', line)
        if m:
            a = int(m[1], 16)
            ins[a] = m[2].strip()
            order.append(a)
    return ins, order


def waits_on(ins, order, idx, pc):
    """The load whose destination the stalled instruction reads, searched back up to 60 instructions."""
    i = idx.get(pc)
    if i is None:
        return 'unmapped'
    txt = ins[pc]
    regs = set(re.findall(r'\bR(\d+)\b', txt.split(' ', 1)[1] if ' ' in txt else ''))
    for j in range(i - 1, max(-1, i - 60), -1):
        t = ins[order[j]]
        op = t.split()[1] if t.startswith('@') else t.split()[0]
        if LOADS.match(op):
            dst = re.findall(r'\bR(\d+)\b', t)
            if dst and dst[0] in regs:
                return op.split('.')[0] + ('.CONSTANT' if 'CONSTANT' in op else '')
    return 'not found'


def main(argv):
    if '--' not in argv or argv.index('--') != 2:
        sys.exit(__doc__)
    out, cmd = os.path.abspath(argv[1]), argv[3:]
    os.makedirs(out, exist_ok=True)
    root, util = build(out)
    env = dict(os.environ, LD_LIBRARY_PATH='/opt/cuda/lib64:' + os.path.join(root, 'pc_sampling_continuous'))
    # a buffer wide enough for every offset of a kernel of half a megabyte of instructions
    subprocess.run(['perl', os.path.join(root, 'pc_sampling_continuous', 'libpc_sampling_continuous.pl'), '--collection-mode', '1',
                    '--sampling-period', '12', '--scratch-buf-size', str(16 << 20), '--pc-config-buf-record-count', '30000',
                    '--pc-circular-buf-record-count', '3000', '--file-name', 'pcs.dat', '--app', ' '.join(cmd)],
                   cwd=out, env=env, check=True, stdout=open(os.path.join(out, 'run.out'), 'w'), stderr=subprocess.STDOUT)
    read = subprocess.run([util, '--file-name', '1_pcs.dat'], cwd=out, env=env, capture_output=True, text=True).stdout
    open(os.path.join(out, 'samples.txt'), 'w').write(read)
    ins, order = sass(out)
    idx = {a: i for i, a in enumerate(order)}
    reasons, loads = collections.Counter(), collections.Counter()
    for line in read.splitlines():
        if not line.startswith('functionName: level_section'):
            continue
        at = re.search(r'pcOffset: (\d+)', line)
        if at is None:
            continue
        pc = int(at[1])
        for name, v in re.findall(r'stalled_(\w+?): (\d+)', line):
            if not name.endswith('_not_issued'):
                reasons[name] += int(v)
        m = re.search(r'stalled_long_scoreboard: (\d+)', line)
        if m:
            loads[waits_on(ins, order, idx, pc)] += int(m[1])
    total, waiting = sum(reasons.values()), sum(loads.values())
    if not total:
        sys.exit('STALLS no samples of level_section (see OUT/run.out)')
    print(f'STALLS samples={total} kernel_bytes={order[-1] + 16 if order else 0}')
    print('STALLS reason ' + ' '.join(f'{k}={100 * v / total:.1f}%' for k, v in reasons.most_common(10)))
    print('STALLS long_scoreboard_waits_on ' + ' '.join(f'{k}={100 * v / waiting:.1f}%' for k, v in loads.most_common()))


if __name__ == '__main__':
    main(sys.argv)
