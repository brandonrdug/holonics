"""Her sums' and differences' places by how many places stand below them (the places she has not yet written when she writes this
one, since she writes the top place first), with the operands' widths. A description made after `near_ten.py` and `own_wrap.py`;
no guess was fixed before it.

python3 by_depth.py Z5_writes.md Z6_writes.md
"""
import collections
import re
import sys

pat = re.compile(r'(?:(?<=⏎)|^)(\d+) ([+\-]) (\d+) = (\d+)⏎')
probs = set()
for path in sys.argv[1:]:
    for line in open(path, encoding='utf-8', errors='replace').read().split('\n'):
        m = re.match(r'\| ([^|]+?:h\d+) \| `(.*?)` \| `(.*?)` \| `(.*?)` \| (yes|no) \|', line)
        if m:
            _, prompt, _, written, _ = m.groups()
            hm = re.match(r'(\d+) ([+\-]) (\d+) = $', prompt)
            first = written.split('⏎')[0]
            if hm and first.isdigit() and '⏎' in written:
                probs.add((int(hm.group(1)), hm.group(2), int(hm.group(3)), first))
            for mm in pat.finditer(written):
                probs.add((int(mm.group(1)), mm.group(2), int(mm.group(3)), mm.group(4)))
        else:
            for mm in pat.finditer(line.replace('\\n', '⏎') + '⏎'):
                probs.add((int(mm.group(1)), mm.group(2), int(mm.group(3)), mm.group(4)))

for op in '+-':
    rows = [(a, b, c) for a, o, b, c in probs if o == op and (op == '+' or a >= b)]
    depth = collections.defaultdict(lambda: [0, 0, 0, 0])
    shared = collections.defaultdict(lambda: [0, 0])
    lengths = [0, 0]
    for a, b, c in rows:
        t = str(a + b if op == '+' else a - b)
        lengths[0] += 1
        if len(c) != len(t):
            lengths[1] += 1
            continue
        short = min(len(str(a)), len(str(b)))
        for k in range(len(t)):
            d = (int(c[::-1][k]) - int(t[::-1][k]) + 5) % 10 - 5
            cell = depth[k]
            cell[0] += 1
            cell[1] += d == -1
            cell[2] += d == 1
            cell[3] += d not in (-1, 0, 1)
            # the places below this one at which both operands hold a digit: the columns whose pair the place's carry passes through
            s = shared[min(k, short)]
            s[0] += 1
            s[1] += d != 0
    name = 'sums' if op == '+' else 'differences'
    print(f'{name}: {lengths[0]} distinct records, {lengths[1]} of another length than the reference')
    print('  places below it: places, one low, one high, other, share that differ')
    for k in sorted(depth):
        n, lo, hi, other = depth[k]
        print(f'  {k}: {n:4d}  {lo:3d}  {hi:3d}  {other:3d}  {(lo + hi + other) / n:.3f}')
    print('  columns of two digits below it: places, share that differ')
    for k in sorted(shared):
        n, off = shared[k]
        print(f'  {k}: {n:4d}  {off / n:.3f}')
