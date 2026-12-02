"""Her sums' interior places, read against how near the column below stands to ten.

Guess E1 (fixed 19:20 UTC, December 2, before this read): the share of interior places that slip is at least three times higher
where the column below totals 8 to 11 (its two digits and the carry into it) than where it totals 6 or less or 13 or more. A soft
comparison of a magnitude with ten slips near ten; a smear blind to the operands is flat in the total.

python3 near_ten.py Z5_writes.md Z6_writes.md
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
    by_total = collections.defaultdict(lambda: [0, 0])
    by_own = collections.defaultdict(lambda: [0, 0])
    for a, b, c in rows:
        t = str(a + b if op == '+' else a - b)
        if len(c) != len(t):
            continue
        A, B = str(a)[::-1], str(b)[::-1]
        n = max(len(A), len(B))
        da = [int(A[k]) if k < len(A) else 0 for k in range(n)]
        db = [int(B[k]) if k < len(B) else 0 for k in range(n)]
        carry = [0]
        tot = []
        for k in range(n):
            s = da[k] + db[k] + carry[k] if op == '+' else da[k] - db[k] - carry[k]
            tot.append(s)
            carry.append((1 if s >= 10 else 0) if op == '+' else (1 if s < 0 else 0))
        for k in range(1, len(t)):
            off = int(c[::-1][k]) != int(t[::-1][k])
            by_total[tot[k - 1]][0] += 1
            by_total[tot[k - 1]][1] += off
            if k < n:
                by_own[tot[k]][0] += 1
                by_own[tot[k]][1] += off
    name = 'sums' if op == '+' else 'differences'
    print(f'{name}: {len(rows)} distinct records; interior places (a column below, lengths agree) by the total of the column below')
    for s in sorted(by_total):
        n, off = by_total[s]
        print(f'  total below {s:3d}: {n:4d} places, {off:3d} differ, {off / n:.3f}')
    edge = (8, 11) if op == '+' else (-2, 1)
    near = [by_total[s] for s in by_total if edge[0] <= s <= edge[1]]
    far = [by_total[s] for s in by_total if s <= edge[0] - 2 or s >= edge[1] + 2]
    nn, no = sum(x[0] for x in near), sum(x[1] for x in near)
    fn, fo = sum(x[0] for x in far), sum(x[1] for x in far)
    print(f'  near the crossing ({edge[0]} to {edge[1]}): {no} of {nn}, {no / max(nn, 1):.3f};  far from it: {fo} of {fn}, {fo / max(fn, 1):.3f}')
    print(f'  by the place\'s own total:')
    for s in sorted(by_own):
        n, off = by_own[s]
        print(f'    own total {s:3d}: {n:4d} places, {off:3d} differ, {off / n:.3f}')
