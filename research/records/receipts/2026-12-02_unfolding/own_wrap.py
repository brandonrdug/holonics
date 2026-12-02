"""Her sums' and differences' places by the place's own two digits and the carry into it: where the digit she writes differs, and
which way. A read made after `near_ten.py` showed the slips flat in the column below and steep in the place's own total; no guess
was fixed before it, so it is a description and scores nothing.

python3 own_wrap.py Z5_writes.md Z6_writes.md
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


def band(s, op):
    if op == '+':
        return 'under ten' if s <= 9 else 'ten to twelve' if s <= 12 else 'thirteen up'
    return 'zero up' if s >= 0 else 'minus one to minus three' if s >= -3 else 'minus four down'


for op in '+-':
    rows = [(a, b, c) for a, o, b, c in probs if o == op and (op == '+' or a >= b)]
    cell = collections.defaultdict(collections.Counter)
    for a, b, c in rows:
        t = str(a + b if op == '+' else a - b)
        if len(c) != len(t):
            continue
        A, B = str(a)[::-1], str(b)[::-1]
        n = max(len(A), len(B))
        da = [int(A[k]) if k < len(A) else 0 for k in range(n)]
        db = [int(B[k]) if k < len(B) else 0 for k in range(n)]
        carry = [0]
        for k in range(n):
            s = da[k] + db[k] + carry[k] if op == '+' else da[k] - db[k] - carry[k]
            carry.append((1 if s >= 10 else 0) if op == '+' else (1 if s < 0 else 0))
        for k in range(min(n, len(t))):
            d = (int(c[::-1][k]) - int(t[::-1][k]) + 5) % 10 - 5
            pair = da[k] + db[k] if op == '+' else da[k] - db[k]
            where = 'units' if k == 0 else 'last operand place' if k == n - 1 else 'between'
            # both operands present at this place?
            both = k < len(A) and k < len(B)
            key = (where, 'both digits' if both else 'one digit', band(pair, op), carry[k])
            cell[key]['n'] += 1
            cell[key][d] += 1
    print('sums' if op == '+' else 'differences', len(rows), 'distinct records')
    print('  place, operands there, the pair alone, carry in: places, share one low, whole, one high, other')
    for key in sorted(cell):
        c = cell[key]
        n = c['n']
        if n < 6:
            continue
        other = n - c[0] - c[1] - c[-1]
        print(f'  {key[0]:19s} {key[1]:11s} {key[2]:24s} carry {key[3]}: {n:4d}  -1 {c[-1] / n:.3f}  0 {c[0] / n:.3f}  +1 {c[1] / n:.3f}  other {other / n:.3f}')
