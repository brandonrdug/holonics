#!/usr/bin/env python3
"""plant_lines.py SEED > ROWS: planted practice lines for the address of a copy and of a reversal (rows for read-reach; a host ruler's
input, drawn by a seeded generator; no state is read or changed).

Kinds, eight lines each of 3 to 7 items: `plain` (distinct items), `same` (one symbol repeated), `wrong` (distinct items; the answer's
item at index W is replaced by a symbol of the set the line does not hold, and the label's middle word names W, so the place to read
is the answer's item W + 1). Sets: capitals and digits for a copy, digits for a reversal."""
import sys, random
rng = random.Random(int(sys.argv[1]))
sets = {'capitals': [chr(65 + i) for i in range(26)], 'digits': [str(i) for i in range(10)]}
def line(move, items, answer, kind, set_, w):
    head = f"{move} {' '.join(items)} = "
    print(f"{move}-{set_}-{kind}:w{w}:{len(head)}\t{head}{' '.join(answer)}\t\\n")
for move, set_ in (('copy', 'capitals'), ('copy', 'digits'), ('reverse', 'digits')):
    for r in range(8):
        n = 3 + r % 5 if r < 5 else rng.randint(4, 7)
        items = rng.sample(sets[set_], n)
        ans = items if move == 'copy' else items[::-1]
        line(move, items, ans, 'plain', set_, 0)
        s = rng.choice(sets[set_]); line(move, [s] * n, [s] * n, 'same', set_, 0)
        w = rng.randint(0, n - 2); x = rng.choice([c for c in sets[set_] if c not in items])
        line(move, items, ans[:w] + [x] + ans[w + 1:], 'wrong', set_, w)
