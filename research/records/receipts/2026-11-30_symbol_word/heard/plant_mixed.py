#!/usr/bin/env python3
"""plant_mixed.py SEED > ROWS: planted five-item lines that mix a shown set with a held one, for which side of the lock a held symbol
disturbs (rows for read-reach; a host ruler's input, drawn by a seeded generator). Kinds, eight lines each:
copy-plain-cap (capitals), copy-plain-low (lowercase), copy-ansLow (capital sources, the answer's first three items written in
lowercase), copy-ansCap (lowercase sources, the answer's first three written as capitals), copy-oneLow (capitals, item 3 a lowercase
letter), copy-oneCap (lowercase, item 3 a capital), reverse-plain-dig (digits), reverse-oneCap (digits, the item written third a
capital), reverse-oneLow (the same with a lowercase letter)."""
import sys, random
rng = random.Random(int(sys.argv[1]))
CAP = [chr(65 + i) for i in range(26)]; LOW = [chr(97 + i) for i in range(26)]; DIG = [str(i) for i in range(10)]
def line(kind, move, items, answer):
    head = f"{move} {' '.join(items)} = "
    print(f"{kind}:w0:{len(head)}\t{head}{' '.join(answer)}\t\\n")
for r in range(8):
    idx = rng.sample(range(26), 5); cap = [CAP[i] for i in idx]; low = [LOW[i] for i in idx]
    line('copy-plain-cap', 'copy', cap, cap); line('copy-plain-low', 'copy', low, low)
    line('copy-ansLow', 'copy', cap, low[:3] + cap[3:]); line('copy-ansCap', 'copy', low, cap[:3] + low[3:])
    one = cap[:2] + [low[2]] + cap[3:]; line('copy-oneLow', 'copy', one, one)
    one = low[:2] + [cap[2]] + low[3:]; line('copy-oneCap', 'copy', one, one)
    dig = rng.sample(DIG, 5); line('reverse-plain-dig', 'reverse', dig, dig[::-1])
    for kind, sym in (('reverse-oneCap', cap[0]), ('reverse-oneLow', low[0])):
        one = dig[:2] + [sym] + dig[3:]; line(kind, 'reverse', one, one[::-1])
