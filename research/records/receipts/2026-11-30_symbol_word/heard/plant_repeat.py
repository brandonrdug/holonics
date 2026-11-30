#!/usr/bin/env python3
"""plant_repeat.py SEED N > ROWS: N copy lines and N reversal lines a symbol set (lowercase, capitals, digits) of one symbol repeated,
3 to 7 items each, the same draws of the letter for the two cases (rows for read-reach; a seeded generator). On such a line every item
is the answer's symbol, so a head's share on any item brings the reference."""
import sys, random
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
def line(kind, move, items):
    head = f"{move} {' '.join(items)} = "
    print(f"{kind}:w0:{len(head)}\t{head}{' '.join(items)}\t\\n")
for r in range(N):
    n = 3 + r % 5; i = rng.randrange(26); d = rng.randrange(10)
    for name, ch in (('lowercase', chr(97 + i)), ('capitals', chr(65 + i)), ('digits', str(d))):
        line(f'copy-{name}', 'copy', [ch] * n); line(f'reverse-{name}', 'reverse', [ch] * n)
