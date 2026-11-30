#!/usr/bin/env python3
"""plant_sets.py SEED N > ROWS: N plain copy lines and N plain reversal lines a symbol set (lowercase, capitals, digits), 3 to 7
distinct items each, the same draws of indices for the two letter cases (rows for read-reach; a seeded generator)."""
import sys, random
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
CAP = [chr(65 + i) for i in range(26)]; LOW = [chr(97 + i) for i in range(26)]; DIG = [str(i) for i in range(10)]
def line(kind, move, items, answer):
    head = f"{move} {' '.join(items)} = "
    print(f"{kind}:w0:{len(head)}\t{head}{' '.join(answer)}\t\\n")
for r in range(N):
    n = 3 + r % 5; idx = rng.sample(range(26), n); dig = rng.sample(range(10), n)
    for name, sym in (('lowercase', LOW), ('capitals', CAP)):
        it = [sym[i] for i in idx]; line(f'copy-{name}', 'copy', it, it); line(f'reverse-{name}', 'reverse', it, it[::-1])
    it = [DIG[i] for i in dig]; line('copy-digits', 'copy', it, it); line('reverse-digits', 'reverse', it, it[::-1])
