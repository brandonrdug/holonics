# What stands in a capital's place under a reversal after digits: rows "reverse d d d X =" with every digit, T and X itself asked at
# the first answer place.   reverse_what.py OUT_ROWS
import random, sys, string
rng = random.Random(20261130)
out = []
for X in string.ascii_uppercase:
    for rep in range(6):
        d = [rng.choice(string.digits) for _ in range(3)]
        known = 'reverse ' + ' '.join(d) + ' ' + X + ' = '
        for asked in dict.fromkeys(list(string.digits) + ['T', X]):
            out.append(f'{X}:{asked}:{rep}:{"".join(d)}\t{known}\t{asked}')
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
print(len(out))
