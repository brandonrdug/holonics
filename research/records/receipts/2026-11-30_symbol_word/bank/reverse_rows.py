# Rows for the reversal's read (GUESS_R1): "reverse a b c X = " asked for X at the first answer place.
#   group B: a b c digits, X each capital;  group A: a b c capitals;  group C: all digits;  group E: "copy x l l l = " in lowercase.
import random, sys
random.seed(20261130)
digits = '0123456789'; caps = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'; lows = caps.lower()
out = open(sys.argv[1], 'w')
for rep in range(6):
    for X in caps:
        d = random.sample(digits, 3); out.write(f'B:{X}:{rep}\treverse {" ".join(d)} {X} = \t{X}\n')
        c = random.sample([y for y in caps if y != X], 3); out.write(f'A:{X}:{rep}\treverse {" ".join(c)} {X} = \t{X}\n')
    for X in digits:
        d = random.sample([y for y in digits if y != X], 3); out.write(f'C:{X}:{rep}\treverse {" ".join(d)} {X} = \t{X}\n')
    for x in lows:
        l = random.sample([y for y in lows if y != x], 3); out.write(f'E:{x}:{rep}\tcopy {x} {" ".join(l)} = \t{x}\n')
