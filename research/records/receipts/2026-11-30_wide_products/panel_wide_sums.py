"""panel_wide_sums.py OUT: a ruler's panel of sums of two operands of equal width, three and five digits, with no zero digit, sixteen
records each, none before (labels `terrain:sum-w{W}:hK`), drawn by a fixed seed. The world writes sums of one to three digits; five-digit
operands are a width it never wrote. Terrain at the exterior: the rows are generated arithmetic."""
import random, sys
rng = random.Random(0x73756d73)
rows = []
for w in (3, 4, 5):
    for k in range(16):
        a, b = (int(''.join(str(rng.randint(1, 9)) for _ in range(w))) for _ in range(2))
        rows.append(f"terrain:sum-w{w}:h{k}\t{a} + {b} = \t{a + b}")
open(sys.argv[1], 'w').write('\n'.join(rows) + '\n')
print(len(rows), 'rows')
