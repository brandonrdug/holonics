"""panel_by_multiplier.py OUT: a ruler's panel of products by each multiplier 2 to 9, first operands of three and of five digits, eight
records each, none before (labels `terrain:product-w{W}b{B}:hK`), drawn by a fixed seed from operands with no zero digit so every place
carries a product. Terrain at the exterior: the rows are generated arithmetic."""
import random, sys
rng = random.Random(0x70726f64)
rows = []
for b in range(2, 10):
    for w in (3, 5):
        for k in range(8):
            a = int(''.join(str(rng.randint(1, 9)) for _ in range(w)))
            rows.append(f"terrain:product-w{w}b{b}:h{k}\t{a} * {b} = \t{a * b}")
open(sys.argv[1], 'w').write('\n'.join(rows) + '\n')
print(len(rows), 'rows')
