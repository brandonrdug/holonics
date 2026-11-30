#!/usr/bin/env python3
"""plant_grips.py STATE OUT B G0 G1 ...: a woven block's gate and grips set by hand for a parity: the slopes `a` at zero, the bias `b` at
B, and each string's grip (65536 is one; the block's own string first). A ruler's tool; every other line of the state is copied."""
import sys
src, out, b = sys.argv[1], sys.argv[2], int(sys.argv[3])
grips = [int(v) for v in sys.argv[4:]]
plant = False
done = 0
with open(src) as f, open(out, 'w') as g:
    for line in f:
        if plant:
            n = len(line.split())
            width = n - 1 - len(grips)
            assert width > 0 and 'weave' in head, 'a block whose grips are not the strings given'
            g.write(' '.join(['0'] * width + [str(b)] + [str(v) for v in grips]) + '\n')
            plant = False
            done += 1
            continue
        if line.startswith('heard '):
            plant = True
            head = line
            assert len(line.split(' weave ')[1].split()) + 1 == len(grips), 'one grip a string, the own first'
        g.write(line)
assert done == 1, 'a state that holds no heard rows, or more than one block'
print(f'gate and grips planted: slopes at zero, bias {b}, grips {grips}')
