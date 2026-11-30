#!/usr/bin/env python3
"""plant_gate.py STATE OUT B: a state's heard rows' gate set by hand: the slopes `a` at zero and the bias `b` at B (65536 is one, the
heard row added as itself; 0 switches the term off). A founding's tool and a ruler's; every other line of the state is copied."""
import sys
src, out, b = sys.argv[1], sys.argv[2], int(sys.argv[3])
plant = False
done = 0
with open(src) as f, open(out, 'w') as g:
    for line in f:
        if plant:
            n = len(line.split())
            g.write(' '.join(['0'] * (n - 1) + [str(b)]) + '\n')
            plant = False
            done += 1
            continue
        if line.startswith('heard '):
            plant = True
        g.write(line)
assert done == 1, 'a state that holds no heard rows, or more than one block'
print(f'gate planted: slopes at zero, bias {b}')
