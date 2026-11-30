#!/usr/bin/env python3
"""plant_slopes.py STATE OUT ENTRIES: a state's heard block's gate set by hand to ENTRIES (one whole number a line: the slopes on the
material's grain, then the bias on 2^-16 bits). A ruler's plant on a saved state: every other line of the state is copied."""
import sys
src, out = sys.argv[1], sys.argv[2]; e = [l.strip() for l in open(sys.argv[3]) if l.strip()]
plant = False; done = 0
with open(src) as f, open(out, 'w') as g:
    for line in f:
        if plant:
            assert len(line.split()) == len(e), 'the block holds another count of entries'
            g.write(' '.join(e) + '\n'); plant = False; done += 1; continue
        if line.startswith('heard '): plant = True
        g.write(line)
assert done == 1, 'a state that holds no heard block, or more than one'
print(f'planted {len(e)} entries')
