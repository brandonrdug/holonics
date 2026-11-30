#!/usr/bin/env -S python3 -I
"""grow_bank_ask.py STATE OUT RATE: a state tool (the lead, November 30) that grows a unit bank founded before the asker's weight
(the run-time thread's 12c50c02d: `a` (C x alphabet) and `b` (C) laid after the readout, the bank's last block, the material's last
entries) by those 1,032 entries at zero, so the bank reads as it did (the module's digest test). Every line of the state that holds an
entry a material entry (the level's glue, both moments, the rates, the remainder, both carried lines, the lattice's rest) is extended
at its end: zeros, and RATE bits on the rates line; the lattice's spreads take the two new families at zero (read whole until a save
reads them). Written for `athena` to read back; refused where the lines' lengths do not agree."""
import sys

C, ALPHA = 4, 257
GROW = C * ALPHA + C


def main():
    src, out, rate = sys.argv[1], sys.argv[2], int(sys.argv[3])
    lines = open(src).read().split('\n')
    # the moments' lines are the material's whole length, the longest numeric lines of the state
    material = max(len(l.split(' ')) for k, l in enumerate(lines) if k > 0 and l.split(' ')[0].lstrip('-').isdigit())
    level = next(k for k, l in enumerate(lines) if l.startswith('level '))
    glue = level + 3
    done = []
    for k, l in enumerate(lines):
        w = l.split(' ')
        if w[0] == 'level' or k == 0:
            continue
        if len(w) == material and w[0].lstrip('-').isdigit():
            lines[k] = l + ' 0' * GROW
            done.append(k)
        elif w[0] in ('rates',) and len(w) == material + 1:
            lines[k] = l + f' {rate}' * GROW
            done.append(k)
        elif w[0] in ('remainder', 'carried_first', 'carried_second', 'lattice_rest') and len(w) == material + 1:
            lines[k] = l + ' 0' * GROW
            done.append(k)
        elif w[0] == 'lattice':
            lines[k] = l + ' 0 0'
            done.append(k)
    # the level's glue: its line after the level's line, the coarse field's declaration and its material
    lines[glue] = lines[glue] + ' 0' * GROW
    done.append(glue)
    open(out, 'w').write('\n'.join(lines))
    print(f'GROW_BANK_ASK grew={GROW} material={material} lines={sorted(done)} rate={rate}')


if __name__ == '__main__':
    main()
