#!/usr/bin/env -S python3 -I
"""grow_bank_held.py STATE OUT RATE W: a state tool (the run-time thread, November 30; the twin of the lead's grow_bank_ask.py) that
grows a unit bank founded before its gates read the charges the bank holds (`H`, C x C*W, laid after the asker's biases, the bank's
last block, the material's last entries) by those entries at zero, so the bank reads as it did (the module's digest test). W is the
drive's width, the level's coarse width (64 on the line: 1,024 entries). Every line of the state that holds an entry a material
entry (the level's glue, both moments, the rates, the remainder, both carried lines, the lattice's rest) is extended at its end:
zeros, and RATE bits on the rates line; the lattice's spreads take the one new family at zero (read whole until a save reads it).
Written for `athena` to read back; refused where the lines' lengths do not agree. Not run on a state by its author: the lines it
extends are the ones grow_bank_ask.py extends."""
import sys

C = 4


def main():
    src, out, rate, w = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    grow = C * C * w
    lines = open(src).read().split('\n')
    # the moments' lines are the material's whole length, the longest numeric lines of the state
    material = max(len(l.split(' ')) for k, l in enumerate(lines) if k > 0 and l.split(' ')[0].lstrip('-').isdigit())
    level = next(k for k, l in enumerate(lines) if l.startswith('level '))
    glue = level + 3
    done = []
    for k, l in enumerate(lines):
        word = l.split(' ')
        if word[0] == 'level' or k == 0:
            continue
        if len(word) == material and word[0].lstrip('-').isdigit():
            lines[k] = l + ' 0' * grow
            done.append(k)
        elif word[0] in ('rates',) and len(word) == material + 1:
            lines[k] = l + f' {rate}' * grow
            done.append(k)
        elif word[0] in ('remainder', 'carried_first', 'carried_second', 'lattice_rest') and len(word) == material + 1:
            lines[k] = l + ' 0' * grow
            done.append(k)
        elif word[0] == 'lattice':
            lines[k] = l + ' 0'
            done.append(k)
    if glue in done:
        sys.exit('GROW_BANK_HELD refused: the level\'s glue line is as long as the material')
    # the level's glue: its line after the level's line, the coarse field's declaration and its material
    lines[glue] = lines[glue] + ' 0' * grow
    done.append(glue)
    open(out, 'w').write('\n'.join(lines))
    print(f'GROW_BANK_HELD grew={grow} material={material} lines={sorted(done)} rate={rate}')


if __name__ == '__main__':
    main()
