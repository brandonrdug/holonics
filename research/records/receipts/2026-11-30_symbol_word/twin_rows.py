#!/usr/bin/env python3
"""A ruler's state: every lowercase letter's rows set to its capital's rows and the case's mean difference.

    python3 twin_rows.py STATE CODEC OUT

Reads a learner's saved state as text (its third line is the material; the first three blocks are the encodings `enc`, `before`
and `after`, `(A + 1)` rows of `D` each), and writes OUT with, in each of the three tables, row(lowercase k) = row(capital K) +
round(mean of the lowercase rows - mean of the capital rows). Every other octet of the state is kept. The state it writes is a
ruler's: a planted sharing of identity between a letter's two cases, to read whether a move shown on the capitals then reaches the
lowercase letters with no further deposit. It is never a line's state.
"""
import sys

A, D = 257, 224


def main(state, codec, out):
    by = {int(b): c for c, b in enumerate(open(codec).read().split('\n')[1].split())}
    data = open(state, 'rb').read()
    first = data.index(b'\n') + 1
    second = data.index(b'\n', first) + 1
    end = data.index(b'\n', second)
    tokens = data[second:end].split(b' ')
    assert b' '.join(tokens) == data[second:end], 'the material line is not single-spaced'
    caps = [by[b] for b in range(ord('A'), ord('Z') + 1)]
    lows = [by[b] for b in range(ord('a'), ord('z') + 1)]
    moved = 0
    for table in range(3):
        base = table * (A + 1) * D
        row = lambda c: [int(t) for t in tokens[base + c * D:base + (c + 1) * D]]
        cap_rows, low_rows = [row(c) for c in caps], [row(c) for c in lows]
        case = [round((sum(l[i] for l in low_rows) - sum(c[i] for c in cap_rows)) / 26) for i in range(D)]
        for k, c in enumerate(lows):
            new = [cap_rows[k][i] + case[i] for i in range(D)]
            moved += sum(1 for i in range(D) if new[i] != low_rows[k][i])
            tokens[base + c * D:base + (c + 1) * D] = [str(v).encode() for v in new]
    open(out, 'wb').write(data[:second] + b' '.join(tokens) + data[end:])
    print(f'TWIN_ROWS tables=3 letters=26 entries_moved={moved} of {3 * 26 * D}')


if __name__ == '__main__':
    main(*sys.argv[1:4])
