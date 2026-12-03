#!/usr/bin/env python3
"""Rows for the fit of the slip's key: worked chains of every width, as many of each (guess F1's founding).

usage: f1_rows.py TOOLS OUT [EACH]

TOOLS is the tree's `tools` directory (`unfold_world.py`). The rows are worked products of an operand of two to seven places,
EACH of each width (40 where none is given), drawn by the world's mixer over a salt of this file's, a width and a count; a held
expression is passed over, so no row is the panel's and none is an expression a section never writes. A row is
`train:product-wW:kN<TAB>a * m = <TAB>the chain`, a line feed written as backslash n, as the worked panel's rows are written.
Why: a run slips at the end of a strand that has shed a digit, and a chain of width w holds w - 1 such ends, so the rows a
line trains on by its own draw (most of them one to three places wide) hold few of the places the slip's key is fitted for.
Prints the count of rows and of places by width.
"""
import collections
import sys

sys.path.insert(0, sys.argv[1])
import unfold_world as uw  # noqa: E402

SALT = 0x736C69700A0A0A07
each = int(sys.argv[3]) if len(sys.argv) > 3 else 40
esc = lambda t: t.replace("\n", "\\n")
rows, by = [], collections.Counter()
for width in range(2, 8):
    n, z, seen = 0, uw.mix(SALT ^ (width << 40)), set()
    while n < each:
        z = uw.mix(z)
        m = 2 + z % 8
        z = uw.mix(z)
        a = 10 ** (width - 1) + z % (10 ** width - 10 ** (width - 1))
        if uw.held(f"{a} * {m}") or (a, m) in seen:
            continue
        seen.add((a, m))
        question, rest = uw.worked_record(a, m)
        rows.append(f"train:product-w{width}:k{n}\t{esc(question)}\t{esc(rest)}")
        by[width] += len(rest)
        n += 1
with open(sys.argv[2], "w") as fh:
    fh.write("".join(row + "\n" for row in rows))
print(f"{len(rows)} rows; places by width: " + ", ".join(f"{w}: {by[w]}" for w in sorted(by)) + f"; {sum(by.values())} in all")
