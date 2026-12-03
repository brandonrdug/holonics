#!/usr/bin/env python3
"""Rows for the fit of the switch on the key's line: rules-world asks whose act begins inside a unit (guess V1p).

usage: v1p_rows.py TOOLS OUT [RECORDS]

TOOLS is the tree's `tools` directory (`unfold_world.py`). The rows are drawn as a section's are: `rules_record(key, False)`,
so no row is of the held radix or a held expression and none is the panel's; the keys are the world's mixer over a salt of this
file's and a count, RECORDS of them (160 where none is given). A row is a place where a record's chain asks a plain record's
answer, as the panel's ask rows are written (`rules_panel`): `rules:rB-wW:kN:aK<TAB>the text before it<TAB>the answer`, a line
feed written as backslash n. Her act in such a row begins after `x * m = ` or `p + c = `, inside her unit, which no row of the
worked world's fit does. Prints the count of rows by radix.
"""
import collections
import sys

sys.path.insert(0, sys.argv[1])
import unfold_world as uw  # noqa: E402

SALT = 0x61736B730A0A0A09
records = int(sys.argv[3]) if len(sys.argv) > 3 else 160
esc = lambda t: t.replace("\n", "\\n")
rows, by = [], collections.Counter()
for n in range(records):
    key = uw.mix(SALT ^ n)
    a, m, b = uw.rules_draw(key)
    question, rest = uw.rules_passage(a, m, b, key)
    width = len(uw.numeral(a, b))
    whole = question + rest
    places = [r for r in uw.asks(whole) if r[0] > len(question)] or [(len(question), len(whole))]
    for j, (start, end) in enumerate(places):
        rows.append(f"rules:r{b}-w{width}:k{n}:a{j}\t{esc(whole[:start])}\t{esc(whole[start:end])}")
        by[b] += 1
with open(sys.argv[2], "w") as fh:
    fh.write("".join(row + "\n" for row in rows))
print(f"{records} records, {len(rows)} rows; by radix: " + ", ".join(f"{b}: {by[b]}" for b in sorted(by)))
