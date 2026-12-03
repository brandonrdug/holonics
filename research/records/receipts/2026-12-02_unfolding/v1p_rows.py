#!/usr/bin/env python3
"""Rows for the fit of the switch on the key's line: rules-world asks whose act begins inside a unit (guess V1p).

usage: v1p_rows.py TOOLS OUT [RECORDS] [chains=CHAINS]

TOOLS is the tree's `tools` directory (`unfold_world.py`). The rows are drawn as a section's are: `rules_record(key, False)`,
so no row is of the held radix or a held expression and none is the panel's; the keys are the world's mixer over a salt of this
file's and a count, RECORDS of them (160 where none is given). A row is a place where a record's chain asks a plain record's
answer, as the panel's ask rows are written (`rules_panel`): `rules:rB-wW:kN:aK<TAB>the text before it<TAB>the answer`, a line
feed written as backslash n. Her act in such a row begins after `x * m = ` or `p + c = `, inside her unit, which no row of the
worked world's fit does. With `chains=CHAINS`, the same records are written to CHAINS as a section's own acts,
`rules:rB-wW:kN<TAB>the table and the question<TAB>the chain`, so every place an ask row reads is also read where her act began
at the chain's first place: one text under two openings of an act, which is what a switch read at each place must not tell
apart. Prints the count of rows by radix.
"""
import collections
import sys

sys.path.insert(0, sys.argv[1])
import unfold_world as uw  # noqa: E402

SALT = 0x61736B730A0A0A09
args = [v for v in sys.argv[3:] if not v.startswith("chains=")]
chains_out = next((v[7:] for v in sys.argv[3:] if v.startswith("chains=")), None)
records = int(args[0]) if args else 160
esc = lambda t: t.replace("\n", "\\n")
rows, chain_rows, by = [], [], collections.Counter()
for n in range(records):
    key = uw.mix(SALT ^ n)
    a, m, b = uw.rules_draw(key)
    question, rest = uw.rules_passage(a, m, b, key)
    width = len(uw.numeral(a, b))
    whole = question + rest
    chain_rows.append(f"rules:r{b}-w{width}:k{n}\t{esc(question)}\t{esc(rest)}")
    places = [r for r in uw.asks(whole) if r[0] > len(question)] or [(len(question), len(whole))]
    for j, (start, end) in enumerate(places):
        rows.append(f"rules:r{b}-w{width}:k{n}:a{j}\t{esc(whole[:start])}\t{esc(whole[start:end])}")
        by[b] += 1
with open(sys.argv[2], "w") as fh:
    fh.write("".join(row + "\n" for row in rows))
if chains_out:
    with open(chains_out, "w") as fh:
        fh.write("".join(row + "\n" for row in chain_rows))
    print(f"{len(chain_rows)} chain rows, {sum(len(r.split(chr(9))[2].replace(chr(92) + 'n', chr(10))) for r in chain_rows)} places after the question")
print(f"{records} records, {len(rows)} rows; by radix: " + ", ".join(f"{b}: {by[b]}" for b in sorted(by)))
