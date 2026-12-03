#!/usr/bin/env python3
"""The state lines of the worked panel whose every place has the written symbol on top of the joined write (guess F1's last clause; a ruler beside the code).

usage: f1_state_lines.py PANEL PLACES [PLACES ...]

Inputs as `f1_space.py`'s; the row's `top` is one where the joined write's top is the written symbol. A line is a state line
where `u3_fields.py` names a field of a state in it, the first state's line included. Neither input is in the tree.
"""
import collections
import os
import sys

argv = sys.argv
sys.argv = [argv[0], argv[1]]
ns = {}
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "u3_fields.py")).read().split("tabs = []")[0], ns)
sys.argv = argv
chains, fields = ns["chains"], ns["fields"]
for path in argv[2:]:
    pl = collections.defaultdict(dict)
    for line in open(path):
        w = line.split()
        if w and w[0] == "PLACE":
            pl[w[1]][int(w[2])] = w[7]
    whole = tot = 0
    for nm, text in chains.items():
        if "\n" not in text:
            continue
        cur, kinds = [], set()
        for k, lab in fields(text):
            cur.append(k)
            kinds.add(lab.split(":")[0])
            if lab == "line feed":
                if "state" in kinds or "first state" in kinds:
                    tot += 1
                    whole += all(pl[nm].get(k2) == "1" for k2 in cur)
                cur, kinds = [], set()
    print(f"{os.path.basename(path)}: state lines whole by the top {whole} of {tot}")
