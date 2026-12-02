#!/usr/bin/env python3
"""Her own share of the written symbol by the field of a worked chain's line, a run's first places apart (the record §11.10).

usage: u3_fields.py PANEL_WORKED PLACES [PLACES ...]

PANEL_WORKED is the worked panel (name, prompt, the reference chain; tab separated, a line feed written as backslash n) and each
PLACES the lead's `read-places` output on it at one state (rows `PLACE name k ... share ... top`: her face's share of the written
symbol at place k of the chain, and whether it is her top). Neither is in the tree. Each place of a chain is named by its line's
field: a state's newest settled digit, its older settled digits and its strand (the run carried down from the state above, its
first place apart from its later places), its multiplier and its carry; a record's operands and its answer's digits; the answer
line's digits. Prints, a column a PLACES file, the mean share and the count of places where the written symbol is her top.
"""
import collections, sys
NL = "\\n"
chains = {}
for line in open(sys.argv[1]):
    name, prompt, ref = line.rstrip("\n").split("\t")
    chains[name] = ref.replace(NL, "\n")
def fields(text):
    """(k, label) for each place k >= 1 of the chain's text (place 0 is the line feed after the question)."""
    out, at, n_state = [], 0, 0
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if i > 0:
            lab = []
            if " = " in line:
                kind = "product" if " * " in line else "sum"
                u, rest = line.split(" ", 1)
                v = rest.split(" ")[1]
                ans = line.split(" = ")[1]
                lab += [f"{kind}: first operand"] * len(u) + ["form"] * 3 + [f"{kind}: second operand"] * len(v) + ["form"] * 3
                lab += [f"{kind}: answer, leading digit" if len(ans) == 2 else f"{kind}: answer, one digit"] + ([f"{kind}: answer, last digit"] if len(ans) == 2 else [])
            elif " * " in line:
                n_state += 1
                head, tail = line.split(" * ")
                if " " in head:
                    D, X = head.split(" ")
                    older = ["state: older settled digits, first place (the far run's first)"] + ["state: older settled digits, later places"] * (len(D) - 2) if len(D) > 1 else []
                    strand = ["state: strand, first place" + (" (the far run's first)" if len(D) == 1 else " after settled digits")] + ["state: strand, later places"] * (len(X) - 1) if X else []
                    lab += ["state: newest settled digit"] + older + ["form"] + strand
                else:
                    lab += (["first state: strand, first place", "first state: strand, second place"] + ["first state: strand, later places"] * len(head))[:len(head)]
                m, c = tail.split(" + ")
                lab += ["form"] * 3 + [("first state" if n_state == 1 else "state") + ": multiplier"] * len(m) + ["form"] * 3 + [("first state: the 0" if n_state == 1 else "state: carry")] * len(c)
            else:
                k = min(n_state - 1, len(line))
                lab += ["answer: leading digits"] * (len(line) - k) + ["answer: settled digits"] * k
            assert len(lab) == len(line), (line, lab)
            for j, l in enumerate(lab):
                out.append((at + j, l))
            out.append((at + len(line), "line feed"))
        at += len(line) + 1
    return out[:-1]
tabs = []
for path in sys.argv[2:]:
    places = collections.defaultdict(dict)
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if f[0] == "PLACE":
            places[f[1]][int(f[2])] = (float(f[5]), int(f[7]))
    t = collections.defaultdict(lambda: [0, 0.0, 0])
    for name, text in chains.items():
        if "\n" not in text:
            continue
        for k, lab in fields(text):
            if k in places[name]:
                c = t[lab]; c[0] += 1; c[1] += places[name][k][0]; c[2] += places[name][k][1]
    tabs.append(t)
labs = sorted(tabs[0])
print(f"{'field':66s}" + "".join(f"{p.split('/')[-1][:18]:>20s}" for p in sys.argv[2:]))
for lab in labs:
    print(f"{lab:66s}" + "".join(f"{t[lab][1] / max(t[lab][0], 1):>10.3f} {t[lab][2]:>4d}/{t[lab][0]:<4d}" for t in tabs))
