#!/usr/bin/env python3
"""The lead's place read on the worked chains, by kind of place (the record §11.10).

usage: u3_places.py TOOLS PANEL_WORKED PLACES

TOOLS is the tree's `tools` directory (for `unfold_world.worked_sources`). PANEL_WORKED is the lead's panel of worked chains
(name, the question, the reference chain; tab separated, a line feed written as backslash n). PLACES is the lead's
`read-place-shares` output on a state of the line: rows `PLACE name k class joined her rho top`, tab separated, one a place of
the chain read teacher-forced, `her` the share of the written symbol in her own face and `top` whether the joined face's top is
the written symbol. Neither is in the tree. Prints, by kind of place (a near move, a far move, a table's answer, a carry, the
form) and width, her own face's mean share and the count of places whose top is the written symbol; the records' answers whole
by width and step; and her share at a product record's leading digit (a winding written before its turn) and at a state's carry
(the same winding written after it).
"""
import collections
import sys

sys.path.insert(0, sys.argv[1])
import unfold_world as u  # noqa: E402

NL = "\\n"
chains = {}
for line in open(sys.argv[2]):
    name, prompt, ref = line.rstrip("\n").split("\t")
    chains[name] = (prompt, ref.replace(NL, "\n"))
places = collections.defaultdict(dict)
for line in open(sys.argv[3]):
    f = line.rstrip("\n").split("\t")
    if f[0] == "PLACE":
        places[f[1]][int(f[2])] = (int(f[3]), float(f[4]), float(f[5]), float(f[6]), int(f[7]))
kind_w = collections.defaultdict(lambda: [0, 0.0, 0])
whole = collections.defaultdict(lambda: [0, 0])
lead = collections.defaultdict(lambda: [0, 0.0, 0])
for name, (prompt, text) in chains.items():
    width = int(name.split("-w")[1].split(":")[0])
    if "\n" not in text:
        continue
    a, m = (int(x) for x in prompt.rstrip(" =").split(" * "))
    full, src = u.worked_sources(a, m)
    assert full.endswith(text), name
    row = places[name]
    for k in range(1, len(text)):
        sym, kind, lag = src[k - 1]
        assert sym == text[k], (name, k)
        c = kind_w[(kind, width)]
        c[0] += 1
        c[1] += row[k][2]
        c[2] += row[k][4]
    at, step = 0, {"product": 0, "sum": 0}
    for line in text.split("\n"):
        if " = " in line and line.split(" = ", 1)[1]:
            head, ans = line.split(" = ", 1)
            kind = "product" if " * " in head else "sum"
            when = "first" if step[kind] == 0 else "later"
            step[kind] += 1
            start = at + len(head) + 3
            ok = all(row[start + j][4] for j in range(len(ans) + 1))
            w = whole[(kind, when, width)]
            w[0] += ok
            w[1] += 1
            if kind == "product" and len(ans) == 2:
                c = lead[("a product record's leading digit", when)]
                c[0] += 1
                c[1] += row[start][2]
                c[2] += row[start][4]
        elif line and " + " in line and at > 0:
            # a state line: its last symbol is the carry
            k = at + len(line) - 1
            first_state = " " not in line.split(" * ")[0]
            c = lead[("a state's carry at its end", "first" if first_state else "later")]
            c[0] += 1
            c[1] += row[k][2]
            c[2] += row[k][4]
        at += len(line) + 1
widths = sorted({w for _, w in kind_w})
print("places by kind and width", widths, ": her own face's mean share of the written symbol; (joined top is the written symbol) of places")
for kind in ("near", "far", "table", "carry", "form"):
    cells = []
    for w in widths:
        n, o, t = kind_w[(kind, w)]
        cells.append(f"{o / n:.3f} ({t}/{n})" if n else "-")
    print(f"  {kind:6s} " + "  ".join(cells))
print("records' answers whole, teacher-forced (every digit and the line feed the joined top), by width")
for kind in ("product", "sum"):
    for when in ("first", "later"):
        print(f"  {kind:8s} {when:6s} " + "  ".join(f"{whole[(kind, when, w)][0]}/{whole[(kind, when, w)][1]}" for w in widths))
print("the winding written after the turn and before it: her own face's mean share; top of places")
for key in sorted(lead):
    n, o, t = lead[key]
    print(f"  {key[0]:34s} {key[1]:6s} {o / n:.3f}  {t} of {n}")
