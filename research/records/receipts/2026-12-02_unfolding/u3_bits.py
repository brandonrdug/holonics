#!/usr/bin/env python3
"""Her code on a worked chain in bits, by part: by the kind of place, and by the field of the chain's line (the record §11.10).

usage: u3_bits.py PANEL PLACES [PLACES ...]

PANEL is a panel of worked chains (the worked panel, or the rules panel's rows `rules:rB-...`; name, prompt, the reference chain,
tab separated, a line feed written as backslash n) and each PLACES the lead's `read-place-shares` output on it at one state: rows
`PLACE name k class joined her rho top [reader]`, `joined` the share of the written symbol in the joined write, `her` its share in
her own face, and `reader`, where the row holds it, the reader's own share of the written class. Neither is in the tree. A place's
code is minus the binary logarithm of a share, floored at a millionth. Each place is named by its line's field as `u3_fields.py`
names it (this script runs that file's reading of a chain, which stands beside it), and the fields are gathered into the parts a
chain is made of: the form and the line feed; a record's answer (the meeting); a single digit carried; a carried run's first
place, its second place and its inside; and the answer line. Prints, a PLACES file a block, her own face's code a place, a step
and a chain with the joined write's beside it; each part's places, code a place, share of the chain's code and code a step in
her own face, the joined write's code a place and a step, and, where the rows hold it, the reader's mean share there; and, for the first and the last file, the fields. A rules panel's rows are
also told by radix: ten, the held radix seven, and the rest. To read nats, multiply by ln 2 = 0.693.
"""
import collections
import math
import os
import sys

src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "u3_fields.py")).read().split("tabs = []")[0]
ns = {"sys": type("S", (), {"argv": sys.argv})}
exec(src, ns)
chains, fields = ns["chains"], ns["fields"]
GROUP = lambda lab: ("edge: first place of a carried run" if "first place" in lab and "after settled" not in lab else
                     "edge: second place of a carried run" if "second place" in lab or lab == "state: older settled digits, later places" else
                     "single digit carried (newest settled, carry, head's digit, sum operands)" if lab in ("state: newest settled digit", "state: carry", "product: first operand", "sum: first operand", "sum: second operand") else
                     "inside a carried run" if ("strand" in lab or "multiplier" in lab or lab == "product: second operand") else
                     "answer line" if lab.startswith("answer:") else
                     "meeting (a record's answer)" if "answer" in lab else "form and line feed")


def radix_class(name):
    if not name.startswith("rules:r"):
        return None
    b = int(name.split(":")[1].split("-")[0][1:])
    return "radix ten" if b == 10 else "radix seven (held)" if b == 7 else "radices 3 to 6, 8, 9"


for path in sys.argv[2:]:
    places = collections.defaultdict(dict)
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if f[0] == "PLACE":
            places[f[1]][int(f[2])] = (float(f[4]), float(f[5]), float(f[8]) if len(f) > 8 else None)
    by, grp, tot, n, chains_n, steps_n = collections.defaultdict(lambda: [0, 0.0, 0.0]), collections.defaultdict(lambda: [0, 0.0, 0.0, 0, 0.0]), [0.0, 0.0], 0, 0, 0
    radix = collections.defaultdict(lambda: collections.defaultdict(lambda: [0, 0.0, 0.0, 0, 0.0]))
    for name, text in chains.items():
        if "\n" not in text:
            continue
        chains_n += 1
        steps_n += sum(1 for l in text.split("\n")[1:] if " * " in l and " = " not in l)
        for k, lab in fields(text):
            if k in places[name]:
                joined, her, reader = places[name][k]
                cj, ch = -math.log2(max(joined, 1e-6)), -math.log2(max(her, 1e-6))
                c = by[lab]; c[0] += 1; c[1] += cj; c[2] += ch
                for g in [grp[GROUP(lab)]] + ([radix[radix_class(name)][GROUP(lab)]] if radix_class(name) else []):
                    g[0] += 1; g[1] += ch; g[4] += cj
                    if reader is not None:
                        g[2] += reader; g[3] += 1
                tot[0] += cj; tot[1] += ch; n += 1
    print(f"== {path.split('/')[-1]}: {chains_n} chains, {steps_n} steps, {n} places; bits a place {tot[1]/n:.3f} (the joined write's: {tot[0]/n:.3f}); bits a step {tot[1]/steps_n:.2f}; bits a chain {tot[1]/chains_n:.1f}")
    for g, (cnt, bits, rd, rn, jbits) in sorted(grp.items(), key=lambda kv: -kv[1][1]):
        print(f"   {g:78s} places {cnt:5d}  bits a place {bits/cnt:6.3f}  share of the chain's bits {bits/tot[1]:5.3f}  bits a step {bits/steps_n:6.2f}  joined: bits a place {jbits/cnt:6.3f}  bits a step {jbits/steps_n:6.2f}" + (f"  the reader's share {rd/rn:5.3f}" if rn else ""))
    for cls in sorted(radix):
        print(f"   -- {cls}")
        for g, (cnt, bits, rd, rn, jbits) in sorted(radix[cls].items(), key=lambda kv: -kv[1][1]):
            print(f"      {g:75s} places {cnt:5d}  bits a place {bits/cnt:6.3f}  joined {jbits/cnt:6.3f}" + (f"  the reader's share {rd/rn:5.3f}" if rn else ""))
    if path == sys.argv[-1] or path == sys.argv[2]:
        for lab, (cnt, cj, ch) in sorted(by.items(), key=lambda kv: -kv[1][2]):
            print(f"      {lab:66s} places {cnt:5d}  bits a place {ch/cnt:6.3f}  share {ch/tot[1]:5.3f}  joined: bits a place {cj/cnt:6.3f}")
