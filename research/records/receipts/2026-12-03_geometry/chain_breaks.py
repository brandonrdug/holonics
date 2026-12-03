#!/usr/bin/env python3
"""Where her free worked chains first part from the page, by the field of the place (the geometry record's §8).

usage: chain_breaks.py FORMS [FORMS ...]

Each FORMS is a `write-next` run's `forms.written` on the worked panel (label, prompt, her write, the reference chain; tab
separated, a line feed written as backslash n). None is in the tree. For each chain of two places or more (labels
`worked:product-w2` and wider) it finds the first place where her write and the reference differ and names that place by its
field (`u3_fields.py`'s fields of the reference). Prints, a FORMS file, the chains written whole, the count of first
departures a field, and the first twelve departures (prompt, the reference line so far, the reference's symbol, hers).
"""
import collections, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "2026-12-02_unfolding", "u3_fields.py")).read()
ns = {}
exec(src[src.index("def fields"):src.index("tabs = []")], {"NL": "\\n"}, ns)
fields = ns["fields"]

for path in sys.argv[1:]:
    cnt, whole, n, ex = collections.Counter(), 0, 0, []
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if len(f) < 4 or not f[0].startswith("worked:product-w") or f[0].startswith("worked:product-w1:"):
            continue
        n += 1
        w, r = f[2].replace("\\n", "\n"), f[3].replace("\\n", "\n")
        k = next((i for i in range(min(len(w), len(r))) if w[i] != r[i]), min(len(w), len(r)))
        if k >= len(r):
            whole += 1
            continue
        lab = dict(fields(r)).get(k, "the line feed after the question" if k == 0 else "past the chain")
        cnt[lab] += 1
        if len(ex) < 12:
            ex.append((f[1].strip(), repr(r[:k].split("\n")[-1]), repr(r[k]), repr(w[k] if k < len(w) else ""), lab))
    print(f"{path}: {n} chains, {whole} whole")
    for lab, c in cnt.most_common():
        print(f"  {c:3d}  {lab}")
    for e in ex:
        print("    ", *e)
