#!/usr/bin/env python3
"""The organ tables (a ruler; the lead, December 5): from organs.awk's sums (each kind, tick and head: the share of the contact row on
sources by their distance back), three tables: the share on the place 28 to 30 back (an image's line above), on the 5 places just
behind, and on places 32 or more back, for every kind by tick and head. usage: organs_table.py ORGANS_TSV"""
import sys, collections
T = collections.defaultdict(dict)
for r in (l.rstrip("\n").split("\t") for l in open(sys.argv[1])):
    T[r[0]][(int(r[1]), int(r[2]))] = {a: float(b) for a, b in (x.split("=") for x in r[3:])}
kinds = [k for k in ["books", "web", "science", "theory", "logic", "code", "wikidata", "acts", "raster", "wave", "write", "ref"] if k in T]
ticks = sorted({t for k in T for t, _ in T[k]}); heads = sorted({h for k in T for _, h in T[k]})
def show(name, f):
    print(name); print("            " + "  ".join(f"t{t}h{h}" for t in ticks for h in heads))
    for k in kinds: print(f"  {k:9s} " + "  ".join(f"{f(T[k][(t, h)]):4.2f}" for t in ticks for h in heads))
show("the line above in an image (28-30 back)", lambda v: v["28-30"])
show("near (1-5 back)", lambda v: v["1"] + v["2"] + v["3-5"])
show("far (32 and more back)", lambda v: v["32-127"] + v["128+"])
