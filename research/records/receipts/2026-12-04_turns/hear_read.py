#!/usr/bin/env python3
"""Read of hear_build.py's variants: at each target, her code (last tick, bits) at the target word's first and second letters in each
variant less the original's; positive = what the changed piece was worth to her there. Medians and shares, and a few probes whole.
usage: hear_read.py DIR PROBES"""
import sys, collections, numpy as np
d, pf = sys.argv[1], sys.argv[2]
code = collections.defaultdict(dict)
for l in open(f"{d}/rows.tsv"):
    lab, p, t, s, pl, c = l.rstrip("\n").split("\t")
    if t == "3": code[lab][int(p)] = int(c) / 2**20
res = collections.defaultdict(list); show = []
for l in open(pf):
    lab, t, name, words, ctx = l.rstrip("\n").split("\t"); t = int(t)
    o, v = code[f"{lab}#orig"], code[f"{lab}#{t}#{name}"]
    d1, d2 = v[t] - o[t], v[t + 1] - o[t + 1]
    res[name].append((d1, d2, o[t], o[t + 1]))
    if len(show) < 12 and name == "prev": show.append((lab, words, ctx, o[t], v[t]))
print("what each piece before a word was worth to her at the word's first two letters (bits; variant less original)")
for name in ("last", "prev", "prev2", "far"):
    a = np.array(res[name])
    print(f"  {name:6s} probes {len(a):4d}  first letter: mean {a[:,0].mean():+.3f} median {np.median(a[:,0]):+.3f}, worth over 0.5 bit in {np.mean(a[:,0] > 0.5):.2f}, under -0.5 in {np.mean(a[:,0] < -0.5):.2f}"
          f" | second letter: mean {a[:,1].mean():+.3f}  (her code there in the original: {a[:,2].mean():.2f}, {a[:,3].mean():.2f})")
print("\nthe word before swapped, a few probes (original code -> with the word swapped, at the target's first letter):")
for lab, words, ctx, a, b in show: print(f"  {words:40s} {ctx:46s} {a:.2f} -> {b:.2f}")
