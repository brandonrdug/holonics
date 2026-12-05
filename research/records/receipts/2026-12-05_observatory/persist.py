#!/usr/bin/env python3
"""Whether she keeps the kind she was given (a ruler; the lead, December 5): each kind's octets modelled by a second-order chain counted
on 2 MB of its training documents; each 32-octet window of her 256 written places, and of the reference's, named by the kind whose chain
gives it the highest likelihood. The share of windows named the prompt's kind, by distance from the prompt, and where the rest go.
usage: persist.py STORE WRITTEN"""
import sys, collections, numpy as np
st, wr = sys.argv[1:3]
kinds = ["books", "web", "science", "theory", "logic", "code", "wikidata", "acts", "raster", "wave"]
models = {}
for k in kinds:
    raw = open(f"{st}/DOCS_{k}.bin", "rb").read(2_000_000)
    if k == "wave": raw = open(f"{st}/DOCS_{k}.bin", "rb").read(40_000_000)[::20][:2_000_000]
    c3 = collections.Counter(zip(raw, raw[1:], raw[2:])); c2 = collections.Counter(zip(raw, raw[1:])); c1 = collections.Counter(raw)
    models[k] = (c3, c2, c1, len(raw))
def ll(k, b):
    c3, c2, c1, n = models[k]; s = 0.0
    for i in range(2, len(b)):
        p1 = (c1[b[i]] + 0.5) / (n + 128); p2 = (c2[(b[i-1], b[i])] + p1 * 4) / (c1[b[i-1]] + 4); p3 = (c3[(b[i-2], b[i-1], b[i])] + p2 * 4) / (c2[(b[i-2], b[i-1])] + 4)
        s += np.log(p3)
    return s
def unhex(t): return bytes.fromhex(t[4:]) if t.startswith("hex:") else t.replace("\\n", "\n").encode()
rows = [l.rstrip("\n").split("\t") for l in open(wr, newline="\n")]
res = {w: collections.defaultdict(collections.Counter) for w in ("write", "ref")}
for lab, prompt, wrote, ref in rows:
    k = lab.split(":")[1]; W, Rf = unhex(wrote), unhex(ref)
    for who, b in (("write", W), ("ref", Rf)):
        for s in range(0, 256, 32):
            win = b[max(0, s - 2): s + 32]
            if len(win) < 16: continue
            res[who][(k, s)][max(kinds, key=lambda m: ll(m, win))] += 1
print("share of 32-octet windows named the prompt's kind, by distance from the prompt (her write | the reference); where her windows go at 192-255")
for k in kinds:
    line = []
    for s in range(0, 256, 32):
        w, r = res["write"][(k, s)], res["ref"][(k, s)]
        line.append(f"{w[k] / max(1, sum(w.values())):.2f}|{r[k] / max(1, sum(r.values())):.2f}")
    late = collections.Counter(); [late.update(res["write"][(k, s)]) for s in (192, 224)]
    print(f"{k:9s} " + " ".join(line) + "   late: " + ", ".join(f"{m} {c}" for m, c in late.most_common(3)))
