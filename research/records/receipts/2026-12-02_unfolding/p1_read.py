#!/usr/bin/env python3
"""Bits a row by kind under switch lines, on `read-switch-parts` rows.

usage: p1_read.py TOOLS PARTS BUILT LINE [LINE ...] [--held]

BUILT is the state's own switch line (226: a' over the question, b_act, b_out), read with the act's running sum (as built).
Each LINE is a placed switch line (451: a' 224, b_act, b_out, a 224, gain on 2^-16). With --held, only the rows the ruler's
alternate split did not fit on. Prints a kind's rows, then bits a row under each, and the count of rows whose every place has the
written symbol as the joined face's top (a ruler).
"""
import collections
import sys

import numpy as np

sys.path.insert(0, sys.argv[1])
import switch_ruler as sr  # noqa: E402

args = [a for a in sys.argv[2:] if not a.startswith("--")]
held = "--held" in sys.argv
places, fit_rows = sr.load(args[0])
if held:
    places = [p for p in places if p[0] not in fit_rows]
x, _, logp, f, a = sr.arrays(places)
R = np.array([p[4] for p in places])
Q = np.array([p[5] for p in places])
dw = Q.shape[1]
p = np.exp2(logp - logp.max(axis=1, keepdims=True))
p /= p.sum(axis=1, keepdims=True)
z = (p * f).sum(axis=1)
fx = f[np.arange(len(x)), x]
ev = np.where(z > 0, np.log2(np.maximum(fx, 1e-300)) - np.log2(np.maximum(z, 1e-300)), 0.0)
act = np.zeros(len(x))
acc, last = 0.0, None
for i, pl in enumerate(places):
    if pl[0] != last:
        acc, last = 0.0, pl[0]
    act[i] = acc
    acc += ev[i]


def line(path):
    return [int(v) for v in open(path).read().split("\n")[0].split()]


laws = collections.OrderedDict()
b = line(args[1])
lo = Q @ np.array(b[:dw], dtype=float) / 2.0**24 + b[dw] / 2.0**16 + act
laws["built"] = 1 / (1 + np.exp2(-np.clip(lo, -1000, 1000)))
for path in args[2:]:
    v = line(path)
    assert len(v) == 2 * dw + 3, (path, len(v))
    lo = Q @ np.array(v[:dw], dtype=float) / 2.0**24 + v[dw] / 2.0**16 + R @ np.array(v[dw + 2:2 * dw + 2], dtype=float) / 2.0**24 + v[-1] / 2.0**16 * act
    laws[path.split("/")[-1]] = 1 / (1 + np.exp2(-np.clip(lo, -1000, 1000)))
codes = {n: sr.codes(r, x, logp, f, a)[0] for n, r in laws.items()}
tops = {}
for n, r in laws.items():
    fp = (1 - r)[:, None] / a + r[:, None] * f
    tops[n] = (logp + np.log2(fp)).argmax(axis=1) == x
kind = np.array([pl[1] for pl in places])
label = np.array([pl[0] for pl in places])
print(f"{args[0].split('/')[-1]}{' (held half)' if held else ''}: {len(set(label))} rows, {len(x)} places")
print(f"{'kind':28s} rows " + " ".join(f"{n[:14]:>14s}" for n in laws) + "   tops whole " + " ".join(f"{n[:8]:>8s}" for n in laws))
for k in sorted(set(kind)):
    idx = kind == k
    rows = sorted(set(label[idx]))
    whole = {n: sum(1 for r in rows if tops[n][label == r].all()) for n in laws}
    print(f"{k:28s} {len(rows):4d} " + " ".join(f"{codes[n][idx].sum() / len(rows):14.3f}" for n in laws)
          + "              " + " ".join(f"{whole[n]:8d}" for n in laws))
print(f"{'all':28s} {len(set(label)):4d} " + " ".join(f"{codes[n].sum() / len(set(label)):14.3f}" for n in laws))
