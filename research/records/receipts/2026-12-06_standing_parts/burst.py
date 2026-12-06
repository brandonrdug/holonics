#!/usr/bin/env python3
"""Where the opening mass G must be read (record of December 6, section 4e). No inputs; a few minutes.

rare.py's family (40 parents, 20,000 children near their parent at a spread of 20, Zipf rates), read now in documents of 2,000
places. Within a document each child follows its own draw q_doc ~ Dirichlet(beta q_c) around its corpus law (beta = inf: no
document variation). The counts do not depend on G, so one pass reads every G of a grid at once:
  online: the face's code at each place before its deposit (what the descent on the face reads);
  held:   after 40 laps, 30 fresh documents read with no deposit (what her held rows read).
The descent (rare.py's covector, collision step) is run twice: on every place, and on a slice, every tenth document, read with no
deposit (its places are not deposited). Exponent 0.6 beside the parent's 0.4. Saving in bits a place against the parent alone;
the online saving is split by the site's count (W < 32, W >= 128). Floats are the ruler's."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rare  # noqa: E402

K, NC, DOC, PER_LAP, LAPS, HELD, BATCH, CAP = rare.K, rare.NC, 2000, 10, 40, 30, 200, rare.CAP
THP, THC = 0.4, 0.6
GRID = np.array([0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 40.0])
LAM = 1 - 2.0 ** -12
LN2 = np.log(2.0)


def face_logs(c, W, pp, G):
    l = np.log((c + G * pp) / (W[:, None] + G))
    z = THP * np.log(pp) + THC * l
    z -= z.max(axis=1, keepdims=True)
    return z - np.log(np.exp(z).sum(axis=1, keepdims=True))


def run(beta, seed):
    rng = np.random.default_rng(seed)
    qP, par, qC, _, _ = rare.world(seed)
    rate = 1 / (rng.permutation(NC) + 1.0); rate /= rate.sum()
    c = np.zeros((NC, K)); W = np.zeros(NC)
    on = np.zeros(len(GRID)); on_n = 0
    young = np.zeros(len(GRID)); young_n = 0; grown = np.zeros(len(GRID)); grown_n = 0
    desc = {"every place": [0.0, 1.0], "no-deposit slice": [0.0, 1.0]}   # u = ln G, mass M
    track = {k: [] for k in desc}

    def doc_law(i):
        if np.isinf(beta):
            return qC[i]
        g = rng.gamma(np.maximum(beta * qC[i], 1e-6))
        return g / g.sum(axis=1, keepdims=True)

    def read(i, x, pp, deposit, slice_doc):
        nonlocal on_n, young_n, grown_n
        r = np.arange(len(i))
        for key, st in desc.items():
            if key == "no-deposit slice" and not slice_doc:
                continue
            if key == "every place" and slice_doc:
                continue
            G = np.exp(st[0]); num = c[i] + G * pp
            lf = face_logs(c[i], W[i], pp, G)
            pi = G * pp / num
            g = -THC * (pi[r, x] - (np.exp(lf) * pi).sum(axis=1))
            for gi in g:
                st[1] = LAM * st[1] + gi * gi
                st[0] -= gi / st[1]
        if deposit:
            for j, G in enumerate(GRID):
                s = (face_logs(c[i], W[i], pp, G)[r, x] - np.log(pp[r, x])) / LN2
                on[j] += s.sum(); young[j] += s[W[i] < 32].sum(); grown[j] += s[W[i] >= 128].sum()
            on_n += len(i); young_n += int((W[i] < 32).sum()); grown_n += int((W[i] >= 128).sum())
            np.add.at(c, (i, x), 1); np.add.at(W, i, 1)
            full = W >= CAP
            if full.any():
                c[full] /= 2; W[full] /= 2

    for lap in range(LAPS):
        for d in range(PER_LAP):
            slice_doc = (d == PER_LAP - 1)
            ctx = rng.choice(NC, size=DOC, p=rate)
            uniq, inv = np.unique(ctx, return_inverse=True)
            law = doc_law(uniq)
            for b in range(0, DOC, BATCH):
                i = ctx[b:b + BATCH]; L = law[inv[b:b + BATCH]]
                x = (L.cumsum(axis=1) < rng.random(len(i))[:, None]).sum(axis=1).clip(max=K - 1)
                read(i, x, qP[par[i]], deposit=not slice_doc, slice_doc=slice_doc)
        for k in desc:
            track[k].append(np.exp(desc[k][0]))
    held = np.zeros(len(GRID)); hn = 0
    for d in range(HELD):
        ctx = rng.choice(NC, size=DOC, p=rate)
        uniq, inv = np.unique(ctx, return_inverse=True)
        law = doc_law(uniq)
        for b in range(0, DOC, BATCH):
            i = ctx[b:b + BATCH]; L = law[inv[b:b + BATCH]]; pp = qP[par[i]]
            x = (L.cumsum(axis=1) < rng.random(len(i))[:, None]).sum(axis=1).clip(max=K - 1)
            r = np.arange(len(i))
            for j, G in enumerate(GRID):
                held[j] += ((face_logs(c[i], W[i], pp, G)[r, x] - np.log(pp[r, x])) / LN2).sum()
            hn += len(i)
    return on / on_n, young / max(young_n, 1), grown / max(grown_n, 1), held / hn, track


def fmt(v):
    return "  ".join(f"{x:.4f}" for x in v)


out = [f"Opening mass on documents of {DOC} places, {LAPS} laps of {PER_LAP} documents, {HELD} held documents; "
       f"saving in bits a place at G = {', '.join(f'{g:g}' for g in GRID)}"]
for beta in (np.inf, 30.0, 10.0):
    on, yo, gr, he, tr = run(beta, 1)
    out.append(f"  document spread beta {beta:g}")
    out.append(f"    online, every place   {fmt(on)}   best G {GRID[on.argmax()]:g}")
    out.append(f"    online, W < 32        {fmt(yo)}   best G {GRID[yo.argmax()]:g}")
    out.append(f"    online, W >= 128      {fmt(gr)}   best G {GRID[gr.argmax()]:g}")
    out.append(f"    held, no deposit      {fmt(he)}   best G {GRID[he.argmax()]:g}")
    for k, v in tr.items():
        out.append(f"    descent on {k:17s} G at laps 1, 5, 20, 40 = {v[0]:.2f}, {v[4]:.2f}, {v[19]:.2f}, {v[39]:.2f}")
print("\n".join(out))
open(__file__.replace("burst.py", "burst_output.txt"), "w").write("\n".join(out) + "\n")
