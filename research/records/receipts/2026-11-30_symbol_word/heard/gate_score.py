#!/usr/bin/env python3
"""gate_score.py FIT_ROWS FIT_HEARD READ_ROWS READ_HEARD [B0]: the head's shares added to each symbol's own score, z'(a) = z(a) +
g pi[a] with g in bits, pi[a] the head's shares summed on the sites that hold a (a host ruler: a saved state's faces joined by hand,
nothing trained). The face stays one face of one comparison, so the gate's covector is dg = sum_a (p'(a) - q(a)) pi[a].
(a) one gate in bits over READ's shown answer items and line ends: the code at 0, 2, 4, 8, 12, 16, 24 bits.
(b) a gate the place reads from its own state, g = max(<a, x> + b, 0) bits, x the place's own read over its root mean square, founded
    at a = 0 and b = B0 bits (default 0); plain descent on the mean code over every answering place of FIT's shown lines (capitals and
    digits); read on READ's lines, the never-shown (lowercase) ones among them."""
import sys, collections
import numpy as np
def load(rows_path, heard_path):
    rows = [l.rstrip('\n').split('\t') for l in open(rows_path)]
    info = {}; order = []
    for r, (label, known, nxt) in enumerate(rows):
        kind, w, ans0 = label.split(':'); info[r] = (kind, int(ans0), known)
        if kind not in order: order.append(kind)
    P = []
    for line in open(heard_path):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        kind, ans0, known = info[r]
        if place < ans0: continue
        k = place - ans0
        where = 'end' if place == len(known) else ('first' if k == 0 else ('item' if k % 2 == 0 else 'space'))
        z = np.array(f[5].split(' '), dtype=np.float64) / 65536.0
        pi = np.zeros(len(z))
        for s in f[4].split(' '):
            if s: j, c, sh = s.split(':'); pi[int(c)] += int(sh) / 2.0**63
        x = np.array(next(c for c in f[9:] if ' ' in c).split(' '), dtype=np.float64)
        P.append((r, kind, where, own, z, pi, x))
    return P, order
FIT, _ = load(sys.argv[1], sys.argv[2]); READ, order = load(sys.argv[3], sys.argv[4]); B0 = float(sys.argv[5]) if len(sys.argv) > 5 else 0.0
shown = lambda kind: 'lowercase' not in kind
LN2 = np.log(2.0)
def faces(Z, PI, g):  # g a vector of bits a place
    v = Z + g[:, None] * PI; v = v - v.max(1, keepdims=True); e = np.exp2(v); return e / e.sum(1, keepdims=True)
def pack(sel): return np.array([p[4] for p in sel]), np.array([p[5] for p in sel]), np.array([p[3] for p in sel]), np.array([p[6] for p in sel])
bits = [0, 2, 4, 8, 12, 16, 24]
for name, wh in (("(a) READ's shown answer items, 2 and later", 'item'), ("    READ's shown line ends", 'end'), ("    READ's never-shown answer items, 2 and later", 'item'), ("    READ's never-shown line ends", 'end')):
    sel = [p for p in READ if (shown(p[1]) != ('never' in name)) and p[2] == wh]
    Z, PI, OWN, X = pack(sel); n = len(sel)
    out = []
    for b in bits:
        p = faces(Z, PI, np.full(n, float(b)))[np.arange(n), OWN]; out.append(f"{-np.log(p).mean():.4f} ({p.mean():.3f})")
    print(f"{name}: {n} places | the code in nats a place (the reference's mean share) at a gate of {', '.join(map(str, bits))} bits: " + ' / '.join(out))
fit = [p for p in FIT if shown(p[1])]
Z, PI, OWN, X = pack(fit); rms = float(np.sqrt((X ** 2).mean())); X = X / rms; n = len(fit)
a = np.zeros(X.shape[1]); b = B0
def step(a, b):
    raw = X @ a + b; g = np.maximum(raw, 0.0); p = faces(Z, PI, g)
    dg = ((p * PI).sum(1) - PI[np.arange(n), OWN]) * LN2
    live = (raw > 0.0) | (dg < 0); dg = dg * live
    return (X * dg[:, None]).mean(0), float(dg.mean()), float(-np.log(p[np.arange(n), OWN]).mean()), g
trace = []
lr = 2.0
for it in range(1, 4001):
    ga, gb, c, g = step(a, b); a -= lr * ga; b -= lr * gb
    if it in (1, 10, 100, 1000, 4000): trace.append((it, c, float(g.mean())))
ga, gb, c, g = step(a, b)
wf = collections.defaultdict(list)
for p, gg in zip(fit, g): wf[p[2]].append(gg)
print(f"(b) a gate the place reads, founded at {B0} bits, fitted on {n} answering places of FIT's shown lines by plain descent: their code by step " + ', '.join(f"{it}: {cc:.4f} (gate {gm:.2f})" for it, cc, gm in trace) + f" | the gate's mean in bits at items / spaces / ends: {np.mean(wf['item'] + wf['first']):.2f} / {np.mean(wf['space']):.2f} / {np.mean(wf['end']):.2f} | its bias {b:.2f}, its slopes' root mean square {np.sqrt((a ** 2).mean()):.3f}")
print("    READ's lines. kind | items 2 and later: places, her face on the reference / under the fitted gate [its mean, bits] / a gate of 8 bits everywhere | the spaces between: the same | the line's end: the same")
for kind in order:
    out = []; codes = []
    for wh in ('item', 'space', 'end'):
        sel = [p for p in READ if p[1] == kind and p[2] == wh]
        Zr, PIr, OWNr, Xr = pack(sel); m = len(sel); gr = np.maximum((Xr / rms) @ a + b, 0.0); ar = np.arange(m)
        p0 = faces(Zr, PIr, np.zeros(m))[ar, OWNr]; p1 = faces(Zr, PIr, gr)[ar, OWNr]; p8 = faces(Zr, PIr, np.full(m, 8.0))[ar, OWNr]
        out.append(f"{m:3d} {p0.mean():.3f} / {p1.mean():.3f} [{gr.mean():.2f}] / {p8.mean():.3f}"); codes.append(f"{-np.log(p0).mean():.3f} / {-np.log(p1).mean():.3f} / {-np.log(p8).mean():.3f}")
    print(f"    {kind:18s} | " + " | ".join(out)); print(f"      code, nats a place       | " + " | ".join(codes))
