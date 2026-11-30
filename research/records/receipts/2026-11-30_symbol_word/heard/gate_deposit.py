#!/usr/bin/env python3
"""gate_deposit.py FIT_ROWS FIT_HEARD READ_ROWS READ_HEARD [RATE] [B0]: the second face's budget as the engine deposits it, by hand on
a saved state (a host ruler; her state, her face and the head's shares are held still, so this is the gate's own motion alone).

The law (heard.rs, second law, §19): l = <a, r> + b bits (r the place's own read on 2^-16), g = 2^l / (1 + 2^l) held a grain under
one, q = (1 - g sigma) p(x) + g s[x], dl = g (1 - g)(sigma p(x) - s[x]) / q. The deposit (deposit.rs): each entry's first moment
moves toward the section's summed covector at 2^-3, its second at 2^-8, and the entry steps by 2^-RATE m / sqrt(v) (RATE 12).
A section is every answering place of FIT's shown lines (capitals and digits). Printed at sections 10, 40, 100, 200, 400: the heard
face's mean share of the budget at READ's lines by kind and place, and the reference's mean share under the joined face."""
import sys, collections
import numpy as np
def load(rows_path, heard_path):
    rows = [l.rstrip('\n').split('\t') for l in open(rows_path)]
    info = {}; order = []
    for r, (label, known, nxt) in enumerate(rows):
        kind, w, ans0 = label.split(':'); info[r] = (kind, int(ans0), known)
        if kind not in order: order.append(kind)
    K, W, P, S, SG, X = [], [], [], [], [], []
    for line in open(heard_path):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        kind, ans0, known = info[r]
        if place < ans0: continue
        k = place - ans0
        where = 'end' if place == len(known) else ('item' if k % 2 == 0 else 'space')
        z = np.array(f[5].split(' '), dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); p = e / e.sum()
        s = 0.0; sg = 0.0
        for t in f[4].split(' '):
            if t:
                j, c, sh = t.split(':'); sg += int(sh) / 2.0**63
                if int(c) == own: s += int(sh) / 2.0**63
        x = np.array(next(c for c in f[9:] if ' ' in c).split(' '), dtype=np.float64) / 65536.0
        K.append(kind); W.append(where); P.append(p[own]); S.append(s); SG.append(sg); X.append(x)
    return np.array(K), np.array(W), np.array(P), np.array(S), np.array(SG), np.array(X), order
fK, fW, fP, fS, fSG, fX, _ = load(sys.argv[1], sys.argv[2]); rK, rW, rP, rS, rSG, rX, order = load(sys.argv[3], sys.argv[4])
rate = int(sys.argv[5]) if len(sys.argv) > 5 else 12; b0 = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
shown = np.array(['lowercase' not in k for k in fK]); fP, fS, fSG, fX, fWs = fP[shown], fS[shown], fSG[shown], fX[shown], fW[shown]
print(f"# the read's words: root mean square {np.sqrt((fX**2).mean()):.4f}, mean size {np.abs(fX).mean():.4f}, {fX.shape[1]} words; {len(fP)} answering places a section; rate 2^-{rate}; founded at {b0} bits")
def share(a, b, X):
    g = 1.0 / (1.0 + np.exp2(-(X @ a + b))); return np.minimum(g, 1 - 2.0**-16)
a = np.zeros(fX.shape[1]); b = b0; m = np.zeros(len(a) + 1); v = np.zeros(len(a) + 1)
def table(n):
    out = []
    for kind in order:
        row = []
        for wh in ('item', 'space', 'end'):
            sel = (rK == kind) & (rW == wh); g = share(a, b, rX[sel]); q = (1 - g * rSG[sel]) * rP[sel] + g * rS[sel]
            row.append(f"{g.mean():.2f} {rP[sel].mean():.3f}>{q.mean():.3f}")
        out.append(f"    {kind:18s} | " + " | ".join(row))
    print(f"section {n}: bias {b:+.3f} bits, slopes' root mean square {np.sqrt((a**2).mean()):.4f}. kind | items: the heard face's share, the reference's share hers>joined | the spaces between | the line's end"); print("\n".join(out))
for n in range(1, 401):
    g = share(a, b, fX); q = (1 - g * fSG) * fP + g * fS
    dl = np.clip(g * (1 - g) * (fSG * fP - fS) / np.maximum(q, 2.0**-24), -1, 1)
    G = np.concatenate([fX.T @ dl, [dl.sum()]])
    m += (G - m) / 8; v += (G * G - v) / 256
    step = 2.0**-rate * m / (np.sqrt(v) + 2.0**-32)
    a -= step[:-1]; b -= step[-1]
    if n in (10, 40, 100, 200, 400): table(n)
