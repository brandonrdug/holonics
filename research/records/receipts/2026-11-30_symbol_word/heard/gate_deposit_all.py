#!/usr/bin/env python3
"""gate_deposit_all.py FIT_ROWS FIT_HEARD READ_ROWS READ_HEARD [TAIL] [RATE]: the second face's budget as the engine deposits it, by hand
on a saved state, over EVERY compared place of a line (a host ruler; her state, her face and the head's shares are held still, so
this is the budget's own motion alone). gate_deposit.py held the answering places alone, which is not the engine's section: the engine
compares every place past a line's first at its own frontier, the prompt's among them (the record's §20).

The law (heard.rs, second law): l = <a, r> + b bits, g = 2^l / (1 + 2^l), q = (1 - g sigma) p(x) + g s[x],
dl = g (1 - g)(sigma p(x) - s[x]) / q. The deposit (deposit.rs): first moment at 2^-3, second at 2^-8, step 2^-RATE m / sqrt(v).
A section is every place of FIT's shown lines (capitals and digits) and, with TAIL above zero, FIT's lowercase lines weighed so they
make TAIL of the section's lines: lines on which she is not fitted and the head is, standing in for moves shown on symbols from a set
too wide for her rows to fit each. (These stand-ins are the held letters' own lines, so the play spends the held test: an arm takes
another set.) With TAIL_UNTIL=N in the environment those lines leave the section after section N, as when she has fitted them, and
SECTIONS sets the play's length (400). Printed at sections 10, 40, 100, 200, 400 for READ's lines (other lines than FIT's): the heard
face's mean share of the budget by kind and place, and the reference's mean share under her face and under the joined face at the
answer items and the line's end."""
import sys, collections
import numpy as np
def load(rows_path, heard_path):
    rows = [l.rstrip('\n').split('\t') for l in open(rows_path)]
    K, W, P, S, SG, X = [], [], [], [], [], []
    for line in open(heard_path):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        kind, w, ans0 = rows[r][0].split(':'); ans0 = int(ans0); known = rows[r][1]; word = len(known.split(' ')[0])
        if place == len(known): where = 'end'
        elif place >= ans0: where = 'item' if (place - ans0) % 2 == 0 else 'space'
        elif place < word: where = 'p-word'
        elif known[place] == '=': where = 'p-eq'
        elif known[place] == ' ': where = 'p-space'
        else: where = 'p-item'
        z = np.array(f[5].split(' '), dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); p = e / e.sum()
        s = 0.0; sg = 0.0
        for t in f[4].split(' '):
            if t:
                j, c, sh = t.split(':'); sg += int(sh) / 2.0**63
                if int(c) == own: s += int(sh) / 2.0**63
        x = np.array(next(c for c in f[9:] if ' ' in c).split(' '), dtype=np.float64) / 65536.0
        K.append(kind); W.append(where); P.append(p[own]); S.append(s); SG.append(sg); X.append(x)
    return np.array(K), np.array(W), np.array(P), np.array(S), np.array(SG), np.array(X)
fK, fW, fP, fS, fSG, fX = load(sys.argv[1], sys.argv[2]); rK, rW, rP, rS, rSG, rX = load(sys.argv[3], sys.argv[4])
tail = float(sys.argv[5]) if len(sys.argv) > 5 else 0.0; rate = int(sys.argv[6]) if len(sys.argv) > 6 else 12
low = np.array(['lowercase' in k for k in fK]); n_shown = len(set(zip(fK[~low], np.cumsum(fW == 'end')[~low]))); 
# a line's weight: shown lines one each; the lowercase lines together TAIL / (1 - TAIL) of the shown lines' count
lines_shown = int((fW[~low] == 'end').sum()); lines_low = int((fW[low] == 'end').sum())
wt = np.where(low, (tail / (1 - tail)) * lines_shown / max(lines_low, 1) if tail > 0 else 0.0, 1.0)
print(f"# a section: {lines_shown} shown lines, {int((~low).sum())} places" + (f"; and {lines_low} lines she is not fitted on, weighed to {tail:g} of the lines" if tail > 0 else "") + f"; rate 2^-{rate}; founded at zero (the equal budget)")
def share(a, b, X): return np.minimum(1.0 / (1.0 + np.exp2(-(X @ a + b))), 1 - 2.0**-16)
a = np.zeros(fX.shape[1]); b = 0.0; m = np.zeros(len(a) + 1); v = np.zeros(len(a) + 1)
kinds = list(dict.fromkeys(rK)); wheres = ('item', 'space', 'end', 'p-item', 'p-space', 'p-word', 'p-eq')
def table(n):
    print(f"section {n}: bias {b:+.3f} bits, slopes' root mean square {np.sqrt((a**2).mean()):.4f}. kind | heard share at: answer items, spaces, the end | prompt items, spaces, word, '=' | the reference's share hers>joined at items, at the end")
    for kind in kinds:
        g = {wh: share(a, b, rX[(rK == kind) & (rW == wh)]).mean() for wh in wheres}
        out = []
        for wh in ('item', 'end'):
            sel = (rK == kind) & (rW == wh); gg = share(a, b, rX[sel]); q = (1 - gg * rSG[sel]) * rP[sel] + gg * rS[sel]; out.append(f"{rP[sel].mean():.3f}>{q.mean():.3f}")
        print(f"    {kind:18s} | {g['item']:.3f} {g['space']:.3f} {g['end']:.3f} | {g['p-item']:.3f} {g['p-space']:.3f} {g['p-word']:.3f} {g['p-eq']:.3f} | {out[0]}  {out[1]}")
import os
until = int(os.environ.get('TAIL_UNTIL', '0')); last = int(os.environ.get('SECTIONS', '400'))
if until: print(f"# the lines she is not fitted on leave the section after section {until} (she has fitted them: their items then tie)")
for n in range(1, last + 1):
    g = share(a, b, fX); q = (1 - g * fSG) * fP + g * fS
    dl = (np.where(low, 0.0, 1.0) if until and n > until else wt) * np.clip(g * (1 - g) * (fSG * fP - fS) / np.maximum(q, 2.0**-24), -1, 1)
    G = np.concatenate([fX.T @ dl, [dl.sum()]])
    m += (G - m) / 8; v += (G * G - v) / 256
    step = 2.0**-rate * m / (np.sqrt(v) + 2.0**-32)
    a -= step[:-1]; b -= step[-1]
    if n in (10, 40, 100, 200, 400, 600, 800): table(n)
if os.environ.get('SLOPES_OUT'):
    np.savetxt(os.environ['SLOPES_OUT'], np.concatenate([np.rint(a * 2.0**24), [np.rint(b * 65536.0)]]).astype(np.int64), fmt='%d')
    print('# slopes (on 2^-24) and bias (on 2^-16 bits) written to', os.path.basename(os.environ['SLOPES_OUT']))
