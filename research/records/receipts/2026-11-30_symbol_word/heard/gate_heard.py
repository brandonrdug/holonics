#!/usr/bin/env python3
"""gate_heard.py FIT_ROWS FIT_HEARD READ_ROWS READ_HEARD: the head's shares read by symbol as a second face under one budget of mass,
with the gate the shown kinds themselves give (a host ruler: a saved state's faces joined by hand, nothing trained). Every fit takes
the answering places (items, the spaces between, the line's end) of FIT's shown lines (capitals and digits) and is read on READ's
lines, the never-shown (lowercase) ones among them.
(a), (b) the one gate g of p = (1 - g) hers + g the head's that codes READ's shown answer items (2 and later) and line ends best.
(c) a weight a heard symbol: p(a) = (1 - m) hers(a) + pi[a] w[a], m = sum_u pi[u] w[u]; every weight founded just under one;
    projected descent on the mean code.
(d) a gate the place reads from its own state: g = clip(<a, x> + b, 0, 1), x the place's own read over its root mean square, founded
    at a = 0 and b just under one; descent on the mean code."""
import sys, collections
import numpy as np
def load(rows_path, heard_path):
    rows = [l.rstrip('\n').split('\t') for l in open(rows_path)]
    info = {}; order = []
    for r, (label, known, nxt) in enumerate(rows):
        kind, w, ans0 = label.split(':'); ans0 = int(ans0)
        info[r] = (kind, ans0, known)
        if kind not in order: order.append(kind)
    P = []; cls_of = {}
    for line in open(heard_path):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        kind, ans0, known = info[r]
        if place < ans0:
            if place < 12:
                for s in f[4].split(' '):
                    if s and int(s.split(':')[0]) < len(known): cls_of[known[int(s.split(':')[0])]] = int(s.split(':')[1])
            continue
        k = place - ans0
        where = 'end' if place == len(known) else ('first' if k == 0 else ('item' if k % 2 == 0 else 'space'))
        z = np.array(f[5].split(' '), dtype=np.float64) / 65536.0
        e = np.exp2(z - z.max()); e /= e.sum()
        pi = np.zeros(len(z))
        for s in f[4].split(' '):
            if s:
                j, c, sh = s.split(':'); pi[int(c)] += int(sh) / 2.0**63
                if int(j) < len(known): cls_of[known[int(j)]] = int(c)
        x = np.array(next(c for c in f[9:] if ' ' in c).split(' '), dtype=np.float64)
        P.append((r, kind, where, own, e[own], pi, x))
    return P, order, cls_of
FIT, _, cls_of = load(sys.argv[1], sys.argv[2]); READ, order, c2 = load(sys.argv[3], sys.argv[4]); cls_of.update(c2)
ch_of = {c: ch for ch, c in cls_of.items()}
shown = lambda kind: 'lowercase' not in kind
tiny = 1e-9
grid = [i / 200 for i in range(201)]
def code(sel, g): return float(np.mean([-np.log(max((1 - g) * p[4] + g * p[5][p[3]], tiny)) for p in sel]))
for name, wh in (("(a) READ's shown answer items, 2 and later", 'item'), ("(b) READ's shown line ends", 'end')):
    sel = [p for p in READ if shown(p[1]) and p[2] == wh]
    cs = [code(sel, g) for g in grid]; i = int(np.argmin(cs))
    print(f"{name}: {len(sel)} places | the gate that codes them best {grid[i]:.3f} | the code in nats a place at gates 0 / best / 1: {cs[0]:.4f} / {cs[i]:.4f} / {cs[-1]:.4f}")
    for kind in order:
        if not shown(kind): continue
        s2 = [p for p in sel if p[1] == kind]; cc = [code(s2, g) for g in grid]; j = int(np.argmin(cc))
        print(f"    {kind:18s} {len(s2):3d} | best gate {grid[j]:.3f} | code {cc[0]:.4f} / {cc[j]:.4f} / {cc[-1]:.4f}")
fit = [p for p in FIT if shown(p[1])]
E = np.array([p[4] for p in fit]); PI = np.array([p[5] for p in fit]); OWN = np.array([p[3] for p in fit]); PT = PI[np.arange(len(fit)), OWN]
X = np.array([p[6] for p in fit]); rms = float(np.sqrt((X ** 2).mean())); X /= rms
# (c)
top = 1 - 2.0 ** -8
w = np.full(PI.shape[1], top)
def cw(w):
    m = PI @ w; pt = np.maximum((1 - m) * E + PT * w[OWN], tiny)
    g = (PI * (E / pt)[:, None]).sum(0); np.subtract.at(g, OWN, PT / pt)
    return g / len(fit), float(np.mean(-np.log(pt)))
c_open = cw(w)[1]
for it in range(30000):
    g, c = cw(w); w = np.clip(w - 0.5 * g, 0.0, top)
c_w = cw(w)[1]; heard = PI.sum(0); word = set('copyreverse')
print(f"(c) a weight a heard symbol, fitted on {len(fit)} answering places of FIT's shown lines: their code {c_w:.4f} nats a place (every weight just under one {c_open:.4f}, her face alone {cw(np.zeros_like(w))[1]:.4f})")
for name, pred in (("the space", lambda ch: ch == ' '), ("the sign =", lambda ch: ch == '='), ("digits", str.isdigit), ("capitals", str.isupper), ("the moves' words' letters", lambda ch: ch in word)):
    ks = [k for k, ch in ch_of.items() if pred(ch) and heard[k] > 1e-3]
    if ks: print(f"    weights: {name:26s} heard symbols {len(ks):2d} | their weights' mean {np.mean(w[ks]):.3f}, least {np.min(w[ks]):.3f}, most {np.max(w[ks]):.3f} | the head's mass on them over the fit places {heard[ks].sum():.1f}")
def face_w(p, w): m = float(p[5] @ w); return (1 - m) * p[4] + p[5][p[3]] * w[p[3]]
# (d)
a = np.zeros(X.shape[1]); b = float(sys.argv[5]) if len(sys.argv) > 5 else top
ma = np.zeros_like(a); va = np.zeros_like(a); mb = 0.0; vb = 0.0
def cd(a, b):
    raw = X @ a + b; g = np.clip(raw, 0.0, 1.0); pt = np.maximum((1 - g) * E + g * PT, tiny)
    dg = -(PT - E) / pt; live = ((raw > 0.0) | (dg < 0)) & ((raw < 1.0) | (dg > 0))
    dg = dg * live
    return (X * dg[:, None]).mean(0), float(dg.mean()), float(np.mean(-np.log(pt))), g
for it in range(1, 6001):
    ga, gb, c, g = cd(a, b)
    ma = 0.9 * ma + 0.1 * ga; va = 0.999 * va + 0.001 * ga * ga; mb = 0.9 * mb + 0.1 * gb; vb = 0.999 * vb + 0.001 * gb * gb
    lr = 0.003
    a -= lr * (ma / (1 - 0.9 ** it)) / (np.sqrt(va / (1 - 0.999 ** it)) + 1e-8); b -= lr * (mb / (1 - 0.9 ** it)) / (np.sqrt(vb / (1 - 0.999 ** it)) + 1e-8)
ga, gb, c_d, g = cd(a, b)
wf = collections.defaultdict(list)
for p, gg in zip(fit, g): wf[p[2]].append(gg)
print(f"(d) a gate the place reads from its own state, fitted on the same places: their code {c_d:.4f} nats a place | the gate's mean there at items / spaces / ends: {np.mean(wf['item'] + wf['first']):.3f} / {np.mean(wf['space']):.3f} / {np.mean(wf['end']):.3f} | its bias {b:.3f}, its slopes' root mean square {np.sqrt((a ** 2).mean()):.4f}")
def gate_d(p): return float(np.clip((p[6] / rms) @ a + b, 0.0, 1.0))
def face_d(p): gg = gate_d(p); return (1 - gg) * p[4] + gg * p[5][p[3]]
print("    READ's lines. kind | items 2 and later: places, her face on the reference / (c) the fitted weights / (d) the fitted gate [its mean] / the gate held at one | the spaces between: the same | the line's end: the same")
for kind in order:
    out = []
    for wh in ('item', 'space', 'end'):
        sel = [p for p in READ if p[1] == kind and p[2] == wh]
        out.append(f"{len(sel):3d} {np.mean([p[4] for p in sel]):.3f} / {np.mean([face_w(p, w) for p in sel]):.3f} / {np.mean([face_d(p) for p in sel]):.3f} [{np.mean([gate_d(p) for p in sel]):.3f}] / {np.mean([p[5][p[3]] for p in sel]):.3f}")
    print(f"    {kind:18s} | " + " | ".join(out))
for kind in order:
    out = []
    for wh in ('item', 'space', 'end'):
        sel = [p for p in READ if p[1] == kind and p[2] == wh]
        out.append(f"{-np.mean([np.log(max(p[4], tiny)) for p in sel]):.3f} / {-np.mean([np.log(max(face_w(p, w), tiny)) for p in sel]):.3f} / {-np.mean([np.log(max(face_d(p), tiny)) for p in sel]):.3f}")
    print(f"    code, nats a place: {kind:18s} | " + " | ".join(out))
