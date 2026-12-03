#!/usr/bin/env python3
"""Her unit read along a held passage as an open chain: one step of it fitted as a swing, and the swing's kinds read.

usage: open_chain.py CODEC PARTS [PARTS ...]

PARTS is `read-kind-parts` output on a held panel (per reference place: the row's label, the place's offset, the written
symbol, ..., her unit read at the place, last; the read at a place is the one that writes that place, so it holds the
places before it).  A ruler: nothing here is machinery, and floats are the ruler's.

The law read (the record's section 2): a part of a closed whole moves by a rate that is a turn plus a boost against its
reader's metric, and a reader that only fades and is driven holds each symbol to a depth set by its slowest fade.  Four reads,
each fitted on half the rows (by label) and read on the other half, both ways:

  1. The step r(t+1) = F(r(t), u(t)) fitted as (a) the symbol's drive alone, b_u; (b) one swing shared by every symbol with
     the symbol's drive, A r + b_u; (c) a swing of its own for each common symbol, A_u r + b_u, in the read's leading
     directions.  (b) against (c) says whether a symbol turns her read or only displaces it.
  2. The shared swing's modes: each mode's fade |lambda| and turn arg(lambda), the count of modes by fade, and the periods
     of the modes that turn.
  3. Whether the eigenvalues read the response: the departure from normality, and the largest gain of A^k beside the
     slowest fade's k-th power.
  4. What a symbol's drive is worth k places later through the swing, as a share of the read's power, beside the share a
     ridge read of the symbol k back recovers (the direct read, whatever the path).
"""
import collections
import sys

import numpy as np

np.set_printoptions(linewidth=200, precision=3, suppress=True)
perm = [int(t) for t in open(sys.argv[1]).read().split("\n")[1].split()]
rows = collections.defaultdict(list)
for path in sys.argv[2:]:
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        rows[w[0]].append((int(w[1]), int(w[2]), np.array(w[-1].split(), dtype=np.float64)))
labels = sorted(rows)
half = {l: i % 2 for i, l in enumerate(labels)}

X, Y, U, H, SL = [], [], [], [], []
seqs = []
for lab in labels:
    pl = sorted(rows[lab], key=lambda t: t[0])
    seqs.append((lab, pl))
    for a, b in zip(pl[:-1], pl[1:]):
        if b[0] != a[0] + 1:
            continue
        X.append(a[2]); Y.append(b[2]); U.append(a[1]); H.append(half[lab]); SL.append(lab.split(":")[1])
X = np.array(X); Y = np.array(Y); U = np.array(U); H = np.array(H); SL = np.array(SL)
scale = np.sqrt((X ** 2).mean())
X /= scale; Y /= scale
rest = X.mean(0)
print(f"power of a read (mean square norm at the scale): {(X**2).sum(1).mean():.2f}; of its rest (the mean read): {(rest**2).sum():.2f}; the reads are taken about their rest")
X -= rest; Y -= rest
n, d = X.shape
syms = sorted(set(U.tolist()))
sidx = {s: i for i, s in enumerate(syms)}
ui = np.array([sidx[s] for s in U])
S = len(syms)
print(f"places with a next place: {n}; read width {d}; symbols met {S}; labels {len(labels)}; rms of a read's entry {scale:.1f}")


def onehot(ix):
    m = np.zeros((len(ix), S))
    m[np.arange(len(ix)), ix] = 1.0
    return m


def ridge(F, T, lam):
    G = F.T @ F
    G[np.diag_indices_from(G)] += lam * np.trace(G) / len(G)
    return np.linalg.solve(G, F.T @ T)


def held(build, lam=1e-3):
    """share of the next read's power about its mean explained on the held half, both ways"""
    num = den = 0.0
    out = []
    for h in (0, 1):
        tr, te = H == h, H != h
        W = ridge(build(tr), Y[tr], lam)
        P = build(te) @ W
        mu = Y[tr].mean(0)
        num += ((Y[te] - P) ** 2).sum(); den += ((Y[te] - mu) ** 2).sum()
        out.append(W)
    return 1 - num / den, out


O = onehot(ui)
r_drive, _ = held(lambda m: O[m])
r_swing, Ws = held(lambda m: np.hstack([X[m], O[m]]))
r_hold, _ = held(lambda m: np.hstack([X[m], np.ones((m.sum(), 1))]))
print("\n1. one step of her read, fitted on half the labels and read on the other half (share of the next read's power about its mean)")
print(f"  (a) the symbol's drive alone, b_u:                  {r_drive:.3f}")
print(f"      the read before alone, A r + c:                 {r_hold:.3f}")
print(f"  (b) one shared swing and the drive, A r + b_u:      {r_swing:.3f}")

# (c) a swing of its own for each common symbol, in the leading directions of the read
k = 24
mu = X.mean(0)
_, sv, Vt = np.linalg.svd(X - mu, full_matrices=False)
Pk = Vt[:k].T
print(f"      the read's {k} leading directions hold {(sv[:k]**2).sum()/(sv**2).sum():.3f} of its power about its mean")
Xk = (X - mu) @ Pk; Yk = (Y - mu) @ Pk
cnt = collections.Counter(ui.tolist())
common = [s for s, c in cnt.most_common() if c >= 40 * (k + 1)]
num_b = num_c = den = 0.0
for h in (0, 1):
    tr, te = H == h, H != h
    Fb = np.hstack([Xk, O])
    Wb = ridge(Fb[tr], Yk[tr], 1e-3)
    for s in common:
        mtr, mte = tr & (ui == s), te & (ui == s)
        Fc = np.hstack([Xk, np.ones((n, 1))])
        Wc = ridge(Fc[mtr], Yk[mtr], 1e-2)
        num_c += ((Yk[mte] - Fc[mte] @ Wc) ** 2).sum()
        num_b += ((Yk[mte] - Fb[mte] @ Wb) ** 2).sum()
        den += ((Yk[mte] - Yk[tr].mean(0)) ** 2).sum()
names = "".join(chr(perm[syms[s]]) if 32 < perm[syms[s]] < 127 else "_" for s in common)
print(f"  in those directions, on the {len(common)} symbols met {40*(k+1)} times or more ({names}; _ is a space or a break):")
print(f"      (b) one shared swing and the drive:             {1 - num_b/den:.3f}")
print(f"      (c) a swing of its own for each symbol:         {1 - num_c/den:.3f}")

# 2. the shared swing's modes
A = 0.5 * (Ws[0][:d].T + Ws[1][:d].T)
B = 0.5 * (Ws[0][d:].T + Ws[1][d:].T)  # d x S, the drives
ev = np.linalg.eigvals(A)
mod = np.abs(ev); arg = np.angle(ev)
order = np.argsort(-mod)
print("\n2. the shared swing's modes (fade |lambda| a place, turn arg(lambda) as a period in places)")
print("  modes by fade:  " + "  ".join(f"|l|>{t}: {(mod > t).sum()}" for t in (0.95, 0.9, 0.8, 0.7, 0.6, 0.5, 0.3)) + f"  of {d}")
print(f"  the slowest fade {mod.max():.3f}; half-depth of that mode {np.log(0.5)/np.log(mod.max()):.2f} places; the two halves' slowest fades "
      + ", ".join(f"{np.abs(np.linalg.eigvals(W[:d].T)).max():.3f}" for W in Ws))
print("  the twelve slowest modes (fade, period in places; a real mode has no period):")
line = []
for i in order[:12]:
    per = "real+" if abs(arg[i]) < 1e-9 else ("real-" if abs(abs(arg[i]) - np.pi) < 1e-9 else f"{2*np.pi/abs(arg[i]):.1f}")
    line.append(f"{mod[i]:.3f}/{per}")
print("   " + "  ".join(line))
turning = (np.abs(arg) > 1e-9) & (np.abs(np.abs(arg) - np.pi) > 1e-9)
print(f"  modes that turn (complex pairs counted once): {turning.sum()//2}; real and positive: {((np.abs(arg) < 1e-9)).sum()}; real and negative (a flip a place): {(np.abs(np.abs(arg) - np.pi) < 1e-9).sum()}")
big = turning & (mod > 0.5) & (arg > 0)
print("  turning modes with fade over 0.5: " + ("  ".join(f"{mod[i]:.2f}/{2*np.pi/arg[i]:.1f}" for i in np.argsort(-mod) if big[i]) or "none"))
print(f"  a mode's turn against its fade, |arg|/(-ln|l|), over the turning modes with fade over 0.3: median "
      f"{np.median(np.abs(arg[turning & (mod > 0.3)]) / -np.log(mod[turning & (mod > 0.3)])):.2f}"
      "  (the skin of a medium of no quality has 1; a ring that holds has it large)")

# 3. normality
N = A @ A.T - A.T @ A
sig = np.linalg.svd(A, compute_uv=False)
print("\n3. whether the modes read the response")
print(f"  departure from normality ||A A' - A' A||_F / ||A||_F^2: {np.linalg.norm(N)/np.linalg.norm(A)**2:.3f}  (0 for a turn and a boost that commute)")
print(f"  largest gain of one step {sig[0]:.3f} against the slowest fade {mod.max():.3f}; gains over 1: {(sig > 1).sum()}")
Ak = np.eye(d)
row = []
for kk in range(1, 9):
    Ak = Ak @ A
    row.append(f"k={kk}: {np.linalg.norm(Ak, 2):.3f} ({mod.max()**kk:.3f})")
print("  largest gain of k steps (beside the slowest fade's k-th power): " + "  ".join(row))

# 4. what a symbol's drive is worth k places later
p_u = np.bincount(ui, minlength=S) / n
Bc = B - (B * p_u).sum(1, keepdims=True)
tot = ((Y - Y.mean(0)) ** 2).sum(1).mean()
print("\n4. a symbol's worth k places later, as a share of the read's power about its mean")
print("   through the swing (A^(k-1) b_u), and by a ridge read of the symbol k back fitted on half and read on the other half")
Ak = np.eye(d)
thr = []
for kk in range(1, 9):
    D = Ak @ Bc
    thr.append((D ** 2 * p_u).sum() / tot)
    Ak = Ak @ A
# direct: regress the read on the one-hot of the symbol k back
dire = []
for kk in range(1, 9):
    R, Uo, Hh = [], [], []
    for lab, pl in seqs:
        for i in range(kk, len(pl)):
            if pl[i][0] - pl[i - kk][0] != kk:
                continue
            R.append(pl[i][2] / scale - rest); Uo.append(sidx.get(pl[i - kk][1], -1)); Hh.append(half[lab])
    R = np.array(R); Uo = np.array(Uo); Hh = np.array(Hh)
    ok = Uo >= 0
    R, Uo, Hh = R[ok], Uo[ok], Hh[ok]
    Oo = np.zeros((len(Uo), S)); Oo[np.arange(len(Uo)), Uo] = 1.0
    num = den = 0.0
    for h in (0, 1):
        tr, te = Hh == h, Hh != h
        W = ridge(Oo[tr], R[tr], 1e-3)
        num += ((R[te] - Oo[te] @ W) ** 2).sum(); den += ((R[te] - R[tr].mean(0)) ** 2).sum()
    dire.append(1 - num / den)
print("   k:            " + "  ".join(f"{kk:6d}" for kk in range(1, 9)))
print("   through A:    " + "  ".join(f"{v:6.3f}" for v in thr))
print("   direct read:  " + "  ".join(f"{v:6.3f}" for v in dire))
print("   ratio of successive direct reads: " + "  ".join(f"{dire[i+1]/dire[i]:.2f}" for i in range(7)))

# 5. what the slowest modes read: each mode's left vector paired with the read, against the slice and the place's offset
lam, Vl = np.linalg.eig(A.T)
oo = np.argsort(-np.abs(lam))
offs = []
for lab, pl in seqs:
    for a, b in zip(pl[:-1], pl[1:]):
        if b[0] == a[0] + 1:
            offs.append(a[0])
offs = np.array(offs, dtype=float)
isweb = (SL == "web").astype(float)
labid = np.array([labels.index(l) for l, pl in seqs for a, b in zip(pl[:-1], pl[1:]) if b[0] == a[0] + 1])
print("\n5. what the four slowest modes read (the mode's coordinate of the read; correlation with the slice, with the place's offset,")
print("   and the share of its variance that stands between labels: a mode that holds a line's identity has that share near one)")
for i in oo[:4]:
    c = (X @ Vl[:, i]).real
    between = np.array([c[labid == j].mean() for j in range(len(labels)) if (labid == j).any()])
    sizes = np.array([(labid == j).sum() for j in range(len(labels)) if (labid == j).any()])
    share = (sizes * (between - c.mean()) ** 2).sum() / ((c - c.mean()) ** 2).sum()
    print(f"   fade {abs(lam[i]):.3f}: slice {np.corrcoef(c, isweb)[0,1]:+.2f}  offset {np.corrcoef(c, offs)[0,1]:+.2f}  between labels {share:.2f}")

# 6. each common symbol's own swing in the leading directions: its fades, whether two symbols' swings commute, its pivot
print(f"\n6. each common symbol's own swing A_u in the read's {k} leading directions (fitted on all rows of the symbol; the two halves' fits beside)")
Fc = np.hstack([Xk, np.ones((n, 1))])
Au, bu, Ah = {}, {}, {}
for s in common:
    m = ui == s
    W = ridge(Fc[m], Yk[m], 1e-2)
    Au[s] = W[:k].T; bu[s] = W[k]
    Ah[s] = [ridge(Fc[m & (H == h)], Yk[m & (H == h)], 1e-2)[:k].T for h in (0, 1)]
Wsh = ridge(np.hstack([Xk, O]), Yk, 1e-3)
Ash = Wsh[:k].T
def nm(M): return np.linalg.norm(M)
print("   symbol: slowest fades of A_u (period if it turns) | its two halves' distance / its norm | its distance from the shared swing / its norm")
for s in common:
    e = np.linalg.eigvals(Au[s]); o = np.argsort(-np.abs(e))[:3]
    f = "  ".join(f"{abs(e[i]):.2f}" + ("" if abs(e[i].imag) < 1e-9 else f"/{2*np.pi/abs(np.angle(e[i])):.0f}") for i in o)
    ch = chr(perm[syms[s]]) if 32 < perm[syms[s]] < 127 else "_"
    print(f"   {ch}: {f:28s} | {nm(Ah[s][0]-Ah[s][1])/nm(Au[s]):.2f} | {nm(Au[s]-Ash)/nm(Au[s]):.2f}")
com, flo = [], []
for a in common:
    for b in common:
        if a < b:
            com.append(nm(Au[a] @ Au[b] - Au[b] @ Au[a]) / (nm(Au[a]) * nm(Au[b])))
            flo.append(nm(Ah[a][0] @ Ah[b][0] - Ah[b][0] @ Ah[a][0] - (Ah[a][1] @ Ah[b][1] - Ah[b][1] @ Ah[a][1])) / (nm(Au[a]) * nm(Au[b])))
print(f"   two symbols' swings in the two orders, ||A_u A_v - A_v A_u|| / (||A_u|| ||A_v||): median {np.median(com):.3f}, least {min(com):.3f}, most {max(com):.3f};"
      f" the same quantity's difference between the two halves' fits (its scatter): median {np.median(flo):.3f}")
piv = {s: np.linalg.solve(np.eye(k) - Au[s], bu[s]) for s in common}
Pm = np.array([piv[s] for s in common])
dist = np.linalg.norm(Pm[:, None] - Pm[None], axis=2)
print(f"   pivots (1 - A_u)^-1 b_u, where the symbol held forever would bring the read: norms " + " ".join(f"{np.linalg.norm(p):.1f}" for p in Pm)
      + f"; the read's rms norm in these directions {np.sqrt((Xk**2).sum(1).mean()):.1f}; least distance between two pivots {dist[dist>0].min():.1f}")
gains = [np.linalg.norm(Au[s], 2) for s in common]
print("   largest gain of one step of each symbol's swing: " + " ".join(f"{g:.2f}" for g in gains))
