#!/usr/bin/env python3
"""The figure address's grade rows fitted under the state's switch, and read where they stand (guess F2b's founding).

usage: f2_fit.py TOOLS SWITCH TRAIN_PARTS [NAME=PARTS ...] address=KA [figrun=KF] [chains=PANEL] [out=FILE] [steps=N]
                 [l2=X] [posterior] [through] [depth=U,F] [weigh=FILE grades=KG biases=BG,BR]

TOOLS is the tree's `tools` directory (`kind_ruler.py`'s reading of the rows and its face). SWITCH is the state's switch line
in the engine's grains: its slopes over the question's head's read (2^-24), its log-odds inside an act and outside every act
(2^-16 bits), and under `placed` its slopes over her read at the place (2^-24) and its running sum's gain (2^-16); without
`placed` the running sum is heard at a gain of one. TRAIN_PARTS (several files,
with commas) and each PARTS are the lead's `read-kind-parts ... head reads` rows at that state, as F1's were (per reference
place: label, offset in the act, written symbol, her face's codes, the question's mean read, the hypotheses as
`class:evidence:kind:at`, the kinds' log-weights the state gives the place, the head's mean read, the edges, her read at the
place). In them each figure address is a kind of its own: Begin(u, k) and End(u, k), the first and last place of the k-th
figure from the end of the u-th unit behind, at kind `KA + ((u − 1) F + (k − 1)) 2 + e` (e = 0 Begin, 1 End; u = 1 … U,
k = 1 … F, `depth=U,F`, 4,6 by default), and the run begun at a figure address is kind KF (KA + 2 U F by default). PANEL is
the worked panel, for naming the places of the set of rows named `panel` by field (`u3_fields.py` beside this file). None of
the rows is in the tree.

The law fitted. An address's log-weight is the sum of its three grades' terms, `t_u + t_k + t_e`, each `⟨a_g, r̂⟩ + b_g` over
her read at the place; the run begun at an address takes its own row, `⟨a_F, r̂⟩ + b_F`. The joined write is
m ∝ p ((1 − ρ) u + ρ f), f the reader's face with every other kind at the log-weight the state gives the place and ρ the
switch run along the act as built (the head's read, her read's slopes, the act's sum of evidence through the gain). The 13
rows are fitted by the joint code's own descent (Adam, her read scaled by one number) on the ruler's alternate half of the
training rows. With `through` (and `weigh=`) the rows are fitted as combinations of the state's own
kinds' slopes over her read, the directions deposition already located on every kind of act, in place of free slopes. With
`posterior` the descent starts from a logistic fit of whether an address holds the written symbol where
it stands, from her read at the place through the same grade sum (in bits), so that no address starts shut before its
slopes have told the places where it holds from those where it does not.

Written with `out=FILE`: one line of the 13 rows' slopes on 2^-24 (units 1 … U, figures 1 … F, Begin, End, then the run's),
13 D integers, then a line of the 13 biases on 2^-16 bits, in the same order. With `weigh=FILE` (the state's weighing line:
a row of 2 D slopes a kind of the state, her read's then the question's, then the biases) it writes instead the whole weighing
line with the 13 rows laid in: the grades at kinds KG … KG + U + F + 1, the run at kind KF, their biases at the bias indices
BG … BG + U + F + 1 and BR, every other entry and the file's later lines as they were. The lead's layout of December 3
(`figured`): `address=32 figrun=31 grades=17 biases=11,25`, the state's kinds 32. Read, means and counts only: on each set of rows
by kind of row, bits a row with the addresses and their run shut, at zero and fitted; where an address holds the written
symbol, the addresses' share of the reader's face there, and the expected whole rows (the sum over rows of 2^-bits) shut and
fitted; with the panel, the same by field of a chain, and the chains' code in
nats a step beside them (a figure kept for the record's comparisons, never the claim).
"""
import collections
import os
import sys

import numpy as np

sys.path.insert(0, sys.argv[1])
import kind_ruler as kr  # noqa: E402

kr.HEAD, kr.UNITS = True, 0  # the dump's head read and her read at the place are loaded
args = sys.argv[4:]
opts = dict(a.split("=", 1) for a in args if "=" in a)
steps, l2 = int(opts.pop("steps", "400")), float(opts.pop("l2", "1e-3"))
out, panel = opts.pop("out", None), opts.pop("chains", None)
U, F = (int(v) for v in opts.pop("depth", "4,6").split(","))
KA = int(opts.pop("address"))
opts_w = {k: opts.pop(k) for k in ("weigh", "grades", "biases") if k in opts}
KF = int(opts.pop("figrun", str(KA + 2 * U * F)))
G = U + F + 2 + 1  # the grade rows and the run's

train_rows, fit_labels = [], set()
for path in sys.argv[3].split(","):
    rows_, labels_ = kr.load(path)
    train_rows += rows_
    fit_labels |= set(labels_)

# the switch line: the key's slopes over the question's (head's) read and its two log-odds, and under `placed` her read's slopes
# and the running sum's gain after them; without `placed` the sum is heard at a gain of one (`FoveaRows::run_gain`)
sw = [int(v) for v in open(sys.argv[2]).read().split("\n")[0].split()]
D = len(train_rows[0][10])
a_q, b_act = np.array(sw[:D], float) / 2.0**24, sw[D] / 65536.0
if len(sw) == 2 * D + 3:
    a_r, gain = np.array(sw[D + 2:2 * D + 2], float) / 2.0**24, sw[-1] / 65536.0
else:
    assert len(sw) == D + 2, (len(sw), D)
    a_r, gain = np.zeros(D), 1.0
sets = {"train": train_rows}
for name, path in opts.items():
    sets[name] = kr.load(path)[0]
K_STATE = len(train_rows[0][7])  # the kinds the state weighs; the addresses print as kinds past them
K = max(K_STATE, KF + 1, KA + 2 * U * F)

# each address kind's three grades, and the run's own row: a [K, G] incidence of kinds on grade rows
INC = np.zeros((K, G))
for u in range(U):
    for k in range(F):
        for e in range(2):
            h = KA + (u * F + k) * 2 + e
            INC[h, u] = INC[h, U + k] = INC[h, U + F + e] = 1.0
INC[KF, G - 1] = 1.0
FITTED = INC.sum(axis=1) > 0
SHUT = -60.0


class Set:
    def __init__(self, rows):
        self.rows = rows
        self.pl = kr.Places(rows, K)
        terms = np.zeros((len(rows), K))
        for i, r in enumerate(rows):
            if r[7] is not None:
                terms[i, :min(K, len(r[7]))] = r[7][:K]
        self.terms = terms
        q = np.array([r[8] if r[8] is not None else r[5] for r in rows])
        self.r = np.array([r[10] for r in rows])
        self.key = q @ a_q + self.r @ a_r + b_act
        lab = [r[0] for r in rows]
        self.first = np.array([i == 0 or lab[i] != lab[i - 1] for i in range(len(lab))])
        self.group = np.cumsum(self.first) - 1
        on = FITTED[self.pl.hk]
        self.stands = np.zeros(self.pl.n, bool)
        self.stands[self.pl.hp[on]] = True
        hit = on & (self.pl.hc == self.pl.x[self.pl.hp])
        self.holds = np.zeros(self.pl.n, bool)
        self.holds[self.pl.hp[hit]] = True

    def ell(self, A):
        """the kinds' log-weights with the fitted kinds' read through the grade terms A [n, G] (bits)."""
        e = self.terms.copy()
        e[:, FITTED] = A @ INC[FITTED].T
        return e

    def read(self, A):
        pl = self.pl
        f, wz = pl.face(self.ell(A))
        ev = np.log2(np.maximum(f[np.arange(pl.n), pl.x], 1e-300)) - np.log2(np.maximum((pl.p * f).sum(axis=1), 1e-300))
        ev[~pl.has] = 0.0
        before = np.cumsum(ev) - ev
        act = before - before[self.first][self.group]
        rho = 1 / (1 + np.exp2(-np.clip(self.key + gain * act, -1000, 1000)))
        c, m, fp, rho2 = pl.codes(f, rho)
        share = np.zeros(pl.n)
        on = FITTED[pl.hk]
        np.add.at(share, pl.hp[on], wz[on])
        return c, share, (f, wz, rho2, m, fp)


tr = Set(train_rows)
fit = np.array([r[0] in fit_labels for r in train_rows])
# the basis the rows are fitted in: her read itself, or with `through` the directions the card already trained, the state's own
# kinds' slopes over her read (every kind with a row but the grades and the run), so a fitted row is a combination of rows that
# deposition located on every kind of act and holds no direction that only the fit's few hundred rows showed
BASIS = np.eye(D)
if "through" in args and "weigh" in opts_w:
    wl = [int(v) for v in open(opts_w["weigh"]).read().split("\n")[0].split()]
    KG = int(opts_w["grades"])
    own = [k for k in range(K_STATE) if not (KG <= k < KG + G - 1 or k == KF)]
    rows_k = np.array([wl[k * 2 * D:k * 2 * D + D] for k in own], float) / 2.0**24
    rows_k = rows_k[np.abs(rows_k).sum(axis=1) > 0]
    BASIS = rows_k.T / np.linalg.norm(rows_k, axis=1)
    print(f"through the state's own rows: {BASIS.shape[1]} kinds' slopes over her read")
DF = BASIS.shape[1]
phi = lambda s: s.r @ BASIS
mu = phi(tr)[fit].mean(axis=0)
scale = float(np.sqrt(((phi(tr)[fit] - mu) ** 2).mean())) + 1e-9
z_of = lambda s: (phi(s) - mu) / scale
z = z_of(tr)
TH = np.zeros((DF + 1, G))  # each grade row's slopes over z and its bias (bits)
grade_terms = lambda zz, th: zz @ th[:DF] + th[DF]
lr, b1, b2 = 0.05, 0.9, 0.999

if "posterior" in args:
    # (place, kind) pairs where a fitted kind stands, and whether its class is the written symbol
    on = FITTED[tr.pl.hk] & fit[tr.pl.hp]
    pp, kk = tr.pl.hp[on], tr.pl.hk[on]
    y = (tr.pl.hc[on] == tr.pl.x[pp]).astype(float)
    th, mp, vp = np.zeros((DF + 1, G)), np.zeros((DF + 1, G)), np.zeros((DF + 1, G))
    for step in range(1, 401):
        s = (grade_terms(z, th) @ INC.T)[pp, kk] * np.log(2)  # bits to nats
        res = 1 / (1 + np.exp(-np.clip(s, -700, 700))) - y
        R = np.zeros((tr.pl.n, G))
        np.add.at(R, pp, res[:, None] * INC[kk])
        g = np.vstack([z.T @ R / len(y) + l2 * th[:DF], R.sum(axis=0) / len(y)])
        mp, vp = b1 * mp + (1 - b1) * g, b2 * vp + (1 - b2) * g * g
        th -= lr * (mp / (1 - b1**step)) / (np.sqrt(vp / (1 - b2**step)) + 1e-8)
    TH = th
    held = FITTED[tr.pl.hk] & ~fit[tr.pl.hp]
    s = (grade_terms(z, TH) @ INC.T)[tr.pl.hp[held], tr.pl.hk[held]]
    yh = tr.pl.hc[held] == tr.pl.x[tr.pl.hp[held]]
    print(f"posterior start: fitted kinds stand {int(on.sum())} times on the fit rows' places and hold the symbol at {y.mean():.3f}; "
          f"on the other half their odds say 0.5 or more at {(s[yh] >= 0).mean():.3f} of the stands that hold and at {(s[~yh] >= 0).mean():.3f} of those that do not")

m1, v1 = np.zeros_like(TH), np.zeros_like(TH)
for step in range(1, steps + 1):
    A = grade_terms(z, TH)
    c, share, (f, wz, rho, m, fp) = tr.read(A)
    ge = tr.pl.grad_ell(f, wz, rho, m, fp, K) * fit[:, None]  # d code / d each kind's log-weight
    GG = ge @ INC  # d code / d each grade's term
    g = np.vstack([z.T @ GG / fit.sum() + l2 * TH[:DF], GG.sum(axis=0) / fit.sum()])
    m1, v1 = b1 * m1 + (1 - b1) * g, b2 * v1 + (1 - b2) * g * g
    TH -= lr * (m1 / (1 - b1**step)) / (np.sqrt(v1 / (1 - b2**step)) + 1e-8)
    if step == 1 or step % 100 == 0:
        print(f"fit step {step}: {c[fit].mean():.4f} bits a place on the fit rows ({int(fit.sum())} places); the biases "
              + " ".join(f"{b:.2f}" for b in TH[DF]))

a_real = BASIS @ TH[:DF] / scale
b_bits = TH[DF] - (mu @ TH[:DF]) / scale
ints = np.rint(a_real * 2.0**24).astype(np.int64)
b_int = np.rint(b_bits * 65536).astype(np.int64)
through = lambda s: s.r @ (ints / 2.0**24) + b_int / 65536.0  # each grade's term through the integers
names = [f"unit {u + 1}" for u in range(U)] + [f"figure {k + 1}" for k in range(F)] + ["Begin", "End", "the run"]
print(f"kinds {K}, the addresses {KA} to {KA + 2 * U * F - 1}, the run {KF}; her read's scale {scale:.4f}; largest slope "
      f"{int(np.abs(ints).max())} on 2^-24; biases " + ", ".join(f"{n} {b:.2f}" for n, b in zip(names, b_bits)))
if out and "weigh" in opts_w:
    lines = open(opts_w["weigh"]).read().split("\n")
    line = [int(v) for v in lines[0].split()]
    KG, (BG, BR) = int(opts_w["grades"]), (int(v) for v in opts_w["biases"].split(","))
    row_w, base = 2 * D, K_STATE * 2 * D
    assert len(line) > base + max(BG + G - 2, BR), (len(line), base)
    for g in range(G):
        kind, bias = (KG + g, BG + g) if g < G - 1 else (KF, BR)
        line[kind * row_w:kind * row_w + D] = [int(v) for v in ints[:, g]]
        line[base + bias] = int(b_int[g])
    with open(out, "w") as fh:
        fh.write(" ".join(str(v) for v in line) + "\n" + "\n".join(lines[1:]))
    print(f"written: the weighing line, {len(line)} entries, the 13 rows and biases laid in; its later lines as they were")
elif out:
    with open(out, "w") as fh:
        fh.write(" ".join(str(int(v)) for v in ints.T.reshape(-1)) + "\n" + " ".join(str(int(v)) for v in b_int) + "\n")
    print(f"written: {G} rows of {D} slopes and {G} biases")

field_of = {}
if panel:
    here = os.path.dirname(os.path.abspath(__file__))
    ns, argv = {}, sys.argv
    sys.argv = [argv[0], panel]
    exec(open(os.path.join(here, "u3_fields.py")).read().split("tabs = []")[0], ns)
    sys.argv = argv
    chains, fields = ns["chains"], ns["fields"]
    for name, text in chains.items():
        for k, lab in fields(text) if "\n" in text else []:
            field_of[(name, k)] = lab
    n_steps = sum(1 for text in chains.values() if "\n" in text for line in text.split("\n")[1:] if " * " in line and " = " in line)

for name, rows in sets.items():
    s = tr if name == "train" else Set(rows)
    keep = ~fit if name == "train" else np.ones(s.pl.n, bool)
    shut = np.full((s.pl.n, G), SHUT / 3)
    reads = [s.read(shut), s.read(np.zeros((s.pl.n, G))), s.read(through(s))]
    print(f"\n{name}: {int(keep.sum())} places" + (" (the half the fit did not take)" if name == "train" else ""))
    print(f"{'kind of row':28} {'rows':>5} {'places':>7} | bits a row: {'shut':>8} {'at zero':>8} {'fitted':>8} | {'stands':>7} {'holds':>6} {'share':>6} {'astray':>6} | expected whole rows, shut and fitted")
    for kd in sorted(set(r[1] for r in rows)) + ["all"]:
        idx = keep & (np.array([r[1] == kd for r in rows]) if kd != "all" else True)
        if not idx.any():
            continue
        nrows = len(set(r[0] for i, r in enumerate(rows) if idx[i]))
        st = idx & s.stands
        miss = st & ~s.holds
        sh = reads[2][1]
        rid = np.array([r[0] for r in rows])
        whole = [sum(2.0 ** -rd[0][idx & (rid == lab)].sum() for lab in set(rid[idx])) for rd in (reads[0], reads[2])]
        print(f"{kd:28} {nrows:5d} {int(idx.sum()):7d} |             " + " ".join(f"{rd[0][idx].sum() / nrows:8.3f}" for rd in reads)
              + f" | {int(st.sum()):7d} {(s.holds[st].mean() if st.any() else 0):6.3f} {(sh[st].mean() if st.any() else 0):6.3f} {(sh[miss].mean() if miss.any() else 0):6.3f}"
              + f" | expected whole {whole[0]:6.1f} {whole[1]:6.1f}")
    if panel and name == "panel":
        labs = [field_of.get((r[0], r[2])) for r in rows]
        named = np.array([lab is not None for lab in labs])
        print(f"\nthe chains by field ({int(named.sum())} places named, {n_steps} steps); nats a step: "
              + ", ".join(f"{nm} {rd[0][named].sum() * np.log(2) / n_steps:.2f}" for nm, rd in zip(("shut", "at zero", "fitted"), reads)))
        print(f"{'field':66} {'places':>6} | bits a place: {'shut':>6} {'zero':>6} {'fitted':>6} | {'holds':>6} {'share':>6} {'switch':>6}")
        by = collections.defaultdict(list)
        for i, lab in enumerate(labs):
            if lab is not None:
                by[lab].append(i)
        for lab in sorted(by):
            i = np.array(by[lab])
            print(f"{lab:66} {len(i):6d} |               " + " ".join(f"{rd[0][i].mean():6.3f}" for rd in reads)
                  + f" | {s.holds[i].mean():6.3f} {reads[2][1][i].mean():6.3f} {reads[2][2][2][i].mean():6.3f}")
