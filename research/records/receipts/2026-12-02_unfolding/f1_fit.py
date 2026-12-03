#!/usr/bin/env python3
"""The slip's key fitted under the switch read at each place, and read where it stands (the record §11.14; guess F1's founding).

usage: f1_fit.py TOOLS SWITCH WEIGH TRAIN_PARTS [NAME=PARTS ...] [panel=PANEL] [kind=K] [out=FILE] [steps=N] [l2=X] [whole]

TOOLS is the tree's `tools` directory (`kind_ruler.py`'s reading of the rows and its face). SWITCH and WEIGH are a state's switch
line and weighing line in the engine's own grains: the switch's slopes over the question's head's read (2^-24), its log-odds
inside an act and outside every act (2^-16 bits), its slopes over her read at the place (2^-24) and its running sum's gain
(2^-16); the weighing's rows, a kind a row (her read's slopes, then the question's, 2^-24), then the biases (2^-16 bits), the
slip's row and bias last. TRAIN_PARTS and each PARTS are the lead's `read-kind-parts ... head reads` rows at that state (per
reference place: label, offset in the act, written symbol, her face's codes, the question's mean read, the hypotheses as
`class:evidence:kind:at`, the kinds' log-weights the state gives the place, the head's mean read, the edges, her read at the
place). PANEL is the worked panel, for naming a chain's places by field (`u3_fields.py` beside this file). None is in the tree.

The joined write is m ∝ p ((1 − ρ) u + ρ f); f the reader's face, every kind at the log-weight the state gives the place but
kind K (the slip; by default the last kind), whose log-weight is ⟨a, r̂⟩ + b over her read at the place; ρ the switch read at
each place, σ₂(⟨a′, q̂_head⟩ + ⟨a_s, r̂⟩ + b_act + g · the act's sum of evidence). a and b are fitted by the joint code's own
descent (the ruler's Adam, 400 steps, her read scaled by one number) on the ruler's alternate half of the training rows, and
written with `out=FILE` as a whole weighing line with only the slip's row and bias changed, and a second line of zeros for the
centres' adds. With `whole`, the question's read at the switch is the whole question's mean in place of the head's.

Read, means and counts only: on each set of rows by kind of row, bits a row with the slip shut (its log-weight far down), laid
at zero and fitted; the places where a slip hypothesis stands, the share of them whose class is the written symbol, and the
slip's share of the reader's face there. With the panel, the same by field of a chain, a form place named by the field it
follows, and the chains' code in nats a step.
"""
import collections
import os
import sys

import numpy as np

sys.path.insert(0, sys.argv[1])
import kind_ruler as kr  # noqa: E402

kr.HEAD, kr.UNITS = True, 0  # the dump's head read and her read at the place are loaded
opts = dict(a.split("=", 1) for a in sys.argv[5:] if "=" in a)
whole = "whole" in sys.argv[5:]
steps, l2 = int(opts.pop("steps", "400")), float(opts.pop("l2", "1e-3"))
out, panel = opts.pop("out", None), opts.pop("panel", None)
kind_arg = opts.pop("kind", None)

sw = [int(v) for v in open(sys.argv[2]).read().split("\n")[0].split()]
weigh = [int(v) for v in open(sys.argv[3]).read().split("\n")[0].split()]
D = (len(sw) - 3) // 2
a_q, b_act, a_r, gain = np.array(sw[:D], float) / 2.0**24, sw[D] / 65536.0, np.array(sw[D + 2:2 * D + 2], float) / 2.0**24, sw[-1] / 65536.0

train_rows, fit_labels = kr.load(sys.argv[4])
sets = {"train": train_rows}
for name, path in opts.items():
    sets[name] = kr.load(path)[0]
K = len(train_rows[0][7])  # the kinds the state weighs: one log-weight a kind at every place
assert all(h[2] < K for rows in sets.values() for r in rows for h in r[6])
KS = int(kind_arg) if kind_arg is not None else K - 1
row_w = 2 * D
assert len(weigh) > K * row_w and (KS == K - 1 or not out), (len(weigh), K, KS)


class Set:
    def __init__(self, rows):
        self.rows = rows
        self.pl = kr.Places(rows, K)
        self.terms = np.array([r[7][:K] if r[7] is not None and len(r[7]) >= K else np.zeros(K) for r in rows])
        q = self.pl.q if whole else np.array([r[8] if r[8] is not None else r[5] for r in rows])
        self.r = np.array([r[10] for r in rows])
        self.key = q @ a_q + self.r @ a_r + b_act
        lab = [r[0] for r in rows]
        self.first = np.array([i == 0 or lab[i] != lab[i - 1] for i in range(len(lab))])
        self.group = np.cumsum(self.first) - 1
        on = self.pl.hk == KS
        self.stands = np.zeros(self.pl.n, bool)
        self.stands[self.pl.hp[on]] = True
        hit = on & (self.pl.hc == self.pl.x[self.pl.hp])
        self.holds = np.zeros(self.pl.n, bool)
        self.holds[self.pl.hp[hit]] = True

    def ell(self, slip):
        e = self.terms.copy()
        e[:, KS] = slip
        return e

    def read(self, slip):
        """codes (bits a place), the slip's share of the reader's face, and what the descent needs, at the slip's log-weights."""
        pl = self.pl
        f, wz = pl.face(self.ell(slip))
        ev = np.log2(np.maximum(f[np.arange(pl.n), pl.x], 1e-300)) - np.log2(np.maximum((pl.p * f).sum(axis=1), 1e-300))
        ev[~pl.has] = 0.0
        before = np.cumsum(ev) - ev
        act = before - before[self.first][self.group]
        rho = 1 / (1 + np.exp2(-np.clip(self.key + gain * act, -1000, 1000)))
        c, m, fp, rho2 = pl.codes(f, rho)
        share = np.zeros(pl.n)
        on = pl.hk == KS
        np.add.at(share, pl.hp[on], wz[on])
        return c, share, (f, wz, rho2, m, fp)


tr = Set(train_rows)
fit = np.array([r[0] in fit_labels for r in train_rows])
mu = tr.r[fit].mean(axis=0)
scale = float(np.sqrt(((tr.r[fit] - mu) ** 2).mean())) + 1e-9
z_of = lambda s: (s.r - mu) / scale
w, b = np.zeros(D), 0.0
th = np.zeros(D + 1)
m1, v1 = np.zeros_like(th), np.zeros_like(th)
lr, b1, b2 = 0.05, 0.9, 0.999
z = z_of(tr)
for step in range(1, steps + 1):
    c, share, (f, wz, rho, m, fp) = tr.read(z @ th[:D] + th[D])
    ge = tr.pl.grad_ell(f, wz, rho, m, fp, K)[:, KS] * fit
    g = np.concatenate([z.T @ ge / fit.sum() + l2 * th[:D], [ge.sum() / fit.sum()]])
    m1, v1 = b1 * m1 + (1 - b1) * g, b2 * v1 + (1 - b2) * g * g
    th -= lr * (m1 / (1 - b1**step)) / (np.sqrt(v1 / (1 - b2**step)) + 1e-8)
    if step == 1 or step % 100 == 0:
        print(f"fit step {step}: {c[fit].mean():.4f} bits a place on the fit rows ({int(fit.sum())} places), the slip's bias {th[D]:.2f} bits")
a_real = th[:D] / scale
b_bits = th[D] - float(th[:D] @ mu) / scale
ints = np.rint(a_real * 2.0**24).astype(np.int64)
b_int = int(round(b_bits * 65536))
through = lambda s: s.r @ (ints / 2.0**24) + b_int / 65536.0  # the slip's log-weight through the integers
print(f"kinds {K}, the slip kind {KS}; her read's scale {scale:.4f}; the slip's bias {b_bits:.2f} bits; largest slope {int(np.abs(ints).max())} on 2^-24")
if out:
    line = list(weigh)
    line[KS * row_w:KS * row_w + D] = [int(v) for v in ints]
    line[-1] = b_int
    with open(out, "w") as fh:
        fh.write(" ".join(str(v) for v in line) + "\n" + " ".join("0" for _ in range(5)) + "\n")
    print(f"written: {len(line)} entries, {sum(1 for u, v in zip(line, weigh) if u != v)} changed, and a second line of five zeros")

field_of = {}
if panel:
    here = os.path.dirname(os.path.abspath(__file__))
    ns, argv = {}, sys.argv
    sys.argv = [argv[0], panel]
    exec(open(os.path.join(here, "u3_fields.py")).read().split("tabs = []")[0], ns)
    sys.argv = argv
    chains, fields = ns["chains"], ns["fields"]
    for name, text in chains.items():
        prev, n = "a line's first place", 0
        for k, lab in fields(text) if "\n" in text else []:
            if lab == "form":
                n += 1
                field_of[(name, k)] = f"form {n} after {prev.split(' (')[0]}"
            else:
                field_of[(name, k)] = lab
                prev, n = ("a line's first place", 0) if lab == "line feed" else (lab, 0)
    n_steps = sum(1 for text in chains.values() if "\n" in text for line in text.split("\n")[1:] if " * " in line and " = " in line)

SHUT = -60.0
for name, rows in sets.items():
    s = tr if name == "train" else Set(rows)
    keep = ~fit if name == "train" else np.ones(s.pl.n, bool)
    reads = [s.read(np.full(s.pl.n, SHUT)), s.read(np.zeros(s.pl.n)), s.read(through(s))]
    print(f"\n{name}: {int(keep.sum())} places" + (" (the half the fit did not take)" if name == "train" else ""))
    print("the slip: places where it stands, the share of them where it holds the written symbol, its share of the reader there, and its share where it does not hold it")
    print(f"{'kind of row':28} {'rows':>5} {'places':>7} | bits a row: {'shut':>8} {'at zero':>8} {'fitted':>8} | {'stands':>7} {'holds':>6} {'share':>6} {'astray':>6}")
    kinds = sorted(set(r[1] for r in rows))
    for kd in kinds + ["all"]:
        idx = keep & (np.array([r[1] == kd for r in rows]) if kd != "all" else True)
        if not idx.any():
            continue
        nrows = len(set(r[0] for i, r in enumerate(rows) if idx[i]))
        st = idx & s.stands
        cells = " ".join(f"{rd[0][idx].sum() / nrows:8.3f}" for rd in reads)
        sh = reads[2][1]
        miss = st & ~s.holds
        print(f"{kd:28} {nrows:5d} {int(idx.sum()):7d} |             {cells} | {int(st.sum()):7d} {(s.holds[st].mean() if st.any() else 0):6.3f} {(sh[st].mean() if st.any() else 0):6.3f} {(sh[miss].mean() if miss.any() else 0):6.3f}")
    if panel and name == "panel":
        labs = [field_of.get((r[0], r[2])) for r in rows]
        named = np.array([lab is not None for lab in labs])
        print(f"\nthe chains by field ({int(named.sum())} places named, {n_steps} steps); nats a step: " + ", ".join(f"{nm} {rd[0][named].sum() * np.log(2) / n_steps:.2f}" for nm, rd in zip(("shut", "at zero", "fitted"), reads)))
        print(f"{'field':66} {'places':>6} | bits a place: {'shut':>6} {'zero':>6} {'fitted':>6} | {'stands':>6} {'holds':>6} {'share':>6} {'switch':>6}")
        by = collections.defaultdict(list)
        for i, lab in enumerate(labs):
            if lab is not None:
                by[lab].append(i)
        for lab in sorted(by):
            i = np.array(by[lab])
            st = i[s.stands[i]]
            cells = " ".join(f"{rd[0][i].mean():6.3f}" for rd in reads)
            print(f"{lab:66} {len(i):6d} |               {cells} | {len(st):6d} {(s.holds[st].mean() if len(st) else 0):6.3f} {(reads[2][1][st].mean() if len(st) else 0):6.3f} {reads[2][2][2][i].mean():6.3f}")
