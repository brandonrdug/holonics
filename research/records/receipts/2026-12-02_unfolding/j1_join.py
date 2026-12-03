#!/usr/bin/env python3
"""The reader as built under her face's vote: the switch refit under each join, and the held rows read (guess J0; the record of
December 3, the reader as one walk, §3 and §8).

usage: j1_join.py TOOLS SWITCH TRAIN_PARTS [NAME=PARTS ...] [chains=PANEL] [steps=N] [l2=X] [kind=K] [open] [gain] [switch=FILE]

TOOLS is the tree's `tools` directory (`kind_ruler.py`'s reading of the rows). SWITCH is a state's switch line in the engine's
grains, as `f1_fit.py` reads it: slopes over the question's head's read (2^-24), the log-odds inside an act and outside every
act (2^-16 bits), slopes over her read at the place (2^-24), the running sum's gain (2^-16). TRAIN_PARTS (several files, with
commas) and each PARTS are the lead's `read-kind-parts ... head reads` rows at that state. PANEL is the worked panel, for the
steps of the set of rows named `panel`. None is in the tree; the output is means and counts.

Two joins of her face p with the reader's face f (every kind at the log-weight the state gives the place; kind K, by default
the last, shut unless `open`) under a switch rho read at each place, sigma_2(key + add + g * the act's sum of evidence):

  as built   m(c) = p(c) ((1 - rho)/A + rho f(c)) / sum,          A the alphabet's count;
  voted      q(c) = p(c) ((1 - rho) + rho f(c)/<p, f>),          <p, f> = sum_c p(c) f(c).

Lean holds that the first is the second at odds multiplied by A <p, f> (`HolonicsResearch.HNN.WalkerJoin.built_eq_voted`,
`moved_odds`), so both are one family in the vote's form, the switch's log-odds taking her face's agreement with the reader's
offer at a weight kappa:

  rho = sigma_2(key + add + g * the act's sum of evidence + kappa * log2(A <p, f>)),   kappa = 1 as built, kappa = 0 the vote.

For kappa at one, at zero and free (begun at one), the add (slopes over her read at the place and a bias) is fitted from zero
by the code's descent on the alternate half of the training rows (Adam, her read scaled by one number); with `gain` the
running sum's gain is fitted with it. Under the vote a written symbol moves the reader's odds by f(x)/<p, f>, which is the
evidence the running sum adds: a gain of one is Bayes's rule there, and the fitted gain is printed beside it.

Read: the join as built computed in its own form beside the family at kappa one (the identity on these rows, the largest
difference of a place's code); each set of rows by kind of row, bits a row, as the state stands and under each fit, with the
switch's mean where the reader stands; with the panel, the chains' code in nats a step under each. `switch=FILE` writes the
vote's refit (kappa zero) as a switch line.
"""
import collections
import os
import sys

import numpy as np

sys.path.insert(0, sys.argv[1])
import kind_ruler as kr  # noqa: E402

kr.HEAD, kr.UNITS = True, 0
args = sys.argv[4:]
opts = dict(a.split("=", 1) for a in args if "=" in a)
steps, l2 = int(opts.pop("steps", "400")), float(opts.pop("l2", "1e-3"))
panel, kind_arg, out_switch = opts.pop("chains", None), opts.pop("kind", None), opts.pop("switch", None)
fit_gain, slip_open = "gain" in args, "open" in args

sw = [int(v) for v in open(sys.argv[2]).read().split("\n")[0].split()]
D = (len(sw) - 3) // 2
a_q, b_act, a_r, gain0 = np.array(sw[:D], float) / 2.0**24, sw[D] / 65536.0, np.array(sw[D + 2:2 * D + 2], float) / 2.0**24, sw[-1] / 65536.0

train_rows, fit_labels = [], set()
for path in sys.argv[3].split(","):
    rows_, labels_ = kr.load(path)
    train_rows += rows_
    fit_labels |= set(labels_)
sets = {"train": train_rows}
for name, path in opts.items():
    sets[name] = kr.load(path)[0]
K = len(train_rows[0][7])
KS = int(kind_arg) if kind_arg is not None else K - 1
SHUT = -60.0


class Set:
    def __init__(self, rows):
        self.rows = rows
        self.pl = pl = kr.Places(rows, K)
        terms = np.array([r[7][:K] if r[7] is not None and len(r[7]) >= K else np.zeros(K) for r in rows])
        if not slip_open:
            terms[:, KS] = SHUT
        self.f, _ = pl.face(terms)
        q = np.array([r[8] if r[8] is not None else r[5] for r in rows])
        self.r = np.array([r[10] for r in rows])
        self.key = q @ a_q + self.r @ a_r + b_act
        lab = [r[0] for r in rows]
        first = np.array([i == 0 or lab[i] != lab[i - 1] for i in range(len(lab))])
        at = np.arange(pl.n)
        self.fx = np.maximum(self.f[at, pl.x], 1e-300)
        self.P = np.maximum((pl.p * self.f).sum(axis=1), 1e-300)
        self.px = np.maximum(pl.p[at, pl.x], 1e-300)
        ev = np.log2(self.fx) - np.log2(self.P)
        ev[~pl.has] = 0.0
        before = np.cumsum(ev) - ev
        self.act = before - before[first][np.cumsum(first) - 1]
        self.agree = np.log2(pl.A * self.P)  # her face's agreement with the reader's offer: the identity's shift of the switch

    def rho(self, add, g, kappa):
        rho = 1 / (1 + np.exp2(-np.clip(self.key + add + g * self.act + kappa * self.agree, -1000, 1000)))
        return np.where(self.pl.has, rho, 0.0)

    def built(self):
        """the code under the join as built, in its own form, at the state's switch (bits a place)."""
        pl = self.pl
        rho = self.rho(0.0, gain0, 0.0)
        fp = (1 - rho)[:, None] / pl.A + rho[:, None] * self.f
        m = pl.p * fp
        m /= m.sum(axis=1, keepdims=True)
        return -np.log2(np.maximum(m[np.arange(pl.n), pl.x], 1e-300))

    def code(self, add, g, kappa):
        """the code under the vote at a switch that takes her face's agreement at kappa (bits a place), its slope over the switch's
        log-odds (bits), and the switch."""
        rho = self.rho(add, g, kappa)
        F = self.fx / self.P
        Q = (1 - rho) + rho * F
        return -np.log2(self.px) - np.log2(np.maximum(Q, 1e-300)), -rho * (1 - rho) * (F - 1) / Q, rho


tr = Set(train_rows)
fit = np.array([r[0] in fit_labels for r in train_rows])
mu = tr.r[fit].mean(axis=0)
scale = float(np.sqrt(((tr.r[fit] - mu) ** 2).mean())) + 1e-9
z = (tr.r - mu) / scale


def descend(name, kappa, free):
    us, g = np.zeros(D + 1), gain0
    m1, v1, mg, vg, mk, vk = np.zeros_like(us), np.zeros_like(us), 0.0, 0.0, 0.0, 0.0
    lr, b1, b2 = 0.05, 0.9, 0.999
    step_of = lambda m, v, step: lr * (m / (1 - b1**step)) / (np.sqrt(v / (1 - b2**step)) + 1e-8)
    for step in range(1, steps + 1):
        c, gr, _ = tr.code(z @ us[:D] + us[D], g, kappa)
        gr = gr * fit
        grad = np.concatenate([z.T @ gr / fit.sum() + l2 * us[:D], [gr.sum() / fit.sum()]])
        m1, v1 = b1 * m1 + (1 - b1) * grad, b2 * v1 + (1 - b2) * grad * grad
        us -= step_of(m1, v1, step)
        if fit_gain:
            gg = float((gr * tr.act).sum() / fit.sum())
            mg, vg = b1 * mg + (1 - b1) * gg, b2 * vg + (1 - b2) * gg * gg
            g -= step_of(mg, vg, step)
        if free:
            gk = float((gr * tr.agree).sum() / fit.sum())
            mk, vk = b1 * mk + (1 - b1) * gk, b2 * vk + (1 - b2) * gk * gk
            kappa -= step_of(mk, vk, step)
        if step == 1 or step % 100 == 0:
            print(f"{name}, fit step {step}: {c[fit].mean():.4f} bits a place on the fit rows ({int(fit.sum())} places); the bias's add {us[D]:+.2f} bits, the gain {g:.3f}, kappa {kappa:.3f}", flush=True)
    return us, g, kappa


print(f"kinds {K}; kind {KS} {'open' if slip_open else 'shut'}; the state's switch: {b_act:.2f} bits inside an act, the running sum's gain {gain0:.3f}; her read {D} coordinates on a scale of {scale:.4f}")
on = fit & tr.pl.has
print(f"where the reader stands on the fit rows ({int(on.sum())} of {int(fit.sum())} places): log2(A <p, f>) mean {tr.agree[on].mean():+.2f} bits, its tenth and ninetieth hundredths {np.percentile(tr.agree[on], 10):+.2f} and {np.percentile(tr.agree[on], 90):+.2f}")
print(f"the identity on these rows: the join as built in its own form against the family at kappa one, the largest difference of a place's code {np.abs(tr.built() - tr.code(0.0, gain0, 1.0)[0]).max():.2e} bits")
fits = [("as built, refit", *descend("kappa one (as built)", 1.0, False)), ("the vote, refit", *descend("kappa zero (the vote)", 0.0, False)),
        ("kappa free", *descend("kappa free", 1.0, True))]
add_of = lambda s, us: ((s.r - mu) / scale) @ us[:D] + us[D]
laws = [("as built", lambda s: s.code(0.0, gain0, 1.0)), ("the vote", lambda s: s.code(0.0, gain0, 0.0))]
for nm, us_, g_, k_ in fits:
    laws.append((nm, (lambda us_, g_, k_: lambda s: s.code(add_of(s, us_), g_, k_))(us_, g_, k_)))
if out_switch:
    _, us_v, g_v, _ = fits[1]
    sw_new = list(sw)
    sw_new[D + 2:2 * D + 2] = [int(v) for v in np.rint((a_r + us_v[:D] / scale) * 2.0**24).astype(np.int64)]
    sw_new[D] = int(round((b_act + us_v[D] - float(us_v[:D] @ mu) / scale) * 65536))
    sw_new[-1] = int(round(g_v * 65536))
    with open(out_switch, "w") as fh:
        fh.write(" ".join(str(v) for v in sw_new) + "\n")
    print(f"switch written for the vote: {len(sw_new)} entries, {sum(1 for u, v in zip(sw_new, sw) if u != v)} changed")

n_steps = 0
if panel:
    here = os.path.dirname(os.path.abspath(__file__))
    ns, argv = {}, sys.argv
    sys.argv = [argv[0], panel]
    exec(open(os.path.join(here, "u3_fields.py")).read().split("tabs = []")[0], ns)
    sys.argv = argv
    n_steps = sum(1 for text in ns["chains"].values() if "\n" in text for line in text.split("\n")[1:] if " * " in line and " = " in line)
    named_places = set((nm, k) for nm, text in ns["chains"].items() if "\n" in text for k, _ in ns["fields"](text))

for name, rows in sets.items():
    s = tr if name == "train" else Set(rows)
    keep = ~fit if name == "train" else np.ones(s.pl.n, bool)
    reads = [law(s) for _, law in laws]
    print(f"\n{name}: {int(keep.sum())} places" + (" (the half the fit did not take)" if name == "train" else ""))
    print(f"{'kind of row':28} {'rows':>5} {'places':>7} | bits a row: " + " ".join(f"{nm:>15}" for nm, _ in laws) + " | the switch's mean where the reader stands: " + " ".join(f"{nm:>15}" for nm, _ in laws))
    for kd in sorted(set(r[1] for r in rows)) + ["all"]:
        idx = keep & (np.array([r[1] == kd for r in rows]) if kd != "all" else True)
        if not idx.any():
            continue
        nrows = len(set(r[0] for i, r in enumerate(rows) if idx[i]))
        st = idx & s.pl.has
        print(f"{kd:28} {nrows:5d} {int(idx.sum()):7d} |             " + " ".join(f"{rd[0][idx].sum() / nrows:15.3f}" for rd in reads) + " |                                             " + " ".join(f"{(rd[2][st].mean() if st.any() else 0):15.3f}" for rd in reads))
    if panel and name == "panel" and n_steps:
        named = np.array([(r[0], r[2]) in named_places for r in rows])
        print(f"\nthe chains ({int(named.sum())} places named, {n_steps} steps), nats a step: " + ", ".join(f"{nm} {rd[0][named].sum() * np.log(2) / n_steps:.2f}" for (nm, _), rd in zip(laws, reads)))
