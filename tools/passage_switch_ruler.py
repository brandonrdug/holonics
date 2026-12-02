#!/usr/bin/env -S python3 -I
"""A ruler on the host: the held passage read as strands with the fovea joined, its switch outside every act read three ways.

Usage: python3 tools/passage_switch_ruler.py PASSAGE [BASE=PASSAGE2] [rho=BITS]

PASSAGE is `athena host complete-language read-switch-passage`'s output (a header `A <alphabet>`, then per open place of the held
stretches read by two streams: the slice, the stretch, the place, the written symbol, her own face's code of it on 2^-20 bits, the fovea's
numerator of it and her mean of the fovea's numerators over 2^16 A (`-` where the fovea holds no symbol), and the joined face's code of
it as the state read it). At a place the switched series codes `x` at `−log₂ p(x) − log₂ f′(x) + log₂((1 − ρ)/A + ρ S)`, `f′(x) = (1 −
ρ)/A + ρ f(x)`, `S = Σ_u p(u) f(u)`, so these three numbers a place are all it needs.

Read on each slice's second half of places, fitted on its first:
  - the state's own: the joined code as read (`joined`), and her face alone (`her`);
  - constant ρ at `rho=BITS` (the state's own bias outside every act) and at `b_out` fitted;
  - the fixed share (the formal thread's G24, December 2 08:35 UTC; atlas `receiver.population-floored-switching`): `ρ_i = (1 − h) ρ̃_(i−1)
    + h σ₂(b_out)`, `ρ̃` the posterior after the place before in the switch's units, its log-odds moved by `log₂ f(x)/S` where the fovea
    held a symbol, from `σ₂(b_out)` at each stretch's first place; `b_out` and `h` fitted (h over 2^-1 to 2^-12 and one).
Printed in nats a place by slice and by surprise fifth (fifths of the constant-ρ code in each slice's read half), beside BASE's joined
code on the same places where it is given. A ruler: nothing is trained in the machine.
"""
import sys

import numpy as np

LN2 = np.log(2.0)


def load(path):
    with open(path) as fh:
        head = fh.readline().split()
        A = int(head[1])
        rows = [line.rstrip("\n").split("\t") for line in fh]
    sl = np.array([r[0] for r in rows])
    st = np.array([int(r[1]) for r in rows])
    t = np.array([int(r[2]) for r in rows])
    her = np.array([float(r[4]) for r in rows]) / 2.0**20
    has = np.array([r[5] != "-" for r in rows])
    den = 65536.0 * A
    fx = np.array([float(r[5]) / den if r[5] != "-" else 0.0 for r in rows])
    S = np.array([float(r[6]) / den if r[6] != "-" else 0.0 for r in rows])
    joined = np.array([float(r[7]) for r in rows]) / 2.0**20
    return dict(A=A, slice=sl, stretch=st, t=t, her=her, has=has, fx=fx, S=S, joined=joined)


def code_at(d, rho, idx):
    """bits at places idx under switch rho [len(idx), G] (a grid of switches)."""
    A = d["A"]
    her = d["her"][idx][:, None]
    has = d["has"][idx][:, None]
    fx = d["fx"][idx][:, None]
    S = d["S"][idx][:, None]
    fp = (1 - rho) / A + rho * fx
    norm = (1 - rho) / A + rho * S
    c = her - np.log2(np.maximum(fp, 1e-300)) + np.log2(np.maximum(norm, 1e-300))
    return np.where(has, c, her)


def fixed_share(d, idx, b_out, h):
    """ρ at places idx (in order, stretches whole) for each (b_out, h) of the grid [G]: the fixed-share filter."""
    base = 1 / (1 + 2.0 ** (-b_out))
    rho = np.zeros((len(idx), len(b_out)))
    ev = np.where(d["has"][idx], np.log2(np.maximum(d["fx"][idx], 1e-300)) - np.log2(np.maximum(d["S"][idx], 1e-300)), 0.0)
    cur = base.copy()
    last = None
    st, sl = d["stretch"][idx], d["slice"][idx]
    for k in range(len(idx)):
        key = (sl[k], st[k])
        if key != last:
            cur = base.copy()
            last = key
        rho[k] = cur
        lg = np.log2(np.maximum(cur, 1e-300)) - np.log2(np.maximum(1 - cur, 1e-300)) + ev[k]
        post = 1 / (1 + 2.0 ** (-np.clip(lg, -60, 60)))
        cur = (1 - h) * post + h * base
    return rho


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    d = load(argv[0])
    base = next((p.split("=", 1)[1] for p in argv if p.startswith("BASE=")), None)
    rho_bits = float(next((p.split("=", 1)[1] for p in argv if p.startswith("rho=")), "3.0"))
    dbase = load(base) if base else None
    slices = list(dict.fromkeys(d["slice"]))
    grid_b = np.arange(-8.0, 8.01, 0.25)
    grid_h = np.array([2.0**-j for j in range(1, 13)] + [1.0])
    B, H = np.meshgrid(grid_b, grid_h, indexing="ij")
    B, H = B.ravel(), H.ravel()
    tot = {}
    fifths = {}
    for s in slices:
        idx = np.where(d["slice"] == s)[0]
        # whole stretches to each half: the first half of the slice's stretches by place count
        sts = list(dict.fromkeys(d["stretch"][idx]))
        cum, half = 0, []
        for k in sts:
            n = int((d["stretch"][idx] == k).sum())
            if cum < len(idx) / 2:
                half.append(k)
            cum += n
        fit = idx[np.isin(d["stretch"][idx], half)]
        read = idx[~np.isin(d["stretch"][idx], half)]
        # constant ρ fitted (h = 1) and the fixed share, both on the fit half
        rho_fit = fixed_share(d, fit, B, H)
        cost = code_at(d, rho_fit, fit).mean(axis=0)
        const = H == 1.0
        kc = np.argmin(np.where(const, cost, np.inf))
        kf = np.argmin(cost)
        out = {}
        out["joined"] = d["joined"][read]
        out["her"] = d["her"][read]
        out["rho_state"] = code_at(d, np.full((len(read), 1), 1 / (1 + 2.0 ** (-rho_bits))), read)[:, 0]
        out["b_out"] = code_at(d, fixed_share(d, read, B[kc:kc + 1], H[kc:kc + 1]), read)[:, 0]
        out["fixed_share"] = code_at(d, fixed_share(d, read, B[kf:kf + 1], H[kf:kf + 1]), read)[:, 0]
        if dbase is not None:
            m = {(a, b, c): j for j, (a, b, c) in enumerate(zip(dbase["slice"], dbase["stretch"], dbase["t"]))}
            js = [m.get((d["slice"][i], d["stretch"][i], d["t"][i])) for i in read]
            ok = np.array([j is not None for j in js])
            out["base_joined"] = np.array([dbase["joined"][j] if j is not None else np.nan for j in js])
        q = np.argsort(np.argsort(out["rho_state"])) * 5 // len(read)
        line = " ".join(f"{k}={np.nanmean(v) * LN2:.4f}" for k, v in out.items())
        print(f"PASSAGE_SWITCH slice={s} read_places={len(read)} fit_b_out={B[kc]:.2f} fit_fixed=(b_out {B[kf]:.2f}, h 2^{np.log2(H[kf]):.0f}) nats_a_place: {line}")
        for k, v in out.items():
            tot.setdefault(k, []).append(v)
            for f in range(5):
                fifths.setdefault(k, [[] for _ in range(5)])[f].append(v[q == f])
    allv = {k: np.concatenate(v) for k, v in tot.items()}
    print("PASSAGE_SWITCH_ALL " + " ".join(f"{k}={np.nanmean(v) * LN2:.4f}" for k, v in allv.items()) + " (nats a place)")
    for k in allv:
        print(f"PASSAGE_SWITCH_FIFTHS {k} " + " ".join(f"q{f + 1}={np.nanmean(np.concatenate(fifths[k][f])) * LN2:.4f}" for f in range(5)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
