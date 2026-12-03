#!/usr/bin/env python3
"""R1's founding fit, stage 1: the ring's structure located from each figure's own close (a ruler, floats on the host).

usage: r1_fit.py OUT PARTS... [--steps N] [--seed S]

PARTS are `read-ring-parts` files (label, figure, first place, last place, the reference's first place, classes, the unit's last four
closed figures most recent first, her read at the first place as 224 ints on 2^-16). The model is ring.rs's, line for line, in floats:
a figure's density per ring starts at the delta at 0 and steps by the stride's permutation and the written symbol's kernel; the
prediction is Q = sum_o w_o T_o(A, B) over the unit's four stores. The objective is the closure's own contrast: a compared figure's
closed density against its own Q, beside the closed densities of the other compared figures of its region in the batch (InfoNCE), each
pair's ratio taken under the two hypotheses the join weighs, closed (prod_q q<P, Q>) with weight g and open (1) with 1 - g, g read at the
figure's first place. Nothing hands in a digit's value, a radix, an operator or an address: every one is located from the rows.
"""
import collections
import math
import sys
import time

import numpy as np
import torch

RINGS = [7, 9, 11, 13]
STORES, SLOTS, D, A = 4, 4, 224, 257
torch.set_default_dtype(torch.float64)


def units(q):
    return [b for b in range(1, q) if math.gcd(b, q) == 1]


UNITS = [units(q) for q in RINGS]
NHEADS = sum(len(u) for u in UNITS) + 3 * STORES + 1
STRIDE_AT = np.cumsum([0] + [len(u) for u in UNITS])[:-1].tolist()
ADDR_AT = sum(len(u) for u in UNITS)
GATE = NHEADS - 1
LN2 = math.log(2.0)
RECORDS = False
TABLE_DECAY = 0.0
W_DECAY = 1e-4


def load(paths):
    figs = []  # (row, fig, first, last, refbeg, classes, stores(list of fig ids within row), read)
    for path in paths:
        for line in open(path):
            w = line.rstrip("\n").split("\t")
            stores = [(-1 if s == "-" else int(s)) for s in w[6].split()]
            figs.append((w[0], int(w[1]), int(w[2]), int(w[3]), int(w[4]), [int(c) for c in w[5].split()], stores,
                         np.array(w[7].split(), dtype=np.float64) / 65536.0))
    return figs


class Region:
    """One region's figures as tensors: global indices for the stores, padded classes, reads, and which figures are compared."""

    def __init__(self, name, figs, rows=None):
        if rows is not None:
            figs = [f for f in figs if f[0] in rows]
        self.name = name
        self.figs = figs
        index = {(f[0], f[1]): i for i, f in enumerate(figs)}
        n = len(figs)
        self.n = n
        self.lmax = max(len(f[5]) for f in figs)
        cls = np.zeros((n, self.lmax), dtype=np.int64)
        mask = np.zeros((n, self.lmax), dtype=bool)
        for i, f in enumerate(figs):
            cls[i, :len(f[5])] = f[5]
            mask[i, :len(f[5])] = True
        self.cls = torch.tensor(cls)
        self.mask = torch.tensor(mask)
        self.active = [torch.nonzero(self.mask[:, t]).squeeze(1) for t in range(self.lmax)]
        st = np.full((n, STORES), -1, dtype=np.int64)
        stc = np.full((n, STORES), -1, dtype=np.int64)
        for i, f in enumerate(figs):
            for k, s in enumerate(f[6][:STORES]):
                if s >= 0:
                    j = index[(f[0], s)]
                    st[i, k] = j
                    stc[i, k] = figs[j][5][-1]
        self.stores = torch.tensor(st)
        self.store_cls = torch.tensor(stc)
        self.read = torch.tensor(np.stack([f[7] for f in figs]))
        self.compared = torch.tensor([i for i, f in enumerate(figs) if f[2] >= f[4]], dtype=torch.long)
        # a record's answer: a compared figure whose last closed figure is the record's '=' (class 33); a ruler's selection
        self.records = torch.tensor([i for i in self.compared.tolist() if stc[i, 0] == 33], dtype=torch.long)
        self.rows = sorted({f[0] for f in figs})


class Ring(torch.nn.Module):
    def __init__(self, seed):
        super().__init__()
        g = torch.Generator().manual_seed(seed)
        self.kern = torch.nn.Parameter(torch.randn(A, sum(RINGS), generator=g) * 0.5)
        self.ops = torch.nn.Parameter(torch.randn(A, SLOTS, generator=g) * 0.5)
        self.tables = torch.nn.ParameterList([torch.nn.Parameter(torch.randn(SLOTS, q, q, q, generator=g) * 0.5) for q in RINGS])
        self.W = torch.nn.Parameter(torch.zeros(NHEADS, D))
        self.c = torch.nn.Parameter(torch.zeros(NHEADS))
        ka = np.cumsum([0] + RINGS)[:-1].tolist()
        self.kat = ka
        self.inv = []  # per ring: [units, q] index s = b^-1 u
        self.circ = []  # per ring: [q, q] index (r - u) % q
        for q, us in zip(RINGS, UNITS):
            self.inv.append(torch.tensor([[(pow(b, -1, q) * u) % q for u in range(q)] for b in us]))
            self.circ.append(torch.tensor([[(r - u) % q for u in range(q)] for r in range(q)]))

    @staticmethod
    def soft2(x, dim=-1):
        return torch.softmax(x * LN2, dim=dim)

    def heads(self, read):
        return read @ self.W.T + self.c

    def closed(self, reg, h):
        """Each figure's closed density per ring, [n, q]."""
        out = []
        for ri, q in enumerate(RINGS):
            beta = self.soft2(h[:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])])  # [n, nb]
            K = self.soft2(self.kern[:, self.kat[ri]:self.kat[ri] + q])  # [A, q]
            P = torch.zeros(reg.n, q)
            P[:, 0] = 1.0
            for t in range(reg.lmax):
                act = reg.active[t]
                Pa = P[act]
                M = (Pa[:, self.inv[ri]] * beta[act][:, :, None]).sum(1)  # [m, q]
                Kc = K[reg.cls[act, t]][:, self.circ[ri]]  # [m, q(r), q(u)]
                P = P.index_put((act,), torch.einsum("nu,nru->nr", M, Kc))
            out.append(P)
        return out

    def predicted(self, reg, h, closed, idx):
        """Q per ring for the figures idx, [len(idx), q]; and the gate's logit there."""
        hi = h[idx]
        alpha = self.soft2(hi[:, ADDR_AT:ADDR_AT + STORES])
        beta2 = self.soft2(hi[:, ADDR_AT + STORES:ADDR_AT + 2 * STORES])
        gamma = self.soft2(hi[:, ADDR_AT + 2 * STORES:ADDR_AT + 3 * STORES])
        st = reg.stores[idx]
        sc = reg.store_cls[idx]
        pi = self.soft2(self.ops[sc.clamp(min=0)])  # [m, S, SLOTS]
        pi = torch.where((sc >= 0)[:, :, None], pi, torch.full_like(pi, 1.0 / SLOTS))
        w = (gamma[:, :, None] * pi).sum(1)  # [m, SLOTS]
        Qs = []
        for ri, q in enumerate(RINGS):
            S = closed[ri][st.clamp(min=0)]  # [m, S, q]
            S = torch.where((st >= 0)[:, :, None], S, torch.full_like(S, 1.0 / q))
            Am = (alpha[:, :, None] * S).sum(1)
            Bm = (beta2[:, :, None] * S).sum(1)
            AB = (Am[:, :, None] * Bm[:, None, :]).reshape(len(idx), q * q)
            T = self.soft2(self.tables[ri])  # [SLOTS, q, q, q]
            Qo = torch.einsum("nk,okr->nor", AB, T.reshape(SLOTS, q * q, q))
            Qs.append((w[:, :, None] * Qo).sum(1))
        return Qs, hi[:, GATE], (alpha, beta2, gamma, w)


def nce(model, reg, h, closed, idx):
    """The closure's contrast for the compared figures idx against each other, in bits a figure (the gain over no ring)."""
    Qs, gl, _ = model.predicted(reg, h, closed, idx)
    logr = 0.0
    for ri, q in enumerate(RINGS):
        P = closed[ri][idx]
        logr = logr + torch.log((q * Qs[ri] @ P.T).clamp(min=1e-300))  # [m(f), m(f')] natural log
    lg = torch.nn.functional.logsigmoid(gl * LN2)[:, None]
    l1g = torch.nn.functional.logsigmoid(-gl * LN2)[:, None]
    score = torch.logaddexp(l1g + torch.zeros_like(logr), lg + logr)
    pos = score.diagonal()
    gain = pos - (torch.logsumexp(score, dim=1) - math.log(len(idx)))
    return gain.mean() / LN2


def main():
    args = sys.argv[1:]
    steps, seed = 600, 1
    if "--steps" in args:
        i = args.index("--steps"); steps = int(args[i + 1]); del args[i:i + 2]
    if "--seed" in args:
        i = args.index("--seed"); seed = int(args[i + 1]); del args[i:i + 2]
    global RECORDS, TABLE_DECAY, W_DECAY
    if "--w-decay" in args:
        i = args.index("--w-decay"); W_DECAY = float(args[i + 1]); del args[i:i + 2]
    if "--records" in args:
        args.remove("--records"); RECORDS = True
    if "--table-decay" in args:
        i = args.index("--table-decay"); TABLE_DECAY = float(args[i + 1]); del args[i:i + 2]
    if "--threads" in args:
        i = args.index("--threads"); torch.set_num_threads(int(args[i + 1])); del args[i:i + 2]
    out, paths = args[0], args[1:]
    groups = collections.defaultdict(list)
    for p in paths:
        name = "binary" if "binary" in p else ("prose" if "prose" in p else "worked")
        groups[name].append(p)
    regions = {}
    for name, ps in groups.items():
        figs = load(ps)
        rows = sorted({f[0] for f in figs})
        half = {r: i % 2 for i, r in enumerate(rows)}
        regions[name] = (Region(name, figs, {r for r in rows if half[r] == 0}), Region(name, figs, {r for r in rows if half[r] == 1}))
        print(f"{name}: fit {regions[name][0].n} figures ({len(regions[name][0].compared)} compared), read {regions[name][1].n}", flush=True)
    model = Ring(seed)
    opt = torch.optim.Adam(model.parameters(), lr=0.05)
    gen = torch.Generator().manual_seed(seed)
    batch = 512
    t0 = time.time()
    for step in range(steps + 1):
        opt.zero_grad()
        total = 0.0
        logs = []
        for name, (fit, _) in regions.items():
            h = model.heads(fit.read)
            closed = model.closed(fit, h)
            pool = fit.records if (RECORDS and len(fit.records) > 0) else fit.compared
            perm = pool[torch.randperm(len(pool), generator=gen)[:batch]]
            g = nce(model, fit, h, closed, perm)
            total = total - g
            logs.append(f"{name} {g.item():.3f}")
        reg_l2 = W_DECAY * (model.W ** 2).sum() + TABLE_DECAY * sum((t ** 2).sum() for t in model.tables)
        (total + reg_l2).backward()
        opt.step()
        if step % 50 == 0:
            with torch.no_grad():
                held = []
                for name, (_, rd) in regions.items():
                    h = model.heads(rd.read)
                    closed = model.closed(rd, h)
                    pool = rd.records if (RECORDS and len(rd.records) > 0) else rd.compared
                    idx = pool[:1024]
                    held.append(f"{name} {nce(model, rd, h, closed, idx).item():.3f}")
            print(f"step {step} ({time.time() - t0:.0f} s): fit " + ", ".join(logs) + " | held " + ", ".join(held) + " (bits a compared figure)", flush=True)
            torch.save(model.state_dict(), out)
    torch.save(model.state_dict(), out)


if __name__ == "__main__":
    main()
