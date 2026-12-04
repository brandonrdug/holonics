#!/usr/bin/env python3
"""R1's kernels: the covector that reaches the digit kernels on the founded state, and where it points (a ruler, floats).

usage: r1_cov.py MODEL.pt REGION=CODEC:TABLE:RING_PARTS:KIND_PARTS[,...] ...

For each softness lam in LAMS (the digit rows' logits times lam; lam = 1 is the founding), the joined code is read on each region's
held half, and its covector on the digit kernels is taken on the fitted half (bits of code a bit of logit). Per ring: the covector's
size on the digit rows against the other rows, and the directional derivative, along the descent, of two agreements: the mass at
each digit's present pivot, and the mass at the radix's pivots u*d mod q (u the unit nearest the present kernels).
"""
import os
import sys

import numpy as np
import torch

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, LN2, Ring  # noqa: E402
import r1_join as J  # noqa: E402

DIG = list(range(20, 30))
LAMS = [float(v) for v in os.environ.get("LAMS", "1,0.6,0.4,0.25").split(",")]


def agreements(kern):
    out = []
    for ri, q in enumerate(RINGS):
        k = kern[DIG, J_KAT[ri]:J_KAT[ri] + q]
        lp = torch.log_softmax(k * LN2, 1) / LN2
        piv = k.argmax(1)
        cur = lp[torch.arange(10), piv].sum()
        best = None
        for u in range(1, q):
            if np.gcd(u, q) != 1:
                continue
            tgt = torch.tensor([(u * d) % q for d in range(10)])
            r = lp[torch.arange(10), tgt].sum()
            if best is None or r > best[0]:
                best = (r, u)
        u = best[1]
        tgt = torch.tensor([(u * d) % q for d in range(10)])
        rad = lp[torch.arange(10), tgt].sum()
        agree = int((piv == tgt).sum())
        out.append((cur, rad, u, agree))
    return out


def main():
    global J_KAT
    torch.set_num_threads(4)
    path = sys.argv[1]
    regions = {}
    for spec in sys.argv[2:]:
        name, rest = spec.split("=", 1)
        codec, table, rp, kinds = rest.split(":")
        inv = J.codec_inverse(codec)
        rows, bad = J.rows_of(table, rp, kinds.split(","), inv)
        regions[name] = [J.Built([r for i, r in enumerate(rows) if i % 2 == h]) for h in (0, 1)]
    base = torch.load(path)
    for lam in LAMS:
        model = Ring(1)
        model.load_state_dict(base)
        with torch.no_grad():
            model.kern[DIG] *= lam
        J_KAT = model.kat
        line = [f"lam {lam:.2f}:"]
        with torch.no_grad():
            for name, (fb, hb) in regions.items():
                code, her, g, _ = J.joined(model, hb)
                m = torch.tensor(hb.tags == "answer: last")
                e = torch.tensor(hb.tags == "answer: earlier")
                line.append(f"{name} held {her.sum():.1f}->{code.sum():.1f} bits (answers' last {her[m].sum():.1f}->{code[m].sum():.1f}, earlier {her[e].sum():.1f}->{code[e].sum():.1f})")
        print(" ".join(line), flush=True)
        model.zero_grad()
        tot = 0.0
        for name, (fb, hb) in regions.items():
            code, her, g, _ = J.joined(model, fb)
            tot = tot + code.sum()
        tot.backward()
        gk = model.kern.grad.detach()
        kern = model.kern.detach().clone()
        others = [c for c in range(gk.shape[0]) if c not in DIG and gk[c].abs().sum() > 0]
        for ri, q in enumerate(RINGS):
            sl = slice(model.kat[ri], model.kat[ri] + q)
            gd = gk[DIG, sl]
            go = gk[others, sl]
            # one bit of descent along the covector's direction on the digit rows of this ring
            step = torch.zeros_like(kern)
            nrm = gd.norm()
            step[DIG, sl] = -gd / max(float(nrm), 1e-300)
            eps = 1e-3
            a0 = agreements(kern)[ri]
            a1 = agreements(kern + eps * step)[ri]
            dcur = float(a1[0] - a0[0]) / eps
            drad = float(a1[1] - a0[1]) / eps
            print(f"  ring {q:2d}: covector digits {float(nrm):.3g} ({float(gd.abs().mean()):.3g} an entry), other symbols {float(go.abs().mean()) if len(others) else 0:.3g} an entry; "
                  f"mass at pivots {float(a0[0]):.2f} bits (d/dstep {dcur:+.3f}), at radix u={a0[2]} {float(a0[1]):.2f} bits (d/dstep {drad:+.3f}); pivots on the radix {a0[3]}/10",
                  flush=True)


if __name__ == "__main__":
    main()
