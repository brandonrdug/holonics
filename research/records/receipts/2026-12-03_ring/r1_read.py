#!/usr/bin/env python3
"""What a stage-1 ring holds: its digit pivots, the stride each region reads, the tables in the pivots' chart, the addresses, and the
closure term at each place of a compared figure by its distance from the figure's close.

usage: r1_read.py MODEL.pt PARTS...
"""
import collections
import math
import sys

import numpy as np
import torch

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, UNITS, STRIDE_AT, ADDR_AT, STORES, SLOTS, GATE, LN2, Ring, Region, load  # noqa: E402

DIG = list(range(20, 30))  # '0'..'9'
OPS = {"*": 14, "+": 15, "-": 17, "=": 33}


def main():
    model = Ring(1)
    model.load_state_dict(torch.load(sys.argv[1]))
    groups = collections.defaultdict(list)
    for p in sys.argv[2:]:
        groups["binary" if "binary" in p else ("prose" if "prose" in p else "worked")].append(p)
    with torch.no_grad():
        print("1. the digits' pivots per ring (mode, its mass), and the unit u and shift s that read them as u*d + s")
        for ri, q in enumerate(RINGS):
            K = Ring.soft2(model.kern[:, model.kat[ri]:model.kat[ri] + q])
            modes = [int(K[c].argmax()) for c in DIG]
            mass = [float(K[c].max()) for c in DIG]
            best = max(((sum(1 for d in range(10) if modes[d] == (u * d + s) % q), u, s) for u in range(1, q) for s in range(q)))
            print(f"  ring {q:2d}: modes {modes} masses {' '.join(f'{m:.2f}' for m in mass)} | u*d+s with u={best[1]} s={best[2]}: {best[0]}/10")
        for name, ps in groups.items():
            reg = Region(name, load(ps))
            h = model.heads(reg.read)
            closed = model.closed(reg, h)
            idx = reg.compared
            Qs, gl, (alpha, beta2, gamma, w) = model.predicted(reg, h, closed, idx)
            print(f"\n== {name}: {reg.n} figures, {len(idx)} compared")
            # 2. the stride each region reads, on its compared figures and on all
            for ri, q in enumerate(RINGS):
                beta = Ring.soft2(h[:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])]).mean(0)
                top = int(beta.argmax())
                print(f"  stride ring {q:2d}: mode b={UNITS[ri][top]} ({float(beta[top]):.2f}); 10%q={10 % q}, 2%q={2 % q}")
            # 3. the addresses on records' answers (the figure after '='), and the gate
            figs = reg.figs
            rec = [k for k, i in enumerate(idx.tolist()) if figs[i][6][0] >= 0 and reg.store_cls[i, 0] == OPS["="]]
            oth = [k for k in range(len(idx)) if k not in set(rec)]
            for nm, sel in (("records' answers", rec), ("other compared", oth)):
                if not sel:
                    continue
                s = torch.tensor(sel)
                g = torch.sigmoid(gl[s] * LN2)
                print(f"  {nm} ({len(sel)}): alpha {np.round(alpha[s].mean(0).numpy(), 2)} beta' {np.round(beta2[s].mean(0).numpy(), 2)} "
                      f"gamma {np.round(gamma[s].mean(0).numpy(), 2)} slots {np.round(w[s].mean(0).numpy(), 2)} gate {float(g.mean()):.2f}")
            # 4. the closure term by distance from the close: log2 prod_q q<P_prefix, Q> for each prefix of a compared figure
            K = [Ring.soft2(model.kern[:, model.kat[ri]:model.kat[ri] + q]) for ri, q in enumerate(RINGS)]
            beta = [Ring.soft2(h[:, STRIDE_AT[ri]:STRIDE_AT[ri] + len(UNITS[ri])]) for ri in range(len(RINGS))]
            byd = collections.defaultdict(list)
            for k in (rec if rec else range(len(idx))):
                i = int(idx[k])
                cls = figs[i][5]
                P = [torch.zeros(q) for q in RINGS]
                for ri in range(len(RINGS)):
                    P[ri][0] = 1.0
                for t, c in enumerate(cls):
                    L = 0.0
                    for ri, q in enumerate(RINGS):
                        M = (P[ri][model.inv[ri]] * beta[ri][i][:, None]).sum(0)
                        P[ri] = M[model.circ[ri]] @ torch.ones(1) if False else torch.einsum("u,ru->r", M, K[ri][c][model.circ[ri]])
                        L += math.log2(max(float(q * (P[ri] @ Qs[ri][k])), 1e-300))
                    byd[len(cls) - 1 - t].append(L)
                L = sum(math.log2(max(float(q * (P[ri] @ Qs[ri][k])), 1e-300)) for ri, q in enumerate(RINGS))
                byd["close"].append(L)
            print("  the closure term log2 prod_q q<P,Q> by places before the close (records' answers): mean, share above zero, places")
            for d in ["close"] + sorted(k for k in byd if k != "close")[:6]:
                v = np.array(byd[d])
                print(f"    {str(d):>5s}: {v.mean():8.2f}  {np.mean(v > 0):.2f}  {len(v)}")


if __name__ == "__main__":
    main()
