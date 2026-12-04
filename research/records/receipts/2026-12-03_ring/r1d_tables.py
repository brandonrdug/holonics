#!/usr/bin/env python3
"""The ring's tables against its own moves (a ruler): for each ring and operator slot, the cells whose row peaks over one half, and the
cells whose argmax agrees with the turn x+y, the reverse x-y and the scaling x y u^-1 (u read from the digit kernels).
usage: r1d_tables.py STATE.pt CODEC"""
import sys, torch
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, Ring, SLOTS
torch.set_default_dtype(torch.float64)
m = Ring(1); m.load_state_dict({k: v for k, v in torch.load(sys.argv[1]).items() if not k.startswith(("w1", "c1"))})
perm = [int(t) for t in open(sys.argv[2]).read().split("\n")[1].split()]
opsoft = Ring.soft2(m.ops).detach()
for c, ch in ((33, None),):
    pass
for cls in range(len(perm)):
    ch = chr(perm[cls]) if perm[cls] < 256 else "?"
    if ch in "+-*/=":
        print("operator", repr(ch), "class", cls, "slot weights", [round(float(v), 2) for v in opsoft[cls]])
for ri, q in enumerate(RINGS):
    K = Ring.soft2(m.kern[:, m.kat[ri]:m.kat[ri] + q])
    piv = [int(K[20 + d].argmax()) for d in range(10)]
    u = piv[1]
    print(f"ring {q}: pivots {piv} (unit {u}), kernel peak {float(K[20:30].max(1).values.mean()):.3f}")
    T = Ring.soft2(m.tables[ri])  # [SLOTS, q, q, q]
    for o in range(SLOTS):
        am = T[o].argmax(-1)
        pk = T[o].max(-1).values
        uinv = pow(u, -1, q) if u else 0
        agree = {"+": 0, "-": 0, "*": 0}
        for x in range(q):
            for y in range(q):
                r = int(am[x, y])
                agree["+"] += r == (x + y) % q
                agree["-"] += r == (x - y) % q
                agree["*"] += r == (x * y * uinv) % q
        sharp = (pk > 0.5).sum().item()
        print(f"   slot {o}: cells with a peak over 0.5: {sharp}/{q*q}; argmax agrees with +:{agree['+']} -:{agree['-']} *:{agree['*']} of {q*q}")
