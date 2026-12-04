#!/usr/bin/env python3
"""The ring's tables from its own moves (the menu's maps): slot '+' the turn x+y, slot '-' its reverse x-y, slot '*' the scaling
x*y*u^-1 (u the ring's unit, read from the founded digit kernels), each at SHARP bits over the other residues; slot 3 uniform.
usage: moves.py IN.pt OUT.pt SHARP"""
import sys, torch
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, Ring, SLOTS
torch.set_default_dtype(torch.float64)
m = Ring(1); m.load_state_dict(torch.load(sys.argv[1]))
sharp = float(sys.argv[3])
import os
REV = bool(os.environ.get("REV"))
with torch.no_grad():
    for ri, q in enumerate(RINGS):
        K = Ring.soft2(m.kern[:, m.kat[ri]:m.kat[ri] + q])
        u = int(K[21].argmax())
        ui = pow(u, -1, q)
        t = torch.zeros(SLOTS, q, q, q)
        for x in range(q):
            for y in range(q):
                t[0, x, y, (x + y) % q] = sharp
                t[1, x, y, ((y - x) if REV else (x - y)) % q] = sharp
                t[2, x, y, (x * y * ui) % q] = sharp
        m.tables[ri].copy_(t)
torch.save(m.state_dict(), sys.argv[2])
print("tables from the moves, sharpness", sharp)
