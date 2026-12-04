#!/usr/bin/env python3
"""The write-back's founding read (a ruler, floats): rows_r1e's ring with every head (stride, addresses, gate) read once per figure.

MODE=x0: the head reads x0 at the place before the figure's first place (the lead's `read-ring-parts ... before` dump, E = 0),
         for prompt and answer figures alike, as the write-back build reads it before the forward.
MODE=r:  the head reads her r-hat at the figure's opening place (the control: the same per-figure gate, on the ticks' read).
The stride and gate heads start from zero (their bias kept), so neither mode inherits a fit made on the other's read.
usage: MODE=x0 X0MAP=ringparts=x0file,... python3 heads_x0.py INIT.pt OUT.pt REGION=...   (r1e_stride.py's arguments)
"""
import os
import sys

import numpy as np
import torch

S = "/tmp/claude-0/-home-user/57e6769b-90ec-5a37-96e0-4a0d450326cf/scratchpad"
sys.path.insert(0, S + "/r1")
sys.path.insert(0, S + "/r1d")
import r1_join as J  # noqa: E402

MODE = os.environ.get("MODE", "x0")
X0 = dict(kv.split("=", 1) for kv in os.environ.get("X0MAP", "").split(",") if kv)
_rows_of = J.rows_of


def rows_of(table, ring_parts, kinds, inv):
    rows, bad = _rows_of(table, ring_parts, kinds, inv)
    if MODE != "x0":
        return rows, bad
    x0 = {}
    for line in open(X0[ring_parts]):
        w = line.rstrip("\n").split("\t")
        x0[(w[0], int(w[2]))] = np.array(w[7].split(), dtype=np.float64) / 65536.0
    out, miss = [], 0
    for lab, classes, her, reads in rows:
        r2 = dict(reads)
        for (l, f), v in x0.items():
            if l == lab:
                r2[f] = v
        out.append((lab, classes, her, r2))
    return out, bad


J.rows_of = rows_of
_init = J.Built.__init__


def built_init(self, rows):
    _init(self, rows)
    self.cread = self.read[self.cf]  # the gate reads the figure's head read, once per figure


J.Built.__init__ = built_init

if __name__ == "__main__":
    init = sys.argv[1]
    sd = torch.load(init)
    import r1_fit
    NS = r1_fit.STRIDE_AT[-1] + len(r1_fit.UNITS[-1])
    if not os.environ.get("CONTINUE"):
        sd["W"] = sd["W"].clone()
        sd["W"][:NS] = 0.0
        sd["W"][r1_fit.GATE] = 0.0
        z = init.replace(".pt", f".zero_{MODE}.pt").split("/")[-1]
        torch.save(sd, z)
        sys.argv[1] = z
    import r1e_stride
    r1e_stride.J = J
    r1e_stride.main()
