#!/usr/bin/env python3
"""R1's founding rows from the loop-closure search, and their line for `found-ring`.

usage: r1_found.py build BOMBE.npy OUT.pt REGION=RING_PARTS[,...] ...   the rows as a model (the gate shut at -16 bits)
       r1_found.py line MODEL.pt OUT.txt                                the line: head, kernels, operators, tables, slopes, biases

The pivots, strides and addresses are the search's. A digit's kernel is sharp at its pivot (SHARP bits over the other residues); every
other symbol's is flat. Each operator class the records use takes a slot of its own, sharp. A table's row is the records' own count of
the answer's residue at that cell, `log2 (n_r + 1/2)` centered, flat where the records never reach it. The stride is read over her read
at a figure's first place by a softmax fitted to each region's numerals (a ruler's least squares of log-odds, decayed); the addresses
are their biases alone.
"""
import collections
import math
import sys

import numpy as np
import torch

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import RINGS, UNITS, STRIDE_AT, ADDR_AT, STORES, SLOTS, GATE, LN2, A, D, NHEADS, Ring, load  # noqa: E402
from r1_bombe import records, fold, DIGITS  # noqa: E402

SHARP = 10.0


def build(bombe, out, specs):
    result, names, _ = np.load(bombe, allow_pickle=True)
    model = Ring(1)
    with torch.no_grad():
        for p in model.parameters():
            p.zero_()
        regions = []
        for spec in specs:
            name, paths = spec.split("=", 1)
            figs = load(paths.split(","))
            regions.append((name, figs, records(figs)))
        # the addresses: the rings' majority
        votes = collections.Counter(tuple(result[q][2]) for q in RINGS)
        a, b2, g = votes.most_common(1)[0][0]
        for which, s in ((0, a), (1, b2), (2, g)):
            model.c[ADDR_AT + which * STORES + s] = SHARP
        # the operator classes, a slot each by their count
        opc = collections.Counter(r[2][g][-1] for _, _, recs in regions for r in recs)
        slot = {c: i for i, (c, _) in enumerate(opc.most_common(SLOTS))}
        for c, i in slot.items():
            model.ops[c, i] = SHARP
        for ri, q in enumerate(RINGS):
            piv, strides, _ = result[q]
            for c in DIGITS:
                model.kern[c, model.kat[ri] + piv[c]] = SHARP
            counts = np.zeros((SLOTS, q, q, q))
            for (name, figs, recs) in regions:
                bi = names.tolist().index(name) if hasattr(names, "tolist") else list(names).index(name)
                b = strides[bi]
                for lab, ans, st in recs:
                    o = st[g][-1]
                    if o not in slot:
                        continue
                    x = fold([st[a]], piv, b, q)[0]
                    y = fold([st[b2]], piv, b, q)[0]
                    r = fold([ans], piv, b, q)[0]
                    counts[slot[o], x, y, r] += 1
            seen = counts.sum(-1, keepdims=True) > 0
            lg = np.log2(counts + 0.5)
            lg = lg - lg.mean(-1, keepdims=True)
            model.tables[ri].copy_(torch.tensor(np.where(seen, lg, 0.0)))
            print(f"ring {q}: {int(seen.sum())} of {SLOTS * q * q} cells reached", flush=True)
        # the gate shut
        model.c[GATE] = -16.0
    # the stride over her read: each region's numerals, a softmax per ring fitted by descent (decayed)
    reads, targets = [], []
    for (name, figs, recs) in regions:
        bi = list(names).index(name)
        for f in figs:
            if all(c in DIGITS for c in f[5]):
                reads.append(f[7])
                targets.append(bi)
    X = torch.tensor(np.stack(reads))
    y = torch.tensor(targets)
    for ri, q in enumerate(RINGS):
        us = UNITS[ri]
        tgt = torch.tensor([us.index(result[q][1][t]) for t in y.tolist()])
        W = torch.zeros(len(us), D, requires_grad=True)
        c = torch.zeros(len(us), requires_grad=True)
        opt = torch.optim.Adam([W, c], lr=0.05)
        for _ in range(300):
            opt.zero_grad()
            logit = (X @ W.T + c) * LN2
            loss = torch.nn.functional.cross_entropy(logit, tgt) + 1e-3 * (W ** 2).sum()
            loss.backward()
            opt.step()
        with torch.no_grad():
            acc = ((X @ W.T + c).argmax(1) == tgt).double().mean()
            mass = torch.softmax((X @ W.T + c) * LN2, 1).gather(1, tgt[:, None]).mean()
            model.W[STRIDE_AT[ri]:STRIDE_AT[ri] + len(us)] = W
            model.c[STRIDE_AT[ri]:STRIDE_AT[ri] + len(us)] = c
        print(f"ring {q}: stride read right on {float(acc):.3f} of {len(y)} numerals (mass {float(mass):.3f})", flush=True)
    torch.save(model.state_dict(), out)


def line(model_path, out):
    model = Ring(1)
    model.load_state_dict(torch.load(model_path))
    with torch.no_grad():
        kern = np.rint(model.kern.numpy() * 65536).astype(np.int64)
        ops = np.rint(model.ops.numpy() * 65536).astype(np.int64)
        tables = np.concatenate([np.rint(t.numpy() * 65536).astype(np.int64).reshape(-1) for t in model.tables])
        slopes = np.rint(model.W.numpy() * 2 ** 24).astype(np.int64)
        biases = np.rint(model.c.numpy() * 65536).astype(np.int64)
    for v in (kern, ops, tables, slopes, biases):
        assert np.abs(v).max() < 2 ** 31
    with open(out, "w") as fh:
        fh.write(f"ring {A} {D} mark 1 ground 4\n")
        for v in (kern.reshape(-1), ops.reshape(-1), tables, slopes.reshape(-1), biases):
            fh.write(" ".join(str(int(t)) for t in v) + "\n")
    print(f"{out}: kernels {kern.size}, operators {ops.size}, tables {tables.size}, slopes {slopes.size}, biases {biases.size}")


if __name__ == "__main__":
    if sys.argv[1] == "build":
        build(sys.argv[2], sys.argv[3], sys.argv[4:])
    else:
        line(sys.argv[2], sys.argv[3])
