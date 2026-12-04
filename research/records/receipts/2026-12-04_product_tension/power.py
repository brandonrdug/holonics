#!/usr/bin/env python3
"""The tension left at the answers (a ruler; the lead, December 4): on `read-strand-tension` directories, the covector's mean power a row by
tick and the mean code in nats at the last tick, over every row. usage: power.py DIR..."""
import sys
import numpy as np
for d in sys.argv[1:]:
    dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())
    dw, ticks = int(dims["lambda"]), int(dims["ticks"])
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
    lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(len(rows), dw).astype(np.float64) / 2.0**24
    tick = np.array([int(r[2]) for r in rows]); code = np.array([int(r[5]) for r in rows]) / 2.0**20 * np.log(2.0)
    print(f"POWER {d.rstrip('/').split('/')[-1]} " + " ".join(f"t{t}={(lam[tick == t] ** 2).sum() / (tick == t).sum():.3e}" for t in range(ticks)) + f" code_nats={code[tick == ticks - 1].mean():.4f}")
