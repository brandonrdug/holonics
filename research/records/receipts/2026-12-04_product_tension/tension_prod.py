#!/usr/bin/env python3
"""Her tension at a product's answer (a ruler, floats; the lead, December 4): on a `read-strand-tension` directory written at the answer
places of `a * b = c` lines (answers.py's `at=` table), by tick, over the one-digit facts and over every line, records split in halves by a
hash of their label (fitted on one, read on the other):
  power         the covector's mean power a row;
  chart         the share a linear map of her pair chart r̂′ (with a one) removes (what her present faces could bridge, first order);
  then on the remainder the chart leaves (fitted on the fit half):
  pair, digit   the share one-hots of the operand pair (a, b) with the digit's place in c, and of the written digit, remove (ceilings:
                every function of the fact; the digit the face is compared with);
  J=…           the share J located triads remove (legs α = a·r̄, β = b·r̄ located on the fit half's remainder, products read on the other);
  pca r=…       the share of the held half's remainder that the fit half's top r directions of the remainder hold (its rank).
usage: tension_prod.py DIR TABLE"""
import os
import collections, hashlib, re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import locate, products_of, removed, MATERIAL, FACE

d, table = sys.argv[1], sys.argv[2]
dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())
dw, ticks = int(dims["lambda"]), int(dims["ticks"])
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
n = len(rows)
lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, dw).astype(np.float64) / 2.0**MATERIAL
read = np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
place = {}
for line in open(table):
    w = line.rstrip("\n").split("\t")
    text = (w[1] + w[2]).replace("\\n", "\n")
    for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
        a, b, c = int(m.group(1)), int(m.group(2)), m.group(3)
        for k, p in enumerate(range(m.start(3), m.end(3))):
            place[(w[0], p)] = (a, b, k, len(c), int(c[k]))
meta = [place[(r[0], int(r[1]))] for r in rows]
tick = np.array([int(r[2]) for r in rows])
code = np.array([int(r[5]) for r in rows]) / 2.0**20 * np.log(2.0)
a = np.array([m[0] for m in meta]); b = np.array([m[1] for m in meta]); k = np.array([m[2] for m in meta]); dig = np.array([m[4] for m in meta])
fact = (a < 10) & (b < 10)
half = np.array([hashlib.sha256(f"half:{r[0]}".encode()).digest()[0] % 2 for r in rows])
fit, test = half == 0, half == 1
onehot = lambda v, m: np.eye(m)[v]
pair = onehot(np.where(fact, a * 10 + b, 0) * 2 + np.minimum(k, 1), 200)
digit = onehot(dig, 10)
print(f"PROD_TENSION rows={n} places={n // ticks} ticks={ticks} width={dw} facts={int(fact.sum()) // ticks} fit_rows={int(fit.sum())} test_rows={int(test.sum())}")
print(f"PROD_CODE nats a digit at the last tick: facts {code[fact & (tick == ticks - 1)].mean():.4f} all {code[tick == ticks - 1].mean():.4f}")
rb = np.hstack([read, np.ones((n, 1))])
for scope, mask in (("facts", fact), ("all", np.ones(n, bool))):
    for t in range(ticks):
        sel = mask & (tick == t)
        f, h = sel & fit, sel & test
        power = (lam[h] ** 2).sum() / h.sum()
        chart = removed(read, lam, f, h)
        w = np.linalg.lstsq(rb[f], lam[f], rcond=None)[0]
        rem = lam - rb @ w
        line = f"PROD_SHARE {scope} tick={t} fit={f.sum()} test={h.sum()} power={power:.3e} chart={chart:.4f}"
        if scope == "facts":
            line += f" | on the remainder: pair={removed(pair, rem, f, h):.4f} digit={removed(digit, rem, f, h):.4f}"
        else:
            line += f" | on the remainder: digit={removed(digit, rem, f, h):.4f}"
        la, lb = locate(read[f], rem[f], 20)
        for j in (1, 2, 5, 10, 20):
            line += f" J{j}={removed(products_of(read, la[:j], lb[:j]), rem, f, h):.4f}"
        _, s, vt = np.linalg.svd(rem[f] - rem[f].mean(0), full_matrices=False)
        tot = ((rem[h] - rem[f].mean(0)) ** 2).sum()
        for r in (1, 2, 5, 10, 20, 50):
            proj = (rem[h] - rem[f].mean(0)) @ vt[:r].T
            line += f" pca{r}={(proj ** 2).sum() / tot:.3f}"
        print(line, flush=True)
