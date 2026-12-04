#!/usr/bin/env python3
"""The answers' own descent on a keyed triads' return (a ruler; the lead, December 4): from a `read-strand-tension` directory at the
product answers on a state whose triads' return is zero, the covector on the return from the answers of one half of the records,
G = Σ λ ⊗ c^T (D × 2J, the triads' legs and key read off the state, c^T zero where Re γ ≤ 0), and states whose return is ∓r G/rms(G) for
each r, written beside BASE for a reading of her code at the answers (held half) and at every other place.
usage: descent.py ANSWERS_DIR BASE BEFORE_FOUNDING FOUNDED J OUT_PREFIX R..."""
import hashlib, sys
import numpy as np
d, base, before, founded, J, out = sys.argv[1:7]
J = int(J)
radii = [float(r) for r in sys.argv[7:]]
theta_of = lambda p: np.array(open(p).read().split("\n", 3)[2].split(), dtype=np.int64)
lines = open(base).read().split("\n", 3)
theta = np.array(lines[2].split(), dtype=np.int64)
lo = np.nonzero(theta_of(before) != theta_of(founded))[0][0]  # the triads' charts begin where the founding first wrote
rows = [l.split("\t") for l in open(f"{d}/rows.tsv")]
n, D = len(rows), int(dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())["lambda"])
lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, D).astype(np.float64) / 2**24
read = np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, D).astype(np.float64) / 2**16
chart = theta[lo:lo + 6 * J * D].reshape(6 * J, D).astype(np.float64) / 2**24
bias = theta[lo + 6 * J * D: lo + 6 * J * D + 6 * J].astype(np.float64) / 2**16
abg = read @ chart.T + bias
ar, ai, br, bi, gr, gi = (abg[:, q * J:(q + 1) * J] for q in range(6))
pr, pi = ar * br - ai * bi, ar * bi + ai * br
key = gr > 0
ct = np.hstack([np.where(key, pr * gr - pi * gi, 0), np.where(key, pr * gi + pi * gr, 0)])
fit = np.array([hashlib.sha256(f"half:{r[0]}".encode()).digest()[0] % 2 for r in rows]) == 0
G = lam[fit].T @ ct[fit]
u = G / np.sqrt((G ** 2).mean())
wt = lo + 6 * J * D + 6 * J
print(f"DESCENT rows={n} key_open_at_answers={key.mean():.3f} |G|={np.linalg.norm(G):.3e}")
for sign, name in ((-1, "m"), (1, "p")):
    for r in radii:
        t = theta.copy()
        t[wt:wt + D * 2 * J] = np.rint(sign * r * u * 2**24).astype(np.int64).ravel()
        with open(f"{out}{name}{r}", "w") as f:
            f.write(lines[0] + "\n" + lines[1] + "\n" + " ".join(map(str, t)) + "\n" + lines[3])
