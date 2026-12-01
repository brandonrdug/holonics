#!/usr/bin/env -S python3 -I
"""Does a facet located on one part of the material press on another? A ruler on the host (the lead, December 1, on Brandon's
message of 00:58 UTC: she grows her facets where the material presses, never ones designed for her).

python3 -I tools/chart_facet_ruler.py OUT [OUT ...]

Each OUT is `athena host complete-language read-chart-tension`'s: a header (circles B, alphabet A), then four tensions of the chart's
columns at the identity chart, each `[B][2][A]`: over every row's places before HELD_FROM (`before`) and from it on (`from`), and over
the even and the odd rows whole. Read as a matrix M (2B rows: a bank circle's real and imaginary part; A columns: the symbols), a
tension's leading singular pair is a facet: which symbols and which circles press together, the symbol side and the circle side
located at once. For a located part X and a part it never saw Y, and J = 1, 2, 4, 8:

    transfer_J = < P_J(X), Y > / (|P_J(X)| |Y|)

with P_J(X) X's best rank-J part: the first-order fall of Y's code along the facet grown from X, as a share of Y's own steepest fall
(1 is Y's own direction, 0 a facet that does not press on Y, below 0 a facet that raises Y's code, as the handed chart of November 30
did on held speech). `full` is J at the whole matrix. `planted` adds one shared facet u v^T (at X's own norm) to both parts and reads
transfer_1 again: the ruler sees a shared facet when one is there (rule 11).
"""
import sys
import numpy as np


def read(path):
    head, *lines = open(path).read().split("\n")
    w = head.split()
    b, a = int(w[1]), int(w[3])
    out = {}
    for line in lines:
        if not line.strip():
            continue
        name, *vals = line.split()
        out[name] = np.array([float(v) for v in vals]).reshape(2 * b, a)
    return head, out


def rank(x, j):
    u, s, vt = np.linalg.svd(x, full_matrices=False)
    return (u[:, :j] * s[:j]) @ vt[:j]


def transfer(x, y, j):
    p = rank(x, j) if j else x
    d = np.linalg.norm(p) * np.linalg.norm(y)
    return float((p * y).sum() / d) if d else float("nan")


def main(paths):
    rng = np.random.default_rng(1)
    for path in paths:
        head, t = read(path)
        print(f"{path}: {head}")
        for x, y in (("before", "from"), ("evens", "odds"), ("odds", "evens")):
            if x not in t or y not in t:
                continue
            row = " ".join(f"J{j} {transfer(t[x], t[y], j):+.3f}" for j in (1, 2, 4, 8))
            u = rng.standard_normal((t[x].shape[0], 1))
            v = rng.standard_normal((1, t[x].shape[1]))
            plant = u @ v * (np.linalg.norm(t[x]) / np.linalg.norm(u @ v))
            planted = transfer(t[x] + plant, t[y] + plant, 1)
            s = np.linalg.svd(t[x], compute_uv=False)
            share = s[:4] ** 2 / (s**2).sum()
            print(f"  {x:>6} -> {y:<6} {row}  full {transfer(t[x], t[y], 0):+.3f}  planted {planted:+.3f}  "
                  f"{x}'s power in its first 4 facets {' '.join(f'{v:.2f}' for v in share)}")


if __name__ == "__main__":
    main(sys.argv[1:])
