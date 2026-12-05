#!/usr/bin/env python3
"""The delay rings' locks read against the square-root floor, with no threshold by number (a ruler; the lead, December 5; the review
of PR 1480 section 7, item 3). For each kind and each ring length n: A_n, the places whose unit equals the unit n behind, against the
count independent phases give, W p0 with p0 = sum_c f(c)^2 over the kind's own octet shares. The ring's lock is
(A_n - W p0)^2 / (W p0 (1 - p0)): about 1 for a ring the stream does not close on, up to about W (1 - p0) / p0 for one it always
closes on. Printed: the lock of the strongest ring as a share of that ceiling, and the lengths that lock most.
usage: lock_floor.py STORE [octets a kind]"""
import sys
import numpy as np
st = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 40000; D = 512
for k in ["books", "web", "science", "theory", "logic", "code", "wikidata", "dialogue", "raster", "wave"]:
    try:
        b = np.frombuffer(open(f"{st}/HELD_{k}.bin", "rb").read(N), dtype=np.uint8)
    except OSError:
        continue
    f = np.bincount(b, minlength=256) / len(b); p0 = float((f * f).sum())
    locks = []
    for n in range(1, D + 1):
        W = len(b) - n
        A = int((b[n:] == b[:-n]).sum())
        locks.append(((A - W * p0) ** 2 / (W * p0 * (1 - p0)), n, A / W))
    locks.sort(reverse=True)
    W = len(b); ceiling = W * (1 - p0) / p0
    top = ", ".join(f"{n}:{share:.2f}" for _, n, share in locks[:6])
    print(f"{k:9} chance {p0:.3f}  strongest lock {locks[0][0] / ceiling:.4f} of the ceiling  rings by lock (length:share agreeing): {top}")
