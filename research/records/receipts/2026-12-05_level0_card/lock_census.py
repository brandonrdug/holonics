#!/usr/bin/env python3
"""The lock census of level 0's delay rings by kind (a ruler; the lead, December 5). The rings' charges are a function of the stream
alone (THE_LEVEL, the delay rings), so this reads them off each slice's held octets: at each place the locked ring (most charge,
nearest on a tie), and how the places with charge 8 or more spread over its length. usage: lock_census.py STORE [octets a slice]"""
import sys, collections
st = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 200_000; D = 512
for k in ["books", "web", "science", "theory", "logic", "code", "wikidata", "dialogue", "raster", "wave"]:
    try:
        b = open(f"{st}/HELD_{k}.bin", "rb").read(N)
    except OSError:
        continue
    charge = [0] * (D + 1); locks = collections.Counter(); held = 0; deep = 0
    for t, u in enumerate(b):
        best, n = 0, 0
        for L in range(1, D + 1):
            if charge[L] > best: best, n = charge[L], L
        if best >= 1: held += 1
        if best >= 8: deep += 1; locks[n] += 1
        for L in range(1, D + 1):
            charge[L] = min(charge[L] + 1, 255) if L <= t and b[t - L] == u else 0
    top = ", ".join(f"{n}:{c}" for n, c in locks.most_common(6))
    print(f"{k:9} places {len(b):7d}  locked {held/len(b):.3f}  charge 8+ {deep/len(b):.3f}  lengths at charge 8+: {top}")
