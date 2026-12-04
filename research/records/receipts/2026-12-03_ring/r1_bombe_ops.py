#!/usr/bin/env python3
"""The Bombe with the ring's own moves for the closure (a ruler on the host): does loop closure over the records locate the radix
when the operator is one of the ring's moves (a turn by the other operand, its reverse, a scaling) instead of a free table?

usage: r1_bombe_ops.py REGION=RING_PARTS[,...] ...   (env RINGS_ONLY, STARTS)

On each ring q the search locates each digit symbol's pivot, each region's stride and the three addresses by coordinate ascent from
random starts; each operator class takes the move that closes most of its fitted records (located, never named). The score is the
share of records whose answer closes less the share of its one-symbol near misses that close (a map that collapses
the residues closes both and scores nothing), regions alike. Read beside it: the radix handed in (pivot d, stride 10 or 2), the planted instance.
"""
import collections
import math
import os
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import load, RINGS  # noqa: E402
from r1_bombe import records, DIGITS  # noqa: E402

MOVES = ("x+y", "x-y", "y-x", "x*y")


def pad(seqs):
    L = max(len(s) for s in seqs)
    a = np.full((len(seqs), L), -1, dtype=np.int64)
    for i, s in enumerate(seqs):
        a[i, :len(s)] = s
    return a


class P:
    def __init__(self, regions):
        self.reg = []
        for name, recs in regions:
            rows = sorted({r[0] for r in recs})
            half = {r: i % 2 for i, r in enumerate(rows)}
            for h in (0, 1):
                rr = [r for r in recs if half[r[0]] == h]
                arrs = [pad([r[1] for r in rr])] + [pad([r[2][k] for r in rr]) for k in range(4)]
                lastc = np.array([[r[2][k][-1] for k in range(4)] for r in rr])
                used = sorted({c for r in recs for c in r[1]})
                alts, own = [], []
                for i, r in enumerate(rr):
                    for k in range(len(r[1])):
                        for c in used:
                            if c != r[1][k]:
                                alts.append(r[1][:k] + [c] + r[1][k + 1:])
                                own.append(i)
                arrs.append(pad(alts))
                self.reg.append((name, h, arrs, lastc, np.array(own)))
        self.names = [n for n, _ in regions]

    @staticmethod
    def fold(arr, pv, b, q):
        x = np.zeros(arr.shape[0], dtype=np.int64)
        for t in range(arr.shape[1]):
            c = arr[:, t]
            m = c >= 0
            x[m] = (b * x[m] + pv[c[m]]) % q
        return x

    def closes(self, piv, strides, addr, q, h, assign=None):
        a, b2, g = addr
        pv = np.zeros(257, dtype=np.int64)
        for c, v in piv.items():
            pv[c] = v
        per = {}
        cls_counts = collections.defaultdict(lambda: np.zeros(len(MOVES)))
        rows = []
        for (name, hh, arrs, lastc, own) in self.reg:
            if hh != h:
                continue
            b = strides[self.names.index(name)]
            r = self.fold(arrs[0], pv, b, q)
            x = self.fold(arrs[1 + a], pv, b, q)
            y = self.fold(arrs[1 + b2], pv, b, q)
            ra = self.fold(arrs[5], pv, b, q)
            pred = np.stack([(x + y) % q, (x - y) % q, (y - x) % q, (x * y) % q], 1)
            hit = (pred == r[:, None]).astype(float)
            ahit = (pred[own] == ra[:, None]).astype(float)
            n_alt = np.bincount(own, minlength=len(r)).astype(float)
            amean = np.stack([np.bincount(own, weights=ahit[:, m], minlength=len(r)) for m in range(len(MOVES))], 1) / np.maximum(n_alt, 1)[:, None]
            ok = hit - amean  # the answer closes, its near misses do not: the contrast
            oc = lastc[:, g]
            rows.append((name, ok, oc))
            for o in np.unique(oc):
                cls_counts[int(o)] += ok[oc == o].sum(0)
        if assign is None:
            assign = {o: int(np.argmax(v)) for o, v in cls_counts.items()}
        for name, ok, oc in rows:
            mv = np.array([assign.get(int(o), 0) for o in oc])
            per[name] = float(ok[np.arange(len(oc)), mv].mean())
        return sum(per.values()) / len(per), per, assign


def units(q):
    return [b for b in range(1, q) if math.gcd(b, q) == 1]


def search(pb, q, rng, sweeps=10, fixed=None):
    us = units(q)
    piv = {c: int(rng.integers(q)) for c in DIGITS}
    strides = [int(rng.choice(us)) for _ in pb.names]
    if fixed is not None:
        strides[0] = fixed
    addr = tuple(int(v) for v in rng.integers(4, size=3))
    best = pb.closes(piv, strides, addr, q, 0)[0]
    for _ in range(sweeps):
        moved = False
        for c in DIGITS:
            for v in range(q):
                if v == piv[c]:
                    continue
                old = piv[c]
                piv[c] = v
                s = pb.closes(piv, strides, addr, q, 0)[0]
                if s > best + 1e-12:
                    best, moved = s, True
                else:
                    piv[c] = old
        for i, c in enumerate(DIGITS):
            for c2 in DIGITS[i + 1:]:
                piv[c], piv[c2] = piv[c2], piv[c]
                s = pb.closes(piv, strides, addr, q, 0)[0]
                if s > best + 1e-12:
                    best, moved = s, True
                else:
                    piv[c], piv[c2] = piv[c2], piv[c]
        for ri in range(len(pb.names)):
            if fixed is not None and ri == 0:
                continue
            for b in us:
                if b == strides[ri]:
                    continue
                old = strides[ri]
                strides[ri] = b
                s = pb.closes(piv, strides, addr, q, 0)[0]
                if s > best + 1e-12:
                    best, moved = s, True
                else:
                    strides[ri] = old
        for cand in [(a, b2, g) for a in range(4) for b2 in range(4) for g in range(4)]:
            if cand == addr:
                continue
            s = pb.closes(piv, strides, cand, q, 0)[0]
            if s > best + 1e-12:
                best, addr, moved = s, cand, True
        if not moved:
            break
    return best, dict(piv), list(strides), addr


def main():
    regions = []
    for spec in sys.argv[1:]:
        name, paths = spec.split("=", 1)
        recs = records(load(paths.split(",")))
        regions.append((name, recs))
        print(f"{name}: {len(recs)} records", flush=True)
    pb = P(regions)
    only = [int(v) for v in os.environ.get("RINGS_ONLY", "").split(",") if v]
    starts = int(os.environ.get("STARTS", "20"))
    rng = np.random.default_rng(11)
    for q in RINGS:
        if only and q not in only:
            continue
        # the planted instance: the radix handed in, addresses and moves located
        rad = {c: (c - 20) % q for c in DIGITS}
        rs = [(10 % q) if n == "worked" else (2 % q) for n in pb.names]
        bestp = max(((pb.closes(rad, rs, ad, q, 0)[0], ad) for ad in [(a, b, g) for a in range(4) for b in range(4) for g in range(4)]))
        fit, per_f, assign = pb.closes(rad, rs, bestp[1], q, 0)
        held, per_h, _ = pb.closes(rad, rs, bestp[1], q, 1, assign)
        print(f"ring {q:2d} radix handed: fit {per_f} held {per_h} addresses {bestp[1]} moves {[(o, MOVES[m]) for o, m in sorted(assign.items())]}", flush=True)
        found = []
        menu = [(b if os.environ.get("ENUM") else None) for b in units(q) for _ in range(starts)] if os.environ.get("ENUM") else [None] * starts
        for fx in menu:
            f, piv, strides, addr = search(pb, q, rng, fixed=fx)
            fs, pf, asg = pb.closes(piv, strides, addr, q, 0)
            hs, ph, _ = pb.closes(piv, strides, addr, q, 1, asg)
            found.append((hs, fs, piv, strides, addr, pf, ph, asg))
        found.sort(key=lambda t: -t[0])
        hs, fs, piv, strides, addr, pf, ph, asg = found[0]
        modes = [piv[c] for c in DIGITS]
        aff = max((sum(1 for d in range(10) if modes[d] == (u * d) % q), u) for u in units(q))
        print(f"ring {q:2d} searched: fit {pf} held {ph}; pivots {modes} (u*d, u={aff[1]}: {aff[0]}/10); strides {dict(zip(pb.names, strides))} "
              f"(10%q={10 % q}, 2%q={2 % q}); addresses {addr}; moves {[(o, MOVES[m]) for o, m in sorted(asg.items())]}; "
              f"other starts held {[round(t[0], 3) for t in found[1:8]]}", flush=True)


if __name__ == "__main__":
    main()
