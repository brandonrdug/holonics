#!/usr/bin/env python3
"""R1's founding, the structure by loop closure over the records (a ruler on the host; the Bombe's inference on each ring).

usage: r1_bombe.py OUT.npz REGION=RING_PARTS[,RING_PARTS...] ...

A record is a compared figure written right after a '=' figure, whose symbols and whose second and fourth figures back are all
numerals (runs of the digit symbols; which symbols are digits is read, never what each is worth). On each ring q independently the
search locates, by coordinate ascent from random starts, each digit symbol's pivot in Z/q, each region's stride (a unit of Z/q), the
two operand addresses and the operator's address among the four stores, by the records' closure: the pointwise information, left
one out, that the operands' residues and the operator give about the answer's residue, over its marginal,
sum log2 p(r | x, y, o) / p(r), each table estimated from the other records. A map that collapses the residues gives nothing; a map
under which the records close gives about log2 q a record. Rows alternate between the fitted and the held half.
"""
import collections
import math
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import load, RINGS, UNITS  # noqa: E402

DIGITS = list(range(20, 30))
EQ = 33
ALPHA = 0.5


def records(figs):
    by = {(f[0], f[1]): f for f in figs}
    out = []
    for f in figs:
        if f[2] < f[4] or len(f[6]) < 4 or any(s < 0 for s in f[6][:4]):
            continue
        st = [by[(f[0], s)] for s in f[6][:4]]
        if st[0][5] != [EQ] or not all(c in DIGITS for c in f[5]):
            continue
        out.append((f[0], f[5], [s[5] for s in st]))
    return out


def fold(seqs, piv, b, q):
    x = np.zeros(len(seqs), dtype=np.int64)
    L = max(len(s) for s in seqs)
    arr = np.full((len(seqs), L), -1)
    for i, s in enumerate(seqs):
        arr[i, :len(s)] = [piv.get(c, 0) for c in s]
    for t in range(L):
        m = arr[:, t] >= 0
        x[m] = (b * x[m] + arr[m, t]) % q
    return x


class Problem:
    def __init__(self, regions):
        self.recs = []  # (region index, answer, stores' classes)
        for ri, (name, recs) in enumerate(regions):
            for r in recs:
                self.recs.append((ri, r[1], r[2], r[0]))
        self.nreg = len(regions)
        used = collections.defaultdict(set)
        for (ri, ans, st, _) in self.recs:
            for seq in [ans] + st:
                used[ri].update(seq)
        self.alts = []  # per record: its answer's near misses, one symbol changed
        for (ri, ans, st, _) in self.recs:
            alts = []
            for k in range(len(ans)):
                for c in sorted(used[ri]):
                    if c != ans[k]:
                        alts.append(ans[:k] + [c] + ans[k + 1:])
            self.alts.append(alts)
        ops = collections.Counter(tuple(r[2][k][-1:]) for r in self.recs for k in range(4))
        self.opclasses = sorted({r[2][k][-1] for r in self.recs for k in range(4)})

    def residues(self, piv, strides, q, sel):
        """The answer's residue and each store's residue, for the records sel."""
        out = []
        for ri in range(self.nreg):
            idx = [i for i in sel if self.recs[i][0] == ri]
            if not idx:
                continue
            b = strides[ri]
            ans = fold([self.recs[i][1] for i in idx], piv, b, q)
            sts = [fold([self.recs[i][2][k] for i in idx], piv, b, q) for k in range(4)]
            out.append((idx, ans, sts))
        idx = np.concatenate([o[0] for o in out])
        order = np.argsort(idx)
        ans = np.concatenate([o[1] for o in out])[order]
        sts = [np.concatenate([o[2][k] for o in out])[order] for k in range(4)]
        return ans, sts

    def score(self, piv, strides, addr, q, sel, test=None):
        """LOO pointwise information on sel (or, with test, the tables from sel read on test), bits a record."""
        a, b2, g = addr
        ans, sts = self.residues(piv, strides, q, sel)
        ops = np.array([self.recs[i][2][g][-1] for i in sel])
        cell = collections.defaultdict(lambda: np.zeros(q))
        marg = np.zeros(q)
        keys = list(zip(ops.tolist(), sts[a].tolist(), sts[b2].tolist()))
        for k, r in zip(keys, ans.tolist()):
            cell[k][r] += 1
            marg[r] += 1
        if CONTRAST:
            return self.contrast(piv, strides, q, sel, test, a, b2, g, cell, marg, keys, ans)
        if test is None:
            tot = collections.defaultdict(float)
            cnt = collections.Counter()
            for i, k, r in zip(sel, keys, ans.tolist()):
                c = cell[k]
                p = (c[r] - 1 + ALPHA) / (c.sum() - 1 + q * ALPHA)
                pm = (marg[r] - 1 + ALPHA) / (marg.sum() - 1 + q * ALPHA)
                reg = self.recs[i][0]
                tot[reg] += math.log2(p / pm)
                cnt[reg] += 1
            # each region weighs alike: the mean of its records' information
            return sum(tot[r] / cnt[r] for r in cnt) / len(cnt)
        ans2, sts2 = self.residues(piv, strides, q, test)
        ops2 = np.array([self.recs[i][2][g][-1] for i in test])
        tot, hit, cnt = collections.defaultdict(float), collections.Counter(), collections.Counter()
        for i, o, x, y, r in zip(test, ops2.tolist(), sts2[a].tolist(), sts2[b2].tolist(), ans2.tolist()):
            c = cell.get((o, x, y), np.zeros(q))
            p = (c[r] + ALPHA) / (c.sum() + q * ALPHA)
            pm = (marg[r] + ALPHA) / (marg.sum() + q * ALPHA)
            reg = self.recs[i][0]
            tot[reg] += math.log2(p / pm)
            hit[reg] += int(c.sum() > 0 and c.argmax() == r)
            cnt[reg] += 1
        return {r: round(tot[r] / cnt[r], 3) for r in cnt}, {r: round(hit[r] / cnt[r], 3) for r in cnt}


def _contrast(self, piv, strides, q, sel, test, a, b2, g, cell, marg, keys, ans):
    """Each record's answer against its near misses: log2 p(r | cell) over the mean of p(r') for its one-symbol changes, the table
    left one out (or, with test, counted on sel and read on test); regions alike."""
    tgt = sel if test is None else test
    if test is not None:
        ans, sts = self.residues(piv, strides, q, test)
        ops = [self.recs[i][2][g][-1] for i in test]
        keys = list(zip(ops, sts[a].tolist(), sts[b2].tolist()))
    tot, cnt, hit = collections.defaultdict(float), collections.Counter(), collections.Counter()
    for j, (i, k, r) in enumerate(zip(tgt, keys, ans.tolist())):
        alts = self.alts[i]
        if not alts:
            continue
        c = cell.get(k, np.zeros(q)).copy()
        if test is None:
            c[r] -= 1
        p = (c + ALPHA) / (c.sum() + q * ALPHA)
        ri = self.recs[i][0]
        ra = fold(alts, piv, strides[ri], q)
        tot[ri] += math.log2(p[r] / p[ra].mean())
        hit[ri] += int(p[r] > p[ra].max())
        cnt[ri] += 1
    if test is None:
        return sum(tot[x] / cnt[x] for x in cnt) / len(cnt)
    return {x: round(tot[x] / cnt[x], 3) for x in cnt}, {x: round(hit[x] / cnt[x], 3) for x in cnt}


Problem.contrast = _contrast
CONTRAST = bool(int(__import__("os").environ.get("CONTRAST", "1")))


def search(pb, q, sel, rng, sweeps=8):
    us = units_of(q)
    piv = {c: int(rng.integers(q)) for c in DIGITS}
    strides = [int(rng.choice(us)) for _ in range(pb.nreg)]
    addr = tuple(int(v) for v in rng.integers(4, size=3))
    best = pb.score(piv, strides, addr, q, sel)
    for _ in range(sweeps):
        moved = False
        for c in DIGITS:
            for v in range(q):
                if v == piv[c]:
                    continue
                old = piv[c]
                piv[c] = v
                s = pb.score(piv, strides, addr, q, sel)
                if s > best + 1e-9:
                    best, moved = s, True
                else:
                    piv[c] = old
        for ri in range(pb.nreg):
            for b in us:
                if b == strides[ri]:
                    continue
                old = strides[ri]
                strides[ri] = b
                s = pb.score(piv, strides, addr, q, sel)
                if s > best + 1e-9:
                    best, moved = s, True
                else:
                    strides[ri] = old
        for cand in [(a, b2, g) for a in range(4) for b2 in range(4) for g in range(4)]:
            if cand == addr:
                continue
            s = pb.score(piv, strides, cand, q, sel)
            if s > best + 1e-9:
                best, addr, moved = s, cand, True
        if not moved:
            break
    return best, dict(piv), list(strides), addr


def units_of(q):
    return [b for b in range(1, q) if math.gcd(b, q) == 1]


def main():
    out = sys.argv[1]
    regions = []
    names = []
    for spec in sys.argv[2:]:
        name, paths = spec.split("=", 1)
        figs = load(paths.split(","))
        recs = records(figs)
        regions.append((name, recs))
        names.append(name)
        print(f"{name}: {len(recs)} records", flush=True)
    pb = Problem(regions)
    rows = sorted({r[3] for r in pb.recs})
    half = {r: i % 2 for i, r in enumerate(rows)}
    fit = [i for i, r in enumerate(pb.recs) if half[r[3]] == 0]
    held = [i for i, r in enumerate(pb.recs) if half[r[3]] == 1]
    rng = np.random.default_rng(11)
    result = {}
    only = [int(v) for v in __import__("os").environ.get("RINGS_ONLY", "").split(",") if v]
    starts = int(__import__("os").environ.get("STARTS", "24"))
    for q in RINGS:
        if only and q not in only:
            continue
        found = []
        for start in range(starts):
            s, piv, strides, addr = search(pb, q, fit, rng)
            hs, hit = pb.score(piv, strides, addr, q, fit, test=held)
            found.append((s, piv, strides, addr, sum(hs.values()) / len(hs), hs, hit))
        # chosen by the held half: the start whose tables, counted on the fitted half, close the held records best
        found.sort(key=lambda t: -t[4])
        s, piv, strides, addr, _, hs, hit = found[0]
        modes = [piv[c] for c in DIGITS]
        aff = max(((sum(1 for d in range(10) if modes[d] == (u * d + s0) % q), u, s0) for u in range(1, q) for s0 in range(q)))
        print(f"ring {q:2d}: fit {s:.3f} bits a record (regions alike), held {hs} (the table's mode right {hit}); pivots {modes} "
              f"(u*d+s, u={aff[1]} s={aff[2]}: {aff[0]}/10); strides {dict(zip(names, strides))} (10%q={10 % q}, 2%q={2 % q}); "
              f"addresses a=S{addr[0] + 1} b=S{addr[1] + 1} op=S{addr[2] + 1}; next starts (fit, held) {[(round(f[0], 3), round(f[4], 3)) for f in found[1:6]]}", flush=True)
        result[q] = (piv, strides, addr)
    np.save(out, np.array([result, names, pb.opclasses], dtype=object), allow_pickle=True)


if __name__ == "__main__":
    main()
