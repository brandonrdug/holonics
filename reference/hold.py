#!/usr/bin/env python3
"""The hold's reference arithmetic: the lines `build/hold` must print, derived from Python's integers (docs/CONCEPTS.md, Holds).

A hold is a class kept across a stretch of a level's units, which the units' own nearest past does not see: whose voice it is,
what the passage is about. Classes are not founded one stretch at a time, since one stretch speaks of too few of its kinds for a
class of its own to pay. They are split: one class holds every stretch, and a class splits in two where the two halves of its
stretches disagree by more than the split costs. A symbol pays for a share of its own on each side when Pearson's statistic of
its 2 x 2 table (this symbol or another, this side or the other) passes the binary places of the class's count, as fusion's test
does; each stretch is moved to the side whose shares score it better until none moves; the split stands when what the two sides
score above the class passes one place a stretch (which side it is on) and, for each symbol that pays, half the places of the
count and one more (its share, and that it has one). The stretch is as long as the split that pays most: twice as long, again,
while two stretches are left. Every logarithm is a whole number, log2 to 2^-16 of a place (`lg`).

Writing holds a class across a stretch, its tilt on each symbol the class's share over the ground's, and at a stretch's end the
mouth picks the next class by how often each followed the held one in what she heard.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simplex import Medium  # noqa: E402

PLACES = 64                     # a span's binary places on the processor
FRACTION = PLACES >> 2          # binary places of a logarithm below the point: a quarter span
ONE = 1 << FRACTION             # one binary place


def lg(n):
    """⌊log2(n) 2^16⌋ for a whole n ≥ 1: the top place, then a place of the fraction a squaring, a half span wide."""
    top = n.bit_length() - 1
    y, r = (n << 31) >> top, top << FRACTION
    for i in range(FRACTION):
        y = (y * y) >> 31
        if y >> 32:
            y >>= 1
            r |= 1 << (FRACTION - 1 - i)
    return r


class Hold:
    def __init__(self):
        self.seqs, self.here = {0: []}, 0          # each place's units; the place she hears and writes from
        self.span, self.leaves, self.trans, self.surplus = 0, [], [], 0
        self.rows = []

    @property
    def seq(self):
        return self.seqs[self.here]

    def enter(self, k):
        """Place k's units become the ones she hears and writes after."""
        self.here = k
        self.seqs.setdefault(k, [])

    def heed(self, sym):
        """A unit heard at her place as she is asked: taken in order, and nothing grows."""
        self.seq.append(sym)

    def hear(self, sym):
        self.seq.append(sym)
        n = sum(len(q) for q in self.seqs.values())
        if not n & (n - 1):     # each time what she heard doubles
            self.grow()

    def stretches(self, span):
        """Every place's stretches of span units, the places in order and each place's in its own: where each starts."""
        return [(p, j * span) for p in sorted(self.seqs) for j in range(len(self.seqs[p]) // span)]

    def units(self, s, span):
        p, at = self.rows[s]
        return self.seqs[p][at:at + span]

    # ---- the classes ----------------------------------------------------------------------------------------------------

    def counts(self, rows, span):
        c = {}
        for s in rows:
            for a in self.units(s, span):
                c[a] = c.get(a, 0) + 1
        return c

    def tilt(self, n, N, nc, Nc, pay):
        """Log ratios of a side's shares to the class's: (each paying symbol's, the rest's)."""
        w = {a: lg(nc.get(a, 0) * N + n[a]) - lg((Nc + 1) * n[a]) for a in pay}
        rn = N - sum(n[a] for a in pay)
        rc = Nc - sum(nc.get(a, 0) for a in pay)
        return w, (lg(rc * N + rn) - lg((Nc + 1) * rn) if rn else 0)

    def paying(self, n, N, nl, NL):
        NR, places = N - NL, lg(N.bit_length())
        pay = []
        for a in sorted(n):
            na, l_ = n[a], nl.get(a, 0)
            det = abs(l_ * NR - (na - l_) * NL)
            if det and na < N and NL and NR and lg(N) + 2 * lg(det) > lg(na) + lg(N - na) + lg(NL) + lg(NR) + places:
                pay.append(a)
        return pay

    def score(self, s, span, w, rest):
        return sum(w.get(a, rest) for a in self.units(s, span))

    def fission(self, rows, span, path):
        """[(rows, path's paying symbols)] for the classes under this one, and the surplus of their splits."""
        if len(rows) <= 1:
            return [(rows, path)], 0
        n = self.counts(rows, span)
        N = len(rows) * span
        sq = {}
        for s in rows:
            for a, c in self.counts([s], span).items():
                sq[a] = sq.get(a, 0) + c * c
        k = max(sorted(n), key=lambda a: len(rows) * sq[a] - n[a] * n[a])
        side = {s: self.counts([s], span).get(k, 0) * len(rows) > n[k] for s in rows}

        def sides():
            left = [s for s in rows if side[s]]
            if not left or len(left) == len(rows):
                return None
            nl = self.counts(left, span)
            NL = len(left) * span
            nr = {a: n[a] - nl.get(a, 0) for a in n}
            pay = self.paying(n, N, nl, NL)
            (wl, rl), (wr, rr) = self.tilt(n, N, nl, NL, pay), self.tilt(n, N, nr, N - NL, pay)
            return pay, {s: (self.score(s, span, wl, rl), self.score(s, span, wr, rr)) for s in rows}

        best = None
        for _ in rows:          # stretches move while the sides score them better, and no longer
            got = sides()
            if got is None:
                return [(rows, path)], 0
            scored = sum(got[1][s][0] if side[s] else got[1][s][1] for s in rows)
            if best is not None and scored <= best[0]:
                side = best[1]
                break
            best = (scored, dict(side))
            moved = {s: got[1][s][0] > got[1][s][1] for s in rows}
            if moved == side:
                break
            side = moved
        got = sides()
        if got is None:
            return [(rows, path)], 0
        pay, sc = got
        left, right = [s for s in rows if side[s]], [s for s in rows if not side[s]]
        gain = sum(sc[s][0] for s in left) + sum(sc[s][1] for s in right)
        cost = (len(rows) + len(pay)) * ONE + len(pay) * N.bit_length() * (ONE >> 1)
        if gain <= cost:
            return [(rows, path)], 0
        below = path + [a for a in pay if a not in path]
        a, sa = self.fission(left, span, below)
        b, sb = self.fission(right, span, below)
        return a + b, gain - cost + sa + sb

    def grow(self):
        best = None
        span = 1
        longest = max(len(q) for q in self.seqs.values())
        while True:             # a stretch of more than one unit, while some place holds two of them
            span <<= 1
            if 2 * span > longest:
                break
            self.rows = self.stretches(span)
            leaves, surplus = self.fission(list(range(len(self.rows))), span, [])
            if best is None or surplus > best[2]:
                best = (span, leaves, surplus)
        if best is None or best[2] <= 0:
            self.span, self.leaves, self.trans, self.surplus = 0, [], [], 0
            return
        self.span, leaves, self.surplus = best
        self.rows = self.stretches(self.span)
        whole = len(self.rows)
        g = self.counts(range(whole), self.span)
        G = whole * self.span
        self.leaves = []
        self.sizes = [len(rows) for rows, pay in leaves]    # the stretches each class holds
        of = {}
        for i, (rows, pay) in enumerate(leaves):
            c = self.counts(rows, self.span)
            Nc = len(rows) * self.span
            rg, rc = G - sum(g[a] for a in pay), Nc - sum(c.get(a, 0) for a in pay)
            ratio = {a: (c.get(a, 0) * G + g[a], (Nc + 1) * g[a]) for a in pay}
            self.leaves.append((ratio, (rc * G + rg, (Nc + 1) * rg) if rg else (1, 1), (Nc + 1) * G))
            for s in rows:
                of[s] = i
        self.trans = [[0] * len(leaves) for _ in leaves]
        for s in range(whole - 1):          # a class follows another within a place
            if self.rows[s][0] == self.rows[s + 1][0]:
                self.trans[of[s]][of[s + 1]] += 1

    # ---- writing --------------------------------------------------------------------------------------------------------

    def ratio(self, c, sym):
        ratio, rest, _ = self.leaves[c]
        return ratio.get(sym, rest)

    def bag(self, c, sym, drawn):
        """A port's tilt in a stretch written under class c, to 2^-16: what the class still expects of its unit in the stretch, its
        share times the stretch less one unit for each of the `drawn` it has written there, over the ground's share; and never
        below the lesser of the class's share and the ground's, times the stretch. Spent, a unit the class favours falls to the
        ground's share, and one it shuns keeps its own. A symbol paying for no share of its own is drawn from the rest and keeps
        its tilt."""
        ratio, rest, unit = self.leaves[c]
        num, den = ratio.get(sym, rest)
        left = self.span * num - (drawn * unit if sym in ratio else 0)
        return (max(left, self.span * min(num, den)) << FRACTION) // den

    def begin(self, recent):
        """The class that scores what she heard last best, over the ground."""
        def sc(c):
            return sum(lg(num) - lg(den) for num, den in (self.ratio(c, a) for a in recent))
        return max(range(len(self.leaves)), key=lambda c: (sc(c), -c))

    def next(self, mouth, held):
        """The class after the held one, as a junction deals (Witten and Bell): each class that followed it as often as it did, and
        as many more as classes followed it, shared as the classes hold stretches."""
        row, S = self.trans[held], sum(self.sizes)
        T = sum(1 for t in row if t)
        return mouth.pick([t * S + T * z for t, z in zip(row, self.sizes)] if T else self.sizes[:])


def voices():
    """Two voices in runs of three paragraphs of 64 symbols: a voice's own symbols between symbols both share."""
    lo, hi = 1, 1
    while hi < 64 * 64:                          # neighbouring Fibonacci numbers: a golden-section rotor, with no short period
        lo, hi = hi, lo + hi
    seq = []
    for b in range(64):
        v = b // 3 % 2
        for i in range(64):
            g = (64 * b + i) * lo // hi
            seq.append(12 + g % 4 if g % 3 == 0 else 6 * v + g % 6)
    return seq


def world():
    seq = voices()
    h, m = Hold(), Medium()
    for a in seq:
        h.hear(a)
        m.step(a)
    print("hold heard=%d span=%d classes=%d surplus=%d trans=%s" % (len(seq), h.span, len(h.leaves), h.surplus // ONE,
                                                                     ",".join(" ".join(map(str, r)) for r in h.trans)))
    tilts = []
    for c in range(len(h.leaves)):
        tilts.append(" ".join("%d:%d/%d" % (a, *h.ratio(c, a)) for a in (1, 7, 12)))
    held = h.begin(seq[-h.span:])
    path = [held]
    for _ in range(15):
        held = h.next(m, held)
        path.append(held)
    print("hold tilts=%s begin=%d write=%s" % (" | ".join(tilts), path[0], "".join(map(str, path))))
    h, third = Hold(), len(seq) // 3      # the same world as three places heard at once, a unit of each in turn
    parts = [seq[:third], seq[third:2 * third], seq[2 * third:]]
    for t in range(max(map(len, parts))):
        for k, part in enumerate(parts):
            if t < len(part):
                h.enter(k)
                h.hear(part[t])
    print("hold places=3 span=%d classes=%d surplus=%d trans=%s" % (h.span, len(h.leaves), h.surplus // ONE,
                                                                   ",".join(" ".join(map(str, r)) for r in h.trans)))


if __name__ == "__main__":
    world()
