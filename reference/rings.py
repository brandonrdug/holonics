#!/usr/bin/env python3
"""The rings' reference arithmetic: the lines `build/rings` must print, derived from Python's integers (docs/THE_LAW.md, Rings).

The medium's state is a window: every symbol sets it. A ring is state that turns. It is a circular line of d places with a head:
each time it is turned the head leaves the symbol of that moment at its place and moves on, so what lies under the head is the
symbol it took one turn ago, and the head's place is the ring's phase. The first ring is turned by every symbol and each ring
after it by the carry of the one before, so the phases together are a number in mixed radix: the place in a whole turn of all.

No period is given. Every period from one up is tried at once: a period tried counts each symbol at its phase (and at the place
the kept rings already give). What a table of counts costs is the places it would have taken to say its symbols one by one, each
by the counts before it and one more for every kind: lg (t + K - 1)! - lg (K - 1)! - sum lg c! for a cell of t symbols of K
kinds, which charges a table for its cells without a cost being named. A period is kept when its table says what it counted in
fewer places than the same counts without the phase, by more than it takes to name it: the places of how many periods are tried
and of how much she has heard. The period that saves most is kept, each time what she has heard doubles, and the periods tried
grow with what she has heard. A ring of one place has one phase and saves nothing; a ring whose period is a multiple of the
true one knows no more and has more cells; so the true one is kept.

A figure is a class of whole turns, held across a turn: set at the carry of the last ring and left alone by every symbol inside
it. Each figure scores the turn being heard symbol by symbol; a figure not yet founded stands beside them with the ground's shares;
at the carry the turn joins the figure that scored it best. A symbol's share under a figure is its counts at (figure, place, what
the rings hold there and the symbol before), and below that the junction of its two parents, (figure, place) and (place, what the
rings hold and the symbol before), with (place) divided out. Hearing mixes the figures by what each has scored so far; writing
picks one figure at the carry by how many turns each holds and keeps it for the turn.

A ring kept among whole turns that figures already hold is weighed against them: it lengthens the turn (and the figures start
again over the longer one) only where its phase saves more a symbol than the figures do over the ground. Else it is kept above
the turn. The rings above turn on each whole turn, and what a figure is given before a turn is its share of the turns held at
that place of the rings above, over its share of all turns. Twin: a mixture of templates over a raster
(a mixture of Bernoulli distributions fitted one pass, hard assignment) with a causal neighbourhood.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simplex import Medium  # noqa: E402

PLACES = 64                     # a span's binary places on the processor
HALF = PLACES >> 1
FRACTION = PLACES >> 2          # binary places of a share below the point: a quarter span
ONE = 1 << FRACTION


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


FACTORIALS = [0, 0]


def lg_factorial(n):
    """lg n!, the sum of ⌊log2(i) 2^16⌋ for i to n, kept as far as it has been asked."""
    while len(FACTORIALS) <= n:
        FACTORIALS.append(FACTORIALS[-1] + lg(len(FACTORIALS)))
    return FACTORIALS[n]


def said(count):
    """The places a cell's symbols take said one by one, each by the counts before it and one more for every kind."""
    whole = lg_factorial(sum(count) + len(count) - 1)
    parts = lg_factorial(len(count) - 1) + sum(lg_factorial(c) for c in count)
    return whole - parts if whole > parts else 0


def root(n):
    """The whole square root of n."""
    r = 0
    while (r + 1) * (r + 1) <= n:
        r += 1
    return r


def share(count, lower):
    """A cell's shares out of ONE: each kind's count, and as many escapes as kinds seen, passed to the shares below."""
    total, seen = sum(count), sum(1 for c in count if c)
    if not total:
        return list(lower)
    return [((c << FRACTION) + seen * low) // (total + seen) for c, low in zip(count, lower)]


def junction(a, b, meet):
    """Two paths that share `meet`, multiplied with what they share divided out, out of ONE again."""
    t = [x * y // (m if m else 1) for x, y, m in zip(a, b, meet)]
    whole = sum(t)
    return [(x << FRACTION) // whole for x in t] if whole else list(b)


def above_nought(shares):
    return [s if s else 1 for s in shares]


def aligned(mantissa, moves):
    """A weight's mantissa beside one moved up `moves` quarter spans fewer, a quarter span of it kept for the product."""
    return (mantissa >> (FRACTION * moves)) >> FRACTION if FRACTION * moves < PLACES else 0


def stepped(weight, share):
    """A weight times a share: the mantissa stays in a span's upper half, moved up a quarter span when it falls below."""
    m = (weight[0] * share) >> FRACTION
    return [m << FRACTION, weight[1] + 1] if m >> HALF == 0 else [m, weight[1]]


def above(a, b):
    """Whether weight a is more than weight b."""
    return a[1] < b[1] or (a[1] == b[1] and a[0] > b[0])


class Rings:
    def __init__(self, kinds, mouth):
        self.kinds, self.mouth = kinds, mouth
        self.period, self.at, self.line, self.kept_at = [], [], [], []
        self.above, self.above_at, self.above_kept_at = [], [], []  # rings kept above the turn: their phases deal the figures
        self.tried = []                 # each period tried, period i + 1 at i: [phase, symbols counted, counts]
        self.heard = self.ticks = self.last = 0
        self.lay()

    # ---- the rings ------------------------------------------------------------------------------------------------------

    def places(self):
        p = 1
        for d in self.period:
            p *= d
        return p

    def place(self):
        p, radix = 0, 1
        for d, at in zip(self.period, self.at):
            p, radix = p + at * radix, radix * d
        return p

    def upper_places(self):
        p = 1
        for d in self.above:
            p *= d
        return p

    def upper_place(self):
        p, radix = 0, 1
        for d, at in zip(self.above, self.above_at):
            p, radix = p + at * radix, radix * d
        return p

    def context(self):
        """What each ring holds under its head, and the symbol before: a number in the radix of the kinds."""
        k, radix = 0, 1
        for line, at in zip(self.line, self.at):
            k, radix = k + line[at] * radix, radix * self.kinds
        return k + self.last * radix

    def turn(self, sym):
        """The rings turn on a symbol; returns how many carried (all of them: a whole turn closed)."""
        carried = 0
        for i in range(len(self.period)):
            self.line[i][self.at[i]] = sym
            self.at[i] += 1
            if self.at[i] < self.period[i]:
                break
            self.at[i] = 0
            carried += 1
        self.last = sym
        return carried

    def turn_above(self):
        """A whole turn closed: the rings above turn on it; returns how many carried."""
        carried = 0
        for i in range(len(self.above)):
            self.above_at[i] += 1
            if self.above_at[i] < self.above[i]:
                break
            self.above_at[i] = 0
            carried += 1
        return carried

    def keep(self):
        """Each time what she has heard doubles: the period tried that saves most is kept, where one pays for its name. Among
        whole turns that figures already hold, it lengthens the turn only where its phase saves more a symbol than the figures
        do; else it is kept above the turn, where its phase deals the figures."""
        places, best, most, saved = self.places(), None, 0, 0
        name = (len(self.tried).bit_length() + self.heard.bit_length()) << FRACTION
        for i, (_, n, count) in enumerate(self.tried):
            d = i + 1
            if not n:
                continue
            with_phase = without = 0
            for p in range(places):
                cell = [0] * self.kinds
                for f in range(d):
                    c = count[(f * places + p) * self.kinds:(f * places + p + 1) * self.kinds]
                    with_phase += said(c)
                    cell = [a + b for a, b in zip(cell, c)]
                without += said(cell)
            if without > with_phase + name and without - with_phase - name > most:
                best, most, saved = i, without - with_phase - name, without - with_phase
        if best is None:
            return
        phase, counted = self.tried[best][0], self.tried[best][1]
        figures = self.ground_code - self.code if self.ground_code > self.code else 0
        self.tried, self.ticks = [], 0
        if self.above or (self.scored and saved * self.scored <= figures * counted):
            self.above.append(best + 1)
            self.above_at.append(phase)
            self.above_kept_at.append(self.heard)
            self.held_at = [[0] * self.upper_places() for _ in self.held]
            self.deal()
            return
        self.period.append(best + 1)
        self.at.append(phase)
        self.line.append([0] * (best + 1))
        self.kept_at.append(self.heard)
        self.lay()

    # ---- the figures -----------------------------------------------------------------------------------------------------

    def lay(self):
        """The figures start again over the rings as they now are."""
        self.n_places, self.contexts = self.places(), self.kinds ** (len(self.period) + 1)
        self.g1 = [0] * (self.n_places * self.kinds)
        self.g0 = [0] * (self.n_places * self.contexts * self.kinds)
        self.n2, self.n3, self.held, self.held_at = [], [], [], []
        self.turn_heard, self.whole = [], False
        self.code = self.ground_code = self.scored = 0
        self.deal()

    def deal(self):
        """What each figure is given before a turn: its share of the turns held at this place of the rings above, and below
        that its share of all turns, a figure not yet founded counted as one turn."""
        total, u = sum(self.held), self.upper_place()
        low, fresh = [(h << FRACTION) // (total + 1) for h in self.held], ONE // (total + 1)
        at = [h[u] for h in self.held_at]
        n, seen = sum(at), sum(1 for a in at if a)
        if n:
            low, fresh = [((a << FRACTION) + seen * b) // (n + seen) for a, b in zip(at, low)], seen * fresh // (n + seen)
        self.weight = [[min(max(w, 1), ONE - 1) << HALF, 0] for w in low]
        self.fresh = [min(max(fresh, 1), ONE - 1) << HALF, 0]

    def shares(self, p, k):
        """The ground's shares at a place and in a context there."""
        K = self.kinds
        even = [ONE // K] * K
        p1 = above_nought(share(self.g1[p * K:(p + 1) * K], even))
        pg = above_nought(share(self.g0[(p * self.contexts + k) * K:(p * self.contexts + k + 1) * K], p1))
        return p1, pg

    def figure_shares(self, c, p, k, p1, pg):
        K = self.kinds
        c2 = share(self.n2[c][p * K:(p + 1) * K], p1)
        at = (p * self.contexts + k) * K
        return above_nought(share(self.n3[c][at:at + K], junction(c2, pg, p1)))

    def score(self):
        """A whole turn heard: every figure scores it symbol by symbol, each on its own, and the mouth takes each symbol by
        their mixture. A weight is a mantissa of a span's upper half and how many quarter spans it has been moved up."""
        K = self.kinds
        for p, k, y in self.turn_heard:
            p1, pg = self.shares(p, k)
            q = [self.figure_shares(c, p, k, p1, pg) for c in range(len(self.held))]
            low = min([e for _, e in self.weight] + [self.fresh[1]])
            lined = [aligned(m, e - low) for m, e in self.weight]
            drive = [sum(a * s[x] for a, s in zip(lined, q)) + aligned(self.fresh[0], self.fresh[1] - low) * pg[x] for x in range(K)]
            self.mouth.take(drive, y)
            self.code += lg(sum(drive)) - lg(drive[y])
            self.ground_code += FRACTION * ONE - lg(pg[y])
            self.scored += 1
            self.weight = [stepped(w, s[y]) for w, s in zip(self.weight, q)]
            self.fresh = stepped(self.fresh, pg[y])

    def close(self):
        """It joins the figure that scored it best, or founds one where none beat the ground."""
        K, c = self.kinds, len(self.held)
        for i, w in enumerate(self.weight):
            if above(w, self.weight[c]) if c < len(self.held) else not above(self.fresh, w):
                c = i
        if c == len(self.held):
            self.n2.append([0] * (self.n_places * K))
            self.n3.append([0] * (self.n_places * self.contexts * K))
            self.held.append(0)
            self.held_at.append([0] * self.upper_places())
        self.held[c] += 1
        self.held_at[c][self.upper_place()] += 1
        for p, k, y in self.turn_heard:
            self.g1[p * K + y] += 1
            self.g0[(p * self.contexts + k) * K + y] += 1
            self.n2[c][p * K + y] += 1
            self.n3[c][(p * self.contexts + k) * K + y] += 1
        self.turn_heard = []

    def hear(self, sym):
        K, places = self.kinds, self.n_places
        p, k = self.place(), self.context()
        if self.period and self.whole:  # kept for the carry, where the figures score the whole turn
            self.turn_heard.append((p, k, sym))
        # every period tried counts the symbol at its phase and the kept rings' place
        self.heard += 1
        tick = not self.period
        limit = min(self.ticks.bit_length() ** 2, root((self.heard << 1) // (places * K)))
        while len(self.tried) < limit:
            self.tried.append([0, 0, [0] * ((len(self.tried) + 1) * places * K)])
        for t in self.tried:
            t[2][(t[0] * places + p) * K + sym] += 1
            t[1] += 1
        if self.turn(sym) == len(self.period) and self.period:  # a whole turn closed
            if self.whole:
                self.score()
                self.close()
            tick = self.turn_above() == len(self.above)
            self.whole = True
            self.deal()
        if tick:
            self.ticks += 1
            for i, t in enumerate(self.tried):
                t[0] = (t[0] + 1) % (i + 1)
        if self.heard & (self.heard - 1) == 0:
            self.keep()

    def write(self):
        """A whole turn of her own: the mouth picks a figure by what each is given at this place of the rings above, and it
        is held for the turn."""
        if not self.held:
            return []
        c, out = self.mouth.pick([m >> HALF for m, _ in self.weight]), []
        for _ in range(self.n_places):
            p, k = self.place(), self.context()
            p1, pg = self.shares(p, k)
            y = self.mouth.pick(self.figure_shares(c, p, k, p1, pg))
            out.append(y)
            self.turn(y)
        self.turn_above()
        self.deal()
        return out


class Counters:
    """State that holds a count. A counter is a pair of kinds: one raises it and the other lowers it. Its level is which half of
    the pair is left when the two have met, and how many: no sign, a half. Every pair of kinds is a counter from the start, and
    each keeps the most it has stood above its start and below (its span is their sum). A pair is tried, its table of counts
    by (level, kind) kept, while its span is within the binary places of what she has heard and each of its kinds has been heard
    as often as those places squared: a pair that balances stays within its nesting, and one that does not wanders as the root
    of its count. A pair tried is kept by the rings' law: when its table says what it counted in fewer places than the same
    counts without the level, by more than it takes to name it."""

    def __init__(self, kinds):
        self.kinds, self.heard = kinds, 0
        self.count = [0] * kinds
        self.fore, self.back, self.rise, self.fall = ([0] * (kinds * kinds) for _ in range(4))
        self.table, self.counted, self.kept_at = {}, {}, {}   # by pair, lesser kind first: rows above the start, then below

    def row(self, i):
        """A pair's level as a row of its table: its start and above first, then below."""
        return self.fore[i] if not self.back[i] else self.rise_room + self.back[i]

    def hear(self, sym):
        K = self.kinds
        self.heard += 1
        bound = self.heard.bit_length()
        for i, table in self.table.items():   # every pair tried counts the symbol at its level, before the level moves
            table[self.row(i) * K + sym] += 1
            self.counted[i] += 1
        self.count[sym] += 1
        self.move(sym)
        for i in [i for i in self.table if self.rise[i] + self.fall[i] > self.bound_laid]:
            del self.table[i], self.counted[i]
        if self.heard & (self.heard - 1):
            return
        # what she has heard has doubled: the pairs tried are weighed, and the pairs within the new bound are tried
        name = ((K * (K - 1) >> 1).bit_length() + self.heard.bit_length()) << FRACTION
        for i, table in sorted(self.table.items()):
            if i in self.kept_at or not self.counted[i]:
                continue
            rows = [table[r * K:(r + 1) * K] for r in range(len(table) // K)]
            with_level = sum(said(r) for r in rows)
            without = said([sum(r[x] for r in rows) for x in range(K)])
            if without > with_level + name:
                self.kept_at[i] = self.heard
        self.bound_laid, self.rise_room = bound, bound
        fresh = {}
        for a in range(K):
            for b in range(a + 1, K):
                i = a * K + b
                within = self.rise[i] + self.fall[i] <= bound and min(self.count[a], self.count[b]) >= bound * bound
                if within:   # its table laid again, at nought, over the new bound
                    fresh[i] = [0] * ((bound + bound + 1) * K)
                    self.counted[i] = 0
        self.table = fresh

    def kept(self):
        K = self.kinds
        return ["%d-%d@%d" % (i // K, i % K, at) for i, at in sorted(self.kept_at.items())]

    def move(self, sym):
        """Every pair's level moves on a symbol; a pair past the bound its table was laid over is tried no more."""
        K = self.kinds
        for other in range(K):
            if other == sym:
                continue
            i = min(sym, other) * K + max(sym, other)
            if sym < other:   # the lesser kind raises the pair, the greater lowers it
                if self.back[i]:
                    self.back[i] -= 1
                else:
                    self.fore[i] += 1
                    self.rise[i] = max(self.rise[i], self.fore[i])
            elif self.fore[i]:
                self.fore[i] -= 1
            else:
                self.back[i] += 1
                self.fall[i] = max(self.fall[i], self.back[i])

    def rest(self):
        """A new prompt: every pair at its start, and a kept pair at the level it was most often at, with nothing open."""
        K, bound = self.kinds, self.bound_laid
        self.fore, self.back = [0] * (K * K), [0] * (K * K)
        for i in sorted(self.kept_at):
            if i not in self.table:
                continue
            totals = [sum(self.table[i][r * K:(r + 1) * K]) for r in range(bound + bound + 1)]
            best = max(range(len(totals)), key=lambda r: (totals[r], -r))
            if best > bound:
                self.back[i] = best - bound
            else:
                self.fore[i] = best

    def follow(self, sym):
        """A symbol she wrote: the levels move, and nothing is counted or let go."""
        self.move(sym)

    def tilts(self):
        """Every kind's tilt under the kept counters, to 2^-16: for each, the kind's share at the pair's level over its share
        at every level, a level past the table's rows read at the last row."""
        K, bound = self.kinds, self.bound_laid
        tilt = [ONE] * K
        for i in sorted(self.kept_at):
            if i not in self.table:
                continue
            table = self.table[i]
            rows = [table[r * K:(r + 1) * K] for r in range(bound + bound + 1)]
            whole = [sum(r[x] for r in rows) for x in range(K)]
            low = above_nought(share(whole, [ONE // K] * K))
            r = bound + min(self.back[i], bound) if self.back[i] else min(self.fore[i], bound)
            at = share(rows[r], low)
            tilt = [(t * ((a << FRACTION) // b)) >> FRACTION for t, a, b in zip(tilt, at, low)]
        return tilt


def nested(n):
    """A stream of two kinds of bracket and four letters: brackets open while fewer than four are open and close the last
    opened, and a letter says whether each kind's depth is odd. Which comes next goes by the ones among a count's places."""
    out, stack = [], []
    for i in range(n):
        r = (ones(i) * 3 + i) % 8
        if r < 2 and len(stack) < 4:
            stack.append(r)
            out.append(2 * r)                      # 0 opens the first kind, 2 the second
        elif r in (2, 3) and stack:
            out.append(2 * stack.pop() + 1)        # 1 closes the first kind, 3 the second
        else:
            out.append(4 + stack.count(0) % 2 + 2 * (stack.count(1) % 2))
    return out


SIDE, SQUARES = 8, 160


def ones(n):
    """How many of n's binary places hold a one."""
    k = 0
    while n:
        k, n = k + (n & 1), n >> 1
    return k


def world():
    """Squares of SIDE by SIDE lit-or-not places, one of three figures each (a box, a bar, a slope), the bar and the slope
    moved a place aside in some squares and a place in 29 turned over. Which figure and whether aside go by the ones among a
    count's binary places, which follow no period."""
    out = []
    for s in range(SQUARES):
        figure, aside = ones(s) % 3, ones(3 * s + 1) % 2
        for r in range(SIDE):
            for c in range(SIDE):
                if figure == 0:
                    lit = 1 <= r <= 6 and 1 <= c <= 6 and (r in (1, 6) or c in (1, 6))
                elif figure == 1:
                    lit = 1 <= r <= 6 and c in (3 + aside, 4 + aside)
                else:
                    lit = 1 <= r <= 6 and c in (r - 1 + aside, r + aside)
                out.append(int(lit) ^ int((s * 7 + r * 3 + c * 5) % 29 == 0))
    return out


def main():
    seq, mouth = world(), Medium()
    r = Rings(2, mouth)
    for y in seq:
        r.hear(y)
    print("rings heard=%d kept=%s above=%s places=%d" % (r.heard, ",".join("%d@%d" % (d, at) for d, at in zip(r.period, r.kept_at)),
                                                         ",".join("%d@%d" % (d, at) for d, at in zip(r.above, r.above_kept_at)), r.places()))
    print("rings figures=%d held=%s millibits=%d ground_millibits=%d" % (len(r.held), ",".join(str(h) for h in r.held),
                                                                         (r.code * 1000 // r.scored) >> FRACTION, (r.ground_code * 1000 // r.scored) >> FRACTION))
    heard = [seq[i:i + SIDE * SIDE] for i in range(0, len(seq), SIDE * SIDE)]
    wrote = [r.write() for _ in range(8)]
    side = r.places() // SIDE
    rows = ["".join("%02x" % sum(w[row * SIDE + c] << (SIDE - 1 - c) for c in range(SIDE)) for row in range(side)) for w in wrote]
    print("rings wrote=%s" % " ".join(rows))
    print("rings nearest=%s" % ",".join(str(min(sum(a != b for a, b in zip(w, h)) for h in heard)) for w in wrote))
    c = Counters(8)
    for y in nested(8000):   # short of a doubling, so the tables hold what was counted since the last
        c.hear(y)
    print("counters heard=%d kept=%s" % (c.heard, ",".join(c.kept())))
    shown = []
    for y in (None, 0, 2, 0, 1, 3, 1):   # as she stands, then as she opens three brackets and closes them
        if y is not None:
            c.follow(y)
        shown.append(" ".join(str(t) for t in c.tilts()))
    print("counters tilts=%s" % " | ".join(shown))
    c.rest()
    print("counters rest=%s" % ",".join("%d-%d:%d+%d" % (i // 8, i % 8, c.fore[i], c.back[i]) for i in sorted(c.kept_at)))


if __name__ == "__main__":
    main()
