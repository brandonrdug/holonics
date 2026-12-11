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
    counts without the level, by more than it takes to name it.

    The kept pairs share one word: what is open, the innermost last. A pair's lesser kind opens a letter and its greater closes
    it. A closer closes the last letter of its pair that is open, and the letters above that one were never closed; a closer
    with no letter of its own leaves the word alone, so nothing said after it is read against it. A pair's level alone drifts:
    one opener never closed and every level after it is one too many. So a letter is let go when the odds pass even that it
    will never close: when, of its pair's letters, those that closed after lasting as many binary places are no more than those
    that never closed. A closer that finds its letter let go takes it back, and that letter is counted as lasting one place
    more than it had when it was let go, at most: a record is raised a place at a time, so one closer far away cannot make
    every later letter wait as long. The word's counts are by (the innermost letter, kind), nothing open first, and are laid
    anew when a pair joins the word."""

    def __init__(self, kinds):
        self.kinds, self.heard = kinds, 0
        self.count = [0] * kinds
        self.fore, self.back, self.rise, self.fall = ([0] * (kinds * kinds) for _ in range(4))
        self.table, self.counted, self.kept_at = {}, {}, {}   # by pair, lesser kind first: rows above the start, then below
        self.letters, self.opens, self.shuts = [], {}, {}     # the kept pairs in the word, and by kind which letter it opens or closes
        self.word = []                                        # [letter, what she had heard when it was said], the innermost last
        self.lasted, self.gone, self.grave, self.let_go_at = [], [], [], []   # by letter
        self.rows = [[0] * kinds]                             # by (the innermost letter, nothing first; kind)
        self.let_go = self.taken_back = self.seen_through = self.alone = 0

    def innermost(self):
        """The word's row: nought with nothing open, else one more than the innermost letter."""
        return self.word[-1][0] + 1 if self.word else 0

    def innermost_after(self, sym):
        """The word's row were sym said next."""
        if sym in self.opens:
            return self.opens[sym] + 1
        if sym in self.shuts:
            at = max((k for k, w in enumerate(self.word) if w[0] == self.shuts[sym]), default=None)
            if at is not None:
                return self.word[at - 1][0] + 1 if at else 0
        return self.innermost()

    def weigh(self, j):
        """The places a letter of j lasts before it is let go: the first at which the closed that lasted as many are no more
        than the never closed."""
        tail, p = 0, SPAN_PLACES + 1
        while p > 0 and tail + self.lasted[j][p] <= self.gone[j]:
            tail += self.lasted[j][p]
            p -= 1
        self.let_go_at[j] = p + 1

    def say(self, sym, learns):
        """The word moves on a symbol. As she hears (learns), how long letters last is counted and letters are let go."""
        now = self.heard
        if sym in self.opens:
            self.word.append([self.opens[sym], now])
        elif sym in self.shuts:
            j = self.shuts[sym]
            at = max((k for k, w in enumerate(self.word) if w[0] == j), default=None)
            if at is not None and (not learns or not self.grave[j] or self.grave[j][-1][0] < self.word[at][1]):
                while len(self.word) - 1 > at:   # the letters above it were never closed
                    q, opened = self.word.pop()
                    if learns:
                        self.grave[q].append((opened, (now - opened).bit_length()))
                        self.gone[q] += 1
                        self.weigh(q)
                        self.seen_through += 1
                q, opened = self.word.pop()
                if learns:
                    self.lasted[j][(now - opened).bit_length()] += 1
                    self.weigh(j)
            elif learns and self.grave[j]:       # its letter was let go: taken back, a place past where it was let go at most
                opened, places = self.grave[j].pop()
                self.gone[j] -= 1
                self.lasted[j][min((now - opened).bit_length(), places + 1)] += 1
                self.weigh(j)
                self.taken_back += 1
            elif learns:
                self.alone += 1
        k = 0
        while learns and k < len(self.word):
            j, opened = self.word[k]
            if (now - opened).bit_length() >= self.let_go_at[j]:
                self.word.pop(k)
                self.grave[j].append((opened, (now - opened).bit_length()))
                self.gone[j] += 1
                self.weigh(j)
                self.let_go += 1
            else:
                k += 1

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
        self.rows[self.innermost()][sym] += 1   # counted at the innermost letter, before the word moves
        self.say(sym, True)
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
                a, b = i // K, i % K
                if not any(x in self.opens or x in self.shuts for x in (a, b)):   # a kind is a letter of the first pair kept with it
                    self.opens[a] = self.shuts[b] = len(self.letters)
                    self.letters.append(i)
                    self.lasted.append([0] * (SPAN_PLACES + 2))
                    self.gone.append(0)
                    self.grave.append([])
                    self.let_go_at.append(1)
                    self.rows = [[0] * K for _ in range(len(self.letters) + 1)]   # laid anew: what was counted did not know it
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
        """A new prompt: every pair at its start and nothing open."""
        K = self.kinds
        self.fore, self.back, self.word = [0] * (K * K), [0] * (K * K), []

    def follow(self, sym):
        """A symbol she wrote: the levels and the word move, and nothing is counted or let go."""
        self.move(sym)
        self.say(sym, False)

    def tilts(self):
        """Every kind's tilt under the word, to 2^-16: its share after the innermost letter over its share after any. A closer
        whose letter is not the innermost has next to no share, and the innermost letter's closer more than its own."""
        K = self.kinds
        if not self.letters:
            return [ONE] * K
        whole = [sum(r[x] for r in self.rows) for x in range(K)]
        low = above_nought(share(whole, [ONE // K] * K))
        at = share(self.rows[self.innermost()], low)
        return [(a << FRACTION) // b for a, b in zip(at, low)]


RING_PLACES = 61
FIELD = (1 << RING_PLACES) - 1   # a ring of 2^61 - 1 places: that many has no factor, so every place but nought has an inverse


class Steps:
    """State that kinds step. A counter is a state two kinds move, one each way; a ring is one every symbol moves by one. Here
    every kind has a step of its own on one line, and a step is rigid: the same wherever the state stands. So one hearing of
    a kind's step fixes it for every state, which a context that has to be heard itself cannot do.

    The steps are not tried one by one, for every kind has its own: they are solved. A try is two kinds, one that rests the
    state and one after which the world says where it is. Between two rests, what is heard before the second kind is a
    history and what follows it is a label; the try's claim is one equation a history, its kinds' steps sum to its label's
    place. The equations are kept in echelon on a ring of 2^61 - 1 places, and a place is what is left of a history, or of a
    label, when every equation heard has been taken from it. A stretch heard for the first time whose history's place is its
    label's was foretold: the steps said its label before it was heard (a sum the other way round is one). A history whose place is another label's breaks the try, as do two labels at one place.
    A try is kept when what it foretold, each label the places it takes to say one of the labels, is more than its name. A
    kind is tried as a rest while what is heard between two of it stays within the binary places of what she has heard, and
    a try while its histories are within those places squared.

    One line cannot hold two conventions: a sum and a product of the same two kinds would put two labels at one place. So a
    try may have a third kind, a mark, that says which line: only the stretches whose history holds the mark are its, and
    the kinds before the mark and after it have steps of their own. Under a mark that adds they come out the same; under
    one that takes away, the second the first turned round. The mark is one more name to pay for."""

    def __init__(self, kinds):
        self.kinds, self.heard = kinds, 0
        self.count = [0] * kinds
        self.since = [None] * kinds        # by rest kind: what was heard since the last of it; None before the first, or past the bound
        self.rest_dead = [False] * kinds
        self.tries, self.kept = {}, []     # by (rest, reveal); the kept ones in the order kept
        self.line = []                     # what was heard or written since the prompt began, for the kept tries

    def reduced(self, t, v):
        """What is left of a vector (place by column) when every equation of the try has been taken from it."""
        v = dict(v)
        for pivot, row in t["rows"]:
            c = v.get(pivot, 0)
            if c:
                for col, val in row:
                    w = (v.get(col, 0) - c * val) % FIELD
                    if w:
                        v[col] = w
                    else:
                        v.pop(col, None)
        return tuple(sorted(v.items()))

    def named(self, t, history):
        """The label at a history's place, or None."""
        left = self.reduced(t, history)
        for j, mark in enumerate(t["marks"]):
            if mark == left:
                return j
        return None

    def learn(self, t, history, label):
        K = self.kinds
        if label not in t["label_at"]:
            t["label_at"][label] = len(t["labels"])
            t["labels"].append(label)
            t["marks"].append(None)
        j = t["label_at"][label]
        said = self.named(t, history)
        if said == j:
            t["foretold"] += 1           # the steps said this label before it was heard
            return
        if said is not None:
            t["dead"] = True             # one place, two labels
            return
        v = dict(history)
        v[K + K + j] = (v.get(K + K + j, 0) - 1) % FIELD
        left = self.reduced(t, v)
        pivot, lead = left[0]
        inverse = pow(lead, FIELD - 2, FIELD)
        row = tuple((col, val * inverse % FIELD) for col, val in left)
        at = 0
        while at < len(t["rows"]) and t["rows"][at][0] < pivot:
            at += 1
        t["rows"].insert(at, (pivot, row))
        t["marks"] = [self.reduced(t, {K + K + i: 1}) for i in range(len(t["labels"]))]
        if len(set(t["marks"])) < len(t["marks"]):
            t["dead"] = True             # two labels at one place

    def history(self, before, m):
        """A history as a vector: how many of each kind, the kinds after the mark (where the try has one) in columns of
        their own. None where the try has a mark and the history does not hold it."""
        K, tally = self.kinds, {}
        if m == K:
            for k in before:
                tally[k] = tally.get(k, 0) + 1
        else:
            if m not in before:
                return None
            q = before.index(m)
            for k in before[:q]:
                tally[k] = tally.get(k, 0) + 1
            for k in before[q + 1:]:
                tally[K + k] = tally.get(K + k, 0) + 1
        return tuple(sorted(tally.items()))

    def stretch(self, z, seg):
        """A stretch between two of a rest kind: each kind in it is tried as the reveal, at its first place, with no mark
        and with each kind before it as the mark."""
        K, bound, firsts = self.kinds, self.heard.bit_length(), {}
        for i, r in enumerate(seg):
            firsts.setdefault(r, i)
        for r, i in sorted(firsts.items(), key=lambda ri: ri[1]):
            for m in [K] + [k for k, q in sorted(firsts.items(), key=lambda kq: kq[1]) if q < i]:
                t = self.tries.setdefault((z, r, m), {"pairs": set(), "labels": [], "label_at": {}, "marks": [], "rows": [],
                                                      "foretold": 0, "kept_at": 0, "dead": False})
                if t["dead"]:
                    continue
                history, label = self.history(seg[:i], m), tuple(seg[i + 1:])
                if (tuple(seg[:i]), label) in t["pairs"]:   # a stretch heard before says nothing new, and her contexts know it too
                    continue
                if len(t["pairs"]) >= bound * bound:
                    t["dead"] = True
                    continue
                t["pairs"].add((tuple(seg[:i]), label))
                self.learn(t, history, label)

    def follow(self, sym):
        """A symbol she wrote: the kept tries' line runs on, and nothing is learned."""
        self.line.append(sym)

    def rest(self):
        """A new prompt: every state at rest."""
        self.line = []

    def hear(self, sym):
        K = self.kinds
        self.heard += 1
        self.count[sym] += 1
        bound = self.heard.bit_length()
        self.line.append(sym)
        if len(self.line) > bound + bound:   # the kept tries need no more than a stretch
            del self.line[:len(self.line) - bound - bound]
        for z in range(K):
            if self.rest_dead[z] or not self.count[z]:
                continue
            if z == sym:
                if self.since[z]:
                    self.stretch(z, self.since[z])
                self.since[z] = []
            elif self.since[z] is not None:
                self.since[z].append(sym)
                if len(self.since[z]) > bound:
                    self.since[z] = None
                    if self.count[z] >= bound * bound:   # heard often enough to say: it is no rest
                        self.rest_dead[z] = True
                        for key in [key for key in self.tries if key[0] == z]:
                            self.tries[key]["dead"] = True
        self.kept = [key for key in self.kept if not self.tries[key]["dead"]]
        if self.heard & (self.heard - 1):
            return
        for key, t in sorted(self.tries.items()):
            if t["dead"] or t["kept_at"] or len(t["labels"]) < 2:
                continue
            name = ((K * (K - 1)).bit_length() + (K.bit_length() if key[2] < K else 0) + self.heard.bit_length()) << FRACTION
            if t["foretold"] * lg(len(t["labels"])) > name:
                t["kept_at"] = self.heard
                self.kept.append(key)

    def foretold(self, key):
        """Under a kept try, the kind its steps say comes next on the line since the last rest: None where they say nothing."""
        z, r, m = key
        t, line = self.tries[key], self.line
        if z in line:
            line = line[len(line) - line[::-1].index(z):]
        if r not in line:
            return None
        i = line.index(r)
        history = self.history(line[:i], m)
        j = self.named(t, history) if history is not None else None
        if j is None:
            return None
        label, written = t["labels"][j], tuple(line[i + 1:])
        if written != label[:len(written)]:
            return None                  # she has left the label
        return label[len(written)] if len(written) < len(label) else z

    def said(self):
        """The kind the kept tries say comes next: None where none says, or where two say different kinds."""
        kinds = set(self.foretold(key) for key in self.kept) - {None}
        return kinds.pop() if len(kinds) == 1 else None

    def tilts(self):
        """Every kind's tilt under the kept tries, to 2^-16: where they say what comes next, that kind one and every other
        nought. A kept try has foretold more than its name and has never been wrong, for one wrong label ends it; a tilt
        by odds counted from its record lost to a context that was sure and wrong (after `+ 8 = ` she had heard a 1 seven
        times in eight and a 9 never)."""
        said = self.said()
        return [ONE if said is None or x == said else 0 for x in range(self.kinds)]

    def worth(self, key, kind, unit, nought, after=False, back=False):
        """How many of the unit's step past nought's the kind's step is, where the equations say: None where they do not.
        The unit and nought are kinds before the mark; `after`: the kind is one after it; `back`: its step is asked the
        other way round (how many of the unit's it goes back)."""
        t, K = self.tries[key], self.kinds
        base = K if after else 0
        for w in range(self.heard.bit_length() * self.heard.bit_length()):
            v, sign = {}, (FIELD - 1 if back else 1)
            for col, val in ((base + kind, 1), (base + nought, FIELD - 1), (unit, (FIELD - w) * sign), (nought, w * sign)):
                v[col] = (v.get(col, 0) + val) % FIELD
            if not self.reduced(t, {col: val for col, val in v.items() if val}):
                return w
        return None


def schooled(reps):
    """A school of sums in six digits: a line is a digit, a plus (6), a digit, an equals (7), their sum in the six digits and
    a rest (8). Six of the 36 pairs are never said (the pairs a, b where a b + a + b leaves 2 over 5: the same either way
    round, each answer still said by another pair). The pairs said go round `reps` times, in orders that differ. Returns the
    stream, the pairs said and the pairs kept back."""
    held = [(a, b) for a in range(6) for b in range(6) if (a * b + a + b) % 5 == 2]
    said = [(a, b) for a in range(6) for b in range(6) if (a, b) not in held]
    steps, out = (1, 7, 11, 13, 17, 19, 23, 29), []
    for r in range(reps):
        for i in range(len(said)):
            a, b = said[(r + i * steps[r % len(steps)]) % len(said)]
            out += [a, 6, b, 7] + ([a + b] if a + b < 6 else [1, a + b - 6]) + [8]
    return out, said, held


def schooled_both(reps):
    """The school in six digits with sums and differences in one world: a line is a digit, a plus (6) or a minus (9), a
    digit, an equals (7), the answer and a rest (8); a difference below nought is a minus and how far below. The same six
    pairs are never said of either."""
    held = [(a, b) for a in range(6) for b in range(6) if (a * b + a + b) % 5 == 2]
    said = [(a, b) for a in range(6) for b in range(6) if (a, b) not in held]
    steps, out = (1, 7, 11, 13, 17, 19, 23, 29), []
    for r in range(reps):
        for i in range(len(said)):
            a, b = said[(r + i * steps[r % len(steps)]) % len(said)]
            out += [a, 6, b, 7] + ([a + b] if a + b < 6 else [1, a + b - 6]) + [8]
            a, b = said[(r + i * steps[(r + 3) % len(steps)]) % len(said)]
            out += [a, 9, b, 7] + ([a - b] if a >= b else [9, b - a]) + [8]
    return out, said, held


def strayed(n):
    """The nested stream with strays: past every thousand symbols an opener that is never closed, and past every fourth
    thousand a closer with nothing of its own to close. With each symbol, whether the stream's own brackets are all closed."""
    out, bare, stack = [], [], []
    for i in range(n):
        if i % 1000 == 500:
            out.append(2 * ((i // 1000) % 2))
            bare.append(not stack)
        if i % 4000 == 3750:
            out.append(2 * ((i // 4000) % 2) + 1)
            bare.append(not stack)
        r = (ones(i) * 3 + i) % 8
        if r < 2 and len(stack) < 4:
            stack.append(r)
            out.append(2 * r)
        elif r in (2, 3) and stack:
            out.append(2 * stack.pop() + 1)
        else:
            out.append(4 + stack.count(0) % 2 + 2 * (stack.count(1) % 2))
        bare.append(not stack)
    return out, bare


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
SPAN_PLACES = 64   # the binary places of a count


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
    c.rest()
    for y in (None, 0, 2, 0, 1, 3, 1):   # with nothing open, then as she opens three brackets and closes them
        if y is not None:
            c.follow(y)
        shown.append(" ".join(str(t) for t in c.tilts()))
    print("counters tilts=%s" % " | ".join(shown))
    c = Counters(8)
    seq, bare = strayed(16000)
    agree = both = 0
    for y, b in zip(seq, bare):
        c.hear(y)
        if c.letters:   # how often the word is empty when the stream's own brackets are all closed, and only then
            both += 1
            agree += b == (not c.word)
    print("counters word heard=%d letters=%s let_go=%d taken_back=%d seen_through=%d alone=%d open=%d let_go_at=%s agree=%d/%d" % (
        c.heard, ",".join("%d-%d" % (i // 8, i % 8) for i in c.letters), c.let_go, c.taken_back, c.seen_through, c.alone, len(c.word),
        ",".join(str(p) for p in c.let_go_at), agree, both))
    s = Steps(9)
    seq, said, held = schooled(40)
    for y in seq:
        s.hear(y)
    tried, dead = len(s.tries), sum(1 for t in s.tries.values() if t["dead"])
    print("steps heard=%d tried=%d dead=%d kept=%s" % (s.heard, tried, dead, ",".join(
        "%d-%d%s@%d(stretches=%d labels=%d equations=%d foretold=%d)" % (
            z, r, "-%d" % m if m < 9 else "", s.tries[z, r, m]["kept_at"], len(s.tries[z, r, m]["pairs"]), len(s.tries[z, r, m]["labels"]),
            len(s.tries[z, r, m]["rows"]), s.tries[z, r, m]["foretold"])
        for z, r, m in s.kept)))
    if s.kept:
        print("steps worth=%s" % ",".join(str(s.worth(s.kept[0], k, 1, 0)) for k in range(6)))
    right = []
    for pairs in (said, held):   # each pair asked: the digits, the plus and the equals followed, then what the tilts say most
        n = 0
        for a, b in pairs:
            s.rest()
            for y in (a, 6, b, 7):
                s.follow(y)
            wrote = []
            while len(wrote) < 4:
                y = s.said()
                if y is None or y == 8:
                    break
                wrote.append(y)
                s.follow(y)
            n += wrote == ([a + b] if a + b < 6 else [1, a + b - 6])
        right.append(n)
    print("steps wrote said=%d/%d unsaid=%d/%d" % (right[0], len(said), right[1], len(held)))
    s = Steps(10)
    seq, said, held = schooled_both(40)
    for y in seq:
        s.hear(y)
    print("steps both heard=%d tried=%d dead=%d kept=%s" % (s.heard, len(s.tries), sum(1 for t in s.tries.values() if t["dead"]), ",".join(
        "%d-%d%s@%d(stretches=%d labels=%d equations=%d foretold=%d)" % (
            z, r, "-%d" % m if m < 10 else "", s.tries[z, r, m]["kept_at"], len(s.tries[z, r, m]["pairs"]), len(s.tries[z, r, m]["labels"]),
            len(s.tries[z, r, m]["rows"]), s.tries[z, r, m]["foretold"])
        for z, r, m in s.kept)))
    for key in s.kept:   # what a digit after the mark is worth, forth and back, in the step from the first digit to the second
        if key[2] < 10:
            print("steps both mark=%d forth=%s back=%s" % (key[2], ",".join(str(s.worth(key, k, 1, 0, after=True)) for k in range(6)),
                                                             ",".join(str(s.worth(key, k, 1, 0, after=True, back=True)) for k in range(6))))
    right = []
    for op in (6, 9):
        for pairs in (said, held):
            n = 0
            for a, b in pairs:
                s.rest()
                for y in (a, op, b, 7):
                    s.follow(y)
                wrote = []
                while len(wrote) < 4:
                    y = s.said()
                    if y is None or y == 8:
                        break
                    wrote.append(y)
                    s.follow(y)
                if op == 6:
                    n += wrote == ([a + b] if a + b < 6 else [1, a + b - 6])
                else:
                    n += wrote == ([a - b] if a >= b else [9, b - a])
            right.append(n)
    print("steps both wrote plus said=%d/%d unsaid=%d/%d minus said=%d/%d unsaid=%d/%d" % (
        right[0], len(said), right[1], len(held), right[2], len(said), right[3], len(held)))


if __name__ == "__main__":
    main()
