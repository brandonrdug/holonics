#!/usr/bin/env python3
"""The rings' reference arithmetic: the lines `build/rings` must print, derived from Python's integers (docs/CONCEPTS.md, Rings).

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
from simplex import Medium, PLACES, TOLD, WAVE  # noqa: E402
from holarchy import Holarchy  # noqa: E402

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
        self.runs = self.best_was = 0    # the runs of kinds another symbol ended; the period that saved most at the doubling before
        self.in_run = False
        self.saying = None               # the figure held for the turn she is saying
        self.unsaid = False              # heard with nothing told or said of it: the figures are not mixed symbol by symbol
        self.ringed = [False] * ((1 << (kinds - 1).bit_length()) - 1)   # by node: the figures hold that band (the coarse one, once a
                                                                         # ring is kept on it)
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
        do, and only where fewer than half the whole turns began right after a symbol of none of the rings' kinds (a turn
        already bounded by what lies between is not lengthened); else it is kept above the turn, where its phase deals the
        figures."""
        self.settle()
        places, best, most, saved = self.places(), None, 0, 0
        name = (len(self.tried).bit_length() + self.heard.bit_length()) << FRACTION
        for i, (_, n, count) in enumerate(self.tried):
            d = i + 1
            if not n:
                continue
            with_phase = without = 0
            for p in range(places):                    # on the coarse band, whether a place is lit, as the figures hold it
                cell = [0, 0]
                for f in range(d):
                    at = (f * places + p) * 2
                    with_phase += said(count[at:at + 2])
                    cell = [cell[0] + count[at], cell[1] + count[at + 1]]
                without += said(cell)
            if without > with_phase + name and without - with_phase - name > most:
                best, most, saved = i, without - with_phase - name, without - with_phase
        now = best + 1 if best is not None else 0
        agreed = now and (not self.seen_other or (now == self.best_was and self.runs > 1))   # where others part the runs: kept
                                                                                              # once two runs ended, the doubling
                                                                                              # before agreeing
        self.best_was = now
        if not agreed:
            return
        phase, counted = self.tried[best][0], self.tried[best][1]
        figures = self.ground_code - self.code if self.ground_code > self.code else 0
        self.tried, self.ticks, self.best_was = [], 0, 0
        bounded = self.period and self.turns and 2 * sum(self.began_after.values()) >= self.turns   # half the whole turns or more
        if self.above or bounded or (self.scored and saved * self.scored <= figures * counted):     # began after another symbol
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
        self.ringed[0] = True                      # the figures hold the coarse band, the band their rings were found on
        self.lay()

    # ---- the figures -----------------------------------------------------------------------------------------------------

    # A kind is said a band at a time: its Gray code's binary places (the coarse band first, so neighbouring kinds differ in one
    # band), each band one of two at a node of the tree of bands already said. A band's cell is (the place, the node) and (the
    # place, what each ring holds there and the symbol before, each read at that band, the node): two kinds are one band, and
    # sixteen greys are four bands whose cells hold two counts where one cell of sixteen kinds held sixteen over every context
    # of sixteen. A kind's share is the product of its bands' shares along its path.

    def lay(self):
        """The figures start again over the rings as they now are."""
        self.n_places, self.contexts = self.places(), self.kinds ** (len(self.period) + 1)
        self.bands = (self.kinds - 1).bit_length()
        self.nodes, self.band_contexts = (1 << self.bands) - 1, 2 ** (len(self.period) + 1)
        if self.bands > 1:                         # below the coarse band, the digits' coarse places too
            self.band_contexts *= self.band_contexts
        self.figured = [n for n in range(self.nodes) if self.ringed[n]]   # the nodes the figures hold, their cells in this order
        self.g1 = [0] * (self.n_places * self.nodes * 2)
        self.g0 = [0] * (self.n_places * self.band_contexts * self.nodes * 2)
        self.n2, self.n3, self.held, self.held_at = [], [], [], []
        self.turn_heard, self.whole = [], False
        self.code = self.ground_code = self.scored = 0
        self.before, self.after, self.then, self.seen_other, self.began_after = {}, [], [], {}, {}   # names (below)
        self.other = self.closed = self.began = self.ended = None
        self.cut = 0
        self.waiting, self.turns, self.since_founded, self.wait_closed = [], 0, 0, False
        self.deal()

    def dealt(self, u, other):
        """What each figure is given before a turn: its share of the turns held at place u of the rings above, and below
        that its share of all turns, a figure not yet founded counted as one turn. A symbol that is none of the rings' kinds,
        heard just before the turn (other), deals them again (names, below). The figures' weights, and the unfounded one's."""
        total = sum(self.held)
        low, fresh = [(h << FRACTION) // (total + 1) for h in self.held], ONE // (total + 1)
        at = [h[u] for h in self.held_at]
        n, seen = sum(at), sum(1 for a in at if a)
        if n:
            low, fresh = [((a << FRACTION) + seen * b) // (n + seen) for a, b in zip(at, low)], seen * fresh // (n + seen)
        began = self.before.get(other) if other is not None else None
        if began:   # and above both, its share of the turns that began after the symbol just heard, where that was no kind of hers
            n, seen = sum(began.values()), len(began)
            low, fresh = [((began.get(c, 0) << FRACTION) + seen * b) // (n + seen) for c, b in enumerate(low)], seen * fresh // (n + seen)
        return [[min(max(w, 1), ONE - 1) << HALF, 0] for w in low], [min(max(fresh, 1), ONE - 1) << HALF, 0]

    def deal(self):
        self.weight, self.fresh = self.dealt(self.upper_place(), self.other)
        self.live, self.live_fresh = [list(w) for w in self.weight], list(self.fresh)   # the weights as the turn is heard or said

    def figure_contexts(self):
        """A figure's contexts: the coarse band's alone where it holds no finer band, else every band's."""
        return self.band_contexts if any(self.ringed[1:]) else 2 ** (len(self.period) + 1)

    def band_context(self, k, band):
        """What each ring holds and the symbol before (k, a number in the kinds' radix), each read at a band, and below the
        coarse band at the coarse band too."""
        out, digits = 0, len(self.period) + 1
        for i in range(digits):
            k, digit = divmod(k, self.kinds)
            g = digit ^ (digit >> 1)
            out |= (g >> band & 1) << i
            if band + 1 < self.bands:
                out |= (g >> (self.bands - 1) & 1) << (digits + i)
        return out

    def path(self, y):
        """A kind's bands, the coarse one first: (node, band, which of two) along its Gray code."""
        g, n, out = y ^ (y >> 1), 0, []
        for band in range(self.bands - 1, -1, -1):
            bit = g >> band & 1
            out.append((n, band, bit))
            n = 2 * n + 1 + bit
        return out

    def by_bands(self, node_shares):
        """Every kind's share from its bands': the product along its path."""
        out = []
        for y in range(self.kinds):
            v = ONE
            for n, band, bit in self.path(y):
                v = v * node_shares[n][bit] >> FRACTION
            out.append(max(v, 1))
        return out

    def shares(self, p, k):
        """The ground's shares at a place and in a context there: each band's at the place and in its context, and every
        kind's (the product of its bands')."""
        cell, H = [], len(self.figured)
        for n in range(self.nodes):
            band = self.bands - 1 - (n + 1).bit_length() + 1
            bcv = self.band_context(k, band)
            at, bc = (p * self.nodes + n) * 2, (p * self.band_contexts + bcv) * self.nodes + n
            p1 = above_nought(share(self.g1[at:at + 2], [ONE // 2] * 2))
            pg = above_nought(share(self.g0[bc * 2:bc * 2 + 2], p1))
            r = self.figured.index(n) if self.ringed[n] else None   # a figure's cells, at the nodes it holds
            cell.append((p1, pg, None if r is None else (p * H + r) * 2, None if r is None else ((p * self.figure_contexts() + bcv) * H + r) * 2))
        return cell, self.by_bands([pg for _, pg, _, _ in cell])

    def figure_shares(self, c, p, k, cell, pg):
        """A figure's shares: its own at the bands it holds, the ground's at the rest."""
        return self.by_bands([above_nought(share(self.n3[c][bc:bc + 2], junction(share(self.n2[c][at:at + 2], p1), pg_n, p1)))
                              if at is not None else pg_n for p1, pg_n, at, bc in cell])

    def count(self, c, p, k, y):
        """One count more for kind y at a place and in a context there, in each band along its path: in the ground and in
        figure c."""
        H = len(self.figured)
        for n, band, bit in self.path(y):
            bcv = self.band_context(k, band)
            at, bc = (p * self.nodes + n) * 2 + bit, ((p * self.band_contexts + bcv) * self.nodes + n) * 2 + bit
            self.g1[at] += 1
            self.g0[bc] += 1
            if self.ringed[n]:                         # the figure's cells only at the nodes it holds
                r = self.figured.index(n)
                self.n2[c][(p * H + r) * 2 + bit] += 1
                self.n3[c][((p * self.figure_contexts() + bcv) * H + r) * 2 + bit] += 1

    def score_turn(self, turn, weight, fresh):
        """A whole turn scored by every figure, symbol by symbol, from the weights it was dealt (a mantissa of a span's upper
        half and its moves up a quarter span): by symbol the mixture's drive and the ground's share, and the weights after."""
        K, drives, grounds = self.kinds, [], []
        for p, k, y in turn:
            p1, pg = self.shares(p, k)
            q = [self.figure_shares(c, p, k, p1, pg) for c in range(len(weight))]
            low = min([e for _, e in weight] + [fresh[1]])
            lined = [aligned(m, e - low) for m, e in weight]
            drives.append([sum(a * s[x] for a, s in zip(lined, q)) + aligned(fresh[0], fresh[1] - low) * pg[x] for x in range(K)])
            grounds.append(pg[y])
            weight, fresh = [stepped(w, s[y]) for w, s in zip(weight, q)], stepped(fresh, pg[y])
        return drives, grounds, weight + [fresh]

    def taken(self, turn, drives, grounds):
        """The mouth takes each symbol by the mixture, and what it cost is kept, beside what the ground alone would cost."""
        for (_, _, y), drive, g in zip(turn, drives, grounds):
            self.mouth.take(drive, y)
            self.code += lg(sum(drive)) - lg(drive[y])
            self.ground_code += FRACTION * ONE - lg(g)
            self.scored += 1

    def chosen(self, fin):
        """The figure that scored a turn best, or none (the last) where none beat the ground."""
        F = c = len(fin) - 1
        for i in range(F):
            if above(fin[i], fin[c]) if c < F else not above(fin[F], fin[i]):
                c = i
        return c

    def close(self, turn, fin, upper, began, after, then):
        """It joins the figure that scored it best, or founds one where none beat the ground."""
        F = len(self.held)
        self.ended = [list(w) for w in fin[:F]]   # what each figure scored the whole turn: they name it together (names)
        c = self.chosen(fin)
        self.since_founded = 0 if c == F else self.since_founded + 1
        if c == F:
            self.n2.append([0] * (self.n_places * len(self.figured) * 2))
            self.n3.append([0] * (self.n_places * self.figure_contexts() * len(self.figured) * 2))
            self.held_at.append([0] * self.upper_places())
            self.held.append(0), self.after.append({}), self.then.append(0)
        self.held[c] += 1
        self.held_at[c][upper] += 1
        self.then[c] += then
        self.turns += 1
        for p, k, y in turn:
            self.count(c, p, k, y)
        if began is not None:   # the turn began after a symbol that was none of the rings' kinds
            self.before.setdefault(began, {})[c] = self.before.get(began, {}).get(c, 0) + 1
            self.began_after[began] = self.began_after.get(began, 0) + 1
        if after is not None:
            self.after[c][after] = self.after[c].get(after, 0) + 1
        self.closed = c

    # Heard in order with nothing told or said of it (unsaid), whole turns wait and are scored a batch at once against the
    # figures as they stand: as many as have closed since a figure was last founded, and no more than a figure holds on the
    # whole; one at a time where what is heard is told or said. A turn that founds one ends the batch, and those after it
    # wait to be scored again.

    def wait_turn(self):
        batch = min(self.since_founded, self.turns // len(self.held) if self.held and self.unsaid else 1)
        self.waiting.append((self.turn_heard, [self.upper_place(), self.began, None, 0]))
        self.closed, self.wait_closed = None, True
        if len(self.waiting) >= max(batch, 1):
            self.settle_once()

    def settle_once(self):
        F, scores = len(self.held), []
        for turn, (u, began, _, _) in self.waiting:
            weight, fresh = self.dealt(u, began)
            scores.append(self.score_turn(turn, weight, fresh))
        done = 0
        while done < len(self.waiting) and self.chosen(scores[done][2]) != F:
            done += 1
        done += done < len(self.waiting)           # the turn that founds one joins too
        for b in range(done):                     # each taken by the mouth, then joined
            self.taken(self.waiting[b][0], scores[b][0], scores[b][1])
            self.close(self.waiting[b][0], scores[b][2], *self.waiting[b][1])
        self.waiting = self.waiting[done:]
        if self.waiting or not self.wait_closed:
            self.closed = None                     # the last turn heard still waits, or something followed it
        self.wait_closed = self.wait_closed and bool(self.waiting)

    def settle(self):
        """Every turn waiting scored and joined."""
        while self.waiting:
            self.settle_once()

    # ---- as a knower of a medium's symbols ---------------------------------------------------------------------------------
    # The figures score a whole turn at its carry (score), each symbol by the weights the symbols before it left. The same
    # weights kept as the turn is heard are what the figures know before each symbol comes: their mixture's share of every
    # kind at this place is the rings' saying. It is a share of its own and no tilt (beside): the figures' shares already
    # count the symbol before, as the medium's contexts do, and a tilt multiplied onto the contexts' flow would count it twice.
    #
    # Names. A symbol that is none of the rings' kinds does not turn them. It rests them: a raster comes as pixels on end,
    # and what follows such a symbol begins a turn at its first place (so a ring's phase, which has no first place of its
    # own, takes one from the text beside the raster). And it is heard. Each figure counts the symbol its turns began after and the symbol that followed them at once, and each
    # such symbol how often a turn began after it. So a symbol heard just before a turn deals the figures by the turns that
    # began after it; when a turn has closed, the figure it joined says which symbols follow, and a pixel only as often as
    # one followed its turns; and after a symbol that is no pixel the rings say a pixel as often as a turn began after it.
    beside = True
    hers = True                                   # the figure she holds for a turn she says is hers to fix: its share held whole

    def holds(self):
        """A figure held for the turn she is saying, the turn not closed."""
        return self.saying is not None and self.closed is None

    def other_heard(self, s, learns):
        """A symbol that is none of the rings' kinds, heard (learns) or her own: counted where it follows a turn. It rests
        the rings: what comes after it begins a turn at its first place, a turn cut short let go, and the figures are dealt
        by it."""
        if learns:
            if self.in_run:                        # a run of kinds ended
                self.runs, self.in_run = self.runs + 1, False
            self.seen_other[s] = self.seen_other.get(s, 0) + 1
            self.cut += bool(self.place())         # it cut a turn short
            if self.closed is not None and self.ended is not None:
                self.after[self.closed][s] = self.after[self.closed].get(s, 0) + 1
            if self.wait_closed:
                self.waiting[-1][1][2] = s
        self.other, self.closed, self.saying, self.wait_closed = s, None, None, False
        self.at, self.turn_heard, self.whole = [0] * len(self.at), [], bool(self.period)
        self.deal()

    def mix(self):
        """The figures' mixture at the place she is at, by what each has scored of the turn so far: its drive for every kind,
        each figure's shares, and the ground's."""
        K = self.kinds
        p, k = self.place(), self.context()
        p1, pg = self.shares(p, k)
        q = [self.figure_shares(c, p, k, p1, pg) for c in range(len(self.held))]
        low = min([e for _, e in self.live] + [self.live_fresh[1]])
        lined = [aligned(m, e - low) for m, e in self.live]
        drive = [sum(a * s[x] for a, s in zip(lined, q)) + aligned(self.live_fresh[0], self.live_fresh[1] - low) * pg[x] for x in range(K)]
        return drive, q, pg

    def moved(self, y):
        """The weights step on a symbol of the turn, heard or her own."""
        if self.period:
            _, q, pg = self.mix()
            self.live = [stepped(w, s[y]) for w, s in zip(self.live, q)]
            self.live_fresh = stepped(self.live_fresh, pg[y])

    def says(self):
        """As a knower: each kind's share under the figures at this place, to 2^-16, and where a turn has just closed the
        shares of the symbols that follow its figure (names, above); the state says which of the three it is. Nothing at
        all before a ring is kept and a figure founded."""
        if not (self.period and self.held):
            return None
        if self.closed is None and self.other is not None and not self.place() and not self.began_after.get(self.other, 0):
            return None                            # after a symbol no turn ever began after: no pixel, and no share to lend
        drive, q, _ = self.mix()
        if self.saying is not None:
            drive = q[self.saying]                 # as she says a turn one figure is held for it, as when the rings write
        total, tilt = sum(drive), []
        down = max(total.bit_length() - (PLACES - FRACTION), 0)   # the drives moved down until one times 2^16 holds in a span
        for x in range(self.kinds):
            tilt.append(((drive[x] >> down) << FRACTION) // ((total >> down) or 1))
        names, state = {}, 0
        if self.closed is not None:                # a turn has just closed: the symbols that followed its figure's turns, and a
            names = self.naming()                  # pixel as often as one followed them
            if names:
                followed = sum(names.values())
                tilt, state = [t * (ONE - followed) // ONE if followed < ONE else 0 for t in tilt], 1
        elif self.other is not None and not self.place():   # a symbol that is no pixel: a turn begins as often as one did after it
            tilt, state = [t * self.began_after.get(self.other, 0) // self.seen_other.get(self.other, 1) for t in tilt], 2
        return (lambda sym: tilt[sym] if sym < self.kinds else names.get(sym, 0)), state

    def naming(self):
        """The shares of the symbols that follow the turn just closed, to 2^-16. One she said had one figure; one she heard,
        every figure by what it scored the whole turn."""
        if not self.ended:
            given = {self.closed: ONE}
        else:
            low = min(e for _, e in self.ended)
            given = {c: aligned(m, e - low) for c, (m, e) in enumerate(self.ended)}
            down = max(max(given.values()).bit_length() - HALF, 0)
            given = {c: a >> down for c, a in given.items() if a >> down}
        whole, names = 0, {}
        for c, a in given.items():
            met = sum(self.after[c].values()) + self.then[c]   # its turns that she heard something follow
            if met:
                whole += a
                for sym, n in self.after[c].items():
                    names[sym] = names.get(sym, 0) + a * n // met
        return {sym: (n << FRACTION) // whole for sym, n in names.items() if (n << FRACTION) // whole}

    def gate(self):
        """Whether one of the rings' kinds may come next, or another symbol, as a tilt for the door: nought for a kind of
        symbol that cannot come where she stands and one for the other. Which pixel and which name are matters of degree and
        are lent as shares (says); that a name comes when a turn has closed, and none inside a turn, is not a matter of
        degree. It forbids only what her counts have never seen: another symbol inside a turn where none ever cut one short;
        a pixel after a turn where none ever followed a turn of any figure that could be it, or another symbol where none
        did. Else it says nothing, and nothing after a symbol that is no pixel: the contexts hold that symbol and know what
        follows it, and in a text that is every moment."""
        if not (self.period and self.held and self.seen_other):
            return None
        pixel = None                               # whether a pixel is what cannot come
        if self.closed is not None:
            could = [self.closed] if not self.ended else range(len(self.ended))
            if not any(self.then[c] for c in could) and any(self.after[c] for c in could):
                pixel = True
            elif not any(self.after[c] for c in could) and any(self.then[c] for c in could):
                pixel = False
            state = 1
        elif self.other is not None and not self.place():
            return None                            # after another symbol the contexts know what follows it: nothing to forbid
        else:
            if not self.cut:
                pixel = False
            state = 0
        if pixel is None:
            return None
        return (lambda sym: 0 if (sym < self.kinds) == pixel else ONE), state

    def follow(self, sym):
        """Her own symbol: the weights step and the rings turn, and nothing is counted. A figure is held for the turn she is
        saying: picked by the mouth's remainder from the weights as they stand, when she begins and at each carry."""
        if sym >= self.kinds:
            self.other_heard(sym, False)
            return
        self.other = self.closed = None
        if self.saying is None and self.period and self.held:
            self.saying = self.mouth.pick([aligned(m, e - min(e for _, e in self.live)) for m, e in self.live])
        self.moved(sym)
        if self.turn(sym) == len(self.period) and self.period:
            said = self.saying
            self.turn_above()
            self.whole = True
            self.deal()
            self.saying = self.mouth.pick([m >> HALF for m, _ in self.weight]) if self.held else None
            self.closed, self.ended = said, None   # the figure she has just said: its name may follow

    def heed(self, sym):
        """The world's symbol as she is asked: the weights step and the rings turn as when she hears, and a whole turn closed is
        named by what each figure scored of it and joins none; nothing is counted."""
        if sym >= self.kinds:
            self.other_heard(sym, False)
            return
        self.other = self.closed = self.saying = None
        self.moved(sym)
        if self.turn(sym) == len(self.period) and self.period:
            if self.whole and self.held:
                c = 0
                for i, w in enumerate(self.live):
                    if above(w, self.live[c]):
                        c = i
                self.closed, self.ended = c, [list(w) for w in self.live]
            self.turn_above()
            self.whole = True
            self.deal()

    def rest(self):
        """A new prompt: the figures are dealt afresh. The rings keep their places, for a ring has no first place to go back
        to: its phase is the count of what it has heard and said. The turn already begun is not a whole one to learn."""
        self.whole, self.turn_heard, self.saying = False, [], None
        self.other = self.closed = self.began = None
        self.deal()

    def hear(self, sym):
        K, places = self.kinds, self.n_places
        if sym >= K:
            self.other_heard(sym, True)
            return
        self.in_run = True
        if self.period and not self.place():
            self.began = self.other                # a turn begins: after the symbol just heard, where that was no kind of hers
        if self.closed is not None and self.ended is not None:
            self.then[self.closed] += 1            # a pixel followed the turn she heard at once
        if self.wait_closed:
            self.waiting[-1][1][3] += 1
        self.other = self.closed = None
        self.wait_closed = False
        if not self.unsaid:                        # the turn's running weights are for what is told or said as it is heard; what
            self.moved(sym)                        # the figures learn is scored of the whole turn, and is the same without them
        self.saying = None
        p, k = self.place(), self.context()
        if self.period and self.whole:  # kept for the carry, where the figures score the whole turn
            self.turn_heard.append((p, k, sym))
        # every period tried counts the symbol at its phase and the kept rings' place
        self.heard += 1
        tick = not self.period
        limit = min(self.ticks.bit_length() ** 2, root((self.heard << 1) // (places << 1)))   # the coarse band's two kinds fill a cell
        while len(self.tried) < limit:
            self.tried.append([0, 0, [0] * ((len(self.tried) + 1) * places * 2)])
        for t in self.tried:
            t[2][(t[0] * places + p) * 2 + self.path(sym)[0][2]] += 1   # the coarse band, whether the place is lit
            t[1] += 1
        if self.turn(sym) == len(self.period) and self.period:  # a whole turn closed
            if self.whole:
                self.wait_turn()
            self.turn_heard = []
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


class Gate:
    """The rings' second saying as a knower of its own (Rings.gate): a tilt, where the first is a share. It hears nothing
    itself; the rings it speaks for are heard as the knower before it."""

    def __init__(self, rings):
        self.rings = rings

    def says(self):
        return self.rings.gate()

    def hear(self, sym):
        pass

    def follow(self, sym):
        pass

    def rest(self):
        pass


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
        self.rise, self.fall = [0] * (kinds * kinds), [0] * (kinds * kinds)
        self.most = [0] * (kinds * kinds)                     # by pair: the most both its kinds were heard at one place since it rested
        self.table, self.counted, self.kept_at = {}, {}, {}   # by pair, lesser kind first: rows above the start, then below
        self.letters, self.opens, self.shuts = [], {}, {}     # the kept pairs in the word, and by kind which letter it opens or closes
        self.lasted, self.gone, self.let_go_at = [], [], []   # by letter
        self.rows = [[0] * kinds]                             # by (the innermost letter, nothing first; kind)
        self.let_go = self.taken_back = self.seen_through = self.alone = 0
        # A place's word: by kind how often heard there since a rest (a pair's level is its lesser kind's less its greater's),
        # what is open [letter, the place's clock when said], by letter those let go there, and the place's clock.
        self.here, self.places, self.longest = 0, {}, 0
        self.at, self.word, self.grave, self.clock = [0] * kinds, [], {}, 0

    def enter(self, k):
        """Place k's word becomes the one heard, followed and told."""
        if k == self.here:
            return
        self.places[self.here] = (self.at, self.word, self.grave, self.clock)
        self.at, self.word, self.grave, self.clock = self.places.pop(k, ([0] * self.kinds, [], {}, 0))
        self.here = k

    def innermost(self):
        """The word's row: nought with nothing open, else one more than the innermost letter."""
        return self.word[-1][0] + 1 if self.word else 0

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
        now = self.clock
        if sym in self.opens:
            self.word.append([self.opens[sym], now])
        elif sym in self.shuts:
            j = self.shuts[sym]
            at = max((k for k, w in enumerate(self.word) if w[0] == j), default=None)
            grave = self.grave.setdefault(j, [])
            if at is not None and (not learns or not grave or grave[-1][0] < self.word[at][1]):
                while len(self.word) - 1 > at:   # the letters above it were never closed
                    q, opened = self.word.pop()
                    if learns:
                        self.grave.setdefault(q, []).append((opened, (now - opened).bit_length()))
                        self.gone[q] += 1
                        self.weigh(q)
                        self.seen_through += 1
                q, opened = self.word.pop()
                if learns:
                    self.lasted[j][(now - opened).bit_length()] += 1
                    self.weigh(j)
            elif learns and grave:               # its letter was let go: taken back, a place past where it was let go at most
                opened, places = grave.pop()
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
                self.grave.setdefault(j, []).append((opened, (now - opened).bit_length()))
                self.gone[j] += 1
                self.weigh(j)
                self.let_go += 1
            else:
                k += 1

    def row(self, i):
        """A pair's level at the place as a row of its table: its start and above first, then below."""
        a, b = self.at[i // self.kinds], self.at[i % self.kinds]
        return a - b if a >= b else self.rise_room + b - a

    def hear(self, sym):
        K = self.kinds
        self.heard += 1
        self.clock += 1
        self.longest = max(self.longest, self.clock)
        bound = self.longest.bit_length()     # a level wanders over a place's own stream: the places of the longest one's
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
                    self.let_go_at.append(1)
                    self.rows = [[0] * K for _ in range(len(self.letters) + 1)]   # laid anew: what was counted did not know it
        self.bound_laid, self.rise_room = bound, bound
        fresh = {}
        for a in range(K):
            for b in range(a + 1, K):
                i = a * K + b
                within = self.rise[i] + self.fall[i] <= bound and self.most[i] >= bound * bound
                if within:   # its table laid again, at nought, over the new bound
                    fresh[i] = [0] * ((bound + bound + 1) * K)
                    self.counted[i] = 0
        self.table = fresh

    def kept(self):
        K = self.kinds
        return ["%d-%d@%d" % (i // K, i % K, at) for i, at in sorted(self.kept_at.items())]

    def move(self, sym):
        """Every pair's level moves on a symbol at the place: its kind is heard once more there, and a pair stands as far above
        its start or below as its two kinds' counts there are apart."""
        K = self.kinds
        self.at[sym] += 1
        a = self.at[sym]
        for other in range(K):
            if other == sym:
                continue
            i = min(sym, other) * K + max(sym, other)
            if a <= self.at[other]:                   # both its kinds heard as often here
                self.most[i] = max(self.most[i], a)
                continue
            if sym < other:   # the lesser kind raises the pair, the greater lowers it
                self.rise[i] = max(self.rise[i], a - self.at[other])
            else:
                self.fall[i] = max(self.fall[i], a - self.at[other])

    def rest(self):
        """A new prompt: every pair at its start and nothing open."""
        self.at, self.word = [0] * self.kinds, []

    def follow(self, sym):
        """A symbol she wrote: the levels and the word move, and nothing is counted or let go."""
        self.move(sym)
        self.say(sym, False)

    def says(self):
        """As a knower (Medium.tell): every kind's tilt under the word and the innermost letter as the kind of state; nothing
        while no pair is kept. A symbol past the kinds is not its to hear, and has a tilt of one."""
        if not self.letters:
            return None
        t = self.tilts()
        return (lambda sym: t[sym] if sym < self.kinds else ONE), self.innermost()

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
WHOLE, PLACED, PRODUCT = -2, -1, -3   # how a try reads a label: whole, as one name; by its places; as the product of the worths
                                       # before and after its mark; (a kind: by its places, turned after that kind)
SUM_BEFORE, PRODUCT_BEFORE, SUM_AFTER, PRODUCT_AFTER = -11, -12, -13, -14   # a code she holds read in another order: the label at
ORDERS = (SUM_BEFORE, PRODUCT_BEFORE, SUM_AFTER, PRODUCT_AFTER)              # the code's first place, and the history before the
                                                                             # mark (or after it) at its last


class Steps:
    """State that kinds step. A counter is a state two kinds move, one each way; a ring is one every symbol moves by one. Here
    every kind has a step of its own on one line, and a step is rigid: the same wherever the state stands. So one hearing of
    a kind's step fixes it for every state, which a context that has to be heard itself cannot do.

    The steps are not tried one by one, for every kind has its own: they are solved. A try names a kind that rests the
    state and a kind after which the world says where it is. Between two rests, what is heard before the second kind is a
    history and what follows it is a label, and the try claims one equation a stretch: the history's steps are the label's.
    A kind's step is by its place: how far it stands before the next boundary of the try. So a numeral is the sum of its
    digits' steps, a digit worth more the further it stands from the numeral's end, and a numeral never heard still has a
    place. The equations are kept in echelon on a ring of 2^61 - 1 places; a stretch heard for the first time whose
    equation the others already give was foretold (a sum the other way round is one).

    One line cannot hold two conventions: a sum and a product of the same two kinds would put two labels at one place. So a
    try may have a third kind, a mark, that says which line: only the stretches whose history holds the mark are its, and
    the kinds before the mark and after it have steps of their own. And a try says how it reads a label: whole, as one
    name with a place of its own (a product's answers are such: their places are not the sums of their digits'); by its
    places; or by its places with one kind that turns the kinds after it (a minus before a numeral).

    A try is kept when what it foretold, each label the places it takes to say one of the labels heard, is more than its
    name and what it got wrong, each label a half span (what its tell put on the kind it said above every other), and no two
    labels heard stand at one place. Where two do, it is mended by the one line to blame: a line no other line's equation
    leans on, without which no two labels stand at one place and the others name another label at its history. That line's
    label it got wrong, and its equations are solved again without it; one line is mended between two doublings. A kept try
    does not learn a label that would put two at one place: it got that label wrong. A try ends when its equations pass the
    binary places of what she has heard, squared, or two labels stand at one place with no one line to blame, or, kept, when
    what it got wrong passes what it foretold less its name. A stretch longer than the places is passed over, and what is
    heard past the places squared since a kind is no stretch of it. A rest and a reveal learn from a stretch only inside a
    run: where more of the rest's stretches in a row than the places have each held the reveal exactly once. A school is such
    a run and a text is not, so nearly nothing is tried in prose and code, and what a pair learned in a school is kept when
    the school gives way to a text. A rest and a reveal are tried no more once their stretches pass the places squared with
    no living try of theirs kept or having foretold more than the places. A kept try says what comes next: the label at the
    history's place, one heard or, where labels are read by their places, one built, the shortest first, from the kinds heard
    at each place from the right of any label. A reading with a turn learns every stretch of its mark, a label without the
    turn read by its places, and is weighed by the labels that hold its turn alone."""

    def __init__(self, kinds):
        self.kinds, self.heard = kinds, 0
        self.count = [0] * kinds
        # A place's line: by rest kind what was heard there since its last (None: no stretch running) and how many of its
        # stretches have ended there; what was heard or written since the prompt began; and by (rest, reveal) how many of the
        # rest's stretches in a row there have each held the reveal once, and the last that did.
        self.here, self.places = 0, {}
        self.since, self.turns, self.line, self.clean = [None] * kinds, [0] * kinds, [], {}
        self.pairs = {}                    # (rest, reveal) -> the stretches heard, each once, and how many of its tries live
        self.turned = {}                   # (rest, reveal, mark) -> the kinds its tries read a label as turned by
        self.tries, self.kept = {}, []     # by (rest, reveal, mark, how the label is read); the kept ones in the order kept
        self.slots, self.free_slots, self.n_dead = 0, 0, 0
        self.found = {}                    # by kept try, at this place: its learning then, the history last named, and its label
        self.learned = {}                  # by try: how often it has learned

    def enter(self, k):
        """Place k's line becomes the one heard, followed and told."""
        if k == self.here:
            return
        self.places[self.here] = (self.since, self.turns, self.line, self.clean, self.found)
        self.since, self.turns, self.line, self.clean, self.found = self.places.pop(k, ([None] * self.kinds, [0] * self.kinds, [], {}, {}))
        self.here = k

    # a column is (place from the right, segment, kind): segment 0 a history before its mark (or all of it), 1 after the mark,
    # 2 a label with no turn in it, 3 a label after its turn, 4 before it, 5 a label read whole (its place the label's number)
    def history(self, before, m):
        K, v = self.kinds, {}
        if m == K:
            parts = ((0, before),)
        else:
            if m not in before:
                return None
            q = before.index(m)
            parts = ((0, before[:q]), (1, before[q + 1:]))
        for seg, text in parts:
            for pos, k in enumerate(reversed(text)):
                v[(pos, seg, k)] = v.get((pos, seg, k), 0) + 1
        return v

    def label(self, t, lam, label):
        """A label as a vector; a label read whole takes the next number where it is new."""
        if lam == WHOLE:
            return {(t["labels"].setdefault(label, len(t["labels"])), 5, 0): 1}
        v = {}
        if lam == PLACED or lam not in label:
            parts = ((2, label),)
        else:
            q = label.index(lam)
            parts = ((4, label[:q]), (3, label[q + 1:]))
        for seg, text in parts:
            for pos, k in enumerate(reversed(text)):
                v[(pos, seg, k)] = v.get((pos, seg, k), 0) + 1
        return v

    def reduced(self, t, v):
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
        return v

    def less(self, a, b):
        v = dict(a)
        for col, val in b.items():
            w = (v.get(col, 0) - val) % FIELD
            if w:
                v[col] = w
            else:
                v.pop(col, None)
        return v

    def sound(self, t, lam):
        """No two labels heard at one place."""
        return self.collision(t, lam) is None

    def collision(self, t, lam):
        """The first two labels heard that stand at one place, or None."""
        left = {}
        for label in t["labels"]:
            mark = tuple(sorted(self.reduced(t, self.label(t, lam, label)).items()))
            if mark in left:
                return left[mark], label
            left[mark] = label
        return None

    def lines(self, key, t):
        """The stretches a try has heard, each once, the shorter first, less the ones it got wrong: with their equations,
        history less label."""
        z, r, m, lam = key
        out = []
        for seg, i in sorted(self.pairs[z, r]["heard"], key=lambda si: (len(si[0]), si[0])):
            if (seg, i) in t["wrongs"]:
                continue
            history = self.history(list(seg[:i]), m)
            if history is not None:
                out.append(((seg, i), self.less(history, self.label(t, lam, tuple(seg[i + 1:])))))
        return out

    def solve(self, eqs):
        """Equations in echelon, each row with the lines it is made of; and the lines another line's equation leans on."""
        rows, made, leaned = [], [], set()
        for n, eq in enumerate(eqs):
            v, p = self.leaning(rows, made, eq, {n: 1})
            if not v:
                leaned |= set(b for b in p if b != n)
                continue
            pivot = min(v)
            inverse = pow(v[pivot], FIELD - 2, FIELD)
            at = 0
            while at < len(rows) and rows[at][0] < pivot:
                at += 1
            rows.insert(at, (pivot, tuple(sorted((col, val * inverse % FIELD) for col, val in v.items()))))
            made.insert(at, {b: val * inverse % FIELD for b, val in p.items()})
        return rows, made, leaned

    @staticmethod
    def leaning(rows, made, v, p):
        v, p = dict(v), dict(p)
        for (pivot, row), lines in zip(rows, made):
            c = v.get(pivot, 0)
            if not c:
                continue
            for col, val in row:
                w = (v.get(col, 0) - c * val) % FIELD
                if w:
                    v[col] = w
                else:
                    v.pop(col, None)
            for b, val in lines.items():
                w = (p.get(b, 0) - c * val) % FIELD
                if w:
                    p[b] = w
                else:
                    p.pop(b, None)
        return v, p

    def mend(self, key, t, apart):
        """Two labels at one place, mended by the one line to blame: a line no other line's equation leans on, without which
        no two labels stand at one place and the others name another label at its history. True where one is found: it is a
        label got wrong, and the try's equations are solved again without it."""
        lam = key[3]
        heard = self.lines(key, t)
        rows, made, leaned = self.solve([eq for _, eq in heard])
        v, p = self.leaning(rows, made, self.less(self.label(t, lam, apart[0]), self.label(t, lam, apart[1])), {})
        for b in sorted(b for b in p if b not in leaned):
            t["rows"] = self.solve([eq for n, (_, eq) in enumerate(heard) if n != b])[0]
            t.pop("digits", None)
            (seg, i), m = heard[b][0], key[2]
            if self.sound(t, lam) and self.named(key, self.history(list(seg[:i]), m)) not in (None, tuple(seg[i + 1:])):
                t["wrongs"].add(heard[b][0])
                t["wrong"] += 1
                self.learned[key] = self.learned.get(key, 0) + 1
                return True
        t["rows"] = rows
        t.pop("digits", None)
        self.learned[key] = self.learned.get(key, 0) + 1
        return False

    def worth_keeping(self, key, t, name):
        """What a try foretold less what it got wrong, in places, past its name: a label foretold saves the places one of its
        labels takes, and a label got wrong costs what her tell put on the kind it said above every other, a half span."""
        return t["foretold"] * lg(len(t["labels"])) > name + (t["wrong"] * HALF << FRACTION)

    def half_collides(self, t, lam, eqs, mode, side):
        rows = []
        for k, eq in enumerate(eqs):
            take = (((k >> (mode - 1)) & 1) == side) if mode else ((k >= (len(eqs) >> 1)) if side else (k < (len(eqs) >> 1)))
            if not take:
                continue
            v = self.reduced({"rows": rows}, eq)
            if not v:
                continue
            pivot = min(v)
            inv = pow(v[pivot], FIELD - 2, FIELD)
            row = tuple(sorted((col, val * inv % FIELD) for col, val in v.items()))
            q = 0
            while q < len(rows) and rows[q][0] < pivot:
                q += 1
            rows.insert(q, (pivot, row))
        return self.collision({"rows": rows, "labels": t["labels"]}, lam) is not None

    def unmendable_collision(self, key, t):
        lam = key[3]
        if len(t["labels"]) <= 1:
            return False, False
        if self.collision(t, lam) is None:
            return False, False
        heard = self.lines(key, t)
        eqs = [eq for _, eq in heard]
        n = len(eqs)
        for mode in (0, 1, 2):
            if n > 1 and self.half_collides(t, lam, eqs, mode, 0) and self.half_collides(t, lam, eqs, mode, 1):
                return True, True
        bound = self.heard.bit_length()
        if n > bound + bound:
            return False, True
        left, pairs = {}, []
        for label in t["labels"]:
            mark = tuple(sorted(self.reduced(t, self.label(t, lam, label)).items()))
            if mark in left:
                pairs.append((left[mark], label))
            else:
                left[mark] = label
        rows, made, leaned = self.solve(eqs)
        cand = {k for k in range(n) if k not in leaned}
        for a, b in pairs:
            if not cand:
                break
            _, p = self.leaning(rows, made, self.less(self.label(t, lam, b), self.label(t, lam, a)), {})
            cand &= set(p.keys())
        saveable = False
        for line in sorted(cand):
            without = self.solve([eq for k, eq in enumerate(eqs) if k != line])[0]
            if self.collision({"rows": without, "labels": t["labels"]}, lam) is None:
                saveable = True
                break
        return (not saveable), True

    def turned_prune(self, z, r, m):
        K, bound = self.kinds, self.heard.bit_length()
        pt = self.tries.get((z, r, m, PLACED))
        if pt is not None and pt["wrongs"]:
            return set(), False
        pair = self.pairs[z, r]
        heard, labels, label_list = [], {}, []
        for seg, i in sorted(pair["heard"], key=lambda si: (len(si[0]), si[0])):
            history = self.history(list(seg[:i]), m)
            if history is None:
                continue
            lab = tuple(seg[i + 1:])
            if lab not in labels:
                labels[lab] = len(labels)
                label_list.append(lab)
            heard.append((lab, self.less(history, self.label({"labels": labels}, PLACED, lab))))
        n = len(heard)
        if n <= 1 or len(label_list) <= 1 or n > bound + bound:
            return set(), False
        eqs = [eq for _, eq in heard]
        rows, made, _ = self.solve(eqs)
        dummy = {"rows": rows, "labels": labels}
        left, pairs = {}, []
        for lab in label_list:
            mark = tuple(sorted(self.reduced(dummy, self.label(dummy, PLACED, lab)).items()))
            if mark in left:
                pairs.append((left[mark], lab))
            else:
                left[mark] = lab
        if not pairs:
            return set(), False
        supps, has_chars, in_any = [], [], set()
        for a, b in pairs:
            _, p = self.leaning(rows, made, self.less(self.label(dummy, PLACED, b), self.label(dummy, PLACED, a)), {})
            s_q = set(p.keys())
            supps.append(s_q)
            c_q = {x for x in a if x < K} | {x for x in b if x < K}
            for ek in s_q:
                c_q |= {x for x in heard[ek][0] if x < K}
            has_chars.append(c_q)
            in_any |= c_q
        unseen_dead = not set.intersection(*supps)
        dead_c, every = set(), unseen_dead
        for c in range(K):
            if c not in in_any:
                if unseen_dead:
                    dead_c.add(c)
                continue
            untouched = [supps[q] for q in range(len(pairs)) if c not in has_chars[q]]
            if untouched and not set.intersection(*untouched):
                dead_c.add(c)
            else:
                every = False
        return dead_c, every

    def try_dies(self, key):
        t = self.tries.get(key)
        if t is None or t["dead"]:
            return
        kept = bool(t["kept_at"])
        t["dead"] = True
        self.n_dead += 1
        pair = self.pairs[key[0], key[1]]
        pair["live"] -= 1
        if not kept:
            del self.tries[key]
            if not pair["dead"]:
                pair["ended"].add((key[2], key[3]))
            self.free_slots += 1

    def try_of(self, z, r, m, lam):
        pair = self.pairs[z, r]
        if lam >= 0 and (m, None) in pair["ended"]:
            return None
        if (m, lam) in pair["ended"]:
            return None
        key = (z, r, m, lam)
        if key not in self.tries:
            if self.free_slots:
                self.free_slots -= 1
            else:
                self.slots += 1
            self.tries[key] = {"rows": [], "labels": {}, "foretold": 0, "kept_at": 0, "dead": False,
                               "wrong": 0, "wrongs": set(), "collided": False, "col_at": 0, "col_wait": 0}
            pair["tries"] += 1
            pair["live"] += 1
            if lam >= 0:
                self.turned.setdefault((z, r, m), []).append(lam)
        return self.tries[key]

    def pair_has_base(self, z, r, m):
        pair = self.pairs[z, r]
        return ((z, r, m, WHOLE) in self.tries or (z, r, m, PLACED) in self.tries
                or (m, WHOLE) in pair["ended"] or (m, PLACED) in pair["ended"])

    def spawn_base_one(self, z, r, m, lam, trigger):
        pair = self.pairs[z, r]
        t = {"rows": [], "labels": {}, "foretold": 0, "kept_at": 0, "dead": False,
             "wrong": 0, "wrongs": set(), "collided": False, "col_at": 0, "col_wait": 0}
        key = (z, r, m, lam)
        for seg, i in sorted(pair["heard"], key=lambda si: (len(si[0]), si[0])):
            if (seg, i) == trigger:
                continue
            if t["dead"]:
                break
            history = self.history(list(seg[:i]), m)
            if history is None:
                continue
            self.learn(key, t, history, tuple(seg[i + 1:]), (seg, i), check=False)
        if not t["dead"]:
            seg, i = trigger
            history = self.history(list(seg[:i]), m)
            if history is not None:
                self.learn(key, t, history, tuple(seg[i + 1:]), trigger, check=True)
        if t["dead"]:
            pair["ended"].add((m, lam))
            self.n_dead += 1
            return
        if self.free_slots:
            self.free_slots -= 1
        else:
            self.slots += 1
        self.tries[key] = t
        pair["tries"] += 1
        pair["live"] += 1

    def placed_blocked(self, z, r, m):
        pair = self.pairs[z, r]
        if (m, PLACED) in pair["ended"]:
            return True
        pt = self.tries.get((z, r, m, PLACED))
        return pt is not None and (pt["dead"] or bool(pt["wrong"]))

    def spawn_turned_one(self, z, r, m, c):
        pair = self.pairs[z, r]
        t = {"rows": [], "labels": {}, "foretold": 0, "kept_at": 0, "dead": False,
             "wrong": 0, "wrongs": set(), "collided": False, "col_at": 0, "col_wait": 0}
        key = (z, r, m, c)
        for seg, i in sorted(pair["heard"], key=lambda si: (len(si[0]), si[0])):
            if t["dead"]:
                break
            history = self.history(list(seg[:i]), m)
            if history is None:
                continue
            self.learn(key, t, history, tuple(seg[i + 1:]), (seg, i), check=False)
        bound = self.heard.bit_length()
        if not t["dead"] and len(t["labels"]) > 1 and len(t["rows"]) >= bound:
            t["col_at"] = len(t["rows"]) + len(t["labels"])
            dies, col = self.unmendable_collision(key, t)
            t["collided"] = t["collided"] or col
            if dies:
                t["dead"] = True
            else:
                t["col_wait"] = (bound + bound) if col else bound
        return None if t["dead"] else t

    def spawn_turned(self, z, r, m, c):
        pair = self.pairs[z, r]
        if (m, None) in pair["ended"] or (m, c) in pair["ended"] or (z, r, m, c) in self.tries:
            return
        hits = 0
        for seg, i in pair["heard"]:
            if m < self.kinds and m not in seg[:i]:
                continue
            if c in seg[i + 1:]:
                hits += 1
                if hits > 1:
                    break
        if hits <= 1:
            return
        built = self.spawn_turned_one(z, r, m, c)
        if built is None:
            pair["ended"].add((m, c))
            self.n_dead += 1
            return
        if self.free_slots:
            self.free_slots -= 1
        else:
            self.slots += 1
        self.tries[(z, r, m, c)] = built
        pair["tries"] += 1
        pair["live"] += 1
        self.turned.setdefault((z, r, m), []).append(c)

    def spawn_turned_all(self, z, r, m):
        pair = self.pairs[z, r]
        if pair["dead"] or (m, None) in pair["ended"]:
            return False
        dead_c, all_dead = self.turned_prune(z, r, m)
        if all_dead:
            pair["ended"].add((m, None))
            return False
        hits = {}
        for seg, i in pair["heard"]:
            if m < self.kinds and m not in seg[:i]:
                continue
            for c in set(seg[i + 1:]):
                if c < self.kinds:
                    hits[c] = hits.get(c, 0) + 1
        spawned = False
        for c in range(self.kinds):
            if c in dead_c:
                if hits.get(c, 0):
                    pair["ended"].add((m, c))
            elif hits.get(c, 0) > 1:
                before = (z, r, m, c) in self.tries
                self.spawn_turned(z, r, m, c)
                if not before and (z, r, m, c) in self.tries:
                    spawned = True
        return spawned

    def in_held_domain(self, t, history):
        held = {col for _, row in t["rows"] for col, _ in row}
        held_k = {col[2] for col in held if col[1] < 2}
        only0 = {}
        for seg in (0, 1):
            at0 = {col[2] for col in held if col[0] == 0 and col[1] == seg}
            if len(at0) == 1:
                only0[seg] = next(iter(at0))
        for col in history:
            if col[0] == 0 and col[1] in only0 and col[2] != only0[col[1]]:
                return False
            if col[2] not in held_k:
                return False
        return True

    def learn(self, key, t, history, label, at, check=True):
        lam, bound = key[3], self.heard.bit_length()
        if t["kept_at"]:
            if lam == PLACED and (t.get("digits", (None, None))[1] is not None or ("digits" not in t and self.digits(key) is not None)):
                vec = self.label(t, lam, label)
                if not self.reduced(t, self.less(history, vec)):
                    t["labels"].setdefault(label, len(t["labels"]))
                    t["foretold"] += 1
                    return
                ans = self.read_off(key, history)
                if ans is None:
                    return
                found = self.digits(key)
                av, lv = self.value(found, ans), self.value(found, label)
                if ans == label or (av is not None and lv is not None and av == lv):
                    t["labels"].setdefault(label, len(t["labels"]))
                    t["foretold"] += 1
                else:
                    t["wrongs"].add(at)
                    t["wrong"] += 1
                return
            if not self.in_held_domain(t, history):
                return
        new = label not in t["labels"]
        vec = self.label(t, lam, label)
        t["labels"].setdefault(label, len(t["labels"]))
        left = self.reduced(t, self.less(history, vec))
        if not left:
            t["foretold"] += lam in (WHOLE, PLACED) or lam in label
            if not check or t["kept_at"] or not new or len(t["labels"]) <= 1 or len(t["rows"]) < bound:
                return
            span_n, step = len(t["rows"]) + len(t["labels"]), t["col_wait"] or bound
            if span_n < t["col_at"] + step:
                return
            t["col_at"] = span_n
            dies, col = self.unmendable_collision(key, t)
            t["collided"] = t["collided"] or col
            if dies:
                t["dead"] = True
            else:
                t["col_wait"] = (step + step) if col else (step + bound)
            return
        pivot = min(left)
        inverse = pow(left[pivot], FIELD - 2, FIELD)
        row = tuple(sorted((col, val * inverse % FIELD) for col, val in left.items()))
        q = 0
        while q < len(t["rows"]) and t["rows"][q][0] < pivot:
            q += 1
        t["rows"].insert(q, (pivot, row))
        self.learned[key] = self.learned.get(key, 0) + 1
        if t["kept_at"] and not self.sound(t, lam):   # a kept try's label that would put two at one place: a label got wrong
            del t["rows"][q]
            if new:
                del t["labels"][label]
            t["wrongs"].add(at)
            t["wrong"] += 1
        elif len(t["rows"]) > bound * bound:
            t["dead"] = True
        elif check and not t["kept_at"]:
            if lam == PLACED and not t["collided"] and len(t["labels"]) > 1 and len(t["rows"]) < bound:
                t["collided"] = self.collision(t, lam) is not None
            if len(t["labels"]) > 1 and len(t["rows"]) >= bound:
                span_n, step = len(t["rows"]) + len(t["labels"]), t["col_wait"] or bound
                if span_n >= t["col_at"] + step:
                    t["col_at"] = span_n
                    dies, col = self.unmendable_collision(key, t)
                    t["collided"] = t["collided"] or col
                    if dies:
                        t["dead"] = True
                    else:
                        t["col_wait"] = (step + step) if col else (step + bound)

    def foretelling(self, z, r, bound):
        """Whether a living try of the rest and the reveal is kept, or genuinely foretells more than the places."""
        keys = [k for k in self.tries if k[0] == z and k[1] == r]
        for k in keys:
            t = self.tries[k]
            if not t["dead"] and t["kept_at"]:
                return True
        for k in reversed(keys):
            t = self.tries.get(k)
            if t is None or t["dead"] or len(t["labels"]) <= 1 or t["foretold"] <= bound:
                continue
            if k[3] != PRODUCT and len(t["rows"]) >= bound:
                span_n, step = len(t["rows"]) + len(t["labels"]), t["col_wait"] or bound
                if not t["col_at"] or span_n >= t["col_at"] + step:
                    t["col_at"] = span_n
                    dies, col = self.unmendable_collision(k, t)
                    t["collided"] = t["collided"] or col
                    if dies:
                        self.try_dies(k)
                        continue
                    t["col_wait"] = (step + step) if col else (step + bound)
            return True
        return False

    def ends(self, z, r):
        """A rest and a reveal are tried no more: their tries end."""
        pair = self.pairs.setdefault((z, r), {"heard": set(), "tries": 0, "live": 0, "dead": False, "ended": set(), "pending": {}})
        pair["dead"], pair["heard"], pair["ended"], pair["pending"] = True, set(), set(), {}
        for key in [k for k in self.tries if k[0] == z and k[1] == r]:
            self.try_dies(key)

    def stretch(self, z, seg):
        K, firsts, bound = self.kinds, {}, self.heard.bit_length()
        self.turns[z] += 1
        if len(seg) > bound:
            return                                         # a stretch longer than the places is passed over
        for i, r in enumerate(seg):
            firsts.setdefault(r, i)
        order = sorted(firsts.items(), key=lambda ri: ri[1])
        for r, i in order:
            pair = self.pairs.setdefault((z, r), {"heard": set(), "tries": 0, "live": 0, "dead": False, "ended": set(), "pending": {}})
            if pair["dead"] or ((pair["tries"] or pair["ended"]) and not pair["live"] and not pair["pending"]):
                continue                                   # a pair whose tries have all died is tried no more
            run = self.clean.setdefault((z, r), [0, 0])
            if seg.count(r) > 1:
                run[0] = 0                                 # a kind heard twice in a stretch is no reveal of that rest here
                continue
            run[0] = run[0] + 1 if run[1] + 1 == self.turns[z] else 1
            run[1] = self.turns[z]
            if run[0] <= bound:
                continue                                   # nor is it where fewer of the rest's stretches in a row than the
                                                           # places have each held it once: a school is such a run, a text is not
            if (tuple(seg), i) in pair["heard"]:
                continue                                   # a stretch heard before says nothing new, and her contexts know it too
            pair["heard"].add((tuple(seg), i))
            if len(pair["heard"]) > bound * bound and not self.foretelling(z, r, bound):
                self.ends(z, r)                            # past the places squared in stretches, and no try of theirs foretelling
                continue
            label = tuple(seg[i + 1:])
            marks = [K] + [k for k, q in order if q < i]
            was_blocked = [self.placed_blocked(z, r, m) for m in marks]
            promote = []
            for m in marks:
                deferred = False
                if m in pair["pending"]:
                    lab0, cnt = pair["pending"][m]
                    if label == lab0 and cnt < bound * bound:
                        pair["pending"][m][1] = cnt + 1
                    else:
                        del pair["pending"][m]
                        promote.append(m)
                    deferred = True
                elif not self.pair_has_base(z, r, m):
                    pair["pending"][m] = [label, 1]
                    deferred = True
                history = None if deferred else self.history(seg[:i], m)
                turns = [] if deferred else [c for c in sorted(self.turned.get((z, r, m), [])) if (z, r, m, c) in self.tries]
                product = [PRODUCT] if m < K else []      # with a mark, its reading as a product too
                lams = product if deferred else ([WHOLE, PLACED] + product + turns)
                for lam in lams:
                    key = (z, r, m, lam)
                    t = self.try_of(z, r, m, lam)
                    if t is None or t["dead"]:
                        continue
                    if lam == PRODUCT:
                        self.learn_product(key, t, seg[:i], label)
                        if t["dead"]:
                            t["dead"] = False
                            self.try_dies(key)
                    else:
                        self.learn(key, t, history, label, (tuple(seg), i))
                        if t["dead"]:
                            t["dead"] = False
                            self.try_dies(key)
            for m in promote:
                for lam in (WHOLE, PLACED):
                    self.spawn_base_one(z, r, m, lam, (tuple(seg), i))
            for m, wb in zip(marks, was_blocked):
                if not self.placed_blocked(z, r, m):
                    continue
                if not wb:
                    self.spawn_turned_all(z, r, m)
                else:
                    seen_c = set()
                    for c in label:
                        if c not in seen_c:
                            seen_c.add(c)
                            self.spawn_turned(z, r, m, c)
        self.ordered(z, seg)

    @staticmethod
    def read(order, a, b):
        """The label's number where the code's two other places hold a (the history before the mark) and b (after it): read
        before, the history before the mark stands at the code's last place, read after, the history after it does. None
        where the code holds no such number."""
        if order in (SUM_AFTER, PRODUCT_AFTER):
            a, b = b, a
        if order in (SUM_BEFORE, SUM_AFTER):
            return a - b if a >= b else None
        return a // b if b and a % b == 0 else None

    def code_of(self, z):
        """The kept reading by places of a rest whose digits are found, or None: the sum she holds."""
        return next((k for k in self.kept if k[0] == z and k[3] == PLACED and not self.tries[k]["dead"] and self.digits(k) is not None), None)

    def ordered(self, z, seg):
        """A code she holds read in another order. A mark in a stretch whose rest has a kept reading by places, with digits
        found, gets four more tries: the sum or the ring's own product, with the label at the code's first place and the
        history before the mark, or after it, at its last. A try holds no equations: it checks each line on the ring, each
        once. A wrong label ends it where its wrongs times the places pass what it foretold, as the product's does. It is
        kept at the line, not at a doubling, when what it foretold, each label the places one of the code's labels takes,
        passes its name (the places of the kinds, two for the code and the order, and the places of what she has heard),
        and no kept reading of its mark has foretold as much."""
        K, bound = self.kinds, self.heard.bit_length()
        code = self.code_of(z)
        if len(seg) > bound or code is None:
            return
        r, found = code[1], self.digits(code)
        if seg.count(r) != 1:
            return
        i = seg.index(r)
        label = tuple(seg[i + 1:])
        for m in sorted(set(k for k in seg[:i] if found[3].get(k) is None and seg[:i].count(k) == 1)):
            q = seg.index(m)
            a, b, c = self.value(found, seg[:q]), self.value(found, seg[q + 1:i]), self.value(found, label)
            if None in (a, b, c):
                continue
            for order in ORDERS:
                key, pair = (z, r, m, order), self.pairs[z, r]
                if (m, order) in pair["ended"]:
                    continue
                if key not in self.tries:
                    if self.free_slots:
                        self.free_slots -= 1
                    else:
                        self.slots += 1
                    self.tries[key] = {"rows": [], "labels": {}, "foretold": 0, "kept_at": 0, "dead": False, "wrong": 0, "wrongs": set(), "seen": set()}
                    pair["tries"] += 1
                    pair["live"] += 1
                t = self.tries[key]
                if t["dead"] or (tuple(seg), i) in t["seen"]:
                    continue
                t["seen"].add((tuple(seg), i))
                if self.read(order, a, b) == c:
                    t["labels"].setdefault(label, len(t["labels"]))
                    t["foretold"] += 1
                else:
                    if not t["kept_at"]:
                        t["labels"].setdefault(label, len(t["labels"]))
                    t["wrong"] += 1
                    if not t["kept_at"]:
                        if t["wrong"] * bound > t["foretold"]:
                            self.try_dies(key)
                        continue
                    saved = t["foretold"] * lg(max(len(self.tries[code]["labels"]), 2))
                    name = (K.bit_length() + 2 + self.heard.bit_length()) << FRACTION
                    if saved <= name + (t["wrong"] * (PLACES // 2) << FRACTION):
                        self.try_dies(key)
                    continue
                if t["dead"] or t["kept_at"]:
                    continue
                saved = t["foretold"] * lg(max(len(self.tries[code]["labels"]), 2))
                name = (K.bit_length() + 2 + self.heard.bit_length()) << FRACTION
                if saved > name and not any(k[:3] == key[:3] and k != key and self.tries[k]["foretold"] >= t["foretold"] for k in self.kept):
                    t["kept_at"] = self.heard
                    self.kept.append(key)

    def follow(self, sym):
        self.line.append(sym)

    def rest(self):
        """A new prompt: every state at rest, and every stretch being heard let go."""
        self.line = []
        self.since = [None] * self.kinds

    def says(self):
        """As a knower (Medium.tell): all on the kind a kept try foretells, nothing where none does."""
        said, row = self.said_how()
        if said is None:
            return None
        return (lambda sym: 1 << (PLACES // 2) if sym == said else 0), int(row)  # a row's saying in a tube of its own

    def hear(self, sym):
        K = self.kinds
        self.heard += 1
        self.count[sym] += 1
        bound = self.heard.bit_length()
        self.line.append(sym)
        if len(self.line) > bound + bound:
            del self.line[:len(self.line) - bound - bound]
        for z in range(K):
            if not self.count[z]:
                continue
            if z == sym:
                if self.since[z]:
                    self.stretch(z, self.since[z])
                self.since[z] = []
            elif self.since[z] is not None:
                self.since[z].append(sym)
                if len(self.since[z]) > bound * bound:
                    self.since[z] = None                   # a gap past the places squared is no stretch of any pair's
                    self.turns[z] += 1
        self.kept = [key for key in self.kept if key in self.tries and not self.tries[key]["dead"]]
        if self.heard & (self.heard - 1):
            return
        self.weigh_all()

    def weigh_all(self):
        K, bound = self.kinds, self.heard.bit_length()
        bp = []
        for key, t in sorted(list(self.tries.items())):
            if t["dead"] or len(t["labels"]) < 2 or (t["kept_at"] and not t["wrong"]) or key[3] in ORDERS:
                continue                           # a reading in another order is weighed at each line
            name = ((K * (K - 1)).bit_length() + (K.bit_length() if key[2] < K else 0) + (K + 2).bit_length() + self.heard.bit_length()) << FRACTION
            if not self.worth_keeping(key, t, name):
                if t["kept_at"]:                   # a kept try that has got more wrong than it foretold, in places, ends
                    if key[3] == PLACED:
                        bp.append(key[:3])
                    self.try_dies(key)
                elif key[3] != PRODUCT and (len(t["rows"]) >= bound or (key[3] == PLACED and t["collided"])):
                    dies, col = self.unmendable_collision(key, t)
                    t["collided"] = t["collided"] or col
                    if dies:
                        if key[3] == PLACED:
                            bp.append(key[:3])
                        self.try_dies(key)
                continue
            if t["kept_at"]:
                continue
            apart = None if key[3] == PRODUCT else self.collision(t, key[3])   # one line mended between two doublings
            if apart is not None and self.mend(key, t, apart) and self.worth_keeping(key, t, name):
                apart = self.collision(t, key[3])
            if apart is not None or not self.worth_keeping(key, t, name):
                if key[3] == PLACED:
                    bp.append(key[:3])
                self.try_dies(key)
            elif self.adds(key):
                t["kept_at"] = self.heard
                self.kept.append(key)
        spawned = False
        for z, r, m in bp:
            if self.spawn_turned_all(z, r, m):
                spawned = True
        if spawned:
            self.weigh_all()
        self.kept = [key for key in self.kept if key in self.tries and not self.tries[key]["dead"]]

    def foretells(self, key, seg, i):
        """Whether a try foretells the label of a stretch heard: its equations bring the history before the reveal to it."""
        z, r, m, lam = key
        if lam in ORDERS:
            return False
        if m < self.kinds and m not in seg[:i]:
            return False
        if lam == PRODUCT:
            found = self.numerals(z, r)
            q = seg.index(m)
            a, b = (self.value(found, seg[:q]), self.value(found, seg[q + 1:i])) if found else (None, None)
            return a is not None and b is not None and self.frame(self.tries[key], found) + self.numeral(found, a * b) == tuple(seg[i + 1:])
        history = self.history(list(seg[:i]), m)       # its equations bring the history to the label, as when it learned it
        t = self.tries[key]
        return history is not None and not self.reduced(t, self.less(history, self.label(t, lam, tuple(seg[i + 1:]))))

    def adds(self, key):
        """A reading with a turn is kept once: only for what it foretells that the readings of its rest, reveal and mark kept by
        their places (plain, or with a turn) do not. A reading whose turn never changes what it foretells is the plain reading
        again."""
        others = [k for k in self.kept if k[:3] == key[:3] and k[3] >= PLACED and not self.tries[k]["dead"]]
        if key[3] < 0 or not others:
            return True
        for seg, i in sorted(self.pairs[key[0], key[1]]["heard"]):
            if self.foretells(key, seg, i) and not any(self.foretells(k, seg, i) for k in others):
                return True
        return False

    def numerals(self, z, r):
        """The numerals a kept placed reading of the rest and the reveal reads (digits), or None."""
        for key in self.kept:
            if key[0] == z and key[1] == r and key[3] == PLACED and not self.tries[key]["dead"] and self.digits(key) is not None:
                return self.digits(key)
        return None

    @staticmethod
    def value(found, kinds):
        """A numeral's worth in its digits' base, the kinds that are no digit at its two ends let go (a line's spaces), so they
        be kinds its reading's equations hold ("IHTMLDocument2 *pHtmlDoc2 = 0" is no product of 2 and 2); None where one stands
        inside it, or no digit is left."""
        w, kinds, held = found[3], list(kinds), found[4]
        while kinds and w.get(kinds[0]) is None:
            if kinds[0] not in held:
                return None
            kinds.pop(0)
        while kinds and w.get(kinds[-1]) is None:
            if kinds[-1] not in held:
                return None
            kinds.pop()
        if not kinds or any(w.get(k) is None for k in kinds):
            return None
        n = 0
        for k in kinds:
            n = n * found[2] + w[k]
        return n

    @staticmethod
    def frame(t, found):
        """The kinds no digit that every label the reading heard begins with: a numeral it writes begins with them too."""
        labels, out = [label for label in t["labels"] if label and found[3].get(label[-1]) is not None], []   # those ending in a digit
        for i in range(min((len(label) for label in labels), default=0)):
            k = labels[0][i]
            if found[3].get(k) is not None or any(label[i] != k for label in labels):
                break
            out.append(k)
        return tuple(out)

    @staticmethod
    def numeral(found, n):
        """A number written in the digits' base, the first place last."""
        by_worth, out = {d: k for k, d in found[3].items()}, []
        while True:
            out.insert(0, by_worth[n % found[2]])
            n //= found[2]
            if not n:
                return tuple(out)

    def learn_product(self, key, t, before, label):
        """The mark read as a product, on the ring the steps are solved on: the label's worth is the worth before the mark times
        the worth after it, in the numerals a kept placed reading gives. Foretold where it holds; where it does not, a label got
        wrong, and the try ends where it has foretold fewer than the places a wrong one. It needs the worths from a kept sum,
        and nothing else."""
        found = self.numerals(key[0], key[1])
        if found is None:
            return
        q = before.index(key[2])
        a, b, c = self.value(found, before[:q]), self.value(found, before[q + 1:]), self.value(found, label)
        if None in (a, b, c):
            return
        if a * b % FIELD == c % FIELD:
            t["labels"].setdefault(label, len(t["labels"]))
            t["foretold"] += 1
        else:                                  # a label got wrong: unkept tries end at wrong*bound > foretold; kept tries weigh by MDL
            if not t["kept_at"]:
                t["labels"].setdefault(label, len(t["labels"]))
            t["wrong"] += 1
            if not t["kept_at"] and t["wrong"] * self.heard.bit_length() > t["foretold"]:
                t["dead"] = True

    def digits(self, key):
        """A placed reading's numerals, read off its equations: a nought and a one among the kinds its labels end in, every such
        kind worth 0, 1, ..., base - 1 of the step from the nought to the one, and the one a place further left worth the base.
        None where the equations give no such set. Found again when the equations change."""
        t = self.tries[key]
        if t.get("digits", (None,))[0] == len(t["rows"]):
            return t["digits"][1]
        ends, found = sorted(set(label[-1] for label in t["labels"] if label)), None
        for z in ends:
            for u in ends:
                if u == z or found:
                    continue
                w = {k: self.worth(key, (0, 2, k), (0, 2, u), (0, 2, z)) for k in ends}
                w = {k: v for k, v in w.items() if v is not None}   # a kind its equations give no worth is no digit
                if sorted(w.values()) != list(range(len(w))):
                    continue
                if self.worth(key, (1, 2, u), (0, 2, u), (0, 2, z)) == len(w):
                    found = (z, u, len(w), w, frozenset(col[2] for _, row in t["rows"] for col, _ in row))
        t["digits"] = (len(t["rows"]), found)
        return found

    def read_off(self, key, history):
        """A placed reading's label read off the worths: first by the equations alone; past the places they hold, each segment
        of the history a numeral in the digits' base (a step is rigid), worth forth or back as the equations say of the one at
        its lowest place, and the label their sum written in the base. None where a segment is no numeral, or the number is
        below nought."""
        found = self.digits(key)
        if found is None:
            return None
        z, u, base, w, _ = found
        t, frame = self.tries[key], self.frame(self.tries[key], found)
        left = self.reduced(t, history)            # first by the equations alone, for a label as long as one heard: the history
        one = self.reduced(t, self.less({(0, 2, u): 1}, {(0, 2, z): 1}))   # less a label of its first kind and noughts in its
        if one:                                                            # frame is a number of ones, the step from nought to one
            c, inverse = min(one), pow(one[min(one)], FIELD - 2, FIELD)
            for n in range(1, max(len(label) for label in t["labels"]) - len(frame) + 1):
                for first in sorted(w):
                    if n > 1 and first == z:
                        continue
                    rest = self.reduced(t, self.less(left, self.label(t, PLACED, frame + (first,) + (z,) * (n - 1))))
                    number = rest.get(c, 0) * inverse % FIELD
                    if number < base ** (n - 1) and all((rest.get(col, 0) - number * one.get(col, 0)) % FIELD == 0 for col in set(rest) | set(one)):
                        return frame + self.numeral(found, w[first] * base ** (n - 1) + number)
        segs = {}                                  # past the places heard: each segment of the history read as a numeral (its
        for (pos, seg, kind), n in history.items():  # kinds no digit at its two ends let go), worth forth or back as its
            segs.setdefault(seg, {})[pos] = kind     # equations say of the one at its lowest place holding a digit
        total = 0
        for seg, at in sorted(segs.items()):
            digit_places = [p for p in at if w.get(at[p]) is not None]
            value = self.value(found, [at[p] for p in sorted(at, reverse=True)]) if sorted(at) == list(range(len(at))) else None
            if value is None or not digit_places:
                return None
            low = (min(digit_places), seg, u)
            fwd = self.worth(key, low, (0, 2, u), (0, 2, z))
            back = None if fwd == 1 else self.worth(key, low, (0, 2, u), (0, 2, z), back=True)
            if fwd != 1 and back != 1:
                return None
            total += value if fwd == 1 else -value
        if total < 0:
            return None
        return frame + self.numeral(found, total)   # in the kinds every label it heard begins with

    def named(self, key, history):
        """The label whose steps are the history's: one heard, or where labels are read by their places one read off the worths
        (read_off), or, read with a turn, one built, the shortest first, from the kinds heard at each place from the right of
        any label. None where there is none."""
        t, lam, bound = self.tries[key], key[3], self.heard.bit_length()
        if lam == PLACED and self.digits(key) is not None:
            return self.read_off(key, history)
        left = self.reduced(t, history)
        held = set(col for pivot, row in t["rows"] for col, val in row)
        if any(col[1] < 2 and col not in held for col in left):
            return None                                    # a kind at a place none of its equations held: no label's steps are its
        for label in t["labels"]:
            if not self.reduced(t, self.less(left, self.label(t, lam, label))):
                return label
        if lam == WHOLE:
            return None
        seen, tried = {}, 0        # by place from the right: the kinds heard there in a label of any length, in the order heard
        for label in t["labels"]:
            for at, k in enumerate(reversed(label)):
                kinds = seen.setdefault(at, [])
                if k not in kinds:
                    kinds.append(k)
        for n in range(1, len(seen) + 1):
            which = [0] * n   # at each place of the label, which of the kinds heard there: the last place turns fastest
            while True:
                label = tuple(seen[n - 1 - at][which[at]] for at in range(n))
                tried += 1
                if tried > bound * bound * bound * bound:
                    return None
                if not self.reduced(t, self.less(left, self.label(t, lam, label))):
                    return label
                at = n - 1
                while at >= 0 and which[at] + 1 == len(seen[n - 1 - at]):
                    which[at] = 0
                    at -= 1
                if at < 0:
                    break
                which[at] += 1
        return None

    def foretold(self, key):
        z, r, m, lam = key
        line = self.line
        if z in line:
            line = line[len(line) - line[::-1].index(z):]
        if r not in line:
            return None
        i = line.index(r)
        if lam in ORDERS:                                  # a code she holds read in another order
            found = self.numerals(z, r)
            if found is None or m not in line[:i]:
                return None
            q = line.index(m)
            a, b = self.value(found, line[:q]), self.value(found, line[q + 1:i])
            c = None if a is None or b is None else self.read(lam, a, b)
            if c is None:
                return None
            label, written = self.frame(self.tries[key], found) + self.numeral(found, c), tuple(line[i + 1:])
            if written != label[:len(written)]:
                return None
            return label[len(written)] if len(written) < len(label) else z
        if lam == PRODUCT:                                 # the product of the worths before the mark and after it
            found = self.numerals(z, r)
            if found is None or m not in line[:i]:
                return None
            q = line.index(m)
            a, b = self.value(found, line[:q]), self.value(found, line[q + 1:i])
            if a is None or b is None:
                return None
            label, written = self.frame(self.tries[key], found) + self.numeral(found, a * b), tuple(line[i + 1:])
            if written != label[:len(written)]:
                return None
            return label[len(written)] if len(written) < len(label) else z
        history = self.history(line[:i], m)
        if history is None:
            return None
        was = self.found.get(key)
        if was is None or was[:2] != (self.learned.get(key, 0), tuple(line[:i])):
            was = self.found[key] = (self.learned.get(key, 0), tuple(line[:i]), self.named(key, history))
        label, written = was[2], tuple(line[i + 1:])
        if label is None or written != label[:len(written)]:
            return None
        return label[len(written)] if len(written) < len(label) else z

    def rowed(self):
        """Three numerals in a row with a rest between are one line of the sum she holds: the first and the third sum to twice
        the second. Where the line ends in such a row whose last line held (three numerals in the digits a kept placed reading
        found, whole, the rests between them the same), the kind the row says comes next: the rest, the last numeral twice
        less the one before it, and the rest again. With a kept product reading, a row whose last line holds as a product (the
        first times the third is the second times itself) says the last numeral times itself over the one before it. None
        where none."""
        found = next((self.digits(key) for key in self.kept
                      if key[3] == PLACED and not self.tries[key]["dead"] and self.digits(key) is not None), None)
        if found is None:
            return None
        line, at, runs = self.line, len(self.line), []
        for r in range(7):  # from the end: the numeral begun (or none), a rest, the last, a rest, the one before, a rest, the first
            end = at
            while at and (found[3].get(line[at - 1]) is not None) == (r % 2 == 0):
                at -= 1
            if r and at == end:
                return None
            runs.append(tuple(line[at:end]))
        begun, after, last, rest, before, gap, first = runs
        if not at or gap != rest:
            return None
        w, x, y = (self.value(found, k) for k in (first, before, last))
        if None in (w, x, y):
            return None
        product = any(key[3] == PRODUCT and not self.tries[key]["dead"] for key in self.kept)  # the product she holds
        if w + y == x + x and y + y >= x:
            z = y + y - x
        elif product and x and w * y == x * x and (y * y) % x == 0:  # a line of the product: the next is the last squared over the one before
            z = y * y // x
        else:
            return None
        say, written = rest + self.numeral(found, z) + rest[:1], after + begun
        if len(written) >= len(say) or say[:len(written)] != written:
            return None
        return say[len(written)]

    def said_how(self):
        """The kind the kept tries say, or the row's, and whether it is the row's: the tries first."""
        said, most, apart = None, 0, False  # where they say different kinds, the try that has foretold most: none where two have
        for key in self.kept:
            y, told = self.foretold(key), self.tries[key]["foretold"]
            if y is None:
                continue
            if said is None or told > most:
                said, most, apart = y, told, False
            elif told == most and y != said:
                apart = True
        if apart:
            return None, False
        if said is None:
            said = self.rowed()
            return said, said is not None
        return said, False

    def said(self):
        return self.said_how()[0]

    def tilts(self):
        said = self.said()
        return [ONE if said is None or x == said else 0 for x in range(self.kinds)]

    def worth(self, key, col, unit, nought, back=False):
        """How many of the unit column's step past the nought column's the column's step is, where the equations say."""
        t = self.tries[key]
        zero = (col[0], col[1], nought[2])
        for w in range(self.heard.bit_length() * self.heard.bit_length()):
            v, sign = {}, (FIELD - 1 if back else 1)
            for c, val in ((col, 1), (zero, FIELD - 1), (unit, (FIELD - w) * sign), (nought, w * sign)):
                v[c] = (v.get(c, 0) + val) % FIELD
            if not self.reduced(t, {c: val for c, val in v.items() if val}):
                return w
        return None



def six(n):
    """A number in six digits, the most significant first, no leading nought."""
    out = [n % 6]
    while n >= 6:
        n //= 6
        out.insert(0, n % 6)
    return out


def schooled_places(top, one_in, wrong=()):
    """A school of sums of numbers below `top` in six digits: a line is a number, a plus (6), a number, an equals (7), their sum
    and a rest (8). One pair in `one_in` is said (those where 7 a + 13 b + a b leaves 3 over it), each once; the lines numbered
    in `wrong` say a sum whose first place is one more (one less where it is five)."""
    said = [(a, b) for a in range(top) for b in range(top) if (7 * a + 13 * b + a * b) % one_in == 3]
    unsaid = [(a, b) for a in range(top) for b in range(top) if (7 * a + 13 * b + a * b) % one_in != 3]
    out = []
    for n, (a, b) in enumerate(said):
        c = a + b if n not in wrong else a + b + 1 if (a + b) % 6 != 5 else a + b - 1
        out += six(a) + [6] + six(b) + [7] + six(c) + [8]
    return out, said, unsaid


def schooled_times(top, one_in):
    """Sums and products of numbers below `top` in six digits: a line is a number, a plus (6) or a times (9), a number, an equals
    (7), the answer and a rest (8). One pair in `one_in` is said of each (those where 7 a + 13 b + a b leaves 3 over it), the
    sums and then the products."""
    said = [(a, b) for a in range(top) for b in range(top) if (7 * a + 13 * b + a * b) % one_in == 3]
    unsaid = [(a, b) for a in range(top) for b in range(top) if (7 * a + 13 * b + a * b) % one_in != 3]
    out = []
    for a, b in said:
        out += six(a) + [6] + six(b) + [7] + six(a + b) + [8]
    for a, b in said:
        out += six(a) + [9] + six(b) + [7] + six(a * b) + [8]
    return out, said, unsaid


def schooled_orders(top, one_in, k):
    """The school of sums and products (schooled_times), then k lines of differences under a mark never heard (10) and k of
    exact quotients under another (11), among pairs spread over the range. Returns the stream, and the differences and the
    quotients never said."""
    seq, said, unsaid = schooled_times(top, one_in)
    diffs = [(a, b) for a in range(top) for b in range(top) if a >= b]
    quots = [(a * b, b) for a in range(1, top) for b in range(1, top)]
    d_said = [diffs[(7 + 37 * j) % len(diffs)] for j in range(k)]
    q_said = [quots[(7 + 37 * j) % len(quots)] for j in range(k)]
    for (a, b), (c, d) in zip(d_said, q_said):
        seq += six(a) + [10] + six(b) + [7] + six(a - b) + [8]
        seq += six(c) + [11] + six(d) + [7] + six(c // d) + [8]
    return seq, [p for p in diffs if p not in d_said], [p for p in quots if p not in q_said]


def show(s, K):
    return ",".join("%d-%d%s%s@%d(labels=%d equations=%d foretold=%d)" % (
        z, r, "-%d" % m if m < K else "", {WHOLE: "", PLACED: ":places", PRODUCT: ":product", SUM_BEFORE: ":sum,first", PRODUCT_BEFORE: ":product,first",
                                           SUM_AFTER: ":sum,first,after", PRODUCT_AFTER: ":product,first,after"}.get(lam, ":turn%d" % lam), s.tries[z, r, m, lam]["kept_at"],
        len(s.tries[z, r, m, lam]["labels"]), len(s.tries[z, r, m, lam]["rows"]), s.tries[z, r, m, lam]["foretold"]) for z, r, m, lam in s.kept)


def asked(s, prompt, rest_kind, most):
    s.rest()
    for y in prompt:
        s.follow(y)
    wrote = []
    while len(wrote) < most:
        y = s.said()
        if y is None or y == rest_kind:
            break
        wrote.append(y)
        s.follow(y)
    return wrote



def spoken(h, prompt, rest_kind, most):
    """A prompt heard after a new start, then what she says from the bottom's wave (Holarchy.say), a symbol a moment, until
    she says the rest kind or has said `most`."""
    h.reset()
    for y in prompt:
        h.hear(y)
    wrote = []
    while len(wrote) < most:
        y = h.say()
        if y is None or y == rest_kind:
            break
        wrote.append(y)
    return wrote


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


def named(squares):
    """The squares with names, a line each: a symbol for the square's figure (2 a box, 3 a bar, 4 a slope), the square, the
    same symbol again and a line's end (5); none of the four is a kind of the rings'. Returns the stream, and each square
    with its name."""
    seq, out, each = world_of(squares), [], []
    for s in range(squares):
        name, square = 2 + ones(s) % 3, seq[s * SIDE * SIDE:(s + 1) * SIDE * SIDE]
        out += [name] + square + [name, 5]
        each.append((name, square))
    return out, each


def grey_named(squares):
    """The squares in sixteen greys: a lit place one of the four lightest and an unlit one of the three darkest, which by the ones
    among a count's binary places (no period), and a place in 29 the middle grey; a line each, its figure's name (16 a box, 17 a
    bar, 18 a slope) before and after and a line's end (19), none of them a grey."""
    seq, out = world_of(squares), []
    for s in range(squares):
        name = 16 + ones(s) % 3
        square = []
        for i in range(SIDE * SIDE):
            r, c = divmod(i, SIDE)
            lit = seq[s * SIDE * SIDE + i]
            k = s * SIDE * SIDE + i
            square.append(8 if (s * 7 + r * 3 + c * 5) % 29 == 0 else 15 - ones(k) % 4 if lit else ones(3 * k + 1) % 3)
        out += [name] + square + [name, 19]
    return out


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
    return world_of(SQUARES)


def world_of(squares):
    """Squares of SIDE by SIDE lit-or-not places, one of three figures each (a box, a bar, a slope), the bar and the slope
    moved a place aside in some squares and a place in 29 turned over. Which figure and whether aside go by the ones among a
    count's binary places, which follow no period."""
    out = []
    for s in range(squares):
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
    # Sight in her one wave: the same squares heard by the medium's letters alone, by the rings alone, and by the letters
    # with the rings a knower of them, their saying a share beside the contexts; what each spends on a pixel of the second
    # half; and squares she says from the bottom's wave with the rings beside it.
    half, spent = len(seq) // 2, []
    for knows in (False, True):
        h, r = Holarchy(1), Rings(2, Medium())
        h.knowers = [r] if knows else []
        code = 0
        for i, y in enumerate(seq):
            h.hear(y)
            if i >= half:
                code += lg(WAVE) - lg(h.lv[0].m.heard_flow) if h.lv[0].m.heard_flow else (HALF + 1) << FRACTION
        spent.append((code * 1000 // (len(seq) - half)) >> FRACTION)
    alone, was = Rings(2, Medium()), None
    for i, y in enumerate(seq):
        if i == half:
            was = (alone.code, alone.ground_code, alone.scored)
        alone.hear(y)
    tubes = h.lv[0].m.lent_tubes
    print("sight heard=%d second half millibits a pixel: letters=%d rings=%d ground=%d letters with the rings=%d tube=%s" % (
        len(seq), spent[0], ((alone.code - was[0]) * 1000 // (alone.scored - was[2])) >> FRACTION,
        ((alone.ground_code - was[1]) * 1000 // (alone.scored - was[2])) >> FRACTION, spent[1],
        ",".join("%d:%d-%d" % (places, t[0] >> 16, t[1] >> 16) for places, t in sorted(tubes[TOLD - 2].items()) if t[0] + t[1])))
    h.reset()
    said = [[h.say() for _ in range(r.places())] for _ in range(8)]   # eight squares on end, as the rings alone wrote theirs
    print("sight said=%s" % " ".join("".join("%02x" % sum(w[row * SIDE + c] << (SIDE - 1 - c) for c in range(SIDE)) for row in range(side)) for w in said))
    print("sight nearest=%s" % ",".join(str(min(sum(a != b for a, b in zip(w, hd)) for hd in heard)) for w in said))
    # Text and sight as one stream: the squares each with its figure's name before it and after. Asked for a figure by its
    # name she says a square and then names what she said; shown a square she never heard she names it.
    stream, each = named(SQUARES + 16)
    h, r = Holarchy(1), Rings(2, Medium())
    h.knowers = [r, Gate(r)]
    for y in stream[:SQUARES * (SIDE * SIDE + 3)]:
        h.hear(y)
    print("names heard=%d figures=%d began=%s followed=%s" % (
        SQUARES * (SIDE * SIDE + 3), len(r.held), ",".join("%d:%d" % (s, n) for s, n in sorted(r.began_after.items())),
        ",".join("/".join("%d:%d" % (s, n) for s, n in sorted(a.items())) for a in r.after)))
    drawn = []
    for name in (2, 3, 4, 2, 3, 4):   # a line begun with a name: the square she says, and the symbol she says after it
        h.reset()
        h.hear(5)
        h.hear(name)
        drawn.append(([h.say() for _ in range(r.places())], h.say(), name))
    print("names asked=%s" % " ".join("%d:%s:%s" % (name, "".join("%02x" % sum(w[row * SIDE + c] << (SIDE - 1 - c) for c in range(SIDE)) for row in range(side)), after)
                                    for w, after, name in drawn))
    print("names asked nearest of its name=%s" % ",".join(str(min(sum(a != b for a, b in zip(w, sq)) for nm, sq in each[:SQUARES] if nm == name)) for w, after, name in drawn))
    def held(h, r):   # what the medium and the rings have learned: counts, edges and tubes, figures, names
        m, kept = h.lv[0].m, lambda d: {k: v for k, v in d.items() if v != [0, 0]}
        if m.spent:       # what her writing spent comes back as she next hears
            m.restore()
        return (sum(m.n), [list(e) for e in m.edges if e], kept(m.tube), [kept(t) for t in m.lent_tubes], [list(t.tube) for t in m.stretch],
                r.g0, r.g1, r.n2, r.n3, r.held, r.after, r.then, r.before, r.seen_other)
    was, right = repr(held(h, r)), 0
    h.ask(True)
    for name, square in each[SQUARES:]:   # the same squares asked, as a question that does not teach: heeded, nothing counted
        h.reset()
        for y in [5] + square:
            h.hear(y)
        right += h.say() == name
    h.ask(False)
    print("names asked shown right=%d/%d named=%d nothing learned=%s" % (right, len(each) - SQUARES, h.asked_names, repr(held(h, r)) == was))
    right = 0
    for name, square in each[SQUARES:]:   # a square she never heard, with no name before it: the symbol she says after it
        h.reset()
        for y in [5] + square:
            h.hear(y)
        right += h.say() == name
    print("names shown right=%d/%d" % (right, len(each) - SQUARES))
    # The same squares in sixteen greys: each grey said a band at a time, the coarse band first, its cells two counts at a node.
    greys, gh, gr = grey_named(SQUARES + 16), Holarchy(1), Rings(16, Medium())
    gh.knowers = [gr, Gate(gr)]
    for y in greys[:SQUARES * (SIDE * SIDE + 3)]:
        gh.hear(y)
    right = 0
    for q in range(SQUARES, SQUARES + 16):
        gh.reset()
        for y in [19] + greys[q * (SIDE * SIDE + 3) + 1:(q + 1) * (SIDE * SIDE + 3) - 2]:
            gh.hear(y)
        right += gh.say() == greys[q * (SIDE * SIDE + 3)]
    print("grey kinds=16 bands=%d rings=%s figures=%d names shown right=%d/16 the ground's counts=%d a figure's=%d (one cell of sixteen kinds: %d)" % (
        gr.bands, ",".join(map(str, gr.period)), len(gr.held), right, len(gr.g1) + len(gr.g0), len(gr.n2[0]) + len(gr.n3[0]),
        gr.n_places * gr.kinds + gr.n_places * gr.contexts * gr.kinds))
    # Heard with nothing told or said of it (`unsaid`), as beside the card where a world is heard as many places at once: whole
    # turns wait and are scored a batch at once against the figures as they stood, beside the rings that score each turn alone.
    told, mute = Rings(2, Medium()), Rings(2, Medium())
    mute.unsaid = True
    for y in stream[:SQUARES * (SIDE * SIDE + 3)]:
        told.hear(y)
        mute.hear(y)
    mute.settle()
    def learned(q):
        return (q.held, q.began_after, q.seen_other, q.after, q.then, q.before, q.weight, q.cut)
    print("names unsaid figures=%d followed=%s the same=%s" % (
        len(mute.held), ",".join("/".join("%d:%d" % (s, n) for s, n in sorted(a.items())) for a in mute.after), learned(told) == learned(mute)))
    # The door's order. The same squares and names, with a knower of what is open given before the rings: the counters, who
    # keep a pair from a nested text heard first (its symbols moved up to 6 and past) and from then on tell at every moment, the
    # squares' too, where they know nothing. A share is lent before any tilt is told, so their telling holds a flow with the
    # rings in it, and asked for a figure she draws it as she does without them.
    h, r, c = Holarchy(1), Rings(2, Medium()), Counters(14)
    h.knowers = [c, r, Gate(r)]
    for y in nested(8000):
        h.hear(6 + y)
    for y in stream[:SQUARES * (SIDE * SIDE + 3)]:
        h.hear(y)
    drawn = []
    for name in (2, 3, 4, 2, 3, 4):
        h.reset()
        h.hear(5)
        h.hear(name)
        drawn.append(([h.say() for _ in range(r.places())], h.say(), name))
    print("door heard=%d kept=%s figures=%d asked=%s" % (8000 + SQUARES * (SIDE * SIDE + 3), ",".join(c.kept()), len(r.held), " ".join(
        "%d:%s:%s" % (name, "".join("%02x" % sum((w[row * SIDE + c_] == 1) << (SIDE - 1 - c_) for c_ in range(SIDE)) for row in range(side)), after)
        for w, after, name in drawn)))
    print("door asked nearest of its name=%s" % ",".join(str(min(sum(a != b for a, b in zip(w, sq)) for nm, sq in each[:SQUARES] if nm == name)) for w, after, name in drawn))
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
    print("steps heard=%d tried=%d dead=%d kept=%s" % (s.heard, s.slots, s.n_dead, show(s, 9)))
    if (8, 7, 9, WHOLE) in s.kept:   # what each digit before the equals is worth, in the step from nought to one there
        print("steps worth=%s" % ",".join(str(s.worth((8, 7, 9, WHOLE), (0, 0, k), (0, 0, 1), (0, 0, 0))) for k in range(6)))
    right = [sum(asked(s, (a, 6, b, 7), 8, 4) == ([a + b] if a + b < 6 else [1, a + b - 6]) for a, b in pairs) for pairs in (said, held)]
    print("steps wrote said=%d/%d unsaid=%d/%d" % (right[0], len(said), right[1], len(held)))
    s = Steps(10)
    seq, said, held = schooled_both(40)
    for y in seq:
        s.hear(y)
    print("steps both heard=%d tried=%d dead=%d kept=%s" % (s.heard, s.slots, s.n_dead, show(s, 10)))
    for mark in (6, 9):   # what a digit after the mark is worth, forth and back, in the step from nought to one before it
        if (8, 7, mark, WHOLE) in s.kept:
            print("steps both mark=%d forth=%s back=%s" % (
                mark, ",".join(str(s.worth((8, 7, mark, WHOLE), (0, 1, k), (0, 0, 1), (0, 0, 0))) for k in range(6)),
                ",".join(str(s.worth((8, 7, mark, WHOLE), (0, 1, k), (0, 0, 1), (0, 0, 0), back=True)) for k in range(6))))
    right = []
    for op in (6, 9):
        for pairs in (said, held):
            right.append(sum(asked(s, (a, op, b, 7), 8, 4) == (([a + b] if a + b < 6 else [1, a + b - 6]) if op == 6 else ([a - b] if a >= b else [9, b - a])) for a, b in pairs))
    print("steps both wrote plus said=%d/%d unsaid=%d/%d minus said=%d/%d unsaid=%d/%d" % (right[0], len(said), right[1], len(held), right[2], len(said), right[3], len(held)))
    # The same school heard by two levels of the medium with the counters and the steps as knowers of the bottom (Holarchy.know):
    # their sayings are told to her wave as she hears and as she writes, and she writes from the bottom's wave.
    h, c, s = Holarchy(2), Counters(10), Steps(10)
    h.knowers = [c, s]
    for y in seq:
        h.hear(y)
    tubes = h.lv[0].m.lent_tubes
    told = sorted((j - TOLD, places, t[0] >> 16, t[1] >> 16) for j in range(TOLD, len(tubes)) for places, t in tubes[j].items() if t[0] + t[1])
    print("known levels=2 kept=%s tubes=%s" % (show(s, 10), ",".join("%d:%d:%d-%d" % t for t in told)))
    right = []
    for op in (6, 9):
        for pairs in (said, held):
            want = lambda a, b: ([a + b] if a + b < 6 else [1, a + b - 6]) if op == 6 else ([a - b] if a >= b else [9, b - a])  # noqa: E731
            right.append(sum(spoken(h, (a, op, b, 7), 8, len(want(a, b)) + 1) == want(a, b) for a, b in pairs))
    print("known levels=2 wrote plus said=%d/%d unsaid=%d/%d minus said=%d/%d unsaid=%d/%d" % (right[0], len(said), right[1], len(held), right[2], len(said), right[3], len(held)))
    # The same school heard as four places of one world at once, a quarter each: the knowers have a place each, each place's tell
    # its wave and hear its symbol, the places in order, and what they learn is one. She writes from the first place.
    h, c, s = Holarchy(2), Counters(10), Steps(10)
    h.knowers = [c, s]
    parts = [seq[q * len(seq) // 4:(q + 1) * len(seq) // 4] for q in range(4)]
    for t in range(max(len(part) for part in parts)):
        h.moment([(q, parts[q][t]) for q in range(4) if t < len(parts[q])])
    tubes = h.lv[0].m.lent_tubes
    told = sorted((j - TOLD, places, t[0] >> 16, t[1] >> 16) for j in range(TOLD, len(tubes)) for places, t in tubes[j].items() if t[0] + t[1])
    print("known places=4 kept=%s tubes=%s" % (show(s, 10), ",".join("%d:%d:%d-%d" % t for t in told)))
    right = []
    for op in (6, 9):
        for pairs in (said, held):
            want = lambda a, b: ([a + b] if a + b < 6 else [1, a + b - 6]) if op == 6 else ([a - b] if a >= b else [9, b - a])  # noqa: E731
            right.append(sum(spoken(h, (a, op, b, 7), 8, len(want(a, b)) + 1) == want(a, b) for a, b in pairs))
    print("known places=4 wrote plus said=%d/%d unsaid=%d/%d minus said=%d/%d unsaid=%d/%d" % (right[0], len(said), right[1], len(held), right[2], len(said), right[3], len(held)))
    s = Steps(9)
    seq, said, unsaid = schooled_places(36, 7)
    for y in seq:
        s.hear(y)
    print("steps places heard=%d said=%d tried=%d dead=%d kept=%s" % (s.heard, len(said), s.slots, s.n_dead, show(s, 9)))
    heard_labels = set(tuple(six(a + b)) for a, b in said)
    pick = unsaid[::max(len(unsaid) // 120, 1)][:120]
    right = sum(asked(s, six(a) + [6] + six(b) + [7], 8, 6) == six(a + b) for a, b in pick)
    new = sum(1 for a, b in pick if tuple(six(a + b)) not in heard_labels)
    print("steps places wrote unsaid=%d/%d (answers never heard: %d)" % (right, len(pick), new))
    # Sums of twelve places never told: the school's numerals held two places and its answers three, so past the third place
    # each worth is the first place's moved left by the base, and the answer is the history's worth written in the base.
    long_ = [(7 ** (12 + i) % 6 ** 12, 11 ** (12 + i) % 6 ** 12) for i in range(16)]
    right = sum(asked(s, six(a) + [6] + six(b) + [7], 8, 14) == six(a + b) for a, b in long_)
    print("steps places wrote twelve places=%d/%d" % (right, len(long_)))
    # Products of two places by two never told: the mark 9 read as a product of the worths the kept sum gives, on the ring.
    s = Steps(10)
    seq, said, unsaid = schooled_times(36, 7)
    for y in seq:
        s.hear(y)
    print("steps times heard=%d said=%d tried=%d dead=%d kept=%s" % (s.heard, len(said), s.slots, s.n_dead, show(s, 10)))
    pick = [(a, b) for a, b in unsaid if a >= 6 and b >= 6][::7][:40]
    right = sum(asked(s, six(a) + [9] + six(b) + [7], 8, 6) == six(a * b) for a, b in pick)
    print("steps times wrote unsaid=%d/%d" % (right, len(pick)))
    # Differences and quotients never taught: after the school of sums and products, four lines under each of two marks she has
    # never heard. A difference is the sum she holds read with its label at the first place, a quotient the product so.
    s = Steps(12)
    seq, d_ask, q_ask = schooled_orders(36, 7, 4)
    for y in seq:
        s.hear(y)
    print("steps orders lines=4 heard=%d tried=%d dead=%d kept=%s" % (
        s.heard, s.slots, s.n_dead, show(s, 12)))
    right = []
    for mark, rows in ((10, d_ask), (11, q_ask)):
        ask = [rows[(11 + 53 * j) % len(rows)] for j in range(40)]
        right.append(sum(asked(s, six(a) + [mark] + six(b) + [7], 8, 8) == (six(a - b) if mark == 10 else six(a // b)) for a, b in ask))
    print("steps orders wrote differences=%d/40 quotients=%d/40 3-5=%s 7/2=%s 1225/35=%s" % (
        right[0], right[1], "".join(map(str, asked(s, six(3) + [10] + six(5) + [7], 8, 8))) or "nothing",
        "".join(map(str, asked(s, six(7) + [11] + six(2) + [7], 8, 8))) or "nothing",
        "".join(map(str, asked(s, six(1225) + [11] + six(35) + [7], 8, 8))) or "nothing"))
    # Rows never taught: five numerals a line, each the one before and a step. Three in a row are one line of the sum she holds,
    # the first and the third twice the second, and where the row's last line held she writes the next.
    def row(*numbers):
        return [y for n in numbers for y in six(n) + [8]]
    counts = ((1, 1), (2, 2), (10, 10), (5, 5), (3, 3), (100, 100), (7, 1), (20, 2))
    right = sum(asked(s, row(*(a + d * i for i in range(5))), 8, 8) == six(a + d * 5) for a, d in counts)
    print("steps rows wrote counts=%d/8 30-25-20-15=%s 1-2-4-8=%s" % (
        right, "".join(map(str, asked(s, row(30, 25, 20, 15), 8, 8))) or "nothing",
        "".join(map(str, asked(s, row(1, 2, 4, 8), 8, 8))) or "nothing"))
    # A school of sums with two wrong lines, one before the reading is kept and one after. A wrong label costs a reading a half
    # span; a kept one does not learn it, and one not yet kept is mended by the one line its other lines contradict.
    s = Steps(9)
    seq, said, unsaid = schooled_places(48, 7, (60, 200))
    for y in seq:
        s.hear(y)
    print("steps wrong lines=2 heard=%d said=%d tried=%d dead=%d kept=%s wrong=%s" % (
        s.heard, len(said), s.slots, s.n_dead, show(s, 9),
        ",".join(str(s.tries[key]["wrong"]) for key in s.kept)))
    pick = unsaid[::max(len(unsaid) // 200, 1)][:200]
    right = sum(asked(s, six(a) + [6] + six(b) + [7], 8, 6) == six(a + b) for a, b in pick)
    print("steps wrong wrote unsaid=%d/%d" % (right, len(pick)))

if __name__ == "__main__":
    main()
