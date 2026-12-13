#!/usr/bin/env python3
"""The holarchy's reference arithmetic: the lines `build/holarchy` must print, derived from Python's integers (docs/THE_LAW.md).

Levels of the medium (reference/simplex.py), each hearing the units of the level below. A unit of a level ends where that level's
certainty halves: the most the wave gives one port before a symbol is below half of what it gave before the last. Writing: the top
level deals a unit, and each level below spells it, following its parts without learning.

Ahead: level 1 lends down what it expects as well as what it last heard: the units its contexts above the ground give a share
of the wave, each with that share, a junction of the letters whose tube learns its worth as she hears.

Kinds: level 1's units are heard by the kinds (reference/kinds.py), chosen again each time the units heard at her place double;
what the kinds' path and the rings expect next is lent to level 1's wave as a second path, a junction whose tube learns its
worth, when she hears and when she says.

Knowers: a part of her beside the contexts (reference/rings.py: the counters, the steps) hears what her place hears and tells
the bottom's wave what its state expects (Medium.tell). Saying: one bottom symbol a moment from the bottom's wave, lent and told
as when she hears, every level moving on as when she hears and nothing learning.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simplex import Medium, PLACES, TOLD, WAVE  # noqa: E402
from hold import Hold, FRACTION, lg  # noqa: E402
from kinds import Kinds  # noqa: E402


class Voice:
    """The class a holarchy holds as she says, as a knower of its letters (Holarchy.voice): a tilt, hers to fix and so told
    whole. It hears nothing itself: the holarchy keeps the class and its masses."""
    hers = True

    def __init__(self, h):
        self.h = h

    def says(self):
        return self.h.voice()

    def hear(self, sym):
        pass

    def follow(self, sym):
        pass

    def rest(self):
        pass


class Saying:
    """A saying laid on level 0's runs: what a level above knows of the next unit, a tilt for each unit it names and one for every
    other, said of the next letter. With w(u) a weight for each unit and D(r, x) the units below run r's child by letter x, the
    next letter's tilt is the mean tilt over D(r, x), weighed by w, over the mean over the units that go on from r; and, as often
    as r is itself a whole unit, the same over the units that could begin, over the mean over all. Along a unit's letters the
    factors telescope to its tilt over the mean: the whole tilt is delivered for any weights, and the weights decide where along
    the unit it lands. Each run of level 0 a unit laid passes through holds the masses (w tilt), weights and counts of the units
    laid through it and of the unit it is; every other unit is weighed by its count and worth `rest`. Three calls: clear, lay,
    says."""

    def __init__(self, rest=0):
        self.clear(rest)

    def clear(self, rest):
        self.through, self.own, self.all, self.rest = {}, {}, [0, 0, 0], rest   # by run: [mass, weight, count]

    def lay(self, L, u, tilt, weight=None):
        """Unit u laid, or laid again, with its tilt (to 2^-16) and its weight (None: its count)."""
        if u >= len(L.unit_node):
            return
        node = L.unit_node[u]
        g = L.ended[node]
        w = g if weight is None else weight
        now = [((tilt >> (FRACTION // 2)) * w) >> (FRACTION // 2), w, g]
        was = self.own.get(node, [0, 0, 0])
        self.own[node] = now
        self.all = [a + n - o for a, n, o in zip(self.all, now, was)]
        while node:
            t = self.through.get(node, [0, 0, 0])
            self.through[node] = [a + n - o for a, n, o in zip(t, now, was)]
            node = L.parent[node]

    def lift(self, L, u):
        """Unit u back among the rest: laid with nothing, where it was laid."""
        if u >= len(L.unit_node):
            return
        node = L.unit_node[u]
        was = self.own.get(node)
        if was is None:
            return
        self.own[node] = [0, 0, 0]
        self.all = [a - o for a, o in zip(self.all, was)]
        while node:
            t = self.through.get(node, [0, 0, 0])
            self.through[node] = [a - o for a, o in zip(t, was)]
            node = L.parent[node]

    def weight(self, L, node):                  # the units' weight through a run: those laid as laid, the rest by their counts
        t = self.through.get(node, [0, 0, 0])
        return L.through[node] - t[2] + t[1]

    def mass(self, L, node):                    # and their mass, the rest's by the rest's tilt
        t = self.through.get(node, [0, 0, 0])
        return t[0] + ((self.rest * (L.through[node] - t[2])) >> FRACTION)

    def says(self, L, units):
        """What it says of the next letter where level 0's run stands: a tilt to 2^-16 for each, None for nothing."""
        one = 1 << FRACTION
        ground = units - self.all[2] + self.all[1]
        whole = self.all[0] + ((self.rest * (units - self.all[2])) >> FRACTION)
        if not whole or not ground:
            return None

        def share(a, b):                            # a / b to 2^-16, the two moved down until b holds in half a span
            down = max(b.bit_length() - PLACES // 2, 0)
            return ((a >> down) << FRACTION) // ((b >> down) or 1)

        begins = {sym: (share(self.weight(L, ch), ground), share(self.mass(L, ch), whole))
                  for sym, ch in L.child[0].items() if self.weight(L, ch)}
        at, ground_, held = L.at, {}, {}
        if not at:                                  # nothing of a unit said yet: a unit begins
            ground_, held = {sym: g for sym, (g, c) in begins.items()}, {sym: c for sym, (g, c) in begins.items()}
        else:
            t, own = self.through.get(at, [0, 0, 0]), self.own.get(at, [0, 0, 0])
            runs, ends = self.weight(L, at), L.ended[at] - own[2] + own[1]
            on = (t[0] - own[0]) + ((self.rest * ((L.through[at] - L.ended[at]) - (t[2] - own[2]))) >> FRACTION)
            for sym, (g, c) in begins.items():      # as often as the run is a whole unit, a unit begins
                ground_[sym], held[sym] = ends * g, ends * c
            for sym, ch in L.child[at].items():     # and as often as it is not, it goes on: the ground says how often
                b = self.weight(L, ch)
                if b:
                    ground_[sym] = ground_.get(sym, 0) + (b << FRACTION)
                    held[sym] = held.get(sym, 0) + ((runs - ends) * share(self.mass(L, ch), on) if on else 0)
        tilt = {sym: min((held[sym] << FRACTION) // g, 1 << (PLACES // 2)) for sym, g in ground_.items() if g}
        if not tilt:
            return None
        return lambda sym: tilt.get(sym, one)


CLASS_PLACES, CLASS_SPANS = PLACES + 1, PLACES // 2   # a class: a stretch's index times CLASS_PLACES, and the places of a count
RATE_ONE = 1 << (PLACES // 2)                             # a rate's one: 2^32
QUARTER = PLACES // 4


def span_of(b):
    return 1 << (b << 1)         # 1, 4, 16, 64, ...: the unit just said, then each stretch four times the last


def share16(a, b):
    """a / b to 2^-16, the two moved down until b holds in half a span."""
    down = max(b.bit_length() - PLACES // 2, 0)
    return ((a >> down) << FRACTION) // ((b >> down) or 1)


def part_of(a, s, scale):
    """a·s/scale, s up to a rate's one: a moved down until it holds in half a span, and back up."""
    down = max(a.bit_length() - PLACES // 2, 0)
    return ((a >> down) * s // scale) << down

def letter_share(flow):
    """A flow over the wave, to 2^-32."""
    sh = max(flow.bit_length() - PLACES // 2, 0)
    w = WAVE >> sh
    return ((flow >> sh) << (PLACES // 2)) // w if w else 0


class Kept:
    """What a passage keeps, told to her letters by class in place of the lendings (holarchy.h, Kept). The units said at her
    place since the prompt each stand in a class: the shortest of the stretches 1, 4, 16, ... (as many as the lendings have)
    that holds its last saying, and the binary places of her count of it. A class's rate is how often a unit standing in it came
    back at the next moment over the moments units stood in it, counted as she hears and read each time what she has heard at
    her place doubles (a class that has stood fewer moments than the places of what she has heard, squared, reads its rarer
    neighbour's). Its form: a summand where level 1's belief in its units as they return is below the ground's share of them,
    a factor otherwise. Summands are lent to the letters as a share, each standing unit by its rate, held as the chance that the
    unit being heard is a returning one; factors are told as a tilt, a unit's rate over its share of the ground. As she says,
    whether the unit begun is a standing one is dealt by its share as it is, and the unit is spelled inside that side, told
    whole; the unit she says stands as said, her count of it unmoved."""

    def __init__(self, h):
        self.h = h
        n = CLASS_SPANS * CLASS_PLACES
        self.pop, self.came, self.stood, self.since = [0] * n, [0] * n, [0] * n, [0] * n
        self.above, self.below, self.rate = [0] * n, [0] * n, [0] * n
        self.last, self.places_at, self.class_of = {}, {}, {}
        self.seq, self.spans = [], 0
        self.stand, self.summand, self.factor = Saying(), Saying(), Saying()
        self.pi, self.side, self.said = RATE_ONE, 0, False
        self.dealt, self.drawn = [0, 0], 0
        self.begins = {}                          # as she says: by letter, a unit beginning with it standing and fresh, to 2^-32

    def moments(self):
        return len(self.h.hold.seq)

    def stood_now(self, c, heard):
        self.stood[c] += self.pop[c] * max(heard - self.since[c], 0)
        self.since[c] = heard

    def class_read(self, c, heard):
        b, r = divmod(c, CLASS_PLACES)
        enough = heard.bit_length() ** 2
        while r:
            self.stood_now(b * CLASS_PLACES + r, heard)
            if self.stood[b * CLASS_PLACES + r] >= enough:
                break
            r -= 1
        return b * CLASS_PLACES + r

    def is_summand(self, c, heard):
        k = self.class_read(c, heard)
        return self.below[k] > self.above[k]

    def lay(self, u):
        h, L = self.h, self.h.lv[0]
        c = self.class_of.get(u)
        rate = self.rate[c] if c is not None else 0
        g = L.ended[L.unit_node[u]] if u < len(L.unit_node) else 0
        if c is None or not rate or not g:
            for sy in (self.stand, self.summand, self.factor):
                sy.lift(L, u)
            return
        self.stand.lay(L, u, 1 << FRACTION, rate)
        if self.is_summand(c, self.moments()):
            self.summand.lay(L, u, 1 << FRACTION, rate)
            self.factor.lift(L, u)
        else:
            tilt = (rate * h.units // g) >> QUARTER
            self.factor.lay(L, u, min(tilt, 1 << (PLACES // 2)))
            self.summand.lift(L, u)

    def stands_in(self, u, c):
        heard, was = self.moments(), self.class_of.get(u)
        if was is not None:
            self.stood_now(was, heard)
            self.pop[was] -= 1
        if c is not None:
            self.stood_now(c, heard)
            self.pop[c] += 1
        if c is None:
            self.class_of.pop(u, None)
        else:
            self.class_of[u] = c
        self.lay(u)

    def rates_read(self):
        heard = self.moments()
        for c in range(CLASS_SPANS * CLASS_PLACES):
            k = self.class_read(c, heard)
            self.rate[c] = self.came[k] * RATE_ONE // self.stood[k] if self.stood[k] else 0
        for i, u in enumerate(self.seq):
            if self.class_of.get(u) is not None and self.last.get(u) == i + 1:
                self.lay(u)

    def unit(self, u, learns, flow1):
        """A unit at her place, heard (learns: counted) or her own."""
        h, L = self.h, self.h.lv[0]
        heard = self.moments()
        self.seq.append(u)
        t = len(self.seq)
        g = L.ended[L.unit_node[u]] if u < len(L.unit_node) else 0
        while self.spans < CLASS_SPANS - 1 and span_of(self.spans) << 1 <= t + 1:
            self.spans += 1
        c = self.class_of.get(u)
        if learns and c is not None:
            belief = lg(flow1) + lg(h.units) if flow1 else 0
            ground = lg(WAVE) + lg(g - 1 if g > 1 else 1)   # level 1's flow over the wave, against her count over all
            self.stood_now(c, heard)
            self.came[c] += 1
            if belief >= ground:
                self.above[c] += belief - ground
            else:
                self.below[c] += ground - belief
        self.last[u], self.places_at[u] = t, g.bit_length()
        self.stands_in(u, self.places_at[u] if self.spans else None)
        for b in range(self.spans):               # a unit last said a stretch ago moves on to the next stretch
            if t < span_of(b) + 1:
                break
            i = t - span_of(b) - 1
            v = self.seq[i]
            if self.last.get(v) == i + 1:
                self.stands_in(v, (b + 1) * CLASS_PLACES + self.places_at[v] if b + 1 < self.spans else None)
        if learns and heard and not heard & (heard - 1):
            self.rates_read()

    def clear(self):
        heard = self.moments()
        for u in self.seq:
            c = self.class_of.get(u)
            if c is not None:
                self.stood_now(c, heard)
                self.pop[c] -= 1
            self.class_of.pop(u, None)
            self.last.pop(u, None)
        self.seq, self.spans, self.side, self.pi, self.said = [], 0, 0, RATE_ONE, False
        self.stand, self.summand, self.factor = Saying(), Saying(), Saying()

    def again(self):
        """She hears again after saying: the passage holds what she heard since the prompt."""
        if not self.said:
            return
        self.clear()
        seq = self.h.hold.seq
        for q in range(min(self.h.prompt_at, len(seq)), len(seq)):
            self.unit(seq[q], False, 0)

    def tell(self, saying):
        h, m, L = self.h, self.h.lv[0].m, self.h.lv[0]
        if not m.port_sym or not self.stand.all[1]:
            return
        at, one = L.at, 1 << FRACTION
        R = min(self.stand.all[1], RATE_ONE - (RATE_ONE >> 4))
        rest = ((RATE_ONE - R) >> QUARTER) * (self.pi >> QUARTER)
        kids = sorted(L.child[at].items())
        close = share16(L.ended[at], L.through[at]) if at else one   # how often the run is a whole unit: the next letter begins one
        if saying:                                     # a unit begun with each letter: a standing one by its share, or fresh
            flow, W = m.flow(), self.stand.all[1]
            self.begins = {}
            for p, x in enumerate(m.port_sym):
                ch = L.child[0].get(x)
                w = self.stand.through.get(ch, [0, 0, 0])[1] if ch is not None else 0
                stand = w if R == W else (((w >> QUARTER) * (R >> QUARTER)) // ((W >> QUARTER) or 1)) << QUARTER
                self.begins[x] = (stand, ((RATE_ONE - R) >> QUARTER) * (letter_share(flow[p]) >> QUARTER))
        if saying and self.side:
            own = self.stand.own.get(at, [0, 0, 0])[1] if at else 0
            ws = {x: self.stand.through.get(ch, [0, 0, 0])[1] for x, ch in kids}
            through = sum(ws.values())
            if self.side == 1 and not through and not own:
                self.side = 2                          # no standing unit goes on from here: it is fresh
            fs = [letter_share(f) for f in flow]
            if self.side == 1:   # the standing units through the run by their weights, and where one ends, the letters' own
                mass = [ws.get(x, 0) + (own >> QUARTER) * (f >> QUARTER) for x, f in zip(m.port_sym, fs)]
            else:                # fresh: each letter by the chance it goes on to no standing unit
                mass = []
                for p, x in enumerate(m.port_sym):
                    w, f = ws.get(x, 0), fs[p]
                    mean = (rest >> QUARTER) * (f >> QUARTER)
                    mass.append((f >> QUARTER) * (share16(mean, mean + w) if w else one))
            whole = sum(mass)
            P = [share16(a, whole) << FRACTION for a in mass]
            told = {x: min((a << FRACTION) // f, one << FRACTION) for a, f, x in zip(P, fs, m.port_sym) if f}
            m.tell(len(h.knowers) << 2, lambda sym: told.get(sym, one), True)
            return
        if self.summand.all[1]:                        # the summands: a share, as the chance the unit is a returning one; where
            mass = {}                                  # the run is whole, the chance a unit begun is one

            def claims(node, denom, part):
                for p, x in enumerate(m.port_sym):
                    ch = L.child[node].get(x)
                    w = self.summand.through.get(ch, [0, 0, 0])[1] if ch is not None else 0
                    claim = ((w >> QUARTER) * one) // ((denom >> QUARTER) or 1) if w else 0
                    if claim:
                        mass[p] = mass.get(p, 0) + ((min(claim, one) * part) >> FRACTION)
            through = sum(self.summand.through.get(ch, [0, 0, 0])[1] for x, ch in kids) if at else 0
            if through and close < one:
                claims(at, rest + through, one - close)
            if close:
                claims(0, ((RATE_ONE - R) >> QUARTER) * (RATE_ONE >> QUARTER) + self.summand.all[1], close)
            mass = {p: min(v, one) for p, v in sorted(mass.items()) if v}
            if mass:
                m.lend(0, mass, True)
        if self.factor.all[2] and h.units:          # the factors: a tilt, every other unit's the rest
            Rf = R - min(self.summand.all[1], R)
            share = self.factor.all[2] * RATE_ONE // h.units
            self.factor.rest = ((((RATE_ONE - Rf) >> QUARTER) << FRACTION) // (((RATE_ONE - share) >> QUARTER) or 1)
                                if share < RATE_ONE and Rf < RATE_ONE else one)
            said = self.factor.says(L, h.units)
            if said is not None:
                m.tell(len(h.knowers) << 2, said)

    def said_unit(self, unit, said):
        """As she says, a unit has closed and the next has begun with `said`: the unit stands as said, and the side of the one
        begun is dealt by its share as it is."""
        m = self.h.lv[0].m
        self.said = True
        self.drawn += self.side == 1 and self.class_of.get(unit) is not None
        self.unit(unit, False, 0)
        f = letter_share(m.flow_now[m.port_sym.index(said)]) if said in m.port_sym else 0
        self.pi = f or 1
        w, fresh = self.begins.get(said, (0, 0))      # as the letter was told: a unit begun with it standing, and fresh
        self.side = m.pick([w, fresh or 1]) + 1 if w else 2
        self.dealt[self.side - 1] += 1


class Level:
    def __init__(self):
        self.m = Medium()
        self.parent, self.sym, self.child, self.unit = [None], [None], [{}], [None]   # node 0: the empty run
        self.through, self.ended = [0], [0]         # by node: the units heard that pass through its run, and that are its run
        self.unit_node = []
        self.at = self.held = self.cuts = self.stretched = 0
        self.heard = self.most = 0                  # the units this place has heard, and the most any place has
        self.places = {}                            # each place's run, certainty and units heard while another's are the level's

    def enter(self, here, k):
        self.places[here] = (self.at, self.held, self.heard)
        self.at, self.held, self.heard = self.places.pop(k, (0, 0, 0))
        self.m.enter(k)

    def node_past(self, at, sym):
        if sym not in self.child[at]:
            self.child[at][sym] = len(self.parent)
            self.parent.append(at), self.sym.append(sym), self.child.append({}), self.unit.append(None)
            self.through.append(0), self.ended.append(0)
        return self.child[at][sym]

    def unit_of(self):
        if self.unit[self.at] is None:
            self.unit[self.at] = len(self.unit_node)
            self.unit_node.append(self.at)
        return self.unit[self.at]

    def spell(self, u):
        out, at = [], self.unit_node[u]
        while at:
            out.append(self.sym[at])
            at = self.parent[at]
        return out[::-1]


class Wires:
    """A role as a wire between places (holarchy.h, Wires). Her units at her place fall into stretches between rests: a unit
    holding the rest's letter ends one. A unit's place in a stretch is counted in its kind, the i-th of its kind, and plainly,
    the i-th unit of the stretch. A wire says the j-th unit of a kind (or the j-th unit) in a stretch is the i-th of that kind
    (or the i-th unit) in the stretch before. Where the kinds are chosen again, every letter her units have held is tried as
    a rest and the wires counted over the units heard: how often a wire's two places both stood (tries), how often they held
    one unit (hits), and what its hits save, the places of naming the unit among its kind's (or among all the units heard)
    over the places of saying hit or miss. A wire is kept where it saves more than its name (the places of the kinds three
    times and of the units heard), and a rest where its kept wires save more than the places of naming it among the letters
    tried. A stretch longer than the places of the units heard is passed over, and no unit past them counted. A prompt
    begins with no stretch before. As level 1 moves on, the kept wires whose second place is the next of their kind take
    their shares of that kind's flow for the units at their first places, the kind's ring members the rest; then the plain
    wires whose second place is the next of the stretch take theirs of the whole."""

    def __init__(self, h):
        self.h, self.rests, self.saving = h, [], 0     # each kept rest: [letter, kept wires, stretch before, this one, its length]
        self.letters = {}                           # by unit: the letters it holds

    def holds(self, u):
        if u not in self.letters:
            self.letters[u] = set(self.h.lv[0].spell(u))
        return self.letters[u]

    def moved(self, u, places):
        """One unit more at her place: in every kept rest's stretch, and the stretch before where the rest closes it."""
        k, plain = self.h.kinds.of(u), self.h.kinds.n
        for st in self.rests:
            if st[4] < places + 1:                  # past the places nothing more is held: the stretch is passed over
                st[3].setdefault(k, []).append(u)
                st[3].setdefault(plain, []).append(u)
            st[4] += 1
            if st[0] in self.holds(u):
                st[2] = st[3] if st[4] <= places else {}
                st[3], st[4] = {}, 0

    def clear(self):
        for st in self.rests:
            st[2], st[3], st[4] = {}, {}, 0

    def count(self):
        """The kinds chosen again: the wires counted over the units heard, every letter tried as a rest."""
        h, K = self.h, self.h.kinds
        seq = h.hold.seq
        places, name, plain = len(seq).bit_length(), lg(K.n) * 3 + lg(len(seq)), K.n
        unit_n, kind_n = {}, {}
        for u in seq:
            unit_n[u] = unit_n.get(u, 0) + 1
            kind_n[K.of(u)] = kind_n.get(K.of(u), 0) + 1
        letters = sorted({c for u in set(seq) for c in self.holds(u)})
        rest_name = lg(len(letters))
        self.rests, self.saving = [], 0
        for r in letters:
            stats, prev, cur, n_cur = {}, {}, {}, 0
            for u in seq:
                k = K.of(u)
                if n_cur < places:                  # nothing past the places is counted
                    keys = ((k, kind_n[k]), (plain, len(seq))) if k != K.n - 1 else ((plain, len(seq)),)
                    for kk, among in keys:          # in its kind (not the rest's kind, units no kind holds), and plainly
                        j = len(cur.get(kk, ()))
                        for i, v in enumerate(prev.get(kk, ())):
                            st = stats.setdefault((kk, i, j), [0, 0, 0])
                            st[0] += 1
                            if v == u:
                                st[1] += 1
                                st[2] += max(lg(among) - lg(unit_n[u]), 0)
                if n_cur < places + 1:
                    cur.setdefault(k, []).append(u)
                    cur.setdefault(plain, []).append(u)
                n_cur += 1
                if r in self.holds(u):
                    prev = cur if n_cur <= places else {}
                    cur, n_cur = {}, 0
            kept, total = {}, 0
            for (k, i, j), (t, hit, saved) in sorted(stats.items()):
                miss = t - hit
                net = saved - (hit * (lg(t) - lg(hit)) if hit else 0) - (miss * (lg(t) - lg(miss)) if miss else 0)
                if hit and net > name:
                    kept.setdefault((k, j), []).append((i, hit, t))
                    total += net - name
            if total > rest_name:
                self.rests.append([r, kept, {}, {}, 0])
                self.saving += total - rest_name
        for u in seq:
            self.moved(u, places)

    def expect(self, out):
        """The kinds' expectation (unit: share): the kept wires of every rest whose second place is the next of their kind
        taking their shares of the kind's flow for the units at their first places, its ring members the rest; then the
        plain ones whose second place is the next of the stretch, their shares of the whole."""
        K = self.h.kinds
        if not self.rests or not out:
            return out
        flow, plain = K.path.flow(), K.n

        def wires_at(k):
            return [(st[2][k][i], hit, t) for st in self.rests for i, hit, t in st[1].get((k, len(st[3].get(k, ()))), ())
                    if i < len(st[2].get(k, ()))]
        for port, k in enumerate(K.path.port_sym):
            wires = wires_at(k)
            if not wires or not flow[port]:
                continue
            whole = sum(hit * RATE_ONE // t for _, hit, t in wires)
            scale = max(whole, RATE_ONE)
            for u in [u for u in out if K.of(u) == k]:
                out[u] = part_of(out[u], scale - whole, scale)
            for u, hit, t in wires:
                out[u] = out.get(u, 0) + part_of(flow[port], hit * RATE_ONE // t, scale)
        wires, all_flow = wires_at(plain), sum(flow)
        if wires and all_flow:
            whole = sum(hit * RATE_ONE // t for _, hit, t in wires)
            scale = max(whole, RATE_ONE)
            for u in list(out):
                out[u] = part_of(out[u], scale - whole, scale)
            for u, hit, t in wires:
                out[u] = out.get(u, 0) + part_of(all_flow, hit * RATE_ONE // t, scale)
        return {u: f for u, f in out.items() if f}

class Holarchy:
    def __init__(self, levels):
        self.lv = [Level() for _ in range(max(levels, 1))]
        self.hold = Hold()                          # a class held across a stretch of the units the level above hears
        self.writing, self.held, self.written, self.prompt_at = False, 0, 0, 0
        self.letters = True                         # level 1's writing weighed by what the letters expect of its units' first letters
        self.lending = []                           # [span, the count on each run of level 0, how many units]: level 1's last units, laid down
        self.here, self.places = 0, {}              # the place she hears and writes from; the others' lendings and prompts
        self.knowers = []                           # the knowers of the bottom level: each hears, follows, rests and says
        self.units = 0                              # the units level 0 has cut, at every place
        self.voiced, self.saying, self.say_began = False, False, False   # the class held says to the letters as she says (Voice)
        self.said_class, self.said_units, self.said_drawn = None, 0, {}
        self.said = Saying()                        # the class held's paying units, laid with their bags (Saying)
        self.wrote = []                             # while she says: the units since the prompt began, heard and then her own
        self.wrote_from, self.wrote_in = 0, []      # where her own begin; for each, the lendings that took it (a binary place each)
        self.kinded, self.kinds = False, Kinds()    # level 1's units have kinds, lent to its wave as a second path (kinded_on)
        self.expects = False                        # level 1 lends down what its contexts expect next (looked)
        self.ahead, self.ahead_place = {}, 0        # those units' shares on level 0's runs, and the place they are lent at
        self.asking, self.asked_from, self.asked_names = False, 0, 0   # questions that do not teach (ask)
        self.passage, self.kept = False, Kept(self)   # what a passage keeps, in place of the lendings (one place)
        self.wired, self.wires = False, Wires(self)   # wires between places in kinds, lent with the kinds (one place)

    def enter(self, k):
        """Place k becomes the one she hears and writes from: its run, certainty and wave at every level, its units and what level 1
        lends it."""
        if k == self.here:
            return
        for L in self.lv:
            L.enter(self.here, k)
        self.hold.enter(k)
        self.places[self.here] = (self.lending, self.prompt_at)
        self.lending, self.prompt_at = self.places.pop(k, ([], 0))
        self.here = k

    def lay(self, count, u, d):
        L, at = self.lv[0], self.lv[0].unit_node[u]
        while at:
            count[at] = count.get(at, 0) + d
            at = L.parent[at]

    def lend_heard(self):
        """Level 1 has heard a unit: each lending takes it and lets its oldest go; 4, 16, 64, ... of its last units while two of the
        longest are heard."""
        if self.wrote:                              # she hears again after saying: the lendings hold what she heard
            self.wrote = []
            for g in self.lending:
                g[1], g[2] = {}, 0
                for u in self.hold.seq[max(self.prompt_at, len(self.hold.seq) - 1 - g[0]):-1]:
                    self.lay(g[1], u, 1)
                    g[2] += 1
        seq, since = self.hold.seq, min(self.prompt_at, len(self.hold.seq))
        n = len(seq)
        for g in self.lending:
            self.lay(g[1], seq[n - 1], 1)
            g[2] += 1
            if n - 1 - since >= g[0]:
                self.lay(g[1], seq[n - 1 - g[0]], -1)
                g[2] -= 1
        span = self.lending[-1][0] * 4 if self.lending else 4
        while 2 * span <= n + 1 and not self.asking:
            count, held = {}, 0
            for i in range(n - span if n - since > span else since, n):
                self.lay(count, seq[i], 1)
                held += 1
            self.lending.append([span, count, held])
            span *= 4

    def kinded_on(self, unit, heard):
        """Level 1 has moved on by a unit at her place: the kinds hear it (or follow it, where she said it), are chosen again
        where the units heard have doubled, and what their path and rings expect next is lent to level 1's wave."""
        m1, k = self.lv[1].m, self.kinds
        n = len(self.hold.seq)
        if heard:
            k.hear(unit)
            if n > 1 and not n & (n - 1):
                k.grow(self.hold.seq)
                if self.wired:
                    self.wires.count()
            elif self.wired:
                self.wires.moved(unit, n.bit_length())
        else:
            k.follow(unit)
            if self.wired:
                self.wires.moved(unit, n.bit_length())
        expected = self.wires.expect(k.expect()) if self.wired else k.expect()
        mass = {m1.port_sym.index(u): f for u, f in expected.items() if u in m1.port_sym}
        if mass:
            m1.lend(TOLD - 1, mass)

    def looked(self):
        """Level 1 has moved on at her place: the units its contexts above the ground expect next are laid on level 0's runs, each
        with its share of the wave, those with as much as one part in 2^8 of it. (A common context expects thousands of
        units, nearly all with shares the letters' own contexts hold already; laying them all took four times the hearing.)"""
        m1 = self.lv[1].m
        self.ahead, self.ahead_place = {}, self.here
        for port, share in sorted(m1.expected().items()):
            if share >> (PLACES // 2 - PLACES // 8):    # a share under one part in 2^8 of the wave is not lent
                self.lay(self.ahead, m1.port_sym[port], share)

    def lend_said(self, unit):
        """She has said a unit: her lendings are her last units and no count of hers, so each lets its oldest go as it does when
        she hears, and takes her own unit only where it holds none that begins so. (Taking every one, a unit she wrote was
        lent the more for it and written again: `hand hand hand hand`.)"""
        if not self.wrote:
            self.wrote = list(self.hold.seq[min(self.prompt_at, len(self.hold.seq)):])
            self.wrote_from, self.wrote_in = len(self.wrote), [0] * len(self.wrote)
        self.wrote.append(unit)
        self.wrote_in.append(0)
        at = len(self.wrote) - 1
        for j, g in enumerate(self.lending):
            span, count = g[0], g[1]
            if not count.get(self.lv[0].unit_node[unit], 0):
                self.lay(count, unit, 1)
                g[2] += 1
                self.wrote_in[at] |= 1 << j
            if at >= span and (at - span < self.wrote_from or self.wrote_in[at - span] >> j & 1):
                self.lay(count, self.wrote[at - span], -1)
                g[2] -= 1

    def lend_down(self):
        """Each lending's units that begin with the run level 0 is hearing, as the symbols that would come next. A lending that
        holds no more units than the one below it holds the same units, and is not lent: after a new start every stretch
        holds the prompt's few units, and lent once a stretch they are the same evidence as many times as she has stretches
        (a place that had heard a long stretch then wrote its prompt's words over and over)."""
        L = self.lv[0]
        for j, (span, count, held) in enumerate(self.lending):
            if j and held <= self.lending[j - 1][2]:
                continue
            mass = {}
            for sym in sorted(L.child[L.at]):
                kid = L.child[L.at][sym]
                if count.get(kid, 0) and sym in L.m.port_sym:
                    mass[L.m.port_sym.index(sym)] = count[kid]
            if mass:
                L.m.lend(j, mass)
        if self.expects and self.ahead and self.ahead_place == self.here:   # and what level 1 expects, the last lent junction
            mass = {}
            for sym in sorted(L.child[L.at]):
                kid = L.child[L.at][sym]
                if self.ahead.get(kid, 0) and sym in L.m.port_sym:
                    mass[L.m.port_sym.index(sym)] = self.ahead[kid]
            if mass:
                L.m.lend(TOLD - 1, mass)

    def tell(self, saying=False, placed=False):
        """Each knower's saying told to the bottom's wave at her place. First those whose saying is a share of its own
        (`beside`): each is lent beside the contexts, by the junctions below the one level 1 lends what it expects by, one for
        each such knower and kind of state. Then the tilts, in the order the knowers were given: knower i in a state of kind c
        is the told junction that i and c name. A telling holds the flow as it stood when told, so the shares are lent first:
        a tilt told before a share was lent would hold the wave without it. As she says (`saying`), a knower whose state is
        hers to fix (`hers`) is told whole: its junction holds what its tilt moves, where as she hears its tube's hold
        stands; a share that is hers now (`holds`: the rings' figure held for the turn she says) holds the whole wave that
        reaches it. `placed`: only the knowers with a place each (enter), at the medium's place."""
        m = self.lv[0].m
        if not m.port_sym:
            return
        for i, kn in enumerate(self.knowers):
            said = kn.says() if getattr(kn, "beside", False) and (not placed or hasattr(kn, "enter")) else None
            if said is None:
                continue
            mass = {p: said[0](sym) for p, sym in enumerate(m.port_sym)}
            if any(mass.values()):
                j = TOLD - 2 - i - len(self.knowers) * said[1]
                m.lend(j, mass, True)
                if saying and getattr(kn, "hers", False) and (not hasattr(kn, "holds") or kn.holds()):
                    m.lent[j].least = 0                # hers now: the share holds the whole wave that reaches it
        for i, kn in enumerate(self.knowers):
            said = None if getattr(kn, "beside", False) or (placed and not hasattr(kn, "enter")) else kn.says()
            if said is not None:
                m.tell(i + len(self.knowers) * said[1], said[0], saying and getattr(kn, "hers", False))

    def knowers_enter(self, k):
        for kn in self.knowers:
            if hasattr(kn, "enter"):
                kn.enter(k)

    def hear(self, sym, k=0):
        self.moment([(self.here, sym)], k)

    def moment(self, heard, k=0):
        """Places of the world heard at once at level k, each (place, symbol), the places in order: level 0's each laid what level 1
        lends it, level 1's each heard into the hold; the level hears them in one moment, and the places whose certainty halved cut
        a unit, those units the next moment of the level above."""
        here, L = self.here, self.lv[k]
        asked = self.asking and len(heard) == 1 and heard[0][0] == here   # a question at her place: heeded, nothing counted
        if k == 0:
            self.writing = self.say_began = False
        for p, sym in heard:
            self.enter(p)
            if k == 1:
                (self.hold.heed if asked else self.hold.hear)(sym)
                if not self.passage:
                    self.lend_heard()
                elif len(heard) == 1 and p == here:
                    self.kept.again()
            if k == 0 and len(self.lv) > 1 and not self.passage:
                self.lend_down()
        hers = k == 0 and len(heard) == 1 and heard[0][0] == here   # her own place alone: the knowers tell its wave and hear its symbol
        if hers and self.passage and len(self.lv) > 1:
            self.kept.tell(False)
        if hers:
            self.tell()
        elif k == 0 and any(hasattr(kn, "enter") for kn in self.knowers):   # many places: each place's knowers with a place
            for p, _ in heard:                                                # each tell its wave, the places in order
                self.knowers_enter(p)
                L.m.enter(p)
                self.tell(placed=True)
            self.knowers_enter(here)
            L.m.enter(here)
        if k and not asked:                         # above the bottom, stretches of 4, 16, 64, ... while a place has heard two
            span = L.stretched * 4 if L.stretched else 4
            while 2 * span <= L.most + 1:
                L.m.add_stretch(span)
                L.stretched, span = span, span * 4
        if asked:
            said = L.m.heed(heard[0][1])
            out = [(said, L.m.heard_flow, L.m.most_flow)]
        else:
            out = L.m.moment(heard)
        if k == 1 and self.passage and len(heard) == 1 and heard[0][0] == here:
            self.kept.unit(heard[0][1], not asked, out[0][1])
        if k == 0 and self.passage and hers:          # the run's chance under the letters' contexts, begun again at a cut
            f = letter_share(out[0][1])
            self.kept.pi = (self.kept.pi >> QUARTER) * (f >> QUARTER) if L.at and out[0][2] >= L.held - (L.held >> 1) else f
        cut = []
        for (p, _), (_, _, mx) in zip(heard, out):
            self.enter(p)
            if L.at and mx < L.held - (L.held >> 1):
                had = len(L.unit_node)
                cut.append((p, L.unit_of()))
                self.asked_names += asked and len(L.unit_node) > had
                if k == 0 and not asked:            # the unit's run, and every run it passed through, heard once more
                    L.ended[L.at] += 1
                    self.units += 1
                    x = L.at
                    while x:
                        L.through[x] += 1
                        x = L.parent[x]
                L.at = 0
                L.cuts += 1
        if cut and k + 1 < len(self.lv):
            self.moment(cut, k + 1)
        for (p, sym), (_, _, mx) in zip(heard, out):
            self.enter(p)
            L.at = L.node_past(L.at, sym)
            L.held = mx
            if not asked:
                L.heard += 1
                L.most = max(L.most, L.heard)
        self.enter(here)
        if self.kinded and k == 1 and len(heard) == 1 and heard[0][0] == here:
            self.kinded_on(heard[0][1], not asked)
        if self.expects and k == 1 and len(heard) == 1 and heard[0][0] == here:
            self.looked()                           # level 1 has moved on at her place: what it expects next is lent down
        if hers:
            for kn in self.knowers:
                (kn.hear if not asked else getattr(kn, "heed", kn.follow))(heard[0][1])
        elif k == 0:                                # and each hears its place's symbol, the places in order
            for p, sym in heard:
                self.knowers_enter(p)
                for kn in self.knowers:
                    if hasattr(kn, "enter"):
                        kn.hear(sym)
            self.knowers_enter(here)

    def close(self):
        for k in range(len(self.lv) - 1):
            L = self.lv[k]
            if not L.at:
                continue
            u = L.unit_of()
            L.at = L.held = 0
            L.cuts += 1
            self.hear(u, k + 1)

    def spell_down(self, k, u):
        out = []
        for part in self.lv[k].spell(u):
            self.lv[k].m.follow(part)
            out += [part] if k == 0 else self.spell_down(k - 1, part)
        return out

    def ask(self, on):
        """Questions that do not teach (on), or the world heard again (off). While she is asked each symbol she hears is heeded
        at her place: every level moves on as when she hears, its certainty cutting its units and the level above heeding them,
        the hold and the lendings take them, and each knower heeds it; nothing is counted, credited or divided, no class or kind
        is learned, and a turn shown to the rings joins no figure. A run never heard before is named, as a unit, with no count.
        A new prompt lets the last question's units go from the hold, so each question meets the world as it was heard."""
        if on and not self.asking:
            self.asked_from = len(self.hold.seq)
        if not on and self.asking:
            del self.hold.seq[self.asked_from:]
            self.prompt_at = min(self.prompt_at, self.asked_from)
        self.asking = on

    def reset(self):
        """A new prompt: every level's wave and run start again, and the hold's first class is the one the prompt's units score best."""
        for L in self.lv:
            L.m.reset_wave()
            L.at = L.held = 0
        if self.asking and self.hold.here == self.here:
            del self.hold.seq[self.asked_from:]    # the last question let go
        self.prompt_at = len(self.hold.seq)
        for g in self.lending:
            g[1], g[2] = {}, 0
        self.wrote = []
        self.kept.clear()
        self.wires.clear()
        self.ahead = {}
        self.say_began = False
        self.hold_class(None)
        self.kinds.path.reset_wave()
        for kn in self.knowers:
            kn.rest()

    def say(self):
        """One bottom symbol from the bottom's wave: lent what level 1 lends and told what the knowers say, as when she hears; the
        mouth picks under its flow, and each level's run moves on, its unit closing where its certainty halved and the level
        above following it. Nothing learns; the lendings, which are her last units and no count of hers, move on with her
        own units (lend_said)."""
        m = self.lv[0].m
        if not m.port_sym:
            return None
        if len(self.lv) > 1 and self.passage:
            self.kept.tell(True)
        elif len(self.lv) > 1:
            self.lend_down()
        if self.voiced and not self.say_began and len(self.lv) > 1 and len(self.hold.leaves) > 1 and self.hold.span:
            t = self.hold                           # she begins to say: the class her prompt's units score best is held
            recent = t.seq[self.prompt_at:] if self.prompt_at < len(t.seq) else t.seq[max(len(t.seq) - t.span, 0):]
            self.say_began, self.said_units = True, 0
            self.hold_class(t.begin(recent))
        self.saying = True
        self.tell(True)
        self.saying = False
        said = m.step(None)
        most = m.most_flow
        for kn in self.knowers:
            kn.follow(said)
        if self.passage and len(self.lv) > 1:         # the run's chance, the letter she said in it
            f = letter_share(m.flow_now[m.port_sym.index(said)])
            self.kept.pi = (self.kept.pi >> QUARTER) * (f >> QUARTER)
        sym = said
        for k, L in enumerate(self.lv):
            unit = None
            if L.at and most < L.held - (L.held >> 1):
                unit, L.at = L.unit_of(), 0
                if k == 0 and len(self.lv) > 1 and self.passage:
                    self.kept.said_unit(unit, said)
                elif k == 0 and len(self.lv) > 1:
                    self.lend_said(unit)
                if k == 0 and self.said_class is not None:   # the unit she said is drawn from the class's bag, and at a
                    self.said_drawn[unit] = self.said_drawn.get(unit, 0) + 1   # stretch's end the next class is dealt
                    if unit in self.hold.leaves[self.said_class][0]:
                        self.said.lay(self.lv[0], unit, self.hold.bag(self.said_class, unit, self.said_drawn[unit]))
                    self.said_units += 1
                    if self.said_units == self.hold.span:
                        self.said_units = 0
                        self.hold_class(self.hold.next(self.lv[1].m, self.said_class))
            L.at, L.held = L.node_past(L.at, sym), most
            if unit is None or k + 1 == len(self.lv):
                break
            up = self.lv[k + 1].m
            most, sym = (up.most() if up.port_sym else 0), unit
            up.follow(unit)
            if self.kinded and k == 0:
                self.kinded_on(unit, False)
            if self.expects and k == 0:
                self.looked()
        return said

    # ---- the class held, told to the letters as she says ---------------------------------------------------------------------
    # Her writer from the top level down tilts level 1's mouth by the class held, and a unit so dealt is spelled blind. Her one
    # writer says a letter a moment, so the class has to speak in letters: for each next letter, its chance under the class
    # over its chance under the ground, counted over the units that go on from the run so far and, as often as the run is a
    # whole unit, over the units that could begin. The class says which unit; the ground says where a unit ends, for her
    # units are cut both ways (`them` and `them `) and a class that preferred one would glue her words. A unit's mass under
    # the class is how often it was heard times its bag (Hold.bag), every unit in the bag's measure. It is told whole
    # (Medium.tell): which class she holds as she says is hers to fix, and no guess for a tube to weigh.

    def hold_class(self, c):
        """Class c is held as she says (None: none): its paying units laid on level 0's runs with their bags, by their counts."""
        self.said_class, self.said_drawn = c, {}
        self.said.clear(0 if c is None else self.hold.bag(c, None, 0))
        if c is None:
            return
        for u in sorted(self.hold.leaves[c][0]):
            self.said.lay(self.lv[0], u, self.hold.bag(c, u, 0))

    def voice(self):
        """What the class held says of the next letter at her place, as she says: a tilt, to 2^-16. None while she hears."""
        if not self.saying or self.said_class is None or not self.units:
            return None
        said = self.said.says(self.lv[0], self.units)
        return None if said is None else (said, 0)

    def tilted(self, m):
        """The level above's step when it writes with a class held: each port's drive tilted by what the class still expects of its
        unit in the stretch being written (Hold.bag)."""
        h = self.hold
        if not self.writing:
            recent = h.seq[self.prompt_at:] if self.prompt_at < len(h.seq) else h.seq[max(len(h.seq) - h.span, 0):]
            self.writing, self.held, self.written = True, h.begin(recent), 0
        flow = m.flow()
        m.flow_now = flow
        if not m.port_sym:
            return None
        drive = [(f >> (PLACES // 4)) ** 2 for f in flow]
        if not self.written:
            self.drawn = {}
        r = [h.bag(self.held, sym, self.drawn.get(sym, 0)) for sym in m.port_sym]
        if self.letters:
            w = self.lettered()
            r = [t * w(p) >> (PLACES // 4) for p, t in enumerate(r)]
        y = m.pick(m.weighed(drive, r))
        m.spend(y)
        m.follow(m.port_sym[y])
        self.drawn[m.port_sym[y]] = self.drawn.get(m.port_sym[y], 0) + 1
        self.written += 1
        if self.written == h.span:
            self.held, self.written = h.next(m, self.held), 0
        return m.port_sym[y]

    def lettered(self):
        """What the letters expect of each of level 1's units: level 0's flow of the unit's first letter over that letter's share of
        the ground, to 2^-16 (a unit whose first letter level 0 has not heard, unweighed)."""
        m0, m1 = self.lv[0].m, self.lv[1].m
        flow = m0.flow()
        ground = {dst: c for dst, c in m0.edges[m0.ground]}
        all_ = m0.n[m0.ground]
        sh = max(all_.bit_length() - PLACES // 2, 0)
        weight = {}
        for q in range(len(m0.port_sym)):
            e = WAVE * (ground.get(q, 0) >> sh) // ((all_ >> sh) or 1)    # the flow its share of the ground expects
            weight[q] = flow[q] * (1 << (PLACES // 4)) // (e or 1)
        first = [self.lv[0].spell(u)[:1] for u in m1.port_sym]
        key = [m0.port_sym.index(f[0]) if f and f[0] in m0.port_sym else None for f in first]
        return lambda p: weight[key[p]] if key[p] is not None else 1 << (PLACES // 4)

    def write(self):
        top = len(self.lv) - 1
        while top and not self.lv[top].m.port_sym:
            top -= 1
        h = self.hold
        if top == 1 and self.letters and not h.leaves:
            self.lv[1].m.weigh = self.lettered()
        if top == 1 and h.leaves:
            u = self.tilted(self.lv[1].m)
        else:
            u = self.lv[top].m.step(None)
        if u is None:
            return []
        return [u] if top == 0 else self.spell_down(top - 1, u)


SUBJECT, VERB, OBJECT = ["the cat", "the dog", "a bird", "my aunt"], ["saw", "fed", "met", "heard"], ["the fox.", "a cow.", "her son.", "the king."]


def lap(m):
    """The 64 sentences, the j-th taken at j = i m modulo 64, so no lap repeats another's order."""
    return " ".join(f"{SUBJECT[j % 4]} {VERB[j // 4 % 4]} {OBJECT[j // 16 % 4]}" for j in (i * m % 64 for i in range(64))) + " "


def world():
    h = Holarchy(2)
    text = lap(37) + lap(21) + lap(13)
    for ch in text:
        h.hear(ord(ch))
    shown = []
    for unheard in ["the dog heard a cow. ", "my aunt fed the king. "]:
        line = ""
        for ch in unheard:
            before = h.lv[0].cuts
            h.hear(ord(ch))
            line += ("|" if h.lv[0].cuts > before else "") + ch
        shown.append(line)
    print(f"units heard={len(text)} L0_units={len(h.lv[0].unit_node)} L1_symbols={len(h.lv[1].m.port_sym)} "
          f"L1_units={len(h.lv[1].unit_node)} cuts='{shown[0]}' '{shown[1]}'")
    h.reset()
    for ch in "the dog ":
        h.hear(ord(ch))
    h.close()
    wrote = []
    while len(wrote) < 120:
        w = h.write()
        if not w:
            break
        wrote += w
    print(f"write prompt='the dog ' wrote='{''.join(chr(c) for c in wrote[:120])}'")


def two_voices():
    """Two voices, in runs of three paragraphs of eight sentences. A sentence is the voice's ("i fed my cat." or "she fed her cat.")
    when a golden-section rotor (neighbouring Fibonacci numbers) is a multiple of three, and otherwise one both voices say ("the
    cow ran."), so the voice is not in the nearest past of most sentences: it holds across the paragraphs alone."""
    lo, hi = 1, 1
    while hi < 192 * 8:
        lo, hi = hi, lo + hi
    who, verbs, things = [("i", "my"), ("she", "her")], ["saw", "fed", "met", "heard"], ["dog", "cat", "fox", "son"]
    both = ["the cow ran.", "a bird sang.", "the sun set.", "it was late."]
    text = ""
    for b in range(192):
        subject, own = who[b // 3 % 2]
        for i in range(8):
            g = (8 * b + i) * lo // hi
            text += f"{both[(g + i) % 4]} " if g % 3 else f"{subject} {verbs[g % 4]} {own} {things[(8 * b + i + g) % 4]}. "
    return text


def voices():
    text = two_voices()
    h = Holarchy(2)
    for ch in text:
        h.hear(ord(ch))
    t = h.hold
    print(f"voices heard={len(text)} L1_symbols={len(h.lv[1].m.port_sym)} span={t.span} classes={len(t.leaves)} "
          f"trans={','.join(' '.join(map(str, r)) for r in t.trans)}")
    for prompt in ("i fed my cat. ", "she fed her cat. "):
        h.reset()
        for ch in prompt:
            h.hear(ord(ch))
        h.close()
        wrote = []
        while len(wrote) < 200:
            w = h.write()
            if not w:
                break
            wrote += w
        print(f"voices prompt='{prompt}' held={h.held} wrote='{''.join(chr(c) for c in wrote[:200])}'")
    # The same two voices heard with level 1 lending down what it expects, and what she says from the bottom's wave.
    h = Holarchy(2)
    h.expects = True
    code = heard = 0
    for ch in text:
        steps = h.lv[0].m.steps
        h.hear(ord(ch))
        if steps and h.lv[0].m.heard_flow:
            code, heard = code + WAVE.bit_length() - h.lv[0].m.heard_flow.bit_length(), heard + 1
    tube = h.lv[0].m.lent_tubes[TOLD - 1] if len(h.lv[0].m.lent_tubes) >= TOLD else {}
    print(f"ahead heard={len(text)} places a letter={code * 1000 // heard} in 1000 tube={','.join('%d:%d-%d' % (c, a >> 16, b >> 16) for c, (a, b) in sorted(tube.items()) if a + b)}")
    for prompt in ("i fed my cat. ", "she fed her cat. "):
        h.reset()
        for ch in prompt:
            h.hear(ord(ch))
        wrote = []
        while len(wrote) < 200:
            y = h.say()
            if y is None:
                break
            wrote.append(y)
        print(f"ahead prompt='{prompt}' said='{''.join(chr(c) for c in wrote)}'")


def voiced():
    """The two voices heard at two levels; then what she says from the bottom's wave after each voice's sentence, with the
    class held telling the letters (Voice) and without: the letters, and how many of the voice's own sentences and of the
    other's she says."""
    text = two_voices()
    for on in (False, True):
        h = Holarchy(2)
        h.voiced = on
        if on:
            h.knowers = [Voice(h)]
        for ch in text:
            h.hear(ord(ch))
        for prompt, own, other in (("i fed my cat. ", " my ", " her "), ("she fed her cat. ", " her ", " my ")):
            h.reset()
            for ch in prompt:
                h.hear(ord(ch))
            wrote = []
            while len(wrote) < 600:
                y = h.say()
                if y is None:
                    break
                wrote.append(y)
            said = "".join(chr(c) for c in wrote)
            print(f"voiced {'held' if on else 'plain'} prompt='{prompt}' own={said.count(own)} other={said.count(other)} class={h.said_class} said='{said[:200]}'")


def kinded():
    """The two voices heard at two levels with level 1's units in kinds: the kinds she finds over her own units, what level 1
    spends on the units it knew with and without them, and what she says from the bottom's wave with both lendings."""
    text = two_voices()
    spent = []
    for on in (False, True):
        h = Holarchy(2)
        h.kinded = h.expects = on
        code = known = 0
        for ch in text:
            steps = h.lv[1].m.steps
            h.hear(ord(ch))
            if h.lv[1].m.steps > steps and steps and h.lv[1].m.heard_flow:
                code, known = code + WAVE.bit_length() - h.lv[1].m.heard_flow.bit_length(), known + 1
        spent.append(code * 1000 // known)
    k, L = h.kinds, h.lv[0]
    kinds = {}
    for u in sorted(k.kind):
        kinds.setdefault(k.kind[u], []).append("".join(chr(c) for c in L.spell(u)))
    tube = h.lv[1].m.lent_tubes[TOLD - 1] if len(h.lv[1].m.lent_tubes) >= TOLD else {}
    print(f"kinded heard={len(text)} units={len(k.kind)} kinds={k.n}: {' | '.join(','.join(kinds[c]) for c in sorted(kinds))}")
    print(f"kinded places a unit in 1000: without={spent[0]} with={spent[1]} tube={','.join('%d:%d-%d' % (c, a >> 16, b >> 16) for c, (a, b) in sorted(tube.items()) if a + b)}")
    for prompt in ("i fed my cat. ", "she fed her cat. "):
        h.reset()
        for ch in prompt:
            h.hear(ord(ch))
        wrote = []
        while len(wrote) < 200:
            y = h.say()
            if y is None:
                break
            wrote.append(y)
        print(f"kinded prompt='{prompt}' said='{''.join(chr(c) for c in wrote)}'")


def passage():
    """The two voices heard at two levels, with the lendings and with what a passage keeps in their place: the places a letter
    over the second half, each class that a unit came back in (stretch, places of her count: came over stood, S a share and F
    a tilt), and what she says after each voice's sentence, the sides she dealt."""
    text = two_voices()
    spent = []
    for on in (False, True):
        h = Holarchy(2)
        h.passage = on
        code = heard = 0
        for i, ch in enumerate(text):
            steps = h.lv[0].m.steps
            h.hear(ord(ch))
            if i >= len(text) // 2 and steps and h.lv[0].m.heard_flow:
                code, heard = code + WAVE.bit_length() - h.lv[0].m.heard_flow.bit_length(), heard + 1
        spent.append(code * 1000 // heard)
    k = h.kept
    classes = []
    for b in range(k.spans):
        for r in range(1, CLASS_PLACES):
            c = b * CLASS_PLACES + r
            if k.came[c]:
                classes.append("%d.%d:%d/%d%s" % (span_of(b), r, k.came[c], k.stood[c], "S" if k.below[c] > k.above[c] else "F"))
    print(f"passage heard={len(text)} places a letter in 1000, second half: lendings={spent[0]} passage={spent[1]} classes={' '.join(classes)}")
    for prompt in ("i fed my cat. ", "she fed her cat. "):
        h.reset()
        k.dealt = [0, 0]
        for ch in prompt:
            h.hear(ord(ch))
        wrote = []
        while len(wrote) < 200:
            y = h.say()
            if y is None:
                break
            wrote.append(y)
        print(f"passage prompt='{prompt}' sides={k.dealt[0]}/{k.dealt[1]} said='{''.join(chr(c) for c in wrote)}'")


def gifts():
    """Two sentences a time: someone handed something to someone, and the second answered the first; after each pair, a sentence
    both voices say. Names, verbs and things are taken by a golden-section rotor (neighbouring Fibonacci numbers)."""
    lo, hi = 1, 1
    while hi < 4000:
        lo, hi = hi, lo + hi
    names = ["anna", "ben", "cara", "dan", "eve", "finn", "gina", "hugo", "ida", "jon", "kim", "leo", "mia", "ned", "ola", "pip",
             "rosa", "sam", "tia", "uma", "vic", "wes", "yan", "zoe"]
    verbs, answers = ["gave", "sent", "showed", "sold", "lent", "threw"], ["thanked", "paid", "called", "kissed"]
    things = ["book", "cup", "pen", "hat", "ball", "kite", "lamp", "coat"]
    both = ["the cow ran.", "a bird sang.", "the sun set.", "it was late.", "rain fell.", "we sat down.", "the bell rang.",
            "it grew cold."]
    text = ""
    for i in range(720):
        g = i * lo // hi
        a, b = names[g % 24], names[(g + 1 + i % 23) % 24]
        text += (f"{a} {verbs[(g + i) % 6]} the {things[(g + 2 * i) % 8]} to {b}. {b} {answers[(g + 3 * i) % 4]} {a}. "
                 f"{both[(g + i) % 8]} ")
    return text


def wires():
    """The gifts heard at two levels with level 1's units in kinds, without wires and with: the rest chosen and the wires kept,
    the places a unit level 1 spent on the units it knew, and what she says after a giving."""
    text = gifts()
    spent = []
    for on in (False, True):
        h = Holarchy(2)
        h.kinded = h.expects = True
        h.wired = on
        code = known = 0
        for ch in text:
            steps = h.lv[1].m.steps
            h.hear(ord(ch))
            if h.lv[1].m.steps > steps and steps and h.lv[1].m.heard_flow:
                code, known = code + WAVE.bit_length() - h.lv[1].m.heard_flow.bit_length(), known + 1
        spent.append(code * 1000 // known)
    w, L = h.wires, h.lv[0]
    shown = []
    for st in w.rests:
        for (k, j), ws in sorted(st[1].items()):
            for i, hit, t in ws:
                shown.append("%d:%d:%d>%d %d/%d" % (st[0], k, i, j, hit, t))
    print(f"wires heard={len(text)} rests={','.join(str(st[0]) for st in w.rests)} kept={len(shown)}: {' '.join(shown[:12])}")
    print(f"wires places a unit in 1000: without={spent[0]} with={spent[1]}")
    for prompt in ("gina gave the cup to dan. dan thanked ", "eve sold the hat to wes. wes paid "):
        h.reset()
        for ch in prompt:
            h.hear(ord(ch))
        h.close()
        wrote = []
        while len(wrote) < 40:
            y = h.say()
            if y is None:
                break
            wrote.append(y)
        print(f"wires prompt='{prompt}' said='{''.join(chr(c) for c in wrote)}'")


def places():
    """The three laps of the world as three places heard at once, a moment a letter, each level hearing the units its places cut in
    the next; then the second place written from."""
    h = Holarchy(2)
    texts = [lap(37), lap(21), lap(13)]
    for t in range(max(len(x) for x in texts)):
        h.moment([(k, ord(x[t])) for k, x in enumerate(texts) if t < len(x)])
    h.enter(1)
    h.reset()
    for ch in "the dog ":
        h.hear(ord(ch))
    h.close()
    wrote = []
    while len(wrote) < 120:
        w = h.write()
        if not w:
            break
        wrote += w
    print(f"places heard={sum(map(len, texts))} L0_units={len(h.lv[0].unit_node)} L1_symbols={len(h.lv[1].m.port_sym)} "
          f"L1_units={len(h.lv[1].unit_node)} wrote='{''.join(chr(c) for c in wrote[:120])}'")
    text = two_voices()                     # the two voices' text in three places: the hold's stretches are each place's own
    third = len(text) // 3
    texts = [text[:third], text[third:2 * third], text[2 * third:]]
    h = Holarchy(2)
    for t in range(max(len(x) for x in texts)):
        h.moment([(k, ord(x[t])) for k, x in enumerate(texts) if t < len(x)])
    t = h.hold
    print(f"places voices L1_symbols={len(h.lv[1].m.port_sym)} span={t.span} classes={len(t.leaves)} "
          f"trans={','.join(' '.join(map(str, r)) for r in t.trans)}")
    h.reset()
    for ch in "she fed her cat. ":
        h.hear(ord(ch))
    h.close()
    wrote = []
    while len(wrote) < 200:
        w = h.write()
        if not w:
            break
        wrote += w
    print(f"places voices held={h.held} wrote='{''.join(chr(c) for c in wrote[:200])}'")


if __name__ == "__main__":
    world()
    voices()
    places()
    kinded()
    voiced()
    passage()
    wires()
