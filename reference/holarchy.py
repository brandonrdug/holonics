#!/usr/bin/env python3
"""The holarchy's reference arithmetic: the lines `build/holarchy` must print, derived from Python's integers (docs/CONCEPTS.md).

Levels of the medium (reference/simplex.py), each hearing the units of the level below. A unit of a level ends where that level's
certainty halves: the most the wave gives one port before a symbol is below half of what it gave before the last. Writing: the top
level deals a unit, and each level below spells it, following its parts without learning.

Knowers: a part of her beside the contexts (reference/rings.py: the counters, the steps) hears what her place hears and tells
the bottom's wave what its state expects (Medium.tell). Saying: one bottom symbol a moment from the bottom's wave, lent and told
as when she hears, every level moving on as when she hears and nothing learning.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simplex import Medium, PLACES, TOLD, WAVE  # noqa: E402
from hold import Hold, FRACTION, lg  # noqa: E402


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


START, WEFT = -1, -2                   # a stretch's start, and a register, as the hub a register follows


class Binder:
    """Binding on units (holarchy_registers): a passage's words and the stretches they fall in, and which word of the stretch
    before comes again here. Units are cut by separators: the symbols before which her medium's contexts scatter most, read off
    her own counts (each context of two symbols, b x, held with the contexts y b x deeper than it: how widely its counts spread
    over y, as the square of their sum over the sum of their squares), averaged over each pair's occurrences and ranked, the
    first k of them taken where the units and their lexicon cost least in binary places; with the brackets the counters hold and
    the rests the caller says. The cut is read at each doubling of what the binder has heard, from as many symbols as there are
    pairs of the kinds heard, till two cuts agree. A stretch ends at a rest: the caller's, and each separator after which the
    next word lies nearer the rest's than the space's (the space the commonest separator). A unit heard more often than the
    square root of all units is a hub; any other is a register, kept with its role in its stretch, the hub before it and the one
    after (none where a register or a rest comes next), and whether a bracket is open. Where a stretch ends, each of its
    registers against each of the stretch before it is an edge's try, keyed by the hub before this one and that one's role,
    hubs and bracket, and a hit where their letters are the same. As she says, a word begun is ended as the stretches before
    begun so end it, one not said again here first; at a word's start, the stretch before that shares most with this one,
    rarer units weighing more, gives its registers not said again here, and the one whose edge was hit more often than not and
    most often for its tries is told, its letters and the symbol that followed them."""

    def __init__(self, h, rests=lambda y: False, brackets=lambda y: 0):
        self.h, self.rests_of, self.brackets = h, rests, brackets
        self.tri, self.pair, self.count, self.heard, self.text, self.text_from = {}, {}, {}, 0, [], 0
        self.settled, self.last_cut, self.agreed = False, None, set()
        self.sep, self.rests, self.space = set(), set(), None
        self.units, self.n_units, self.edges, self.y = {}, 0, {}, (None, None)
        self.prefixes = set()                     # level 0's runs of every unit learned and of the letters that begin one: a unit
                                                  # she has a name for (the units are level 0's: the binder keeps no trie of its own)
        self.seconds = {}                         # a stretch's second unit after the stretch before's: (count, {second: count})
        self.second_before = None
        self.rest()

    def rest(self):                             # a prompt's start rests the passage
        self.hist, self.regs, self.stretch, self.unit_from, self.last = [], [], [0], None, START
        self.open, self.pending, self.told, self.at, self.hits, self.tries, self.apart = 0, None, None, 0, 0, 0, False
        self.n_in, self.second, self.second_before, self.hub_told, self.hub_at = 0, None, None, None, 0   # the stretch's units so far,
                                                  # its second, the one before's; a unit told as the stretch's second, and how far

    def spelled(self, u):                       # a unit's letters: its run of level 0, from the empty run
        L, out = self.h.lv[0], []
        while u:
            out.append(L.sym[u])
            u = L.parent[u]
        return out[::-1]

    def cut(self):
        """The separators and the rests, read off her medium's counts and the binder's own (above)."""
        self.said = {b: 3 if self.rests_of(b) else self.brackets(b) for b in self.count}
        m, D = self.h.lv[0].m, len(self.count)
        s1, s2, sym = {}, {}, {v: y for v, y in zip(m.port_v, m.port_sym)}
        for u0, u1, v in m.faces:
            if m.depth[u0] == 2:
                key = (sym[m.last[u0]], sym[m.last[v]])
                s1[key], s2[key] = s1.get(key, 0) + m.n[v], s2.get(key, 0) + m.n[v] * m.n[v]
        num, den = {}, {}
        for (b, x), c in sorted(self.pair.items()):
            if s2.get((b, x)):
                num[b] = num.get(b, 0) + c * ((s1[(b, x)] * s1[(b, x)] << FRACTION) // s2[(b, x)])
                den[b] = den.get(b, 0) + c
        order = []                               # the most scattering first, compared by cross-multiplying
        for b in sorted(den):
            i = len(order)
            while i and num[b] * den[order[i - 1]] > num[order[i - 1]] * den[b]:
                i -= 1
            order.insert(i, b)
        places, best, best_k, k = D.bit_length() << FRACTION, None, 0, 1
        while k <= len(order) and k <= D.bit_length() << 1 and (not best_k or k <= best_k << 1 or k <= D.bit_length()):
            seps, units, cur = set(order[:k]), {}, ()
            for x in self.text[self.text_from:]:
                if x in seps:
                    if cur:
                        units[cur] = units.get(cur, 0) + 1
                    cur = ()
                    units[(x,)] = units.get((x,), 0) + 1
                else:
                    cur += (x,)
            if cur:
                units[cur] = units.get(cur, 0) + 1
            n = sum(units.values())
            cost = n * lg(n) - sum(c * lg(c) for c in units.values()) + sum((len(u) + 1) * places for u in units)
            if best is None or cost < best:
                best, best_k = cost, k
            k += 1
        sep = set(order[:best_k]) | {b for b in self.count if self.brackets(b) or self.rests_of(b)}
        plain = sorted(b for b in sep if not self.brackets(b) and not self.rests_of(b))
        if not plain:
            return sep, {b for b in sep if self.rests_of(b)}, None
        space = min(plain, key=lambda b: (-self.count[b], b))
        def after(b):                            # the symbol that follows b, past one space, where it is no separator
            out = {}
            for (a, x), c in self.pair.items():
                if a == b and x not in sep:
                    out[x] = out.get(x, 0) + c
            for (a, w, x), c in self.tri.items():
                if a == b and w == space and x not in sep:
                    out[x] = out.get(x, 0) + c
            return out
        begins = {x for (a, x) in self.pair if a == space and x not in sep}   # what begins a unit after the space
        def inside(b):                           # half or more of what follows it begins no unit: it lies inside one
            out = after(b)                       # (a lead octet of UTF-8 is followed by its continuations alone)
            t = sum(out.values())
            return t and 2 * sum(c for x, c in out.items() if x in begins) < t
        inner = {b for b in plain if b != space and inside(b)}
        sep, plain = sep - inner, [b for b in plain if b not in inner]
        primary = {b for b in sep if self.rests_of(b)}
        if not primary:
            following = lambda b: sum(1 for (a, x) in self.pair if a == b)
            others = [b for b in plain if b != space]
            primary = {min(others, key=lambda b: (-following(b), b))} if others else set()
        def apart(c1, c2):
            t1, t2 = sum(c1.values()), sum(c2.values())
            return sum(abs(c1.get(k, 0) * t2 - c2.get(k, 0) * t1) for k in set(c1) | set(c2)), t2
        rests = set(primary)
        word = {x: c for (a, x), c in self.pair.items() if a == space and x not in sep}
        for p in sorted(primary):
            ap = after(p)
            for b in plain:
                if b == space or b in primary:
                    continue
                ab = after(b)
                a, tp = apart(ab, ap)
                c, ts = apart(ab, word)
                if sum(ab.values()) and tp and ts and a * ts < c * tp:
                    rests.add(b)
        return sep, rests, space

    def counted(self, sym, y1, y2):
        if y1 is not None:
            self.pair[(y1, sym)] = self.pair.get((y1, sym), 0) + 1
            if y2 is not None:
                self.tri[(y2, y1, sym)] = self.tri.get((y2, y1, sym), 0) + 1
        self.count[sym] = self.count.get(sym, 0) + 1
        self.heard += 1
        D = len(self.count)
        self.text.append(sym)                    # its last symbols kept, as many as a cut reads from (one place: always kept)
        if len(self.text) - self.text_from > D * D * D.bit_length():
            self.text_from += 1
        if self.heard & (self.heard - 1) or self.heard < D * D * D.bit_length():   # at each doubling, once each pair of the kinds
            return                                                                 # could have been heard as often as a kind takes places
        self.units, self.n_units, self.edges, self.prefixes = {}, 0, {}, set()   # what was bound is let go at each doubling, the
        self.rest()                                                              # cut settled or not
        if self.settled:                         # the caller's brackets and rests asked again: where they moved, the cut is read again
            if self.said == {b: 3 if self.rests_of(b) else self.brackets(b) for b in self.count}:
                return
            self.settled = False
        cut = self.cut()
        last = self.last_cut or (set(), set(), None)
        self.agreed = cut[0] & last[0]           # the separators this cut and the last agree on: the binder's, and level 0's
        rests, space = cut[1] & last[1] & self.agreed, cut[2] if cut[2] in self.agreed else None
        self.settled, self.last_cut = cut == self.last_cut and bool(cut[0]), cut   # a cut of no separator settles nothing
        if (self.agreed, rests) != (self.sep, self.rests):       # the cut moved: what was bound on the old units is let go
            self.sep, self.rests, self.space = set(self.agreed), rests, space
            self.units, self.n_units, self.edges, self.prefixes = {}, 0, {}, set()
            self.rest()

    def letters(self, r):
        return tuple(self.hist[r[0]:r[0] + r[1]])

    def hub(self, u):
        c = self.units.get(u, 0)
        return c and c * c >= self.n_units

    def node_of(self, letters):                   # level 0's run of these letters, or None
        L, at = self.h.lv[0], 0
        for x in letters:
            at = L.child[at].get(x)
            if at is None:
                return None
        return at

    def unit_ends(self, learn):
        if self.unit_from is None:
            return
        letters, start, self.unit_from = tuple(self.hist[self.unit_from:]), self.unit_from, None
        u = self.node_of(letters)
        if learn and u is not None:
            self.units[u] = self.units.get(u, 0) + 1
            self.n_units += 1
            x = u
            while x:
                self.prefixes.add(x)
                x = self.h.lv[0].parent[x]
        if u not in self.prefixes:
            u = None
        self.n_in += 1
        if self.n_in == 2 and u is not None:
            self.second = u                     # the stretch's second unit
        if self.hub(u):
            if self.pending is not None:
                self.regs[self.pending][5] = u
            self.pending, self.last = None, u
            return
        self.pending = len(self.regs)            # start, length, role, the hub before, (its unit), the hub after, bracket open, before one
        self.regs.append([start, len(letters), len(self.regs) - self.stretch[-1], self.last, u, None, self.open > 0, False])
        self.last = u if u is not None else WEFT      # a register, its own unit as the hub the next one follows

    def stretch_ends(self, learn):
        if learn and self.second_before is not None and self.second is not None:   # this stretch's second unit after the one before's
            n, to = self.seconds.get(self.second_before, (0, {}))
            to[self.second] = to.get(self.second, 0) + 1
            self.seconds[self.second_before] = (n + 1, to)
        self.second_before, self.second, self.n_in = self.second, None, 0
        s = self.stretch
        if learn and len(s) > 1:
            for r in self.regs[s[-1]:]:
                for q in self.regs[s[-2]:s[-1]]:
                    key, hit = (r[3], q[3], q[5], (q[2] == 0) | (q[6] << 1)), self.letters(r) == self.letters(q)
                    if key in self.edges or hit:     # an edge is born at its first hit, and tried from then on
                        e = self.edges.setdefault(key, [0, 0])
                        e[0] += hit
                        e[1] += 1
        s.append(len(self.regs))

    def heard_sym(self, sym, learn):
        y1, y2 = self.y
        if self.hub_told is not None:            # the second unit told: followed letter by letter, done when spelled
            letters = self.spelled(self.hub_told)
            if self.hub_at < len(letters) and letters[self.hub_at] == sym:
                self.hub_at += 1
                if self.hub_at == len(letters):
                    self.hub_told = None
            else:
                self.hub_told = None
        if self.told is not None:                # the register told, its letters and the symbol after them, while she follows them
            r = self.regs[self.told]
            i = r[0] + self.at
            if self.at <= r[1] and i < len(self.hist) and self.hist[i] == sym:
                self.at += 1
                if self.at > r[1]:
                    self.told = None
            else:
                self.told = None
        if self.sep:
            if sym in self.sep:
                self.unit_ends(learn)
                self.hist.append(sym)
                if sym in self.rests:
                    self.pending = None
                    self.stretch_ends(learn)
                    if self.rests_of(sym) and y1 is not None and self.rests_of(y1):   # a blank line ends the passage
                        self.hist, self.regs, self.stretch, self.told = [], [], [0], None
                    self.last, self.open = START, 0
                elif sym != self.space:
                    if self.pending is not None:
                        self.regs[self.pending][5] = sym
                        self.regs[self.pending][7] = self.brackets(sym) == 1
                        self.pending = None
                    self.open = self.open + 1 if self.brackets(sym) == 1 else max(self.open - 1, 0) if self.brackets(sym) == 2 else self.open
                    self.last = sym
            else:
                if self.unit_from is None:
                    self.unit_from = len(self.hist)
                self.hist.append(sym)
        if learn:
            self.counted(sym, y1, y2)
        self.y = (sym, y1)

    def hear(self, sym):
        self.heard_sym(sym, True)

    def heed(self, sym):
        self.heard_sym(sym, False)

    def follow(self, sym):
        self.heard_sym(sym, False)

    def choose(self):
        s, regs = self.stretch, self.regs
        weft = {self.letters(r) for r in regs[s[-1]:]}
        if self.unit_from is not None:           # a word begun: as the stretches before end the registers it begins
            pre, best = tuple(self.hist[self.unit_from:]), None
            for k, r in enumerate(regs[:s[-1]]):
                L = self.letters(r)
                if len(L) > len(pre) and L[:len(pre)] == pre:
                    st = max(j for j in range(len(s)) if s[j] <= k)
                    key = (L in weft, -st, r[2])
                    if best is None or key < best[0]:
                        best = (key, k)
            if best is not None:
                self.told, self.at, self.hits, self.tries = best[1], len(pre), 0, 0
            return
        if len(s) < 2:
            return
        best = None                              # the stretch that shares most with this one, rarer units weighing more
        for j in range(len(s) - 1):
            names = {self.letters(r) for r in regs[s[j]:s[j + 1]]}
            shared = names & weft
            weight = sum(lg(self.n_units + 1) - lg(self.units.get(self.node_of(u), 0) + 1) for u in sorted(shared))
            free = [k for k in range(s[j], s[j + 1]) if self.letters(regs[k]) not in weft and not regs[k][7]]
            if free and (best is None or (len(shared), weight, j) > best[0]):
                best = ((len(shared), weight, j), free)
        pick = None
        after = self.brackets(self.last) == 1 if isinstance(self.last, int) and self.last >= 0 else self.last not in (START, WEFT)
        for k in best[1] if best else ():
            r = regs[k]
            h, t = self.edges.get((self.last, r[3], r[5], (r[2] == 0) | (r[6] << 1)), (0, 0))
            if not h or (h + h <= t and not after):  # an edge hit at least once tells, how far her tubes learn by its share;
                continue                                # one hit less often than not, only after a unit or an opening bracket
            if pick is None or h * pick[2] > pick[1] * t or (h * pick[2] == pick[1] * t and r[2] < regs[pick[0]][2]):
                pick = (k, h, t)
        if pick is not None:
            self.told, self.at, self.hits, self.tries = pick[0], 0, pick[1], pick[2]

    def second_chosen(self):
        """None told after the stretch's first unit, a register the stretch before held (a name bound again): its second, the one
        the stretches before followed theirs with most (Brandon, December 16: the name two units on); the register after it is
        then told as the edges tell."""
        s, regs = self.stretch, self.regs
        if self.n_in != 1 or self.second_before is None or self.unit_from is not None or len(regs) != s[-1] + 1 or len(s) < 2:
            return
        if not any(self.letters(regs[k]) == self.letters(regs[s[-1]]) for k in range(s[-2], s[-1])):
            return
        if self.second_before not in self.seconds:
            return
        n, to = self.seconds[self.second_before]
        best, most = None, 0
        for u in sorted(to):
            if to[u] > most:
                best, most = u, to[u]
        if best is not None and most > 1 and self.spelled(best):
            self.hub_told, self.hub_at, self.hits, self.tries = best, 0, most, n

    def says(self):
        if not self.sep:
            return None
        if self.told is None and self.hub_told is None:
            self.second_chosen()
        if self.told is None and self.hub_told is None:
            self.choose()
        if self.hub_told is not None:
            letters = self.spelled(self.hub_told)
            if self.hub_at >= len(letters):
                self.hub_told = None
                return None
            said, at = letters[self.hub_at], self.hub_at
        else:
            if self.told is None:
                return None
            r = self.regs[self.told]
            i = r[0] + self.at
            if i >= len(self.hist):
                self.told = None
                return None
            said, at = self.hist[i], self.at
        h, t = self.hits, self.tries
        state = 0 if at else 1 + h.bit_length() if h + h > t else 1 + PLACES + 1 + t.bit_length() - h.bit_length()
        return (lambda sym: 1 << (PLACES // 2) if sym == said else 0), state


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
        self.asking, self.asked_from, self.asked_names = False, 0, 0   # questions that do not teach (ask)
        self.binder, self.cut0 = None, None         # the binder knowing her letters, and the separators it agreed on as the moment began

    def ends(self, k, L, sym, most):
        """Whether the run at this place ends before sym: at the bottom, once the binder's last two cuts agree on a separator,
        before and after each they agree on, so level 1 hears words and the marks between them; else where its certainty halved."""
        if not L.at:
            return False
        if k == 0 and self.cut0:
            return sym in self.cut0 or L.sym[L.at] in self.cut0
        return most < L.held - (L.held >> 1)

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

    def tell(self, saying=False, placed=False):
        """Each knower's saying told to the bottom's wave at her place. First those whose saying is a share of its own
        (`beside`): each is lent beside the contexts, from the junctions below the last lent one down, one for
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
            self.cut0 = set(self.binder.agreed) if self.binder else None
        for p, sym in heard:
            self.enter(p)
            if k == 1:
                (self.hold.heed if asked else self.hold.hear)(sym)
                self.lend_heard()
            if k == 0 and len(self.lv) > 1:
                self.lend_down()
        hers = k == 0 and len(heard) == 1 and heard[0][0] == here   # her own place alone: the knowers tell its wave and hear its symbol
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
        cut, top = [], k and k + 1 == len(self.lv)   # the top above the bottom: no level hears its units, so it keeps no runs
        for (p, sym), (_, _, mx) in zip(heard, out):
            self.enter(p)
            if not top and self.ends(k, L, sym, mx):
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
            if not top:
                L.at = L.node_past(L.at, sym)
            L.held = mx
            if not asked:
                L.heard += 1
                L.most = max(L.most, L.heard)
        self.enter(here)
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
        self.say_began = False
        self.hold_class(None)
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
        if len(self.lv) > 1:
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
        sym = said
        self.cut0 = set(self.binder.agreed) if self.binder else None
        for k, L in enumerate(self.lv):
            unit = None
            if k and k + 1 == len(self.lv):             # the top keeps no runs
                L.held = most
                break
            if self.ends(k, L, sym, most):
                unit, L.at = L.unit_of(), 0
                if k == 0 and len(self.lv) > 1:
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
          f"cuts='{shown[0]}' '{shown[1]}'")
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
          f"wrote='{''.join(chr(c) for c in wrote[:120])}'")
    h = Holarchy(2)                         # written from the bottom's wave
    for t in range(max(len(x) for x in texts)):
        h.moment([(k, ord(x[t])) for k, x in enumerate(texts) if t < len(x)])
    h.enter(1)
    h.reset()
    for ch in "the dog ":
        h.hear(ord(ch))
    wrote = [h.say() for _ in range(120)]
    print(f"places said heard={h.lv[0].m.heard} hits={h.lv[0].m.hits} wrote='{''.join(chr(c) for c in wrote)}'")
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


def school(laps):
    """A school of giving: each of eight names gives one of four things to another, who thanks the giver."""
    names, verbs, things = ["Emma", "Liam", "Olivia", "Hugo", "Noah", "Zoe", "Grace", "Victor"], ["gave", "lent", "sent", "showed"], ["book", "key", "map", "pen"]
    return "".join(f"{names[i]} {verbs[((i * 8 + j) * 5 + l) % 4]} the {things[((i * 8 + j) * 5 + l) // 4 % 4]} to {names[j]}. {names[j]} thanked {names[i]}.\n"
                   for l in range(laps) for i in range(8) for j in range(8) if i != j)


def bound():
    """A school of two shapes, a giving among 24 names and a chase among 24 beasts, 800 lines heard at one place with the binder a
    knower (a line end rests) and without: the cut it reads, its edges, and what she says after two giving lines asked from a
    prompt's start, one with names she never heard. With 24 of each a name is heard less often than the square root of all
    units and is a register; the words every line of a shape holds are hubs."""
    names = "Emma Liam Olivia Hugo Noah Zoe Grace Victor Ella Oscar Ivy Felix Ruby Leo Nora Max Lucy Sam Rosa Ben Iris Jack Mia Paul".split()
    beasts = "dog fox hen owl bee rat bat cow pig ant elk yak goat lamb crow wolf bear frog duck mole seal swan moth crab".split()
    verbs, things = ["gave", "lent", "sent", "showed"], ["book", "key", "map", "pen"]
    text = ""
    for k in range(800):
        m = k // 2
        i = m * 7 % 24
        j = (i + 1 + m * 5 % 23) % 24
        if k % 2 == 0:
            text += f"{names[i]} {verbs[m % 4]} the {things[m // 4 % 4]} to {names[j]}. {names[j]} thanked {names[i]}.\n"
        else:
            text += f"The {beasts[i]} chased the {beasts[j]}. The {beasts[j]} ran from the {beasts[i]}.\n"
    prompts = (f"{names[0]} gave the book to {names[1]}. {names[1]} thanked ", "Alice gave the book to Bob. Bob thanked ")
    for on in (False, True):
        h = Holarchy(2)
        reg = Binder(h, lambda y: y == 10)
        h.knowers, h.binder = ([reg], reg) if on else ([], None)
        for ch in text:
            h.hear(ord(ch))
        h.ask(True)
        said = []
        for prompt in prompts:
            h.reset()
            for ch in prompt:
                h.hear(ord(ch))
            said.append("".join("/" if y == 10 else chr(y) for y in (h.say() for _ in range(12)) if y is not None))
        seps = "".join("/" if y == 10 else chr(y) for y in sorted(reg.sep))
        rests = "".join("/" if y == 10 else chr(y) for y in sorted(reg.rests))
        print(f"bound {'binder' if on else 'plain'} heard={len(text)} separators='{seps}' rests='{rests}' units={len(reg.units)} "
              f"edges={len(reg.edges)} hits={sum(e[0] for e in reg.edges.values())} tries={sum(e[1] for e in reg.edges.values())} "
              f"said='{'|'.join(said)}'")


if __name__ == "__main__":
    world()
    voices()
    places()
    voiced()
    bound()
