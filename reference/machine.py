"""The complete build (docs/THE_LAW.md), as the reference: slow, obvious arithmetic on whole numbers and exact ratios.

Faces: each symbol is a word in L (0) and R (1), its path in a tree that glues symbols whose futures agree (Hilbert's distance).
The point: her passage read newest first, each symbol by its face; cells are the intervals the point falls in, the tree chart
below them keeps what followed each passage (grown one whole face deeper per visit). The cascade: from her deepest cell up, each
cell passes its depth's share and returns its width's share upward; a cell speaks only once it has done better than what is
above it. Membranes: a cell also takes from the passages that differ from hers in one older symbol by a symbol of the same
smallest class, through a membrane whose permeability is what it helped against what it hurt. Tubes: a unit ends where her width
(how many different symbols have followed where she is) peaks; the units are heard by a level above, which lends its expectation
of the unit she is inside down as her ground. Mouths: each mouth integrates what reaches it; the first to fill fires, spends one
whole and keeps its remainder; she hears what she says. The return: what came is taken in on every cell of her passage.

    python3 -I reference/machine.py strings              # the three held strings, written whole (-I: reference/numbers.py
                                                         # would shadow the standard library's numbers)
    python3 -I reference/machine.py books PATH AMOUNT    # hears AMOUNT letters of a text, then writes from five prompts
"""
import copy
import re
import sys
import time
from collections import defaultdict
from fractions import Fraction as Q


def ratio(a, b):
    """a over b, two exact ratios, by their whole terms."""
    a, b = Q(a), Q(b)
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def percent(part, whole):
    part = Q(part)
    return 100 * part.numerator // (part.denominator * max(whole, 1))


class Level:
    def __init__(self, places=True):
        self.places = places
        self.id, self.of = {}, []            # symbol -> index, index -> symbol
        self.store = {}                      # passage (newest first) -> {next: count}: the tree chart
        self.word = {}                       # index -> face word (a string of 0 and 1)
        self.speak = defaultdict(lambda: [0, 0])     # cell -> [better, worse] than what is above it
        self.perm = defaultdict(lambda: [1, 1])      # (depth, position) -> [helped, hurt]
        self.heard, self.past, self.placed = 0, [], 1
        self.kids = defaultdict(set)         # passage -> the symbols that extend it in the tree chart
        self.members = defaultdict(set)

    def sym(self, s):
        """An ear and a mouth born the first time s is heard. On a placed level the newborn has no face until the faces are next
        placed, and her passage ends where it meets it. On a level never placed its face is the shallowest leaf's, halved: the
        old leaf keeps one half and the newborn takes the other."""
        if s not in self.id:
            x = self.id[s] = len(self.of)
            self.of.append(s)
            if self.places:
                self.word[x] = None
            elif not self.word:
                self.word[x] = ""
            else:
                r = min(self.word, key=lambda t: (len(self.word[t]), t))     # the shallowest leaf: faces stay short
                w = self.word[r]
                self.word[r], self.word[x] = w + "0", w + "1"
                for cut in range(len(w) + 2):
                    self.members[(w + "0")[:cut]].add(r)
                    self.members[(w + "1")[:cut]].add(x)
                self.members[w + "1"].discard(r)
        return self.id[s]

    # ---- faces: the tree that glues symbols whose futures agree
    def place(self):
        n = len(self.of)
        keys = range(n)
        vec = [[self.store.get((i,), {}).get(k, 0) + 1 for k in keys] for i in range(n)]
        def most(a, b):                      # the largest a_k / b_k, as a pair
            bn, bd = a[0], b[0]
            for x, y in zip(a, b):
                if x * bd > bn * y:
                    bn, bd = x, y
            return bn, bd
        def apart(a, b):                     # Hilbert's distance as the ratio it is the logarithm of
            p, q = most(a, b)
            r, t = most(b, a)
            return (p * r, q * t)
        def less(u, v):
            return u[0] * v[1] < v[0] * u[1]
        nodes = [(i,) for i in range(n)]
        D = {}
        for i in range(n):
            for j in range(i + 1, n):
                D[i, j] = apart(vec[i], vec[j])
        alive = list(range(n))
        tree = {i: (i,) for i in range(n)}
        nxt = n
        while len(alive) > 1:
            best = None
            for a in range(len(alive)):
                for b in range(a + 1, len(alive)):
                    i, j = alive[a], alive[b]
                    d = D[min(i, j), max(i, j)]
                    if best is None or less(d, best[0]):
                        best = (d, i, j)
            _, i, j = best
            vec.append([x + y - 1 for x, y in zip(vec[i], vec[j])])
            tree[nxt] = (tree[i], tree[j])
            alive = [k for k in alive if k not in (i, j)]
            for k in alive:
                D[k, nxt] = apart(vec[k], vec[nxt])
            alive.append(nxt)
            nxt += 1
        self.word = {}
        def walk(t, w):
            if len(t) == 1:
                self.word[t[0]] = w
            else:
                walk(t[0], w + "0"), walk(t[1], w + "1")
        if alive:
            walk(tree[alive[0]], "")
        self.members = defaultdict(set)
        for t, w in self.word.items():
            for cut in range(len(w) + 1):
                self.members[w[:cut]].add(t)

    def siblings(self, s):
        """The other symbols of s's smallest class."""
        w = self.word[s]
        if w is None:
            return set()
        for cut in range(len(w) - 1, -1, -1):
            sib = self.members[w[:cut]] - {s}
            if sib:
                return sib
        return set()

    # ---- cells on her passage, from the root down
    def cells(self, past):
        """(key, counts) for every cell her point falls in: the root, then for each older symbol the classes of its face, then
        the symbol itself; only cells the tree chart reaches."""
        out = [((), self.store.get((), {}))]
        for k in range(len(past)):
            s, base = past[k], past[:k]
            w = self.word[s]
            if w is None:                     # a symbol not yet placed: her passage ends at it
                return out
            for cut in range(1, len(w)):
                c = defaultdict(int)
                for t in self.kids[base] & self.members[w[:cut]]:
                    for x, m in self.store[base + (t,)].items():
                        c[x] += m
                if not c:
                    return out
                out.append(((base, w[:cut]), c))
            here = self.store.get(base + (s,))
            if not here:
                return out
            out.append((base + (s,), here))
        return out

    def membrane(self, ctx):
        """What followed the passages that end as hers does and began with a symbol of the oldest one's smallest class: her
        cell's neighbours on the line."""
        out = []
        for j in range(len(ctx) - 1, len(ctx)) if len(ctx) >= 2 else ():
            c = defaultdict(int)
            for t in self.siblings(ctx[j]):
                for x, m in self.store.get(ctx[:j] + (t,) + ctx[j + 1:], {}).items():
                    c[x] += m
            if c:
                out.append(((len(ctx), j), c))
        return out

    def predict(self, ground=None):
        """Her expectation over the next symbol: exact ratios that sum to one."""
        past = tuple(self.past)
        n_sym = len(self.of)
        flat = {i: Q(1, n_sym) for i in range(n_sym)} if n_sym and self.places else {}   # the level above has no flat ground
        if ground:                            # the level above lends its expectation, half against the flat ground
            flat = {i: (flat.get(i, 0) + ground.get(i, 0)) * Q(1, 2) for i in range(n_sym)}
        P = flat
        used = []
        for key, c in self.cells(past):
            n, d = sum(c.values()), len(c)
            above = P
            mem = self.membrane(key) if isinstance(key, tuple) and key and not isinstance(key[0], tuple) else []
            if mem:                           # membranes lend beside what is above, each by its permeability
                w0, mix = Q(1), defaultdict(Q)
                for i, v in above.items():
                    mix[i] += v
                for mk, mc in mem:
                    h, b = self.perm[mk]
                    w = Q(h, h + b)
                    tot = sum(mc.values())
                    for x, m in mc.items():
                        mix[x] += w * Q(m, tot)
                    w0 += w
                above = {i: ratio(v, w0) for i, v in mix.items()}
            mine = {i: (Q(c.get(i, 0)) + d * above.get(i, 0)) * Q(1, n + d) for i in set(above) | set(c)}
            used.append((key, above, mine, mem))
            better, worse = self.speak[key]
            if better > worse or key == ():
                P = mine
            else:
                P = above
        self.used = used
        return P

    def hear(self, s, P=None):
        """The return: s is taken in on every cell of her passage; the tree chart grows one whole face deeper; cells and
        membranes are judged by what came."""
        x = self.sym(s)
        if P is not None:
            for key, above, mine, mem in self.used:
                st = self.speak[key]
                if mine.get(x, 0) > above.get(x, 0):
                    st[0] += 1
                elif mine.get(x, 0) < above.get(x, 0):
                    st[1] += 1
                for mk, mc in mem:
                    tot = sum(mc.values())
                    own = sum(self.store.get(key, {}).values()) or 1
                    if Q(mc.get(x, 0), tot) > Q(self.store.get(key, {}).get(x, 0), own):
                        self.perm[mk][0] += 1
                    else:
                        self.perm[mk][1] += 1
        past = tuple(self.past)
        for i, t in enumerate(past):          # her passage ends at a symbol not yet placed
            if self.word.get(t, "") is None:
                past = past[:i]
                break
        for k in range(len(past) + 1):
            ctx = past[:k]
            if ctx in self.store:
                self.store[ctx][x] = self.store[ctx].get(x, 0) + 1
            else:
                self.store[ctx] = {x: 1}
                if ctx:
                    self.kids[ctx[:-1]].add(ctx[-1])
                break
        self.past.insert(0, x)
        depth = max((len(k) for k in self.store), default=0)
        del self.past[depth + 1:]
        self.heard += 1
        if self.places and self.heard >= 2 * self.placed:     # faces re-placed as what she heard doubles; the tree chart is kept
            self.placed = self.heard
            self.place()
        return x

    def width(self):
        """How many different symbols have followed where she is, summed over every depth of her passage the tree chart
        holds: the deepest cell alone cuts fragments, the sum over depths cuts words and syllables."""
        past = tuple(self.past)
        return sum(len(self.store[past[:k]]) for k in range(len(past) + 1) if past[:k] in self.store)


class Machine:
    """Two levels: symbols, and the units her width cuts, heard above."""
    def __init__(self):
        self.low, self.high = Level(), Level(places=False)
        self.unit, self.widths, self.ground, self.Ph = "", [], None, {}

    def expect(self):
        return self.low.predict(self.ground)

    def lend(self):
        """The level above lends what followed where it is: the units heard after its deepest passage, each by its count, as
        the next symbol of the unit she is inside."""
        h = self.high
        past = tuple(h.past)
        here = {}
        for k in range(len(past), -1, -1):
            if past[:k] in h.store:
                here = h.store[past[:k]]
                break
        g = defaultdict(int)
        for i, m in here.items():
            u = h.of[i]
            if len(u) > len(self.unit) and u.startswith(self.unit) and u[len(self.unit)] in self.low.id:
                g[self.low.id[u[len(self.unit)]]] += m
        tot = sum(g.values())
        self.ground = {i: Q(v, tot) for i, v in g.items()} if tot else None

    def hear(self, ch, P=None):
        self.low.hear(ch, P)
        self.unit += ch
        self.widths.append(self.low.width())
        w = self.widths
        if len(w) >= 3 and w[-2] > w[-3] and w[-2] >= w[-1] and len(self.unit) > 1:   # her width peaked a moment ago
            done, self.unit = self.unit[:-1], self.unit[-1]
            self.high.hear(done)
        del self.widths[:-3]
        self.lend()

    def race(self, P, acc):
        """The mouths: each fills by what reaches it; the first to fill fires and spends one whole."""
        best = None
        for i, p in P.items():
            if p > 0:
                t = ratio(1 - acc[i], p)
                if best is None or t < best[0]:
                    best = (t, i)
        t, win = best
        for i, p in P.items():
            acc[i] += p * t
        acc[win] -= 1
        return self.low.of[win]

    def hear_all(self, text):
        for ch in text:
            self.hear(ch, self.expect())


def listen(m, text, score=False, seen=None):
    on, tot, new_on, new_n = Q(0), 0, Q(0), 0
    for t, ch in enumerate(text):
        P = m.expect()
        if score and ch in m.low.id:
            p = P.get(m.low.id[ch], 0)
            on += p; tot += 1
            if seen is not None and t >= 3 and text[t - 3:t] not in seen:
                new_on += p; new_n += 1
        if seen is not None and t >= 3:
            seen.add(text[t - 3:t])
        m.hear(ch, P)
    return on, tot, new_on, new_n


def write(m, prompt, most):
    listen(m, prompt)
    acc, out = {i: Q(0) for i in range(len(m.low.of))}, []
    for _ in range(most):
        P = m.expect()
        for i in P:
            acc.setdefault(i, Q(0))
        ch = m.race(P, acc)
        out.append(ch)
        m.hear(ch, P)
    return "".join(out)


def pieces(heard, w, long=20):
    i, longest, inlong = 0, 0, 0
    while i < len(w):
        k = 1
        while i + k <= len(w) and w[i:i + k] in heard:
            k += 1
        k -= 1
        k = max(k, 1)
        longest = max(longest, k)
        if k >= long:
            inlong += k
        i += k
    return longest, inlong


if __name__ == "__main__" and sys.argv[1:2] == ["strings"]:
    for text, times, prompt in [('abc', 8, 'a'), ('abcb', 8, 'a'), ('copy this string whole, please. ', 8, 'c')]:
        m = Machine()
        listen(m, text * times)
        w = write(m, prompt, 2 * len(text) + 8)
        truth = (text * 10)[text.index(prompt[-1]) + 1:]
        on = sum(a == b for a, b in zip(w, truth))
        print(f"{text!r} x{times} prompt {prompt!r}: wrote {w!r}  on the string {on}/{len(w)}", flush=True)
elif __name__ == "__main__" and sys.argv[1:2] == ["books"]:     # books PATH AMOUNT: hear AMOUNT letters of the text
    body = open(sys.argv[2], encoding='utf-8', errors='replace').read()
    body = re.sub(r'\s+', ' ', body)
    N = int(sys.argv[3])
    m = Machine(); seen = set()
    t0 = time.time()
    tenth = N // 5
    for a in range(0, N, tenth):
        on, tot, new_on, new_n = listen(m, body[a:a + tenth], True, seen)
        print(f"to {a + tenth}: her share on what came {percent(on, tot)} in a hundred; where the last three "
              f"never came together before {percent(new_on, new_n)} ({new_n} moments); units above "
              f"{len(m.high.of)}; {time.time() - t0:.0f} s", flush=True)
    heard = body[:N]
    for prompt in (" said ", "I was ", " the ", "He ", "It was a "):
        w = write(copy.deepcopy(m), prompt, 200)
        lo, il = pieces(heard, w)
        print(f"{prompt!r} -> {w!r}\n   longest piece heard {lo}, in pieces of 20 or more {il}/200", flush=True)
    print("units above, the first 40 born:", m.high.of[:40])
