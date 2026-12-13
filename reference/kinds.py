#!/usr/bin/env python3
"""Kinds of a level's units, and each kind's ring of last members: the lines `build/kinds` must print, derived from Python's
integers (docs/THE_LAW.md, Kinds).

A context has to be heard itself to say anything. After "the alpha sat", "the beta sat" and "the alpha jumps" a medium gives
"jumps" nothing after "the beta": it has no nearness between contexts. A kind is a class of units that stand where one another
stand: what comes before them and after them is one table and not a table each. Kinds are not told and neither is their
number. The units are dealt into K kinds by exchange: the commonest K - 1 units begin as a kind each and the rest as one, and
each unit heard twice or more, the commonest first, moves to the kind that leaves the kinds' order cheapest to say (the sum
of n lg n over the cells of the table of which kind followed which, less the same over its rows and its columns), until none
moves or the binary places of what was heard in passes. K doubles while what the kinds' order and each kind's members then
take to say, said one by one (lg of factorials: a row of the table over K kinds, a kind's tokens over its members), falls;
the K that says it in fewest places is kept. They are chosen again each time the units heard double.

A kind says which sort of unit comes; which one of the sort is mostly one of its last. Each kind keeps a ring of its last
distinct members, the last first, and counts from which place of the ring each member came, or that it was new (not among
the first `reach` places, the binary places of the units heard). A medium of its own hears the kinds as its symbols: the
kinds' path. What the path and the rings expect next is each ring member's share: the path's flow of its kind by the share
of its place among the kind's counts. That is a second path beside the level's own contexts, lent to its wave as a junction
whose tube learns what it is worth. Twin: a class-based n-gram model (Brown and others, 1992) with exchange clustering
(Kneser and Ney, 1993), its emission a move-to-front cache within each class.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simplex import Medium  # noqa: E402
from hold import lg  # noqa: E402

FACTORIALS = [0]


def lg_factorial(n):
    """lg n!, the sum of ⌊log2(i) 2^16⌋ for i to n, kept as far as it has been asked."""
    while len(FACTORIALS) <= n:
        FACTORIALS.append(FACTORIALS[-1] + lg(len(FACTORIALS)))
    return FACTORIALS[n]


def nlgn(n):
    return n * lg(n) if n else 0


class Kinds:
    def __init__(self):
        self.kind = {}                 # each unit's kind; a unit not yet dealt is of the last kind, the rest's
        self.n = 1                     # how many kinds
        self.path = Medium()           # hears the kinds as its symbols
        self.ring = {}                 # by kind: its last distinct members, the last first
        self.slots = {}                # by kind: how often a member came from each place of its ring; at `reach`, new
        self.reach = 1
        self.heard = 0

    def of(self, u):
        return self.kind.get(u, self.n - 1)

    # ---- the kinds chosen ----

    def dealt(self, K, order, count, left, right, own, passes):
        """The units dealt into K kinds by exchange; returns each unit's kind and what it all takes to say."""
        kind = {u: (i if i < K - 1 else K - 1) for i, u in enumerate(order)}
        M = [dict() for _ in range(K)]
        row, col = [0] * K, [0] * K
        for u in order:
            a = kind[u]
            for v, n in right[u].items():
                b = kind[v]
                M[a][b] = M[a].get(b, 0) + n
                row[a] += n
                col[b] += n
        def beside_kinds(u):
            lk, rk, s = {}, {}, own.get(u, 0)
            for v, n in left[u].items():
                if v != u:
                    lk[kind[v]] = lk.get(kind[v], 0) + n
            for v, n in right[u].items():
                if v != u:
                    rk[kind[v]] = rk.get(kind[v], 0) + n
            return lk, rk, s

        def weighed(u):
            """The kind that leaves the order cheapest with u taken out of its own, the table as the batch began, untouched."""
            a = kind[u]
            lk, rk, s = beside_kinds(u)
            nin, nout = sum(lk.values()) + s, sum(rk.values()) + s
            best, most = a, None
            for b in range(K):
                # what the order gains with u in kind b: lesser is better said, so the gain is in n lg n of the cells less the rows' and columns'
                up = down = 0
                for k, n in lk.items():
                    if k != b:
                        c = M[k].get(b, 0) - (lk[k] if b == a else 0) - (rk.get(b, 0) if k == a else 0)
                        up += nlgn(c + n) - nlgn(c)
                for k, n in rk.items():
                    if k != b:
                        c = M[b].get(k, 0) - (rk[k] if b == a else 0) - (lk.get(b, 0) if k == a else 0)
                        up += nlgn(c + n) - nlgn(c)
                c = M[b].get(b, 0) - (lk.get(b, 0) + rk.get(b, 0) + s if b == a else 0)
                up += nlgn(c + lk.get(b, 0) + rk.get(b, 0) + s) - nlgn(c)
                ra, ca = row[b] - (nout if b == a else 0), col[b] - (nin if b == a else 0)
                down += nlgn(ra + nout) - nlgn(ra) + nlgn(ca + nin) - nlgn(ca)
                if most is None or up + most[1] > most[0] + down:   # up - down the greater, with no difference taken
                    best, most = b, (up, down)
            return best

        def exchanged(u, b):
            a = kind[u]
            lk, rk, s = beside_kinds(u)
            for k, n in lk.items():
                M[k][a] -= n
                M[k][b] = M[k].get(b, 0) + n
            for k, n in rk.items():
                M[a][k] -= n
                M[b][k] = M[b].get(k, 0) + n
            M[a][a] = M[a].get(a, 0) - s
            M[b][b] = M[b].get(b, 0) + s
            nin, nout = sum(lk.values()) + s, sum(rk.values()) + s
            row[a] -= nout
            col[a] -= nin
            row[b] += nout
            col[b] += nin
            kind[u] = b

        twice = [u for u in order if count[u] >= 2]
        for _ in range(passes):  # in batches of 1, 2, 4, ... units: each weighed against the table as its batch began, then moved
            moved, start, size = 0, 0, 1
            while start < len(twice):
                batch = twice[start:start + size]
                best = [weighed(u) for u in batch]
                for u, b in zip(batch, best):
                    if b != kind[u]:
                        exchanged(u, b)
                        moved += 1
                start, size = start + size, size * 2
            if not moved:
                break
        # what it takes to say: each row of the kinds' order over K kinds, and each kind's tokens over its members
        places = 0
        for a in range(K):
            places += lg_factorial(row[a] + K - 1) - lg_factorial(K - 1) - sum(lg_factorial(n) for n in M[a].values())
        mass, members = [0] * K, [0] * K
        for u in order:
            mass[kind[u]] += count[u]
            members[kind[u]] += 1
        for k in range(K):
            if members[k]:
                places += lg_factorial(mass[k] + members[k] - 1) - lg_factorial(members[k] - 1)
        return kind, places

    def grow(self, seq):
        """The kinds chosen again from the units heard, their number the doubling that says them in fewest places; the path and
        the rings heard again under them."""
        count, left, right, own = {}, {}, {}, {}
        for u in seq:
            count[u] = count.get(u, 0) + 1
            left.setdefault(u, {})
            right.setdefault(u, {})
        for a, b in zip(seq, seq[1:]):
            right[a][b] = right[a].get(b, 0) + 1
            left[b][a] = left[b].get(a, 0) + 1
            if a == b:
                own[a] = own.get(a, 0) + 1
        order = sorted(count, key=lambda u: (-count[u], u))
        passes = len(seq).bit_length()
        best, least, K = {u: 0 for u in order}, None, 1
        while K <= len(order):
            kind, places = self.dealt(K, order, count, left, right, own, passes) if K > 1 else self.dealt(1, order, count, left, right, own, 0)
            if least is not None and places >= least:
                break
            best, least, kept = kind, places, K
            K *= 2
        self.kind, self.n = best, kept
        self.path, self.ring, self.slots, self.reach, self.heard = Medium(), {}, {}, len(seq).bit_length(), 0
        for u in seq:
            self.hear(u)
        return least

    # ---- the path and the rings ----

    def place(self, k, u):
        r = self.ring.get(k, [])
        return r.index(u) if u in r[:self.reach] else self.reach

    def moved(self, k, u):
        r = self.ring.setdefault(k, [])
        if u in r:
            r.remove(u)
        r.insert(0, u)
        del r[self.reach:]

    def hear(self, u):
        k = self.of(u)
        row = self.slots.setdefault(k, {})
        p = self.place(k, u)
        row[p] = row.get(p, 0) + 1
        self.path.step(k)
        self.moved(k, u)
        self.heard += 1

    def follow(self, u):
        k = self.of(u)
        self.path.follow(k)
        self.moved(k, u)

    def expect(self):
        """What the kinds' path and the rings expect next: each ring member's share of the path's wave, the flow of its kind by
        the share of its place among the kind's counts. A member new to its ring is no one's to name: its share is not said."""
        flow, out = self.path.flow(), {}
        for port, k in enumerate(self.path.port_sym):
            row = self.slots.get(k)
            if not row or not flow[port]:
                continue
            total = sum(row.values())
            for p, u in enumerate(self.ring.get(k, [])[:self.reach]):
                share = flow[port] * row.get(p, 0) // total
                if share:
                    out[u] = share
        return out


def world():
    """Sentences of a subject, a verb and an object over a few of each, heard as a stream of words: the kinds found, what they
    take to say at each number tried, and what the path and the rings expect after a sentence's first words."""
    subjects, verbs, objects = ["cat", "dog", "bird", "aunt", "king"], ["saw", "fed", "met", "heard"], ["fox", "cow", "son", "hen"]
    seq, words = [], {}
    wid = lambda w: words.setdefault(w, len(words))
    for i in range(400):
        s, v, o = subjects[(i * 7 + i // 5) % 5], verbs[(i * 3 + i // 7) % 4], objects[(i * 5 + i // 3) % 4]
        seq += [wid("the"), wid(s), wid(v), wid("a"), wid(o), wid(".")]
    k = Kinds()
    least = k.grow(seq)
    name = {i: w for w, i in words.items()}
    kinds = {}
    for u in sorted(k.kind):
        kinds.setdefault(k.kind[u], []).append(name[u])
    print("kinds heard=%d units=%d kinds=%d places=%d: %s" % (len(seq), len(words), k.n, least >> 16, " | ".join(" ".join(kinds[c]) for c in sorted(kinds))))
    for prompt in (("the",), ("the", "cat"), ("the", "cat", "saw", "a")):
        for w in prompt:
            k.follow(wid(w))
        e = k.expect()
        total = sum(e.values())
        print("kinds after '%s': %s" % (" ".join(prompt), " ".join("%s:%d" % (name[u], e[u] * 1000 // total) for u in sorted(e, key=lambda u: (-e[u], u))[:8])))


if __name__ == "__main__":
    world()
