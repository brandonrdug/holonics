#!/usr/bin/env python3
"""The law's reference arithmetic: the outcomes of its experiments, derived before anything is built (docs/THE_LAW.md).

This is not her implementation. It is the six lines written the slow, obvious way, so that an implementation in C can be held to the
same counts. It uses whole numbers only: no float, no random draw, no hash, and no minus sign in the state. A distance is counted
forward round a ring.

  python3 reference/derive.py         the outcomes under the law, one line each (reference/OUTCOMES.txt is this output)
  python3 reference/derive.py rules   the same experiments under the six rules that were set aside, beside the law
  python3 reference/derive.py regions the law's outcomes with the piles taken a segment at a time, region by region (the same lines)
  python3 reference/derive.py width   how wide those segments are in each experiment: the work the media can share at once
  python3 reference/derive.py wide    experiment 10, proposed: a wide boundary, many receptors set at once (reference/WIDE.txt)
  python3 reference/derive.py carriers what a word would drop: windings, and the widths of depths and piles (CARRIERS.txt)
  python3 reference/derive.py scale   how wide the step gets as a wide boundary widens (reference/SCALE.txt)
  python3 reference/derive.py return  experiment 11, proposed: the return, navigators on experiment 4's clock and on the older
                                      engine's lowercase moves (reference/RETURN.txt)
  python3 reference/derive.py kept    experiment 11 with every count kept, her landing lent (reference/KEPT.txt)
  python3 reference/derive.py places  experiment 12, proposed: a number's places on a ring located from what she heard
                                      (reference/PLACES.txt)

The rule for line 1:
  runs    a place takes its counts of a round one after another, not one a pass (set aside: it undoes its own agreement)
The rules for lines 5 and 6:
  steady  the law: the same distance ahead of the brush as last time is agreement; a contact left with no place reaches; at the
          boundary, whose brush jumps, only nought is agreement
  first   the first wording: agreement only where the counts and the brush arrive together; every miss reaches
  table   the classical count table: the place where the brush came is deeper by one every time; nothing is let go
  places  the law, with the distance at the boundary counted in symbols round the boundary ring, as on an inner ring
  heard   the law, with a landing on the boundary judged when the world comes to it, its distance the symbols heard meanwhile
  several the law, with a miss also reaching where the brush came, beside the places the contact holds
  merged  the six lines before December 7: whatever met at a place leaves as one pile by the place's one contact, so a count
          forgets the road it came by
"""
import itertools
import sys
from collections import defaultdict, deque

WORLD = "world"      # the boundary ring: its brush is the world's
SCHEDULE = "queue"   # how the piles in flight are taken: "queue", one at a time, or "regions", a segment at a time
SEGMENTS = []        # under "regions": for each segment, its piles and the rings they came to
NETS = []            # every network an experiment built, for the lines that read their carriers
STEADY = ("steady", "runs", "places", "heard", "several", "merged")   # the law, and the law with one choice taken the other way


class Contact:
    """Leaves one place; reaches places, each with a depth; deals a pile one count at a time over them in passes, a place taking as
    many counts in a round as its depth. Places taken at the same moment have no order among them: in a pass they take their
    counts together, one each, and a remainder too few for them waits at the contact for its next pile. Under `runs` (set aside)
    a place takes its counts of a round one after another instead."""

    def __init__(self, name, reach, runs=False, id=0):
        self.name, self.runs, self.id = name, runs, id
        self.depth = dict(reach)
        self.order = [p for p, _ in reach]
        self.i = 0                       # its position in the round: the next place it tries
        self.taken = {}                  # the counts each place has taken this round
        self.left = reach[0][1] if reach else 0      # under `runs`: the counts left in the run at the place it is on
        self.wait = defaultdict(int)     # its counts waiting on each place
        self.gap = {}                    # the distance ahead at which its counts last landed on each place
        self.moment = {p: m for m, (p, _) in enumerate(reach)}   # when each place was taken: a list given is taken in its order
        self.moments = len(reach)
        self.held = 0                    # a remainder too few for the places it came to, waiting at the contact

    def next(self):
        """The first place from its position that has not taken its depth this round; when every place has, a new round."""
        n = len(self.order)
        for m in range(self.i, self.i + n):
            if self.taken.get(self.order[m % n], 0) < self.depth[self.order[m % n]]:
                return m % n
        self.taken = {}
        return self.i

    def deal(self, k):
        landed = defaultdict(int)
        if not self.order:                   # a contact holding no place deals nothing: the pile is where it was
            return landed
        k, self.held = k + self.held, 0
        while k:
            j = self.i if self.runs else self.next()
            same = [q for q in self.order if self.moment[q] == self.moment[self.order[j]]]   # taken at one moment with it
            level = [self.order[j]] if self.runs else [q for q in same if self.taken.get(q, 0) < self.depth[q]]
            if k < len(level):
                break
            for p in level:
                self.taken[p] = self.taken.get(p, 0) + 1
                self.wait[p] += 1
                landed[p] += 1
            k, self.left = k - len(level), self.left - 1
            if not self.runs or self.left == 0:
                self.i = (self.order.index(same[-1]) + 1) % len(self.order)
                self.left = self.depth[self.order[self.i]]
        self.held = k
        return landed

    def let_go(self, p):
        j = self.order.index(p)
        self.order.pop(j)
        del self.depth[p]
        self.gap.pop(p, None)
        self.taken.pop(p, None)
        on = j == self.i
        self.i = (self.i - (j < self.i)) % len(self.order) if self.order else 0
        self.left = self.depth[self.order[self.i]] if self.order and on else self.left if self.order else 0

    def take(self, *ps):
        """Reach the places ps, all at one moment."""
        self.moments += 1
        for p in ps:
            self.moment[p] = self.moments
            self.depth[p] = 1
            self.order.append(p)
        if len(self.order) == len(ps):
            self.left = 1


def on_boundary(r):
    """Whether ring r is a boundary ring, whose brush the world sets: the boundary, or one of the receptors of a wide one."""
    return r == WORLD or (type(r) is tuple and r[0] == WORLD)


def view(c):
    """What a meet reads of a road's contact: whether it reaches any place, and its deepest depth."""
    return bool(c.order), max(c.depth.values(), default=0)


class Net:
    def __init__(self, rule="steady", learn=True):
        self.rule, self.learn = rule, learn
        self.d, self.brush, self.start = {}, {}, {}
        self.out = {}                         # (place, the contact a count came by, or None) -> the road it goes on by
        self.rest = defaultdict(int)          # counts lying on a place that belong to no contact's wait
        self.stray = defaultdict(int)         # counts that landed on the boundary where the world did not come: no road of their own
        self.contacts = []
        self.queue = deque()                  # piles in flight, taken in the order they left
        self.pending = []                     # landings on the boundary, judged when the world's brush next comes
        self.heard = 0                        # symbols the world has set
        self.arrivals = defaultdict(int)
        self.passed = defaultdict(int)        # counts that left by each place's contact
        self.changed = defaultdict(int)       # depth changes, by contact
        self.firsts = {}                      # each boundary ring's first place her counts landed on since the world last set it
        self.schedule = SCHEDULE
        NETS.append(self)
        self.piles = 0                        # piles dealt
        self.since = defaultdict(int)         # her counts landed on each boundary place since the world last set its ring

    def ring(self, name, d, brush=0):
        self.d[name], self.brush[name], self.start[name] = d, brush, brush

    def contact(self, src, reach, name=None, into=None):
        """A contact leaving place src. With `into`, it is the road at src for counts that came by contact `into`; without, the
        place's plain road, for counts that came by no road."""
        c = Contact(name or str(src), list(reach), self.rule == "runs", len(self.contacts))
        c.src = src
        self.contacts.append(c)
        if src is not None:
            self.out[(src, into)] = c
        return c

    def lose_way(self, x):
        """At the boundary a count that landed where the world did not come has lost its road: it waits there as a plain count."""
        for c, landed, _ in self.pending:
            for p, k in landed.items():
                if p[0] == x[0] and p != x:
                    k = min(k, c.wait.get(p, 0))
                    c.wait[p] -= k
                    self.stray[p] += k

    def judge(self, c, landed, x, heard=0, reach=None):
        """Lines 5 and 6 for the one contact c, whose counts landed on `landed` when the brush of x's ring came to x. Under `heard`,
        a landing on the boundary is judged only when the world comes to it, `heard` symbols late. `reach`: the places line 6
        reaches, where the world sets many brushes at once (none: line 6 waits for the last of them); by default x."""
        if not self.learn:
            return
        if self.rule == "table":
            self.changed[c.name] += 1
            if x in c.depth:
                c.depth[x] += 1
            else:
                c.take(x)
            return
        hit = missed = False
        far = not on_boundary(x[0]) or self.rule in ("places", "heard")      # a distance is noted, not only nought
        for p in list(landed):
            if p[0] != x[0] or p not in c.depth:
                continue
            self.changed[c.name] += 1
            if self.rule in STEADY and far:
                g = heard if self.rule == "heard" and on_boundary(x[0]) else (p[1] - x[1]) % self.d[x[0]]   # how far ahead
                if c.gap.get(p) == g:
                    c.depth[p] += 1
                elif p in c.gap:
                    c.depth[p] -= 1
                    missed = True
                    if c.depth[p] == 0:
                        c.let_go(p)
                        continue
                c.gap[p] = g
            elif p == x:                                   # at the boundary, and under the first wording: together or not
                c.depth[p] += 1
                hit = True
            else:
                c.depth[p] -= 1
                missed = True
                if c.depth[p] == 0:
                    c.let_go(p)
        if self.rule in STEADY:
            # line 6: a contact left holding no place reaches where the brush came; under `several`, so does one that missed
            if reach != () and (not c.order or (self.rule == "several" and missed and x not in c.depth)):
                for y in reach or (x,):
                    c.take(y)
                    if far:
                        c.gap[y] = 0
                self.changed[c.name] += 1
        elif not hit and x not in c.depth:
            c.take(x)
            self.changed[c.name] += 1

    def world_sets(self, x):
        """The world sets the boundary's brush on x: the landings that waited for it are judged. Under `heard` a landing on another
        symbol waits to be judged until the world comes to it."""
        self.lose_way(x)
        keep = []
        for c, landed, t in self.pending:
            if self.rule != "heard":
                self.judge(c, landed, x)
                continue
            here = {p: k for p, k in landed.items() if p == x}
            later = {p: k for p, k in landed.items() if p != x}
            if here or not landed:
                self.judge(c, here, x, self.heard - t)
            if later:
                keep.append((c, later, t))
        self.pending = keep
        self.heard += 1

    def meet(self, x, born=None, look=None, emit=None):
        """Lines 3 and 4 at place x: everything lying there has met the brush. The counts of each road go on by the place's road
        for it, the deepest road first; counts that came by no road, or by one with no way on from here, go by the place's plain
        road, or stay on a rest. On the boundary while listening (`born`), a road with no way on reaches where the world next sets
        the brush (line 6). Under `merged` everything leaves as one pile by the plain road. `look` is what the meet reads of a
        road's contact (whether it reaches, and how deep), and `emit` where a pile goes; both default to the contact and the queue as
        they stand."""
        look = look or view
        plain = self.rest.pop(x, 0) + self.stray.pop(x, 0)
        piles = {}
        for c in self.contacts:
            k = c.wait.get(x, 0)
            if not k:
                continue
            c.wait[x] = 0
            r = None if self.rule == "merged" else self.out.get((x, c))
            if r is not None and look(r)[0]:
                piles[r] = piles.get(r, 0) + k
                continue
            plain += k
            if born is not None and self.rule != "merged":
                born.append(r or self.contact(x, [], into=c))
        if plain:
            r = self.out.get((x, None))
            if r is not None and look(r)[0]:
                piles[r] = piles.get(r, 0) + plain
            else:
                self.rest[x] += plain
        for r, k in sorted(piles.items(), key=lambda rk: (-look(rk[0])[1], rk[0].id)):
            (emit or self.queue.append)((r, k))
            self.passed[x] += k
        return plain + sum(piles.values())

    def tick(self, r):
        """An experimenter's device: the brush of r moves one place on with no pile behind it, as a steady stream from elsewhere would move it."""
        self.brush[r] = (self.brush[r] + 1) % self.d[r]
        self.arrivals[r] += 1
        self.meet((r, self.brush[r]))
        self.run()

    def run(self):
        if self.schedule == "regions":
            return self.run_regions()
        while self.queue:
            c, k = self.queue.popleft()
            landed = c.deal(k)                             # line 1
            self.piles += 1
            self.land_on_boundary(c, landed)
            for r in sorted({p[0] for p in landed if not on_boundary(p[0])}):
                self.brush[r] = (self.brush[r] + 1) % self.d[r]      # line 2
                self.arrivals[r] += 1
                x = (r, self.brush[r])
                self.judge(c, landed, x)                   # lines 5 and 6
                self.meet(x)                               # lines 3 and 4

    def land_on_boundary(self, c, landed):
        """Her counts that landed on the boundary wait for the world; the first to land on each boundary ring is noted."""
        at = {p: k for p, k in landed.items() if on_boundary(p[0])}
        if at:
            self.pending.append((c, at, self.heard))
            for p, k in at.items():
                self.firsts.setdefault(p[0], p)
                self.since[p] += k

    def run_regions(self):
        """The same step, its piles taken a segment at a time: the longest run from the front of the queue in which no contact comes
        twice. Within a segment each contact deals and is judged on its own, and each ring takes the piles that came to it in the
        order they left, on its own. A meet reads a road's contact as it stood at its own pile's turn: before the segment if that
        contact's pile comes later, after its judgement if earlier, and after the rings already judged if it is the same pile. The
        contacts are taken in reverse and the rings in reverse order here, to show that neither order matters."""
        while self.queue:
            seg, seen = [], set()
            while self.queue and self.queue[0][0].id not in seen:
                seg.append(self.queue.popleft())
                seen.add(seg[-1][0].id)
            landed = [None] * len(seg)
            for j in reversed(range(len(seg))):          # line 1, each contact on its own; the counts wait for their turn
                c, k = seg[j]
                landed[j] = c.deal(k)
                for p, m in landed[j].items():
                    if not on_boundary(p[0]):
                        c.wait[p] -= m
            for j, (c, _) in enumerate(seg):             # the boundary, in the order the piles left
                self.land_on_boundary(c, landed[j])
            rings_of = [sorted({p[0] for p in landed[j] if not on_boundary(p[0])}) for j in range(len(seg))]
            piles_at = defaultdict(list)
            for j, rs in enumerate(rings_of):
                for r in rs:
                    piles_at[r].append(j)
            SEGMENTS.append((len(seg), len(piles_at)))
            self.piles += len(seg)
            came = {}
            for r in sorted(piles_at, reverse=True):     # line 2, each ring on its own: one place on for each pile that came
                for j in piles_at[r]:
                    self.brush[r] = (self.brush[r] + 1) % self.d[r]
                    self.arrivals[r] += 1
                    came[(j, r)] = (r, self.brush[r])
            turn = {c.id: j for j, (c, _) in enumerate(seg)}
            before, after, judged = {c.id: view(c) for c, _ in seg}, {}, {}
            for j in reversed(range(len(seg))):          # lines 5 and 6, each contact on its own, its rings in order
                c = seg[j][0]
                for r in rings_of[j]:
                    self.judge(c, landed[j], came[(j, r)])
                    after[(j, r)] = view(c)
                judged[c.id] = view(c)
            out = []
            for r in sorted(piles_at, reverse=True):     # lines 3 and 4, each ring on its own, in the order the piles left
                for j in piles_at[r]:
                    c = seg[j][0]
                    for p, m in landed[j].items():
                        if p[0] == r:
                            c.wait[p] += m

                    def look(o, j=j, r=r):
                        i = turn.get(o.id)
                        return view(o) if i is None else judged[o.id] if i < j else after[(j, r)] if i == j else before[o.id]

                    self.meet(came[(j, r)], look=look, emit=lambda pile, j=j, r=r: out.append(((j, r, len(out)), pile)))
            self.queue.extend(pile for _, pile in sorted(out, key=lambda e: e[0]))

    def send(self, c, k=1):
        self.queue.append((c, k))
        self.run()

    def hear(self, ch):
        """Listening. The world sets the boundary's brush on a symbol, which judges the landings that waited for it, and one new
        count enters there. What waited on the symbol meets it and goes on with it. A symbol whose place holds no road keeps its
        pile and reaches where the world next sets the brush (line 6: a rest that holds a pile takes its first contact)."""
        x = (WORLD, ord(ch))
        self.world_sets(x)
        self.firsts = {}
        self.rest[x] += 1
        born = [] if self.learn else None
        self.meet(x, born)
        plain = self.out.get((x, None))
        if self.learn and not (plain and plain.order):
            born.append(plain or self.contact(x, []))
        for r in born or ():
            self.pending.append((r, {}, self.heard))
        self.run()

    def frame_sets(self, xs, scope):
        """A wide boundary: the world sets the brush of every receptor at once, on xs. Each landing that waited is judged on its own
        receptor; a contact left holding no place reaches, after the last receptor, the places `scope` names for it."""
        for x in xs:
            self.lose_way(x)
        for c, landed, _ in self.pending:
            for x in xs:
                self.judge(c, landed, x, reach=())
            if self.learn and not c.order:
                for ys in scope(c, xs):
                    c.take(*ys)
                self.changed[c.name] += 1
        self.pending = []
        self.heard += 1

    def hear_frame(self, frame, scope):
        """Listening on a wide boundary: every receptor is set at once, one new count enters on each, and what waited on each goes on
        with it, receptor by receptor; then the step runs for all of them together."""
        xs = [((WORLD, i), ord(ch)) for i, ch in enumerate(frame)]
        self.frame_sets(xs, scope)
        self.firsts, self.since = {}, defaultdict(int)
        born = [] if self.learn else None
        for x in xs:
            self.rest[x] += 1
            self.meet(x, born)
            plain = self.out.get((x, None))
            if self.learn and not (plain and plain.order):
                born.append(plain or self.contact(x, []))
        for r in born or ():
            self.pending.append((r, {}, self.heard))
        self.run()

    def write_frames(self, width, most, writing="first"):
        """Writing on a wide boundary: every receptor's brush is let go; on each, her first count to land sets it (`most`: the place
        most of her counts landed on, the first of them on a tie). A receptor none of her counts reached is written "_"."""
        frames = []
        while len(frames) < most:
            xs = []
            for i in range(width):
                on = [p for p in self.since if p[0] == (WORLD, i)]
                pick = self.firsts.get((WORLD, i)) if writing == "first" else max(on, key=lambda p: self.since[p], default=None)
                xs.append(pick)
            if not any(xs):
                break
            for x in xs:
                if x:
                    self.lose_way(x)
            self.firsts, self.pending, self.since = {}, [], defaultdict(int)
            frames.append("".join(chr(x[1]) if x else "_" for x in xs))
            for x in xs:
                if x:
                    self.brush[x[0]] = x[1]
                    self.meet(x)
            self.run()
        self.pending = []
        return frames

    def write_superposed(self, most):
        """Writing on a wide boundary with nothing picked: every place her counts landed on since the last frame meets, each with its
        own counts, and they go on together, so a frame is the counts on each symbol of each receptor. Their order does not matter."""
        frames = []
        while len(frames) < most:
            held = {p: k for p, k in self.since.items() if k}
            if not held:
                break
            frames.append(held)
            self.firsts, self.pending, self.since = {}, [], defaultdict(int)
            for p in sorted(held, key=lambda p: (p[0][1], p[1])):
                self.meet(p)
            self.run()
        self.pending = []
        return frames

    def write(self, most):
        """Writing. The world lets the brush go. The first of her counts to land sets it, and that symbol goes on as a heard symbol
        does, without a new count. Nothing at the boundary is judged. She stops at a symbol whose pile stays."""
        out = []
        while len(out) < most and WORLD in self.firsts:
            x = self.firsts[WORLD]
            self.lose_way(x)
            self.firsts, self.pending = {}, []
            self.brush[WORLD] = x[1]
            out.append(chr(x[1]))
            self.meet(x)
            self.run()
        self.pending = []
        return "".join(out)


def two_rings(dA, dB, rule="steady", turns=600):
    """Experiment 1. Rings A and B are each moved one place a tick. Each time A's brush arrives on its place 0, one count leaves for B
    by a contact that starts on B's place 0 at depth one."""
    n = Net(rule)
    n.ring("B", dB)
    c = n.contact(None, [(("B", 0), 1)], "c")
    a = 0
    for _ in range(dA * turns):
        a = (a + 1) % dA
        if a == 0:
            n.send(c)
        n.tick("B")
    reach = sorted((p[1], d) for p, d in c.depth.items())
    return f"two_rings {dA} {dB} turns={turns} places={len(reach)} deepest={max([d for _, d in reach] or [0])} waiting={sum(c.wait.values())}"


def carry(N, d=10):
    """Experiment 2. Three rings of d places, each with one way out (its place 0) and d-1 rests. A feeder reaches every place of the
    next ring once, in the order the brush comes to them. Learning is off."""
    n = Net(learn=False)
    for r in "RST":
        n.ring(r, d)
    reach = lambda r: [((r, (j + 1) % d), 1) for j in range(d)]
    w = n.contact(None, reach("R"), "w")
    n.contact(("R", 0), reach("S"))
    n.contact(("S", 0), reach("T"))
    for _ in range(N):
        n.send(w)
    held = [sum(v for (ring, _), v in n.rest.items() if ring == r) for r in "RST"]
    return (f"carry N={N} brushes={n.brush['T']},{n.brush['S']},{n.brush['R']} arrivals={n.arrivals['R']},{n.arrivals['S']},{n.arrivals['T']} "
            f"held={held[0]},{held[1]},{held[2]} total={sum(held) + n.passed.get(('T', 0), 0)}")


def deposit(K, steps=1000):
    """Experiment 3. K pairs of rings of eight places, one contact a pair. Piles are sent through the first contact only. Reported: how
    many contacts had a depth changed, and how many depth changes there were. An implementation also reports its time for a step."""
    n = Net()
    cs = []
    for i in range(K):
        n.ring(f"b{i}", 8)
        cs.append(n.contact(None, [((f"b{i}", 0), 1)], f"c{i}"))
    for _ in range(steps):
        n.send(cs[0])
    return f"deposit contacts={K} steps={steps} contacts_changed={len(n.changed)} depth_changes={sum(n.changed.values())}"


def address(parts, rule="steady", d=35, back=False):
    """Experiment 4. A clock ring of d rests. Hearing: the world sets its brush on a symbol; one count goes to the clock, lands where
    the clock's brush comes and tries the boundary by that place's contact (a rest takes one). The next symbol judges the try. Then the
    experimenter sets the clock back, lets the boundary's brush go and ticks; what lands on the boundary is what she writes."""
    n = Net(rule)
    n.ring("C", d)
    n.ring(WORLD, 256)
    drive = n.contact(None, [(("C", (j + 1) % d), 1) for j in range(d)], "drive")

    def clear():
        for c in n.contacts:
            for p in list(c.wait):
                if p[0] == WORLD:
                    c.wait[p] = 0

    def hear(ch):
        n.world_sets((WORLD, ord(ch)))
        clear()                                            # counts that guessed another symbol are cleared in this experiment
        n.send(drive)
        p = ("C", n.brush["C"])
        k = n.rest.pop(p, 0)
        if (p, None) not in n.out:
            n.contact(p, [])
        c = n.out[(p, None)]
        landed = c.deal(k)
        n.pending.append((c, landed, n.heard))
        if not landed:
            n.rest[p] += k

    for part in parts:
        n.brush["C"] = 0
        n.pending = []
        for ch in "^" + part:                              # "^" is the start mark
            hear(ch)
    n.learn = False
    out = []
    L = len(parts[-1])
    n.brush["C"] = (L + 1) % d if back else 0
    for _ in range(L):
        step = d - 1 if back else 1                        # crossing the clock the other way
        p = ("C", (n.brush["C"] + step) % d)
        n.brush["C"] = p[1]
        c = n.out.get((p, None))
        landed = c.deal(1) if c else {}
        out.append("".join(chr(q[1]) for q in landed) if landed else "_")
        clear()
    return "".join(out)


ON, BACK = 1, -1     # a navigator's hand: on round the clock, or back across it
TURN = "turn"        # the world lets the brush go: a moment of the boundary, no symbol, nothing heard and no count entering
MEET = "meet"        # what a walk reads on the far end of its passage


def navigate(script, navigators=True, meet=True, d=64, most=12, reach=False, kept=None):
    """Experiment 11, proposed: the return. Experiment 4's clock with the experimenter's hands taken away. The clock ring C of d
    rests is moved one place by each symbol heard or written, and each place it comes to takes a contact reaching the symbol heard
    next (experiment 4), so a place holds the passage's next unit. `script` is what the world does: a symbol it sets, or TURN, where
    it lets the brush go. A turn is no symbol: the clock does not move, nothing is judged, and what waited is judged by the next
    symbol set. After the script's last turn she writes. Beside the clock's brush stand navigators. A navigator (t, a, hand) covers
    the passage between the place the clock's brush stood on when its landmark a came and the place where its trigger t (a symbol,
    or a turn) arrives, so nothing is searched for: on, it is set where its landmark was first heard since the world last let go and
    walks round toward the trigger's place; back, it is set at the trigger's place and walks back until it meets its landmark,
    where it was last heard, each step forward in time and back across the places. An inner one covers the passage between where
    its landmark was first and last heard since the world let go, on from the first, back from the last. It
    is the same object in either hand. Beside each stands its twin in the moved hand: the same passage on its unit twin's pace, its
    landings a store that every walk of it wears, one deeper where the world came to the landing, one shallower where not, worn to
    nought reaching where the world came, the unit itself included; a landing on its unit holds no depth there, so an item that
    comes back unchanged teaches it nothing. It reads one place an arrival on its own clock, which ticks after a place whose symbol's
    pace (the navigator's own store, ticking until worn) ticks: it carries from unit to unit in its hand and reads each unit on,
    meeting after the last. At a unit's first read the tick before it is judged (lines 5 and 6): one deeper where the world came
    to the read, one shallower where it came to the place before, worn to nought no tick. Its read is what lies there: the
    symbol whose count was left there when the clock last stood on it, heard or written, which the next lap replaces and nothing
    deepens; its count lands on that unit, or where line 6 moved that unit's landing. On the far end of its passage (`meet`) it
    reads the meeting instead and its walk ends; the meeting's read holds no road until a walk that comes to it founds one where the
    world came next (line 6), and a walk whose meeting's read was then right has closed. Every navigator whose landmark was heard
    since the world last let go, with a place between it and its trigger, is set at its trigger, whatever its depth; any other
    navigator of that trigger ends its walk, since its passage would cross a turn or hold nothing. A wrong turn ends a walk until
    its trigger comes again: no menu and no draw. One at a time is entered and carries her count, and only its landings wear (lines
    5 and 6): one deeper where the world came to the landing, one shallower where not, worn to nought it reaches the symbol the
    world came to. A landing that lies on its unit is the navigator moving what it read, one move for every unit, so its depth is
    the navigator's own: a miss there moves it only where the navigator is worn to nought. A meeting's road is worn by every walk that comes to it, for a walk that missed has already ended.
    Which enters is read from her state at the trigger (the entry): the navigators set at one arrival of x are an instance,
    resolved when x is heard again, its winner the walk that closed right longest, in the unit hand if any closed there (fewer
    moves first), the first among equals; each read beside a
    landmark's place reaches by a junction the winner it saw last, one deeper where that was the instance's winner and one shallower
    where not; each confirmed junction deals its depth onto the navigator it reaches, and the largest pile enters and keeps the
    entry while it lands (a meeting is a landing). At a turn what waited loses its road, and the entry with it. A navigator's own depth is one
    more where the world came to its landing and one less, to nought, where not. Writing: the entered navigator's landing
    sets the brush, and she stops at a line's end or where the entered one reads a meeting with no road. Returned: what she
    writes, and the navigators deeper than one, deepest first, with the reads line 6 moved. With `reach` (set aside) a walk reads
    the place's reach instead, the clock's own guess, which lines 5 and 6 keep over laps: once the clock laps, agreement there is a
    rhythm, not the passage. With `kept` every count is kept: a symbol heard brings one count, which lies on the clock place it
    came to until the clock comes round, then goes on to lie at its symbol. The entered navigator's landing is the count lying on
    the place it read, lent, and the world's next arrival settles it: "back", it goes back to the place it was read from, right,
    wrong or let go; "miss", where the world came to another symbol it lies at the one it landed on; "hit", where the world came to
    it, it lies there; a turn sends it back. Writing moves it from the place read to the place the clock stands. A read of a place
    holding no count lends none, and she stops. The ledger (counts on clock places, at symbols, lent) equals the symbols heard at
    every arrival."""
    assert not (kept and reach)
    n = Net("steady")
    n.ring("C", d)
    n.ring(WORLD, 256)
    drive = n.contact(None, [(("C", (j + 1) % d), 1) for j in range(d)], "drive")
    seen, stand, walk, at, depth, moved, landed, left = [], {}, {}, {}, {}, {}, {}, {}
    hits, last, junction, entry = {}, {}, {}, [None]            # hits since set; each trigger's last instance; the entry
    fresh, opened = set(), {}                                   # the symbols heard since the world last let go, and where each
                                                                # was first heard since
    closed = {}                                                 # a walk that came to its meeting since it was set
    full, lying, lent, read, heard = {}, defaultdict(int), [None, None], {}, [0]  # with `kept`: the ledger, and where each landing read
    pace = {}                                                   # (navigator, symbol): (ticks, depth); unheld, (True, 1)
    roads, prev, readby = [], [None], set()                     # landmarks known by their road, (symbol before, symbol), in the
                                                                # order met; the symbol heard last; (navigator, unit) a walk read
    mark = lambda a: (1, roads.index(a)) if isinstance(a, tuple) else (0, seen.index(a))   # symbols, then roads, as met
    order = lambda v: (seen.index(v[0]), v[4], mark(v[1]), v[3], v[2] == BACK)   # by when their symbols were first heard, the
                                                                                  # unit hand before the moved

    def unit(q):
        if not reach:
            return left.get(q % d)
        c = n.out.get((("C", q % d), None))
        return max(c.order, key=lambda p: (c.depth[p], -c.order.index(p)))[1] if c and c.order else None

    def lies(v, c):                                             # what lies c places from its origin, in its hand
        o, P = at[v]
        return unit(o + c if v[2] == ON else o - c)

    def ticks(v, c):                                            # a moved walk reads its units by its unit twin's pace
        s = lies(v, c)
        return s is None or pace.get((v[:4] + (False,), s), (True, 1))[0]

    def step(v):                                                # its next read and the tick before it, or a meeting
        P, open_ = at[v][1], not meet                           # open_: a passage without end
        if v[2] == ON:                                          # on: its units read in order, a unit's first after a tick
            if not open_ and walk[v] >= P:
                return None
            c = walk[v] = walk[v] + 1
            return c, lies(v, c - 1) if (c > 1 or open_) and (c == 1 or ticks(v, c - 1)) else None
        lo, hi, c = walk[v] or (1, 0, 0)                        # back: unit [lo, hi] from the trigger, read from hi
        if c < lo:
            if not open_ and hi >= P:
                return None
            lo = hi = hi + 1
            while (hi < P or open_) and hi - lo < d and not ticks(v, hi + 1):
                hi += 1
            c = hi
        walk[v] = (lo, hi, c - 1)
        return c, lies(v, hi + 1) if c == hi and (hi < P or open_) else None

    def carried(v, w, q):                                       # q through w, v's move, and back by w's deepest landing on it
        y, a = moved.get((w, q), (q, 1))
        if y == q or y == MEET or a < 2:
            return None
        z, b = moved.get((v, y), (y, 1))
        if z == y or z == MEET or b < 2:
            return None
        backs = [r for r in seen if (w, r) in moved and moved[(w, r)][0] == z and moved[(w, r)][1] >= 2]
        if not backs:
            return None
        r = max(backs, key=lambda r: moved[(w, r)][1])
        return r, min(a, b, moved[(w, r)][1])                   # a loop is as strong as its shallowest leg

    def landing(v):                                             # what the entered navigator lands: a moved hand's unit it never
        u, y = landed[v][0], landed[v][1]                       # read is carried by the adjoint of one other moved hand, the
        if not v[4] or u == MEET or y != u or (v, u) in readby:  # one that carries every unread unit of the passage through
            return y                                            # loops whose weakest is strongest, then by most loops
        units = [q for q in (lies(v, c) for c in range(1, at[v][1] + 1)) if q is not None and (v, q) not in readby] + [u]
        best, key = None, None
        for w in sorted({m for m, _ in moved if m[4] and m != v}, key=order):
            r = carried(v, w, u)
            if r is None or key and r[1] < key[0]:
                continue
            weakest = r[1]
            for q in units:
                rq = carried(v, w, q)
                weakest = 0 if rq is None else min(weakest, rq[1])
                if not weakest:
                    break
            if not weakest or key and weakest < key[0]:
                continue
            loops = sum(carried(v, w, q) is not None for q in seen)
            if key is None or weakest > key[0] or loops > key[1]:
                best, key = r[0], (weakest, loops)
        return y if best is None else best

    def arrive(x, learn):
        if x != TURN:
            if learn:
                n.world_sets((WORLD, x))
                for v, (u, y, tk) in landed.items():            # lines 5 and 6 for each navigator that landed a count; only the
                    to, k = moved.get((v, u), (u, 1))           # entered one, which carried her count, is changed
                    readby.add((v, u))                          # this walk has read u where the world judged it
                    mine = v == entry[0] or u == MEET or v[4]   # a meeting's road is worn by every walk that comes to it, and
                    if tk is not None and not v[4]:             # a moved hand's landings by every walk; its own clock: the
                                                                # tick before a unit's first read
                        t, pk = pace.get((v, tk), (True, 1))
                        if y == x:
                            pace[(v, tk)] = (t, pk + 1)
                        elif x == tk:
                            pace[(v, tk)] = (t, pk - 1) if pk > 1 else (False, 1)
                    if y == MEET:                               # a meeting's read held no road: every walk that came to it founds
                        moved[(v, u)] = (x, 1)                  # one where the world came (line 6), wearing none
                    elif y == x:
                        depth[v] = depth.get(v, 1) + 1
                        hits[v] = hits.get(v, 0) + 1
                        if u == MEET:                           # its meeting's read was right: the walk closed
                            closed[v] = True
                        if mine and not (v[4] and to == u):     # a moved hand's landing on its unit holds no depth
                            moved[(v, u)] = (to, k + 1)
                    else:
                        depth[v] = max(depth.get(v, 1) - 1, 0)
                        walk.pop(v, None)
                        if v[4]:                                # the moved hand: worn to nought, a landing reaches where the
                            moved[(v, u)] = (to, k - 1) if to != u and k > 1 else (x, 1)   # world came, its unit included
                        elif mine and to == u:              # a landing on its unit is the navigator's own move: it
                            if depth[v] == 0:                   # moves only when the navigator is worn to nought
                                moved[(v, u)] = (x, 1)
                        elif mine:
                            moved[(v, u)] = (to, k - 1) if k > 1 else (x, 1)
                if kept and lent[0] is not None:                # the world settles her lent count
                    if kept == "miss" and lent[0] != x or kept == "hit" and lent[0] == x:
                        lying[lent[0]] += 1
                    else:
                        full[lent[1]] = True
                    lent[0] = None
            landed.clear()
            for c in n.contacts:                                # counts that guessed another symbol are cleared, as in experiment 4
                for p in list(c.wait):
                    if p[0] == WORLD:
                        c.wait[p] = 0
        before = n.brush["C"]                                   # at a turn: the place the next symbol will take
        if kept and x == TURN and lent[0] is not None:          # a turn judges nothing: her lent count goes back
            full[lent[1]], lent[0] = True, None
        if kept and x != TURN:                                  # heard, a count enters; written, her lent count is moved here;
            if full.get(before):                                # what lay here a lap goes on to lie at its symbol
                lying[left[before]] += 1
            if learn:
                heard[0] += 1
            else:
                assert lent[0] == x
                lent[0] = None
            full[before] = True
        if x != TURN:
            left[before] = x                                    # the count it brought lies where the clock stood
        if x != TURN and learn:
            n.send(drive)
            p = ("C", n.brush["C"])
            k = n.rest.pop(p, 0)
            c = n.out.get((p, None)) or n.contact(p, [])
            n.pending.append((c, c.deal(k), n.heard))
        elif x != TURN:
            n.brush["C"] = (n.brush["C"] + 1) % d
        if x not in seen:
            seen.append(x)
        if not navigators:
            return
        if learn and x in last:                                 # x's last instance is resolved: its winner is the member whose
            members, feat = last[x]                             # walk closed right longest, in the unit hand if any closed there,
            shut = [m for m in members if closed.get(m)]        # the first among equals
            best = max(shut, key=lambda m: (not m[4], hits.get(m, 0), isinstance(m[1], tuple))) if shut else None
            if best is not None and hits.get(best, 0) > 0:      # then the deeper road, then the first
                for w, h in feat:
                    j = junction.get((x, w, h))
                    right = j is not None and (j[0] == best or closed.get(j[0]))   # the navigator it reaches closed
                    if j is None or not right and j[1] == 1:
                        junction[(x, w, h)] = (best, 1)         # founded, or worn to nought: it reaches the winner (line 6)
                    else:
                        junction[(x, w, h)] = (j[0], j[1] + 1) if right else (j[0], j[1] - 1)
        set_now, feat = [], []
        for a, inner, mv, hand in [(a, i, m, h) for m in (False, True) for a in seen + roads for i in (False, True)
                                   for h in (ON, BACK)]:
            v = (x, a, hand, inner, mv)
            if a not in stand:
                continue
            if inner:                                       # inner: the passage between a's first and last places since
                o = opened.get(a) if hand == ON else stand[a]   # the turn, on from the first, back from the last
                span = ((stand[a] - opened.get(a, stand[a])) % d or d) - 1
                ok = a in fresh and span and opened[a] != stand[a]
            else:                                           # set whatever its depth over the passage from a's place to x's,
                o = opened[a] if hand == ON and a in fresh else stand[a]   # on, from a's first place since the turn
                span = ((before - o) % d or d) - 1          # in its hand, from its origin: the passage's places
                ok = a in fresh and span
            if ok:
                walk[v], at[v] = (0, (o, span)) if hand == ON else (None, (o if inner else before, span))
                set_now.append(v)
            else:                                           # a passage across a turn, or holding nothing: its walk ends
                walk.pop(v, None)
            closed[v] = False
            h = unit(stand[a] + hand)
            if h is not None and not inner and not mv:
                feat.append(((a, hand), h))                 # her read beside landmark a's place, in a's hand
        stand[x] = before
        if x not in fresh:
            opened[x] = before                                  # where x was first heard since the world last let go
        b = (prev[0], x) if prev[0] is not None else None       # x by the road it came by: the symbol heard before it
        if b is not None:
            if b not in roads:
                roads.append(b)
            stand[b] = before
            if b not in fresh:
                opened[b] = before
        prev[0] = x
        if x == TURN:
            fresh.clear()
        else:
            fresh.add(x)
            if b is not None:
                fresh.add(b)
        last[x] = (set_now, feat)
        for v in set_now:
            hits[v] = 0
        for v in (sorted(walk, key=order) if x != TURN else set_now):   # a turn moves no place: only the navigators it sets step,
            landed.pop(v, None)                                         # each with its one landing
            r = step(v)
            if r is None:
                landed[v] = (MEET, moved.get((v, MEET), (MEET, 1))[0], None)
                o, P = at[v]
                read[v] = (o + P + 1 if v[2] == ON else o - P - 1) % d
                walk.pop(v)
                continue
            u = lies(v, r[0])
            if u is not None:
                landed[v] = (u, moved.get((v, u), (u, 1))[0], r[1])
                read[v] = (at[v][0] + r[0] if v[2] == ON else at[v][0] - r[0]) % d
        lands = set(landed)                                     # a meeting is a landing: it is judged by the next symbol
        if x == TURN or entry[0] not in lands:                  # the entered walker keeps the entry while it lands; at a turn what
            entry[0] = None                                     # waited loses its road, and the entry with it
        if entry[0] is None:                                    # none entered: each read's confirmed junction deals its depth onto
            pile = {}                                           # the walker it reaches; the largest pile enters
            for w, h in feat:
                j = junction.get((x, w, h))
                if j is not None and j[1] > 1 and j[0] in lands:
                    pile[j[0]] = pile.get(j[0], 0) + j[1]
            if pile:
                entry[0] = min(pile, key=lambda v: (-pile[v], order(v)))
        if kept:                                                # the entered one lands the count lying where it read, lent
            e = entry[0]
            if e is not None and landed[e][1] != MEET and full.get(read[e]):
                full[read[e]], lent[:] = False, [landing(e), read[e]]
            assert sum(full.values()) + sum(lying.values()) + (lent[0] is not None) == heard[0]

    for x in script:
        arrive(x if x == TURN else ord(x), True)
    out = ""
    while len(out) < most and not out.endswith("\n"):
        if entry[0] is None or landed[entry[0]][1] == MEET:    # nothing entered, or a meeting whose read reaches nothing yet
            break
        if kept and lent[0] is None:                            # the place it read held no count
            break
        ch = chr(landing(entry[0]))                             # the entered walker's landing
        out += ch
        arrive(ord(ch), False)
    deep = sorted((v for v in depth if depth[v] > 1), key=lambda v: (-depth[v], order(v)))
    return out, [(v, depth[v], {u: moved[(v, u)][0] for u in seen + [MEET] if moved.get((v, u), (u,))[0] != u}) for v in deep]


def returns():
    """Experiment 11's lines. The world says an item, lets the brush go, and says the item again, or reversed, and a line's end;
    twelve such lines, each once; then an item never heard, and it lets the brush go. Beside the navigators: the clock without
    them; the same lines heard unbroken, the world never letting go until the prompt; walks that do not meet their trigger; the
    boundary alone, as the law stands; and copies and reverses heard mixed, told apart by the entry."""
    items = ["cat", "dog", "sun", "map", "hen", "rib", "fox", "jug", "kelp", "wand", "bird", "plum"]
    unseen = ["vex", "quiz", "yak", "zeb", "glow", "nib", "tusk", "drop", "whisk", "q"]
    say = lambda s: s.replace("\n", "/")
    sym = lambda x: "turn" if x == TURN else "meet" if x == MEET else say(chr(x))

    def name(v):
        a = f"[{sym(v[1][0])}{sym(v[1][1])}]" if isinstance(v[1], tuple) else sym(v[1])   # a landmark known by its road
        return f"({sym(v[0])} {a} {'on' if v[2] == ON else 'back'}{' inner' if v[3] else ''}{' moved' if v[4] else ''})"

    def whole(wrote, f):
        return sum(o == f(w) + "\n" for o, w in zip(wrote, unseen))

    for kind, f in (("copy", lambda w: w), ("reverse", lambda w: w[::-1])):
        turned = [x for w in items for x in [*w, TURN, *f(w), "\n"]]
        unbroken = [x for w in items for x in [*w, *f(w), "\n"]]
        for label, lines, navs, meets in (("navigators", turned, True, True), ("clock_alone", turned, False, True),
                                          ("unbroken", unbroken, True, True), ("no_meeting", turned, True, False)):
            wrote = [navigate(lines + [*w, TURN], navs, meets)[0] for w in unseen]
            print(f"return {kind} {label} whole={whole(wrote, f)}/{len(unseen)} wrote={say(' '.join(wrote))}")
        _, deep = navigate(turned + [*unseen[0], TURN])
        v, k, moves = deep[0]
        moves = " ".join(f"({sym(u)},{sym(y)})" for u, y in moves.items()) or "-"
        print(f"return {kind} deepest={name(v)} depth={k} next_depth={deep[1][1] if len(deep) > 1 else 0} moved={moves}")
        wrote = []
        for w in unseen:
            m = Net("steady")
            m.ring(WORLD, 256)
            for x in turned + list(w):                          # the boundary hears no turn: nothing is set there
                if x != TURN:
                    m.hear(x)
            wrote.append(m.write(len(w) + 1))
        print(f"return {kind} boundary_alone whole={whole(wrote, f)}/{len(unseen)} wrote={say(' '.join(wrote))}")
        for reach in (False, True):                             # the twelve lines heard again, on a clock sharing a factor
            for d in (64, 97):                                  # with their 92 symbols, and on one coprime to them; walks
                for times in (2, 4, 8)[:3 - reach]:             # reading what lies, then the place's reach (set aside)
                    wrote = [navigate(turned * times + [*w, TURN], d=d, reach=reach)[0] for w in unseen]
                    print(f"return {kind} heard_{times}_times clock={d}{' reach' if reach else ''} whole={whole(wrote, f)}/"
                          f"{len(unseen)} wrote={say(' '.join(wrote))}")
    lines = [x for i, w in enumerate(items) for x in [*("c:" if i % 2 == 0 else "r:"), *w, TURN, *(w if i % 2 == 0 else w[::-1]), "\n"]]
    for kind, f in (("c", lambda w: w), ("r", lambda w: w[::-1])):
        wrote = [navigate(lines + [*kind, ":", *w, TURN])[0] for w in unseen]
        print(f"return mixed_{kind} whole={whole(wrote, f)}/{len(unseen)} wrote={say(' '.join(wrote))}")


PI = "314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651"


def panel(kind, **kw):
    """The older engine's lowercase moves of one kind (reference/MOVES.tsv), written after twenty-four lines of copies and
    reversals on digits, alternating, their items two to seven digits of pi taken in turn: a move's name and its item, the world
    letting go, and the item moved after a space; then a row's prompt and the world letting go, and she writes until a line's end or
    sixteen symbols. Returned: the rows written whole to the line's end, the items written where the reference has them, of how
    many, and what she wrote."""
    lines, at = [], 0
    for i in range(24):
        d, at = list(PI[at:at + 2 + i % 6]), at + 2 + i % 6
        moved = d if i % 2 == 0 else d[::-1]
        lines += [*f"{'copy' if i % 2 == 0 else 'reverse'} {' '.join(d)}", TURN, *f" {' '.join(moved)}\n"]
    rows = [line.rstrip("\n").split("\t") for line in open(__file__.rsplit("/", 1)[0] + "/MOVES.tsv")]
    wrote, whole, items, total = [], 0, 0, 0
    for label, prompt, ref in (r for r in rows if f":{kind}-" in r[0]):
        o = navigate(lines + [*prompt, TURN], most=16, **kw)[0]
        wrote.append(o)
        whole += o == f" {ref}\n"
        items += sum(a == b for a, b in zip(o.split("\n")[0][1:].split(" "), ref.split(" ")))
        total += len(ref.split(" "))
    return whole, items, total, "|".join(wrote).replace("\n", "/")


def moves():
    """Experiment 11 on the older engine's lowercase moves (reference/MOVES.tsv: the plain panel's 32 copies and 32 reversals of
    letters, of which line L step 74 wrote 25 and 30 whole; the older panel's "=" is gone), after the lines of `panel`. Walks read
    what lies on the clock's places, then their reach (set aside). Read: the rows written whole to the line's end, and the items
    written where the reference has them."""
    for reach in (False, True):
        for kind in ("copy", "reverse"):
            whole, items, total, wrote = panel(kind, reach=reach)
            print(f"return moves {kind}{' reach' if reach else ''} whole={whole}/32 items={items}/{total} wrote={wrote}")


def kept():
    """Experiment 11 with every count kept (navigate's `kept`; reference/KEPT.txt): her lent count goes back to the place it was
    read from however the world settles it, or lies where it landed on a miss, or on a hit; the lines of `returns` heard 1, 2, 4
    and 8 times (once each, four times, for the two that leave it lying), heard mixed, and the panel of `moves`."""
    items = ["cat", "dog", "sun", "map", "hen", "rib", "fox", "jug", "kelp", "wand", "bird", "plum"]
    unseen = ["vex", "quiz", "yak", "zeb", "glow", "nib", "tusk", "drop", "whisk", "q"]
    say = lambda s: s.replace("\n", "/")
    whole = lambda wrote, f: sum(o == f(w) + "\n" for o, w in zip(wrote, unseen))
    for how in ("back", "miss", "hit"):
        for kind, f in (("copy", lambda w: w), ("reverse", lambda w: w[::-1])):
            turned = [x for w in items for x in [*w, TURN, *f(w), "\n"]]
            for times in (1, 2, 4, 8) if how == "back" else (1, 4):
                wrote = [navigate(turned * times + [*w, TURN], kept=how)[0] for w in unseen]
                print(f"return {kind} kept={how} heard_{times} whole={whole(wrote, f)}/{len(unseen)} wrote={say(' '.join(wrote))}")
        lines = [x for i, w in enumerate(items) for x in [*("c:" if i % 2 == 0 else "r:"), *w, TURN, *(w if i % 2 == 0 else w[::-1]), "\n"]]
        for kind, f in (("c", lambda w: w), ("r", lambda w: w[::-1])):
            wrote = [navigate(lines + [*kind, ":", *w, TURN], kept=how)[0] for w in unseen]
            print(f"return mixed_{kind} kept={how} whole={whole(wrote, f)}/{len(unseen)} wrote={say(' '.join(wrote))}")
        for kind in ("copy", "reverse"):
            w, items_, total, wrote = panel(kind, kept=how)
            print(f"return moves {kind} kept={how} whole={w}/32 items={items_}/{total} wrote={wrote}")


def landmarks(p):
    """Experiment 12. Each landmark heard in a passage, at its last place: a symbol, and a road (a symbol heard right after another),
    with the symbol lying just beyond it (before its first symbol)."""
    out = {}
    for i in range(1, len(p)):
        out[p[i]] = p[i - 1]
        if i >= 2:
            out[(p[i - 1], p[i])] = p[i - 2]
    return out


def worn(store, key, y):
    """Line 5 on one landing: the same again +1, another -1, let go at nought and set again by the next."""
    s = store.get(key)
    if s is None or s[1] == 0:
        store[key] = [y, 1]
    elif s[0] == y:
        s[1] += 1
    else:
        s[1] -= 1


class Places:
    """Experiment 12: a number's places on a ring located from what she heard, read at a turn beside the navigators.

    Families: for each landmark heard before a turn, the symbol just before the turn (w), the symbol just beyond the landmark (u), and
    the last symbol the world wrote after the turn before its line's end (y): one landing y for each (w, u), worn by line 5. The class:
    a family's unit is a w whose landings move nothing they hold, and a full cycle is a w whose moves, followed from the unit, come
    back to it through every symbol the unit holds. Its candidates for the step are those full cycles, each ordering the ring from the
    unit. Stretches: runs of the ring's symbols, read back from the turn, a place a symbol. A landmark, holding no symbol of the
    ring, separates its stretches or heads them on its own line, or encloses a passage, or follows a stretch. Ways: a landmark's
    stretches meet in one of the ring's own moves, a turn, a turn back or a scaling, or are swept in the order the brush comes
    to them (or the last swept taken), and a passage's symbols arrive on the ring one by one (its own time), counted where they
    meet; the counts dealt on ring k lap onto ring k+1 (experiment 2), and a count crossed the other way laps back. A way agrees
    where its stretches are all of the answer's. Under every candidate, each landmark keeps how many answers it was tried on in
    each reading and how many each way agreed with; the step is the candidate whose ring the class's own landmark missed least.
    Writing: the landmark whose way agreed most, among those whose way agreed with every answer its reading was tried on and
    whose stretches fit the prompt, writes what the world wrote before its answers' first stretch, the rings from the top with
    what lay between its first two, and what lay after its last."""
    WAYS = ("turn", "back", "scale", "swept", "last", "arrivals", "meets", "met_at")
    READINGS = ("separates", "heads", "encloses", "follows")
    PAIRS = (*(("separates", w) for w in WAYS[:5]), *(("heads", w) for w in WAYS[:5]), ("encloses", "arrivals"), ("encloses", "meets"),
             ("follows", "met_at"))

    def __init__(self, force=None, given=None):
        self.fam, self.cls, self.ring, self.step = {}, None, None, None
        self.force, self.given = force, given        # controls: a candidate taken as the step; a ring given by the symbols' order
        self.tried, self.agree, self.lead, self.sep, self.tail = {}, {}, {}, {}, {}
        self.heard, self.prompt, self.answer = [], None, None
        self.records, self.at, self.met = 0, {}, {}   # met: each symbol's place in the order first heard, the order rows are read in
        if given:
            self.ring, self.step = list(given), "given"

    def stretches(self, p, l, ring, reading="separates"):
        """A landmark holds no symbol of the ring. It separates its stretches: the stretch between its last place and the turn,
        then the stretches beyond it, one more wherever it lies right beyond the last; None unless one stretch lies between it and
        the turn and at least one beyond. Or it heads them: every stretch between its last place and the turn, read back from the
        turn; None unless two or more and no line's end lies in it or between it and the last of them (the separating reading never
        crosses one either). Or it encloses a passage: every symbol between the one just beyond it and that symbol's last place,
        on its line, and beside it the passage that symbol encloses first on the line (its first two places); None where that
        symbol was never heard or does not come again (a symbol in them never met meets nothing). Or it follows stretches: the one stretch between it and the turn, then
        every stretch before it on its line, in the order heard; None unless one lies after it and one before."""
        C, t = set(ring), list(l) if isinstance(l, tuple) else [l]
        L = max((i for i in range(len(p) - len(t) + 1) if p[i:i + len(t)] == t), default=None)
        if L is None or C & set(t):
            return None
        if reading == "encloses":
            u = L + len(t)
            if u >= len(p) or p[u] not in self.met:
                return None
            e = max(i for i in range(u, len(p)) if p[i] == p[u])
            if e == u or "\n" in p[L:e]:
                return None
            line = max((i + 1 for i in range(L) if p[i] == "\n"), default=0)
            first = min(i for i in range(line, u + 1) if p[i] == p[u])
            second = min(i for i in range(first + 1, e + 1) if p[i] == p[u])
            unmet = lambda q: [c if c in self.met else object() for c in q]      # a symbol never met meets nothing
            return [unmet(p[u + 1:e]), unmet(p[first + 1:second])]
        if reading == "follows":
            at = [i for i in range(L + len(t), len(p)) if p[i] in C]
            line = max((i + 1 for i in range(L) if p[i] == "\n"), default=0)
            after, before, cur = [], [], []
            for lo, hi, out in ((L + len(t), len(p), after), (line, L, before)):
                for i in range(lo, hi + 1):
                    if i < hi and p[i] in C:
                        cur.append(p[i])
                    elif cur:
                        out.append(cur)
                        cur = []
            if len(after) != 1 or not before or "\n" in p[L:at[-1]]:
                return None
            return after + before
        rs, cur = [], []
        for c in p[L + len(t):]:
            if c in C:
                cur.append(c)
            elif cur:
                rs.append(cur)
                cur = []
        if cur:
            rs.append(cur)
        if reading == "heads":
            last = L + len(t) + max((i for i, c in enumerate(p[L + len(t):]) if c in C), default=0)
            return rs[::-1] if len(rs) >= 2 and "\n" not in p[L:last] else None
        if len(rs) != 1:
            return None
        j = L
        while True:
            k = j
            while k > 0 and p[k - 1] in C:
                k -= 1
            if k == j:
                return rs if len(rs) > 1 else None
            rs.append(p[k:j])
            if k < len(t) or p[k - len(t):k] != t:
                return rs
            j = k - len(t)

    @staticmethod
    def value(way, rs, ring):
        """The stretches met in a way, as a list of stretches: each place's counts dealt on its ring, crossed ones the other way
        round, or a passage's symbols each one count on ring 0, laps carried on; or every stretch in the order the brush comes to
        it, lapping ring 0 from the unit, then ring 1, each lap keeping the order the last one left (a card sorter's passes), or
        the last of them; or ring 0 counts the times the first passage lies where the second arrives, left to right and none
        overlapping (meets), or the stretches that arrive before the first that meets the first stretch (met at): None where
        none does."""
        n, at = len(ring), {c: i for i, c in enumerate(ring)}
        on, back = defaultdict(int), defaultdict(int)
        if way in ("swept", "last"):
            order = list(rs)
            for k in range(max(map(len, rs))):          # the brush laps ring k from the unit, the lowest ring first
                laps = [[] for _ in range(n)]
                for r in order:
                    laps[at[r[-1 - k]] if k < len(r) else 0].append(r)
                order = [r for lap in laps for r in lap]
            return [list(r) for r in order] if way == "swept" else [list(order[-1])]
        if way == "arrivals":
            on[0] = len(rs[0])
        elif way == "meets":
            needle, hay, i = rs[0], rs[1], 0
            if not needle:
                return None
            on[0] = 0
            while i + len(needle) <= len(hay):
                if hay[i:i + len(needle)] == needle:
                    on[0] += 1
                    i += len(needle)
                else:
                    i += 1
        elif way == "met_at":
            if rs[0] not in rs[1:]:
                return None
            on[0] = rs[1:].index(rs[0])
        elif way == "scale":
            on[0] = 1
            for r in rs:
                nx = defaultdict(int)
                for k1, v in on.items():
                    for k, c in enumerate(reversed(r)):
                        nx[k1 + k] += v * at[c]
                on = nx
        else:
            for i, r in enumerate(rs):
                dealt = back if way == "back" and i < len(rs) - 1 else on
                for k, c in enumerate(reversed(r)):
                    dealt[k] += at[c]
        out, k, top = [], 0, max([*on, *back]) + 1
        while k < top or on[k] or back[k]:
            if on[k] >= back[k]:
                d = on[k] - back[k]
                out.append(d % n)
                on[k + 1] += d // n
            else:
                d = back[k] - on[k]
                out.append((n - d % n) % n)
                back[k + 1] += (d + n - 1) // n
            k += 1
            if k >= top and back[k] and not on[k]:
                return None
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return [[ring[r] for r in reversed(out)]]

    def cycles(self, F, e, held):
        out = []
        for g in sorted(F, key=self.met.__getitem__):
            m, o = F[g], [e]
            while o[-1] in m and m[o[-1]][1] and m[o[-1]][0] != e and len(o) <= len(m):
                o.append(m[o[-1]][0])
            if len(o) > 2 and o[-1] in m and m[o[-1]][1] and m[o[-1]][0] == e and set(o) == held:
                out.append((g, o))
        return out

    def candidates(self):
        if self.given:
            return [("given", list(self.given))]
        return self.cycles(self.fam[self.cls[0]], self.cls[1], self.cls[2]) if self.cls else []

    def split(self, a, ring):
        """The answer read whole: what lies before its first stretch, its stretches, what lies between the first two, and what
        lies after its last, to the line's end and the line's end."""
        C, at, ss = set(ring), [], []
        for i, c in enumerate(a):
            if c in C and (i == 0 or a[i - 1] not in C):
                at.append(i)
                ss.append([])
            if c in C:
                ss[-1].append(c)
        if not ss:
            return a, [], "", "\n"
        end = lambda m: at[m] + len(ss[m])
        return a[:at[0]], ss, "".join(a[end(0):at[1]]) if len(ss) > 1 else "", "".join(a[end(-1):]) + "\n"

    def way(self, l):
        """The reading and way that agreed most (the first among equals), kept while it agreed with every answer that reading was
        tried on."""
        g = self.step
        r, w = max(self.PAIRS, key=lambda rw: self.agree.get((g, l, *rw), 0))
        return (r, w) if self.agree.get((g, l, r, w), 0) == self.tried.get((g, l, r), 0) > 0 else None

    def settle(self):
        """The world has written its answer to the last turn's passage, to its line's end."""
        p, a = self.prompt, self.answer
        self.records += 1
        if len(p) < 2 or not a:
            return
        w, y, m = p[-1], a[-1], landmarks(p[:-1])
        if self.cls is None and not self.given:
            for l, u in m.items():
                worn(self.fam.setdefault(l, {}).setdefault(w, {}), u, y)
            for l in m:
                F = self.fam[l]
                for e in sorted(F, key=self.met.__getitem__):
                    row = F[e]
                    held = {u for u, (_, d) in row.items() if d}
                    if len(held) >= 2 and all(row[u][0] == u for u in held) and self.cycles(F, e, held | {e}):
                        self.cls, self.at["class"] = (l, e, held | {e}), self.records
                        return
            return
        if self.cls and self.cls[0] in m:
            worn(self.fam[self.cls[0]].setdefault(w, {}), m[self.cls[0]], y)
        for g, ring in self.candidates():
            lead, s, sep, tail = self.split(a, ring)
            for l in landmarks(p):
                for r in self.READINGS:
                    rs = self.stretches(p, l, ring, r)
                    if not rs:
                        continue
                    self.tried[(g, l, r)] = self.tried.get((g, l, r), 0) + 1
                    for wy in (w for rr, w in self.PAIRS if rr == r):
                        if self.value(wy, rs, ring) == s:
                            self.agree[(g, l, r, wy)] = self.agree.get((g, l, r, wy), 0) + 1
                            if len(lead) <= 8:                  # a lead, a between or a tail longer than eight is not kept
                                worn(self.lead, (g, l, r, wy), "".join(lead))
                            if len(sep) <= 8:
                                worn(self.sep, (g, l, r, wy), sep)
                            if len(tail) <= 8:
                                worn(self.tail, (g, l, r, wy), tail)
        best = None
        for g, ring in self.candidates():
            l = self.cls[0] if self.cls else None
            missed = [(t - k, -k) for t, k in ((self.tried.get((g, l, r), 0), max(self.agree.get((g, l, r, wy), 0) for wy in self.WAYS))
                                               for r in self.READINGS) if t]
            if self.given or (missed and self.force in (None, g) and (best is None or min(missed) < best[0])):
                best = (min(missed) if missed else None, g, ring)
        if best and best[1] != self.step:
            self.step, self.ring, self.at["ring"] = best[1], best[2], self.records

    def hear(self, x):
        if x == TURN:
            self.prompt, self.heard, self.answer = self.heard, [], []
            return
        self.heard.append(x)
        self.met.setdefault(x, len(self.met))
        if self.answer is not None:
            if x == "\n":
                self.settle()
                self.answer = None
            else:
                self.answer.append(x)

    def write(self):
        """At a turn: the landmark whose way agreed most writes the lead, the rings from the top, the tail; None if none fits."""
        if self.ring is None:
            return None
        best = None
        for l in landmarks(self.prompt):
            rw = self.way(l)
            rs = self.stretches(self.prompt, l, self.ring, rw[0]) if rw else None
            v = self.value(rw[1], rs, self.ring) if rs else None
            if v is not None and (best is None or self.agree[(self.step, l, *rw)] > best[0]):
                best = (self.agree[(self.step, l, *rw)], l, rw, v)
        if best is None:
            return None
        _, l, rw, v = best
        kept = lambda d: d.get((self.step, l, *rw), ["", 0])[0]
        return kept(self.lead) + kept(self.sep).join("".join(x) for x in v) + kept(self.tail)


SEVEN = "qbwejoh"    # experiment 12's ring of seven, written in letters: nought, one, two, ... ; their byte order is another


def places():
    """Experiment 12's lines (reference/PLACES.txt). A world of sums, differences and products in radix seven, its digits written in
    letters whose byte order is not the ring's: every pair of one place each way (a difference never below nought), then pairs of
    two places, then lists of two to four numbers as "sum(...)", "max(...)" and "asc(...)" (answered "[...]" in order), then
    words of 1 to 20 letters (none the ring's) as "span('...')" answered by their length, then words of 3 to 12 of the letters
    "acd" as "'...'.tally('x')" answered by how many times x lies in them, then lists of two to six numbers as "[...].find(x)"
    answered by the first place x lies at; each line the prompt, the world letting go, a space, the answer and a line's end; heard
    twice. Then prompts of three and four places, lists of four, words of 21 to 28 letters, tallies over 15 to 22 letters and
    finds in lists of 8 to 12 numbers at their eighth place or later, never heard. Beside the located ring: the step forced onto
    every other full cycle, and the ring given by the symbols' byte order (an adding machine's wheel taken as given)."""
    def name(n, k=1):
        d = []
        while n or not d:
            d.append(SEVEN[n % 7])
            n //= 7
        return "".join(reversed(d))
    ops = (("+", lambda a, b: a + b), ("-", lambda a, b: a - b), ("*", lambda a, b: a * b))
    lines = []
    for a in range(7):
        for b in range(7):
            for o, f in ops:
                if f(a, b) >= 0:
                    lines.append((a, o, b))
    for i in range(21):                       # two places each side, taken by a stride coprime to 49 through 7..48
        a, b = 7 + (i * 17) % 42, 7 + (i * 23 + 5) % 42
        for o, f in ops:
            lines.append((a, o, b) if f(a, b) >= 0 else (b, o, a))
    lists = [[(5 + 11 * i + 19 * j) % 49 for j in range(2 + i % 3)] for i in range(24)]
    letters = "acdfgiklmnprstuvxyz"            # none of them the ring's
    words = ["".join(letters[(3 * i + 5 * j) % 19] for j in range(1 + i % 20)) for i in range(24)]
    tallies = [("".join("acd"[(i + j * (1 + i % 2) + j * j % 3) % 3] for j in range(3 + i % 10)), "acd"[i % 3]) for i in range(24)]
    finds = [([(3 + 7 * i + 11 * j) % 49 for j in range(2 + i % 5)], (i * 5) % (2 + i % 5)) for i in range(24)]
    finds = [(xs, xs[k]) for xs, k in finds]
    kinds = {"sum": (lambda xs: f"sum({', '.join(map(name, xs))})", lambda xs: name(sum(xs))),
             "max": (lambda xs: f"max({', '.join(map(name, xs))})", lambda xs: name(max(xs))),
             "asc": (lambda xs: f"asc({', '.join(map(name, xs))})", lambda xs: f"[{', '.join(map(name, sorted(xs)))}]"),
             "span": (lambda w: f"span('{w}')", lambda w: name(len(w))),
             "tally": (lambda wc: f"'{wc[0]}'.tally('{wc[1]}')", lambda wc: name(wc[0].count(wc[1]))),
             "find": (lambda xx: f"[{', '.join(map(name, xx[0]))}].find({name(xx[1])})", lambda xx: name(xx[0].index(xx[1])))}
    script = []
    for _ in range(2):
        for a, o, b in lines:
            script += [*f"{name(a)} {o} {name(b)}", TURN, *f" {name(dict(ops)[o](a, b))}\n"]
        for xs in lists:
            for o in ("sum", "max", "asc"):
                script += [*kinds[o][0](xs), TURN, *f" {kinds[o][1](xs)}\n"]
        for o, items in (("span", words), ("tally", tallies), ("find", finds)):
            for x in items:
                script += [*kinds[o][0](x), TURN, *f" {kinds[o][1](x)}\n"]
    held = [(50 + 37 * i, 9 + 61 * i) for i in range(8)]
    prompts = {o: [(a, b) if f(a, b) >= 0 else (b, a) for a, b in held] for o, f in ops}
    prompts["*"] = [(a, 1 + i % 6) for i, (a, _) in enumerate(held)]
    held_lists = [[7 + (3 + 13 * i + 29 * j) % 42 for j in range(4)] for i in range(8)]
    assert not any(xs in lists for xs in held_lists)
    prompts.update(sum=held_lists, max=held_lists, asc=held_lists)
    prompts["span"] = ["".join(letters[(7 * i + 2 * j) % 19] for j in range(21 + i)) for i in range(8)]
    prompts["tally"] = [("".join("acd"[(2 * i + j + j * j % 5) % 3] for j in range(15 + i)), "acd"[(i + 1) % 3]) for i in range(8)]
    held_finds = [[(5 + 13 * i + 17 * j) % 49 for j in range(8 + i % 5)] for i in range(8)]
    prompts["find"] = [(xs, xs[7 + i % (len(xs) - 7)]) for i, xs in enumerate(held_finds)]
    out = []

    def run(label, P, show_writes=True):
        for x in script:
            P.hear(x)
        counts = []
        for o in (*dict(ops), *kinds):
            wrote = []
            for xs in prompts[o]:
                Q = Places.__new__(Places)
                Q.__dict__.update(P.__dict__)
                Q.prompt = P.heard + [*(f"{name(xs[0])} {o} {name(xs[1])}" if o in dict(ops) else kinds[o][0](xs))]
                wrote.append((Q.write() or "-").strip("\n"))
            whole = sum(w == f" {name(dict(ops)[o](*xs)) if o in dict(ops) else kinds[o][1](xs)}" for w, xs in zip(wrote, prompts[o]))
            counts.append(f"{o}{whole}/{len(wrote)}")
            if show_writes:
                out.append(f"places {label} {o} whole={whole}/{len(wrote)} wrote={'|'.join(wrote)}")
        if not show_writes:
            ways = sorted({f"{show(m)}={named(P.way(m))}" for g, m, r in P.tried if g == P.step and P.way(m)})
            out.append(f"places {label} ways={','.join(ways) or '-'} whole {' '.join(counts)}")
        return P

    say = lambda c: "/" if c == "\n" else c
    named = lambda rw: rw[1] if rw[0] == "separates" else f"{rw[0]}_{rw[1]}"
    show = lambda l: f"[{''.join(map(say, l))}]" if isinstance(l, tuple) else say(l)
    P = run("located", Places())
    l, e, C = P.cls
    sep = "separates"
    miss = " ".join(f"{g}={P.tried.get((g, l, sep), 0) - max(P.agree.get((g, l, sep, w), 0) for w in Places.WAYS)}/"
                    f"{P.tried.get((g, l, sep), 0)}" for g, _ in P.candidates())
    out.insert(0, f"places ring={''.join(P.ring)} unit={e} step={P.step} family={show(l)} class_at={P.at['class']} "
                  f"ring_at={P.at['ring']} records={P.records} missed_by_candidate {miss}")
    ways = sorted({(-P.agree[(P.step, m, *P.way(m))], show(m), named(P.way(m)), P.tried[(P.step, m, P.way(m)[0])])
                   for g, m, r in P.tried if g == P.step and P.way(m)})
    out.insert(1, "places ways " + " ".join(f"{m}={w} {-k}/{t}" for k, m, w, t in ways))
    for g, _ in P.candidates():
        if g != P.step:
            run(f"step={g}", Places(force=g), False)
    run("given=" + "".join(sorted(SEVEN)), Places(given=sorted(SEVEN)), False)
    print("\n".join(out))


class Pieces:
    """Experiment 13: a line's pieces, keyed by the piece that starts their clause.

    Pieces: the runs of symbols between places of the symbol met most (the first met among equals). The line: the pieces heard
    since the passage's last line's end. Keys: a piece f that starts a clause keeps, for a piece x, one landing (a piece), set at
    its first wear and kept only while no answer contradicts it; a key contradicted holds nothing again. A piece splits a line
    where, heard after the line's first piece, the clauses it starts (it, and every piece up to its next place or the turn; the
    line's start starts one more) number the world's answer's pieces, kept while that held on every line it was heard on. A line's clauses: split at every piece kept
    as splitting, read back from the turn. Ways, on each clause: the slot (its first piece the family, the first later piece
    whose key that family has not contradicted mapped) or each (every later piece mapped). Under the family of the line's first
    piece each way keeps the answers it was tried on (as many pairs as the answer's pieces, every key set and kept) and those it
    agreed with; the way that agreed most (the slot among equals) writes the worn lead, the keys' landings with the symbol met
    most between, and the worn tail. Controls: `keep="worn"` wears a key by line 5 (let go at nought and set again) instead of
    keeping it while uncontradicted; `split=False` keeps every line one clause; `cut=1` cuts pieces at the second symbol met
    most."""
    WAYS = ("slot", "each")

    def __init__(self, keep="kept", split=True, cut=0):
        self.keep, self.splitting_on, self.cut = keep, split, cut
        self.keys, self.splits, self.tried, self.agree, self.lead, self.tail = {}, {}, {}, {}, {}, {}
        self.met, self.heard, self.prompt, self.answer = {}, [], None, None

    def sep(self):
        order = sorted(self.met, key=lambda c: (-self.met[c][0], self.met[c][1]))
        return order[self.cut] if len(order) > self.cut else None

    def cut_up(self, text, s):
        """Pieces of a text: (start, end) of each run between places of s."""
        out, i = [], 0
        while i < len(text):
            if text[i] == s:
                i += 1
                continue
            j = i
            while j < len(text) and text[j] != s:
                j += 1
            out.append((i, j))
            i = j
        return out

    def line(self, p, s):
        q = p[max((i + 1 for i, c in enumerate(p) if c == "\n"), default=0):]
        return ["".join(q[a:b]) for a, b in self.cut_up(q, s)]

    def splitting(self, x):
        t = self.splits.get(x)
        return self.splitting_on and t is not None and t[0] > 0 and t[0] == t[1]

    def clauses(self, w, at=None):
        """The line split at every kept splitter heard (or at `at` alone), read back from the turn."""
        cl = [[]]
        for x in w:
            if cl[-1] and (x == at if at is not None else self.splitting(x)):
                cl.append([])
            cl[-1].append(x)
        return cl[::-1]

    def held(self, f, x):
        """The landing the key holds, or None."""
        k = self.keys.get((f, x))
        if k is None:
            return None
        return k[0] if (k[1] > 0 if self.keep == "worn" else k[1]) else None

    def dead(self, f, x):
        k = self.keys.get((f, x))
        return k is not None and self.keep != "worn" and not k[1]

    def pairs(self, w, way):
        out = []
        for c in self.clauses(w):
            if way == "each":
                out += [(c[0], x) for x in c[1:]]
            else:
                out.append((c[0], next((x for x in c[1:] if not self.dead(c[0], x)), None)))
        return out

    def values(self, ps):
        vs = [self.held(f, x) if x is not None else None for f, x in ps]
        return None if any(v is None for v in vs) else vs

    def wear(self, f, x, y):
        k = self.keys.get((f, x))
        if self.keep == "worn":
            worn(self.keys, (f, x), y)
        elif k is None:
            self.keys[(f, x)] = [y, True]
        elif k[0] != y:
            k[1] = False

    def settle(self):
        s = self.sep()
        p, a = self.prompt, self.answer
        w = self.line(p, s)
        cuts = self.cut_up(a, s)
        ans = ["".join(a[i:j]) for i, j in cuts]
        if not w or not ans:
            return
        for x in dict.fromkeys(w[1:]):
            t = self.splits.setdefault(x, [0, 0])
            t[0] += 1
            t[1] += len(self.clauses(w, x)) == len(ans)
        lead, tail = "".join(a[:cuts[0][0]]), "".join(a[cuts[-1][1]:]) + "\n"
        pss = [self.pairs(w, way) for way in self.WAYS]       # both ways read the keys as they stood, then both wear them
        for way, ps in zip(self.WAYS, pss):
            vs = self.values(ps) if len(ps) == len(ans) else None
            if vs is not None:
                key = (w[0], way)
                self.tried[key] = self.tried.get(key, 0) + 1
                if vs == ans:
                    self.agree[key] = self.agree.get(key, 0) + 1
                    if len(lead) <= 8:
                        worn(self.lead, key, lead)
                    if len(tail) <= 8:
                        worn(self.tail, key, tail)
        for ps in pss:
            if len(ps) == len(ans):
                for (f, x), y in zip(ps, ans):
                    if x is not None:
                        self.wear(f, x, y)

    def hear(self, x):
        if x == TURN:
            self.prompt, self.heard, self.answer = self.heard, [], []
            return
        self.heard.append(x)
        self.met.setdefault(x, [0, len(self.met)])[0] += 1
        if self.answer is not None:
            if x == "\n":
                self.settle()
                self.answer = None
            else:
                self.answer.append(x)

    def way(self, f):
        best = max(self.WAYS, key=lambda wy: self.agree.get((f, wy), 0))
        return best if self.agree.get((f, best), 0) else None

    def write(self, prompt):
        s = self.sep()
        w = self.line(prompt, s) if s is not None else []
        wy = self.way(w[0]) if w else None
        vs = self.values(self.pairs(w, wy)) if wy else None
        if vs is None:
            return None
        kept = lambda d: d.get((w[0], wy), ["", 0])[0]
        return kept(self.lead) + s.join(vs) + kept(self.tail)


def pieces():
    """Experiment 13's lines (reference/PIECES.txt). A made-up language: six nouns, each with its own plural; each noun's verb
    (shared by two nouns) in the singular, the plural and the past, and its verb on another; determiners "ko" and "ta"
    (singular), "mu" and "ri" (plural); adjectives "vel", "zor", "quim"; "ad" and "ib" before a phrase. Lines, each the prompt,
    the world letting go, a space, the answer and a line's end: a phrase, then up to two phrases after it, answered by its
    noun's verb (agree); "pa" (past) or "nu" (now) before it, answered in that time (tense); a phrase with one or two clauses
    after it, each "xe" and a phrase, answered by each clause's verb on another, the last clause first, then the first noun's
    verb (nest); "plo" before a phrase, a verb on another and a phrase, answered by each word moved to the plural (plural). Then
    prompts she never heard: agree with three phrases after the head, tense with two, nest with three clauses, plural with
    pairs never heard together. Beside it: keys worn by line 5 instead of kept while uncontradicted; every line one clause;
    pieces cut at the second symbol met most."""
    nouns = (("bim", "bima"), ("dak", "daku"), ("fep", "fepi"), ("gol", "golo"), ("hun", "huna"), ("jat", "jati"))
    own = (("ravi", "rav", "ravo"), ("seli", "sel", "selo"), ("tumi", "tum", "tumo"), ("ravi", "rav", "ravo"),
           ("wexi", "wex", "wexo"), ("seli", "sel", "selo"))
    on = (("kepi", "kep"), ("lomi", "lom"), ("kepi", "kep"), ("nuri", "nur"), ("lomi", "lom"), ("pazi", "paz"))
    dets, adjs, preps = (("ko", "ta"), ("mu", "ri")), ("vel", "zor", "quim"), ("ad", "ib")

    def phrase(i, n, num):                # a determiner, an adjective on two of three pairs of lines, the noun in its number
        return [dets[num][i % 2], *([adjs[(i // 6) % 3]] if (i // 2) % 3 else []), nouns[n][num]]

    def agree(i, k):                      # head n, number, then k phrases after it
        n, num = (5 * i) % 6, (i // 6) % 2
        w = phrase(i, n, num)
        for j in range(k):
            w += [preps[(i + j) % 2], *phrase(i + 2 * j + 1, (n + 1 + 2 * j + i) % 6, (num + j + 1) % 2)]
        return w, [own[n][num]]

    def tense(i, k):
        w, _ = agree(i + 7, k)
        n, num = (5 * (i + 7)) % 6, ((i + 7) // 6) % 2
        t = i % 2
        return ["pa", "nu"][t:t + 1] + w, [own[n][2] if t == 0 else own[n][num]]

    def nest(i, k):
        ns = [((5 * i + 3 * j) % 6, (i + j) % 2) for j in range(k + 1)]
        w = phrase(i, *ns[0])
        for j, (n, num) in enumerate(ns[1:]):
            w += ["xe", *phrase(i + j + 1, n, num)]
        return w, [on[n][num] for n, num in ns[:0:-1]] + [own[ns[0][0]][ns[0][1]]]

    def plural(i, n, m):                  # "plo", a singular phrase, its noun's verb on another, a singular phrase
        w = ["plo", dets[0][i % 2], nouns[n][0], on[n][0], dets[0][(i + 1) % 2], nouns[m][0]]
        return w, [dets[1][i % 2], nouns[n][1], on[n][1], dets[1][(i + 1) % 2], nouns[m][1]]

    lines = []
    for i in range(36):
        lines += [agree(i, i % 3), tense(i, i % 2), nest(i, 1 + i % 2)]
        lines.append(plural(i, i % 6, (i % 6 + 1 + (i // 6) % 3) % 6))
    script = []
    for _ in range(2):
        for w, a in lines:
            script += [*" ".join(w), TURN, *f" {' '.join(a)}\n"]
    heard_pairs = {(i % 6, (i % 6 + 1 + (i // 6) % 3) % 6) for i in range(36)}
    prompts = {"agree": [agree(40 + i, 3) for i in range(8)], "tense": [tense(41 + i, 2) for i in range(8)],
               "nest": [nest(43 + i, 3) for i in range(8)],
               "plural": [plural(i, n, m) for i, (n, m) in enumerate([(n, m) for n in range(6) for m in range(6)
                                                                      if (n, m) not in heard_pairs][:8])]}
    out = []

    def run(label, P, show_writes=True):
        for x in script:
            P.hear(x)
        counts = []
        for kind, ps in prompts.items():
            wrote = [((P.write(P.heard + [*" ".join(w)]) or "-").strip("\n"), a) for w, a in ps]
            whole = sum(o == " " + " ".join(a) for o, a in wrote)
            counts.append(f"{kind}{whole}/{len(ps)}")
            if show_writes:
                out.append(f"pieces {label} {kind} whole={whole}/{len(ps)} wrote={'|'.join(o for o, _ in wrote)}")
        if not show_writes:
            out.append(f"pieces {label} whole {' '.join(counts)}")
        return P

    P = run("heard", Pieces())
    split = sorted(x for x in P.splits if P.splitting(x))
    ways = sorted(f"{f}={P.way(f)} {P.agree[(f, P.way(f))]}/{P.tried[(f, P.way(f))]}" for f in {f for f, _ in P.tried} if P.way(f))
    kept = sum(1 for k in P.keys.values() if k[1])
    out.insert(0, f"pieces separator={P.sep()!r} splitters={','.join(split)} keys kept={kept} contradicted={len(P.keys) - kept} "
                  f"lines={2 * len(lines)}")
    out.insert(1, "pieces ways " + " ".join(ways))
    run("worn", Pieces(keep="worn"), False)
    run("one_clause", Pieces(split=False), False)
    run("second_symbol", Pieces(cut=1), False)
    print("\n".join(out))



def boundary(script, pile=1, rule="steady"):
    """Experiment 6. One contact and the boundary alone. The contact starts reaching "a", which the world never says, at depth
    one. Each turn the experimenter sends a pile through it; its counts land on the boundary and the world sets the brush on the
    script's next symbol, which judges them. The boundary's places are rests here. Reported: her counts met at once (landed on the
    symbol the world came to) of those sent, the places the contact reaches with their depths in its order, and the symbol her
    first count would set if the world let the brush go."""
    n = Net(rule)
    n.ring(WORLD, 256)
    c = n.contact(None, [((WORLD, ord("a")), 1)], "c")
    met = 0
    for ch in script:
        n.send(c, pile)
        x = (WORLD, ord(ch))
        met += n.pending[-1][1].get(x, 0)
        n.world_sets(x)
    reach = ",".join(f"{chr(p[1])}:{c.depth[p]}" for p in c.order) or "-"
    writes = chr(c.order[c.next()][1]) if c.order else "_"
    return f"boundary script={script} pile={pile} met={met} sent={pile * len(script)} reach={reach} writes={writes}"


def in_step(d, rule="steady", laps=50):
    """Experiment 7. A ring of d places and one contact that reaches each of them at depth one, in the order the brush comes to them.
    A pile of one count goes through it each turn, and nothing else moves the ring. Reported: the places it still reaches, their
    least and greatest depth, and the counts that landed where the brush did not come."""
    n = Net(rule)
    n.ring("R", d)
    c = n.contact(None, [(("R", (j + 1) % d), 1) for j in range(d)], "c")
    off = 0
    for _ in range(d * laps):
        p = c.order[c.next()]
        n.send(c)
        off += p != ("R", n.brush["R"])
    ds = c.depth.values()
    return f"in_step ring={d} sends={d * laps} places={len(c.order)} depths={min(ds)}..{max(ds)} off_step={off}"


def listen(text, times, prompt, rule="steady", most=24):
    """Experiment 8. The boundary alone, with listening and writing as the page states them. She hears a string some times, then
    a prompt, then writes. Reported: the symbols on which her counts were waiting when the world came (expected), the largest pile
    that went on, the symbols holding a road and the deepest, the counts kept on places (one entered per symbol heard), and what
    she writes."""
    n = Net(rule)
    n.ring(WORLD, 256)
    expected = largest = 0
    for ch in text * times + prompt:
        x = (WORLD, ord(ch))
        waiting = sum(c.wait.get(x, 0) for c in n.contacts) + n.stray.get(x, 0)
        expected += waiting > 0
        largest = max(largest, n.rest.get(x, 0) + waiting + 1)
        n.hear(ch)
    kept = sum(n.rest.values()) + sum(n.stray.values()) + sum(sum(c.wait.values()) for c in n.contacts)
    roads = [c for c in n.contacts if c.order]
    deepest = max((d for c in roads for d in c.depth.values()), default=0)
    return (f"listen heard={text!r}x{times} prompt={prompt!r} expected={expected} largest={largest} roads={len(roads)} "
            f"deepest={deepest} kept={kept} wrote={n.write(most)!r}")


def two_back(prompt, rule="steady", most=12):
    """Experiment 9. The boundary alone hears "abcdbe" four times, then a prompt, then writes: whether a symbol two back changes
    what follows the last one."""
    n = Net(rule)
    n.ring(WORLD, 256)
    for ch in "abcdbe" * 4 + prompt:
        n.hear(ch)
    return f"two_back heard='abcdbe'x4 prompt={prompt!r} wrote={n.write(most)!r}"


def loop(ds, offs, rule="steady", learn=True, ticks=2000):
    """Experiment 5. Rings in a loop, each moved one place a tick, each with one way out (its place 0) whose contact starts on the next
    ring's place 0. One count is put on the first ring's place 0. Returned: the counts passed by each way out in the last half."""
    names = "ABCDEFG"[:len(ds)]
    n = Net(rule, learn)
    for r, d, o in zip(names, ds, offs):
        n.ring(r, d, o)
    for i, r in enumerate(names):
        n.contact((r, 0), [((names[(i + 1) % len(ds)], 0), 1)], r)
    n.rest[("A", 0)] += 1
    half = {}
    for t in range(ticks):
        if t == ticks // 2:
            half = dict(n.passed)
        for r in names:
            n.tick(r)
    return [n.passed[(r, 0)] - half.get((r, 0), 0) for r in names]


def loops(ds, rule="steady"):
    holds, laps = 0, set()
    starts = list(itertools.product(*[range(d) for d in ds[1:]]))
    for offs in starts:
        got = loop(ds, (0,) + offs, rule)
        if min(got) > 0:
            holds += 1
            laps.add(max(got))
    off = loop(ds, (0,) * len(ds), rule, learn=False)
    return f"loop {','.join(map(str, ds))} starts={len(starts)} holds={holds} passes_in_1000_ticks={','.join(map(str, sorted(laps))) or '-'} learning_off={off[0]}"


def scope_of(kind, dealt="together"):
    """Where a contact on a wide boundary reaches when it holds no place: on its own receptor, on its receptor and its two
    neighbours, or on every receptor. `together`: outward from its own receptor, the places at one distance taken at one moment,
    both ways at once. `listed` (the reading before): one at a time in the receptors' order, which a remainder then follows."""
    def scope(c, xs):
        i = c.src[0][1] if c.src is not None and type(c.src[0]) is tuple else None
        got = xs if kind == "all" or i is None else xs[max(i - 1, 0):i + 2] if kind == "near" else [xs[i]]
        if dealt == "listed" or i is None:
            return [[y] for y in got]
        return [t for t in ([y for y in got if y[0][1] in (i - r, i + r)] for r in range(len(xs))) if t]   # r receptors away
    return scope


def wide(name, frames, laps, kind, writing="first", most=8, dealt="listed"):
    """Experiment 10 (proposed). A wide boundary of as many receptors as a frame is long, each a ring of 256 places whose brush the
    world sets, all at once each frame. She hears the frames `laps` times and the first frame once more, then writes. Reported: the
    receptors she wrote right of those written against the stream's own continuation, the frames whole, the roads that reach and
    the places they hold, the piles dealt per frame heard, and the first frames she wrote; when nothing is picked, the counts
    standing on "#" and the remainders waiting at contacts when she stops."""
    w = len(frames[0])
    n = Net()
    for i in range(w):
        n.ring((WORLD, i), 256)
    heard = frames * laps + frames[:1]
    for f in heard:
        n.hear_frame(f, scope_of(kind, dealt))
    piles = n.piles
    if writing == "superposed":
        amp = n.write_superposed(most)
        figure = [sum(k for p, k in f.items() if p[1] == ord("#")) for f in amp]
        on = [sum(k for p, k in f.items() if p[1] == ord("#") and frames[(t + 1) % len(frames)][p[0][1]] == "#") for t, f in enumerate(amp)]
        ahead = [sum(k for p, k in f.items() if p[1] == ord("#") and frames[(t + 2) % len(frames)][p[0][1]] == "#") for t, f in enumerate(amp)]
        return (f"wide {name} laps={laps} reach={kind} dealt={dealt} writing=superposed figure_on_truth={sum(on)}/{sum(figure)} "
                f"figure_a_frame_early={sum(ahead)}/{sum(figure)} frames={len(amp)} piles/frame={piles}/{len(heard)} "
                f"waiting={sum(c.held for c in n.contacts)}")
    wrote = n.write_frames(w, most, writing)
    truth = [frames[(1 + t) % len(frames)] for t in range(len(wrote))]
    right = sum(a == b for f, g in zip(wrote, truth) for a, b in zip(f, g))
    whole = sum(f == g for f, g in zip(wrote, truth))
    roads = [c for c in n.contacts if c.order]
    return (f"wide {name} laps={laps} reach={kind} writing={writing} right={right}/{w * most} whole={whole}/{most} roads={len(roads)} "
            f"places={sum(len(c.order) for c in roads)} piles/frame={piles}/{len(heard)} wrote={'|'.join(wrote[:3])}")


RIGHT = ["".join("#" if j == t else "." for j in range(8)) for t in range(8)]
LEFT = [RIGHT[(8 - t) % 8] for t in range(8)]
MIRROR = [f[::-1] for f in RIGHT]
CROSS = ["".join("#" if j in (t, (8 - t) % 8) else "." for j in range(8)) for t in range(8)]


def wides():
    """Experiment 10 (proposed, not the law): a bar moving right, the same bar moving left, and two bars crossing, under each
    reach and writing rule. The receptors meet in their order 0 to 7, so a rule that writes one direction and not its mirror has
    taken that order as a direction. Superposed writing picks nothing: what is read is how many of her counts stand on "#" where
    the stream's next frame has its bar ("figure_on_truth"), and where the frame after it has ("a_frame_early"). Its reach is
    taken in the receptors' order (`listed`), whose remainders keep a direction, or outward, a distance at a moment (`together`)."""
    for name, frames in (("right", RIGHT), ("left", LEFT), ("cross", CROSS)):
        for kind in ("own", "near", "all"):
            for writing in ("first", "most"):
                print(wide(name, frames, 4, kind, writing))
    for dealt in ("listed", "together"):
        for name, frames in (("right", RIGHT), ("mirror", MIRROR), ("cross", CROSS)):
            for kind in ("own", "near", "all"):
                print(wide(name, frames, 8, kind, "superposed", dealt=dealt))


TEXT = "copy this string whole, please."
OTHER = "A SECOND STRING, AS LONG AS IT."


def experiments(rule="steady"):
    """Each outcome line, as a call that derives it."""
    lines = [lambda a=a, b=b: two_rings(a, b, rule) for a, b in [(6, 7), (13, 7), (9, 5), (5, 5), (5, 7), (4, 6), (7, 5)]]
    if rule == "steady":
        lines += [lambda N=N: carry(N) for N in (7, 10, 99, 100, 347, 999)]
        lines += [lambda K=K: deposit(K) for K in (10, 100, 1000)]
    lines += [lambda: f"address whole={address([TEXT], rule)!r}",
              lambda: f"address reversed={address([TEXT], rule, back=True)!r}",
              lambda: f"address forty_on_35={address(['0123456789' * 4], rule)!r}",
              lambda: f"address once_then_another={address([TEXT, OTHER], rule)!r}",
              lambda: f"address twice_then_another={address([TEXT, TEXT, OTHER], rule)!r}"]
    lines += [lambda ds=ds: loops(ds, rule) for ds in [(7, 7, 7), (5, 5, 5), (10, 10), (6, 6, 6, 6), (5, 7, 9), (4, 6)]]
    lines += [lambda sc=sc, k=k: boundary(sc, k, rule)
              for sc, k in [("bbbbcccccccc", 1), ("bbbbbbcccccc", 1), ("bbbcbcbcbcbc", 2), ("bbcbbcbbcbbcbbcbbc", 1)]]
    lines += [lambda d=d: in_step(d, rule) for d in (2, 7, 35)]
    lines += [lambda t=t, k=k, p=p: listen(t, k, p, rule)
              for t, k, p in [("ab", 4, "a"), ("abc", 3, "a"), ("abcb", 3, "a"), (TEXT, 1, "c"), (TEXT, 2, "c")]]
    lines += [lambda: listen(TEXT, 8, "c", rule, len(TEXT))]
    lines += [lambda p=p: two_back(p, rule) for p in ("ab", "db")]
    return lines


def outcomes(rule="steady"):
    return [line() for line in experiments(rule)]


def windings(n):
    """Each inner ring's whole turns, its brush's start and its arrivals over its length, where it has turned; then how many inner
    rings have not. A word that held the brush alone dropped them."""
    turns = {r: (n.start[r] + n.arrivals[r]) // n.d[r] for r in n.d if not on_boundary(r)}
    still = sum(t == 0 for t in turns.values())
    return ",".join([f"{r}:{t}" for r, t in sorted(turns.items(), key=lambda rt: str(rt[0])) if t] + ([f"still:{still}"] if still else []))


def carriers():
    """What a machine word would have dropped or had to hold, for the experiments that run a ring or keep depths and piles: each
    inner ring's windings, and the binary width of the deepest depth, the largest pile kept on a place, and the counts kept."""
    picks = {"two_rings", "carry", "deposit", "in_step", "listen"}
    for derive in experiments():
        NETS.clear()
        words = derive().split(" ")
        if words[0] not in picks:
            continue
        n = NETS[-1]
        depths = [d for c in n.contacts for d in c.depth.values()]
        piles = list(n.rest.values()) + list(n.stray.values()) + [k for c in n.contacts for k in c.wait.values()]
        kept = sum(piles)
        print(f"carriers {' '.join(words[:3])[:48]} windings={windings(n) or '-'} deepest_width={max(depths, default=0).bit_length()} "
              f"pile_width={max(piles, default=0).bit_length()} kept_width={kept.bit_length()}")


def width():
    """For each experiment, the piles taken under the region schedule, the segments they made, the widest segment, and the rings
    the segments came to, summed: how much of the step the media can take at once."""
    global SCHEDULE
    SCHEDULE = "regions"
    for derive in experiments():
        SEGMENTS.clear()
        words = derive().split(" ")
        if SEGMENTS:
            piles, rings = sum(p for p, _ in SEGMENTS), sum(r for _, r in SEGMENTS)
            print(f"width {' '.join(words[:3])[:48]} piles={piles} segments={len(SEGMENTS)} widest={max(p for p, _ in SEGMENTS)} "
                  f"rings={rings}")


def scale():
    """How wide the step gets as the boundary widens: a bar crossing w receptors and a grating moving over them, heard under the
    region schedule with neighbours reached, then written with nothing picked. Reported: the piles, the segments, their mean width
    (whole piles a segment) and the widest. The cores pay from tens of piles a segment; the card from thousands."""
    global SCHEDULE
    SCHEDULE = "regions"
    for w in (8, 16, 32):
        bar = ["".join("#" if j == t else "." for j in range(w)) for t in range(w)]
        grating = ["".join("#" if (j + t) % 4 < 2 else "." for j in range(w)) for t in range(8)]
        for name, frames, laps in (("bar", bar, 2), ("grating", grating, 4)):
            SEGMENTS.clear()
            wide(name, frames, laps, "near", "superposed")
            piles = sum(p for p, _ in SEGMENTS)
            print(f"scale {name} receptors={w} laps={laps} piles={piles} segments={len(SEGMENTS)} mean={piles // len(SEGMENTS)} "
                  f"widest={max(p for p, _ in SEGMENTS)}")


if __name__ == "__main__":
    if sys.argv[1:] == ["regions"]:
        SCHEDULE = "regions"
        print("\n".join(outcomes()))
    elif sys.argv[1:] == ["width"]:
        width()
    elif sys.argv[1:] == ["wide"]:
        wides()
    elif sys.argv[1:] == ["scale"]:
        scale()
    elif sys.argv[1:] == ["return"]:
        returns()
        moves()
    elif sys.argv[1:] == ["kept"]:
        kept()
    elif sys.argv[1:] == ["places"]:
        places()
    elif sys.argv[1:] == ["pieces"]:
        pieces()
    elif sys.argv[1:] == ["carriers"]:
        carriers()
    elif sys.argv[1:] == ["rules"]:
        for rule in ("steady", "merged", "runs", "first", "table", "places", "heard", "several"):
            print(f"# rule {rule}")
            print("\n".join(outcomes(rule)))
    else:
        print("\n".join(outcomes()))
