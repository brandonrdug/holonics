#!/usr/bin/env python3
"""The law's reference arithmetic: the outcomes of the five experiments, derived before anything is built (docs/THE_LAW.md).

This is not her implementation. It is the six lines written the slow, obvious way, so that an implementation in C can be held to the
same counts. It uses whole numbers only: no float, no random draw, no hash, and no minus sign in the state. A distance is counted
forward round a ring.

  python3 law/derive.py            the outcomes under the law, one line each (law/OUTCOMES.txt is this output)
  python3 law/derive.py rules      the same experiments under the two rules that were set aside, beside the law

The three rules for lines 5 and 6:
  steady  the law: the same distance ahead of the brush as last time is agreement; a contact left with no place reaches
  first   the first wording: agreement only where the counts and the brush arrive together; every miss reaches
  table   the classical count table: the place where the brush came is deeper by one every time; nothing is let go
"""
import itertools
import sys
from collections import defaultdict, deque

WORLD = "world"      # the boundary ring: its brush is the world's


class Contact:
    """Leaves one place; reaches places, each with a depth; deals a pile one count at a time, in order, depth-many to a place a round."""

    def __init__(self, name, reach):
        self.name = name
        self.depth = dict(reach)
        self.order = [p for p, _ in reach]
        self.i = 0
        self.left = reach[0][1] if reach else 0
        self.wait = defaultdict(int)     # its counts waiting on each place
        self.gap = {}                    # the distance ahead at which its counts last landed on each place

    def deal(self, k):
        landed = defaultdict(int)
        for _ in range(k):
            if not self.order:
                break
            p = self.order[self.i]
            self.wait[p] += 1
            landed[p] += 1
            self.left -= 1
            if self.left == 0:
                self.i = (self.i + 1) % len(self.order)
                self.left = self.depth[self.order[self.i]]
        return landed

    def let_go(self, p):
        j = self.order.index(p)
        self.order.pop(j)
        del self.depth[p]
        self.gap.pop(p, None)
        if not self.order:
            self.i, self.left = 0, 0
        elif j < self.i:
            self.i -= 1
        elif j == self.i:
            self.i %= len(self.order)
            self.left = self.depth[self.order[self.i]]

    def take(self, p):
        self.depth[p] = 1
        self.order.append(p)
        if len(self.order) == 1:
            self.i, self.left = 0, 1


class Net:
    def __init__(self, rule="steady", learn=True):
        self.rule, self.learn = rule, learn
        self.d, self.brush, self.out = {}, {}, {}
        self.rest = defaultdict(int)          # counts lying on a place that belong to no contact's wait
        self.contacts = []
        self.queue = deque()                  # piles in flight, taken in the order they left
        self.pending = []                     # landings on the boundary, judged when the world's brush next comes
        self.arrivals = defaultdict(int)
        self.passed = defaultdict(int)        # counts that left by each place's contact
        self.changed = defaultdict(int)       # depth changes, by contact

    def ring(self, name, d, brush=0):
        self.d[name], self.brush[name] = d, brush

    def contact(self, src, reach, name=None):
        c = Contact(name or str(src), list(reach))
        self.contacts.append(c)
        if src is not None:
            self.out[src] = c
        return c

    def judge(self, c, landed, x):
        """Lines 5 and 6 for the one contact c, whose counts landed on `landed` when the brush of x's ring came to x."""
        if not self.learn:
            return
        if self.rule == "table":
            self.changed[c.name] += 1
            if x in c.depth:
                c.depth[x] += 1
            else:
                c.take(x)
            return
        hit = False
        for p in list(landed):
            if p[0] != x[0] or p not in c.depth:
                continue
            self.changed[c.name] += 1
            if self.rule == "steady" and x[0] != WORLD:
                g = (p[1] - x[1]) % self.d[x[0]]          # how far ahead of the arriving brush the counts landed
                if c.gap.get(p) == g:
                    c.depth[p] += 1
                elif p in c.gap:
                    c.depth[p] -= 1
                    if c.depth[p] == 0:
                        c.let_go(p)
                        continue
                c.gap[p] = g
            elif p == x:                                   # at the boundary, and under the first wording: together or not
                c.depth[p] += 1
                hit = True
            else:
                c.depth[p] -= 1
                if c.depth[p] == 0:
                    c.let_go(p)
        if self.rule == "steady":
            if not c.order:                                # line 6: a contact left holding no place reaches where the brush came
                c.take(x)
                if x[0] != WORLD:
                    c.gap[x] = 0
                self.changed[c.name] += 1
        elif not hit and x not in c.depth:
            c.take(x)
            self.changed[c.name] += 1

    def meet(self, x):
        """Lines 3 and 4 at place x: everything lying there has met the brush and goes on together, or stays on a rest."""
        m = self.rest.pop(x, 0)
        for c in self.contacts:
            if c.wait.get(x):
                m += c.wait[x]
                c.wait[x] = 0
        if m:
            if x in self.out:
                self.queue.append((self.out[x], m))
                self.passed[x] += m
            else:
                self.rest[x] += m
        return m

    def tick(self, r):
        """An experimenter's device: the brush of r moves one place on with no pile behind it, as a steady stream from elsewhere would move it."""
        self.brush[r] = (self.brush[r] + 1) % self.d[r]
        self.arrivals[r] += 1
        self.meet((r, self.brush[r]))
        self.run()

    def run(self):
        while self.queue:
            c, k = self.queue.popleft()
            landed = c.deal(k)                             # line 1
            for r in sorted({p[0] for p in landed}):
                if r == WORLD:
                    self.pending.append((c, landed))
                    continue
                self.brush[r] = (self.brush[r] + 1) % self.d[r]      # line 2
                self.arrivals[r] += 1
                x = (r, self.brush[r])
                self.judge(c, landed, x)                   # lines 5 and 6
                self.meet(x)                               # lines 3 and 4

    def send(self, c, k=1):
        self.queue.append((c, k))
        self.run()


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


def address(text, rule="steady", d=35, back=False, twice=False, then=""):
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
        x = (WORLD, ord(ch))
        for c, landed in n.pending:
            n.judge(c, landed, x)
        n.pending = []
        clear()                                            # counts that guessed another symbol are cleared in this experiment
        n.send(drive)
        p = ("C", n.brush["C"])
        k = n.rest.pop(p, 0)
        if p not in n.out:
            n.contact(p, [])
        c = n.out[p]
        landed = c.deal(k)
        n.pending.append((c, landed))
        if not landed:
            n.rest[p] += k

    for part in ([text, text] if twice else [text]) + ([then] if then else []):
        n.brush["C"] = 0
        n.pending = []
        for ch in "^" + part:                              # "^" is the start mark
            hear(ch)
    n.learn = False
    out = []
    L = len(then or text)
    n.brush["C"] = (L + 1) % d if back else 0
    for _ in range(L):
        step = d - 1 if back else 1                        # crossing the clock the other way
        p = ("C", (n.brush["C"] + step) % d)
        n.brush["C"] = p[1]
        c = n.out.get(p)
        landed = c.deal(1) if c else {}
        out.append("".join(chr(q[1]) for q in landed) if landed else "_")
        clear()
    return "".join(out)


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


TEXT = "copy this string whole, please."
OTHER = "A SECOND STRING, AS LONG AS IT."


def outcomes(rule="steady"):
    lines = [two_rings(a, b, rule) for a, b in [(6, 7), (13, 7), (9, 5), (5, 5), (5, 7), (4, 6), (7, 5)]]
    if rule == "steady":
        lines += [carry(N) for N in (7, 10, 99, 100, 347, 999)]
        lines += [deposit(K) for K in (10, 100, 1000)]
    lines += [f"address whole={address(TEXT, rule)!r}",
              f"address reversed={address(TEXT, rule, back=True)!r}",
              f"address forty_on_35={address('0123456789' * 4, rule)!r}",
              f"address once_then_another={address(TEXT, rule, then=OTHER)!r}",
              f"address twice_then_another={address(TEXT, rule, twice=True, then=OTHER)!r}"]
    lines += [loops(ds, rule) for ds in [(7, 7, 7), (5, 5, 5), (10, 10), (6, 6, 6, 6), (5, 7, 9), (4, 6)]]
    return lines


if __name__ == "__main__":
    if sys.argv[1:] == ["rules"]:
        for rule in ("steady", "first", "table"):
            print(f"# rule {rule}")
            print("\n".join(outcomes(rule)))
    else:
        print("\n".join(outcomes()))
