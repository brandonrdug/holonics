#!/usr/bin/env python3
"""The medium's reference arithmetic: the lines `build/simplex` must print, derived from Python's integers (docs/THE_LAW.md).

This is not the library. It states the one step the slow, obvious way, as src/simplex/simplex.h describes it: the complex of
contexts (the ground, a port a symbol, a vertex a face), the counts of counts that return along the active vertices, the wave that
passes from the deepest active vertex to the ground to every port, one context divided a symbol heard, mouths that fire on a
coincidence, one a moment by a division of her one carried remainder, and fusion that folds whole futures. Every quantity is a whole number.
"""

PLACES = 64             # a span's binary places on the processor
WAVE = 1 << (PLACES // 2)
K = 1 << (PLACES // 4)  # a tube's evidence comes in parts of K of the world's symbol's flow
GROUND, PORT, FACE = 0, 1, 2


class Stretch:
    """The last `span` symbols the medium heard, a junction of its own met after the contexts and before the ground: it deals its
    ports' counts among them as a vertex deals its edges, and its tube learns how much of the wave to hold."""

    def __init__(self, span):
        self.span, self.ring, self.count, self.tube, self.held, self.y = span, [], {}, [0, 0], 0, 0

    def push(self, y):
        if len(self.ring) == self.span:
            old = self.ring.pop(0)
            self.count[old] -= 1
            if not self.count[old]:
                del self.count[old]
        self.ring.append(y)
        self.count[y] = self.count.get(y, 0) + 1

    def deal(self, wave, flow):
        """What it holds of the wave, its shares added to the flow."""
        self.held = 0
        if not self.ring or not wave:
            return 0
        once = sum(1 for c in self.count.values() if c == 1)
        twice = sum(1 for c in self.count.values() if c == 2)
        den, disc = once + 2 * twice, once
        if not den:
            den, disc = 1, 0
        n = len(self.ring)
        total = n * den - disc * len(self.count)
        if not total:
            return 0
        whole, shift = n * den, 0
        while (whole >> shift) >> (PLACES // 2):
            shift += 1
        first = K * (total >> shift) // (whole >> shift)
        hc, ht, hs = self.tube[0] + first, self.tube[0] + self.tube[1] + K, 0
        while (ht >> hs) >> (PLACES // 2):
            hs += 1
        self.held = wave * (hc >> hs) // (ht >> hs)
        shift = 0
        while (total >> shift) >> (PLACES // 2):
            shift += 1
        run, dealt = 0, 0
        for p in sorted(self.count):
            run += self.count[p] * den - disc
            upto = self.held * (run >> shift) // (total >> shift)
            self.share[p] = upto - dealt
            flow[p] += upto - dealt
            dealt = upto
        return self.held


class Lent:
    """What the level above lends of the next symbol for one moment: masses on a few ports, dealt by the floors of their running sum
    and met before the contexts; its tube, by the places of the mass lent, learns how much of the wave to hold."""

    def __init__(self):
        self.mass, self.tube, self.held, self.share = {}, {}, 0, {}

    def deal(self, wave, flow):
        self.held, self.share = 0, {}
        t = sum(self.mass.values())
        if not t or not wave:
            return 0
        tube = self.tube.setdefault(t.bit_length(), [0, 0])
        whole, ws, shift = t + len(self.mass), 0, 0
        while (whole >> ws) >> (PLACES // 2):
            ws += 1
        first = K * (t >> ws) // (whole >> ws)              # its masses over them and the ports it names, as Witten and Bell
        hc, ht, hs = tube[0] + first, tube[0] + tube[1] + K, 0
        while (ht >> hs) >> (PLACES // 2):
            hs += 1
        self.held = wave * (hc >> hs) // (ht >> hs)
        while (t >> shift) >> (PLACES // 2):
            shift += 1
        run, dealt = 0, 0
        for p in sorted(self.mass):
            run += self.mass[p]
            upto = self.held * (run >> shift) // (t >> shift)
            self.share[p] = upto - dealt
            flow[p] += upto - dealt
            dealt = upto
        return self.held


class Medium:
    def __init__(self):
        self.kind, self.depth, self.merged, self.n, self.last, self.edges, self.faces_of = [], [], [], [], [], [], []
        self.faces = []                     # [u0, u1, target]
        self.tally = []                     # per depth: [edges holding one count, edges holding two]
        self.port_sym, self.port_v = [], []
        self.remainder, self.places = WAVE, []  # her one carried remainder, a whole number from one pulse up, and the half spans below
        self.flow_now = []
        self.heard_flow = self.most_flow = 0  # the world's symbol's flow as it came, and the flow of what she would have said
        self.act, self.prev = [], []
        self.chain, self.chain_in = [], []
        self.tube = {}                      # (places of a junction's counts, its successors) -> [carried, missed]
        self.stretch = []                   # stretches of what she last heard, shortest first
        self.lent = []                      # what the level above lends, met before the contexts in this order
        self.steps = self.heard = self.hits = self.births = self.quotients = self.captured = 0
        self.spent = []                     # the counts writing spent, (vertex, edge), to be given back when she hears
        self.ground = self.new_vertex(GROUND, 0)

    def new_vertex(self, kind, depth):
        v = len(self.kind)
        self.kind.append(kind), self.depth.append(depth), self.merged.append(v), self.n.append(0)
        self.last.append(v if kind == PORT else None), self.edges.append([]), self.faces_of.append([])
        while len(self.tally) <= depth:
            self.tally.append([0, 0])
        return v

    def canon(self, v):
        while self.merged[v] != v:
            v = self.merged[v]
        return v

    def ensure_port(self, sym):
        if sym in self.port_sym:
            return self.port_sym.index(sym)
        self.port_sym.append(sym), self.port_v.append(self.new_vertex(PORT, 1))
        return len(self.port_sym) - 1

    def edge(self, v, dst):
        for e in self.edges[v]:
            if e[0] == dst:
                return e
        return None

    def tally_count(self, depth, c, sign):
        if c == 1 or c == 2:
            self.tally[depth][c - 1] += sign

    def count_up(self, v, e):
        self.tally_count(self.depth[v], e[1], -1)
        e[1] += 1
        self.tally_count(self.depth[v], e[1], 1)
        self.n[v] += 1

    def spend(self, y):
        """Writing spends what she heard: each context the wave came through, the ground aside, gives up one of its counts for port
        y, never its last, so a path she has written wears as she writes it again."""
        for v in self.chain:
            e = self.edge(v, y) if v != self.ground else None
            if e is not None and e[1] > 1:
                self.tally_count(self.depth[v], e[1], -1)
                e[1] -= 1
                self.tally_count(self.depth[v], e[1], 1)
                self.n[v] -= 1
                self.spent.append((v, e))

    def restore(self):
        """What writing spent, given back when she hears again."""
        for v, e in reversed(self.spent):
            self.count_up(v, e)
        self.spent = []

    def face_find(self, cu0, cu1):
        for f in self.faces_of[cu0]:                    # newest first
            if self.canon(self.faces[f][1]) == cu1:
                return f
        return None

    def face_dual(self, u0, u1):
        cu0, cu1 = self.canon(u0), self.canon(u1)
        f = self.face_find(cu0, cu1)
        if f is not None:
            return self.canon(self.faces[f][2])
        vd = self.new_vertex(FACE, max(self.depth[cu0], self.depth[cu1]) + 1)
        self.last[vd] = self.last[cu1]
        self.faces.append([cu0, cu1, vd])
        self.faces_of[cu0].insert(0, len(self.faces) - 1)
        self.births += 1
        return vd

    def propagate(self):
        changed = True
        while changed:
            changed = False
            for p in self.prev:
                cu0 = self.canon(p)
                for f in self.faces_of[cu0]:
                    cu1 = self.canon(self.faces[f][1])
                    if cu1 not in self.act:
                        continue
                    cd = self.canon(self.faces[f][2])
                    if cd not in self.act:
                        self.act.append(cd)
                        changed = True

    def tube_at(self, v):
        """The tube of v's class: the places of its depth, of its counts and of its top successor's count, and its successors."""
        top = max((c for dst, c in self.edges[v]), default=0)
        key = (self.depth[v].bit_length(), self.n[v].bit_length(), top.bit_length(), len(self.edges[v]))
        return self.tube.setdefault(key, [0, 0])

    def junction(self, v, wave, flow, only=None):
        carried, missed = self.tube_at(v)
        once, twice = self.tally[self.depth[v]]
        den, disc = once + 2 * twice, once
        if not den:
            den, disc = 1, 0
        total = sum(c * den - disc for dst, c in self.edges[v] if c)
        if not total:
            return 0
        whole = self.n[v] * den
        shift = 0
        while (whole >> shift) >> (PLACES // 2):
            shift += 1
        first = K * (total >> shift) // (whole >> shift)   # Kneser-Ney's hold, (n - D T) / n, as the tube's first K
        hc, ht = carried + first, carried + missed + K
        hs = 0
        while (ht >> hs) >> (PLACES // 2):
            hs += 1
        held = wave * (hc >> hs) // (ht >> hs)
        shift = 0
        while (total >> shift) >> (PLACES // 2):
            shift += 1
        run, dealt = 0, 0                                  # dealt by the floors of the running sum: the shares tile what it holds
        for dst, c in self.edges[v]:
            if not c:
                continue
            run += c * den - disc
            upto = held * (run >> shift) // (total >> shift)
            if only is None:
                flow[dst] += upto - dealt
            elif dst == only:
                return upto - dealt
            dealt = upto
        return 0 if only is not None else dealt

    def flow(self):
        self.chain = sorted(self.act, key=lambda v: (-self.depth[v], v)) + [self.ground]
        np = len(self.port_sym)
        flow = [0] * np
        self.chain_in = []
        if not np:
            return flow
        wave = WAVE
        for v in self.chain:
            if v == self.chain[0]:
                for le in self.lent:
                    wave -= le.deal(wave, flow)
            if v == self.ground:
                for st in self.stretch:
                    st.share = {}
                    wave -= st.deal(wave, flow)
            self.chain_in.append(wave)
            if self.n[v] and wave:
                wave -= self.junction(v, wave, flow)
        base, rest = wave // np, wave % np
        return [flow[p] + base + (1 if p < rest else 0) for p in range(np)]

    def top(self, v):
        """The port v's most counts go to, the first edge made where several do."""
        best = None
        for i, (dst, c) in enumerate(self.edges[v]):
            if best is None or c > self.edges[v][best][1]:
                best = i
        return self.edges[v][best][0]

    def tubes_return(self, y, fy):
        """The world's symbol's flow goes back along the junctions it came through: each class is credited with what its junction
        gave the symbol and debited with what reached it and was given further on, in parts of K of the whole."""
        if not fy:
            return
        a = [self.junction(v, w, None, y) if self.n[v] and w else 0 for v, w in zip(self.chain, self.chain_in)]
        before = 0
        for i, v in enumerate(self.chain):
            if not i:
                for le in self.lent:
                    if le.held:
                        a_l = le.share.get(y, 0)
                        le.tube[sum(le.mass.values()).bit_length()][0] += a_l * K // fy
                        le.tube[sum(le.mass.values()).bit_length()][1] += (fy - before - a_l) * K // fy
                        before += a_l
            if v == self.ground:
                for st in self.stretch:
                    if st.held:
                        a_s = st.share.get(y, 0)
                        st.tube[0] += a_s * K // fy
                        st.tube[1] += (fy - before - a_s) * K // fy
                        before += a_s
            if not self.n[v] or not self.chain_in[i]:
                continue
            t = self.tube_at(v)
            t[0] += a[i] * K // fy
            t[1] += (fy - before - a[i]) * K // fy
            before += a[i]

    def counts_return(self, y):
        for v in self.chain:
            e = self.edge(v, y)
            fresh = e is None
            if fresh:
                e = [y, 0]
                self.edges[v].append(e)
            self.count_up(v, e)
            if not fresh:
                return

    def divide(self, y):
        u1 = None
        for v in self.act:
            if self.kind[v] == PORT:
                u1 = v
        if u1 is None or not self.prev:
            return
        best = None
        for cu in self.prev:
            if self.face_find(cu, u1) is not None:
                continue
            if best is None or (self.depth[cu], cu) < (self.depth[best], best):
                best = cu
        if best is None:
            return
        vd = self.face_dual(best, u1)
        e = [y, 0]
        self.edges[vd].append(e)
        self.count_up(vd, e)

    @staticmethod
    def circle(run, total, shift):
        """Where a running sum of the drives falls on the circle of W places: the arcs tile it exactly."""
        a, b = run >> shift, total >> shift
        return WAVE if a == b else a * WAVE // b

    def take(self, drive, y):
        """Hearing: the symbol at port y pushed into the carried remainder, the mouth's division crossed the other way."""
        total, shift, half = sum(drive), 0, PLACES // 2
        if not total:
            return
        while total >> shift > WAVE:
            shift += 1
        lo = self.circle(sum(drive[:y]), total, shift)
        arc = self.circle(sum(drive[:y + 1]), total, shift) - lo
        if not arc:
            return
        if self.remainder >> half >= arc:
            self.places.append(self.remainder & (WAVE - 1))
            self.remainder >>= half
        self.remainder = (self.remainder // arc) * WAVE + lo + self.remainder % arc

    def pick(self, drive):
        """Writing: the drives tile a circle of W as arcs; the remainder is divided by W, the arc that holds what is left over
        fires, and quotient and remainder are both kept. Below one pulse with nothing beneath, the most driven port fires."""
        total, shift, half = sum(drive), 0, PLACES // 2
        if not total:
            return 0
        if not self.remainder >> half and not self.places:
            return max(range(len(drive)), key=lambda p: (drive[p], -p))
        while total >> shift > WAVE:
            shift += 1
        r, run, lo = self.remainder & (WAVE - 1), 0, 0
        for p, d in enumerate(drive):
            run += d
            hi = self.circle(run, total, shift)
            if r < hi:
                self.remainder = (hi - lo) * (self.remainder >> half) + (r - lo)
                while not self.remainder >> half and self.places:
                    self.remainder = self.remainder << half | self.places.pop()
                return p
            lo = hi

    def step(self, sym=None):
        if sym is not None and self.spent:
            self.restore()
        flow = self.flow()
        self.flow_now = flow
        named = [self.top(v) for v in self.chain if self.n[v]]    # what each active context would say, and the ground
        best = max(named, key=lambda p: (flow[p], -p)) if flow and named else None
        self.most_flow = flow[best] if best is not None else 0
        if sym is not None:
            np = len(self.port_sym)
            y = self.ensure_port(sym)
            if len(self.port_sym) > np:
                flow.append(0)
            self.take(flow, y)
            said = self.port_sym[best] if best is not None else None
            if self.steps:
                self.heard += 1
                self.hits += best == y
                self.captured += flow[y]
            self.heard_flow = flow[y]
            self.tubes_return(y, flow[y])
            self.counts_return(y)
            self.divide(y)
            for st in self.stretch:
                st.push(y)
        else:
            if not self.port_sym:
                return None
            y = self.pick([(f >> (PLACES // 4)) ** 2 for f in flow])
            said = self.port_sym[y]
            self.spend(y)
        self.moved(y)
        return said

    def moved(self, y):
        """One hop on: what is active becomes what was, port y fires the faces, and what was lent for the moment is spent."""
        for le in self.lent:
            le.mass = {}
        self.prev = list(self.act)
        self.act = [self.canon(self.port_v[y])]
        self.propagate()
        self.steps += 1

    def lend(self, j, mass):
        """Lent junction j for the next moment only: a mass on each of a few ports."""
        while len(self.lent) <= j:
            self.lent.append(Lent())
        self.lent[j].mass = {p: c for p, c in mass.items() if c}

    def follow(self, sym):
        """The boundary set by another part of her: the symbol moves the medium on as a heard one would, and nothing learns."""
        self.moved(self.ensure_port(sym))

    def reset_wave(self):
        self.act, self.prev = [], []
        for st in self.stretch:
            st.ring, st.count = [], {}

    # Fusion.

    def agree(self, u, v, evidenced):
        su, sv, d, stat = self.n[u], self.n[v], 0, 0
        for dst, ca in self.edges[u]:
            eb = self.edge(v, dst)
            cb = eb[1] if eb else 0
            d += 1
            stat += (ca * sv - cb * su) ** 2 // (ca + cb)
        for dst, cv in self.edges[v]:
            if self.edge(u, dst):
                continue
            d += 1
            stat += (cv * su) ** 2 // cv
        places = (su + sv).bit_length()
        cost = (d - 1) * places
        if evidenced and (su <= cost or sv <= cost):
            return False
        return stat <= su * sv * (d - 1) * places

    def extension(self, u, z):
        f = self.face_find(u, z)
        return None if f is None else self.canon(self.faces[f][2])

    def compatible(self, u, v, evidenced, seen):
        if u == v or u in seen:
            return True
        if not self.agree(u, v, evidenced):
            return False
        seen.add(u)
        for f in self.faces_of[u]:
            z, tu = self.canon(self.faces[f][1]), self.canon(self.faces[f][2])
            tv = self.extension(v, z)
            if tv is not None and tu != tv and not self.compatible(tu, tv, False, seen):
                return False
        return True

    def glue(self, u, v):
        for w in (u, v):
            for dst, c in self.edges[w]:
                self.tally_count(self.depth[w], c, -1)
        for dst, c in self.edges[v]:
            e = self.edge(u, dst)
            if e is None:
                e = [dst, 0]
                self.edges[u].append(e)
            e[1] += c
        self.n[u] += self.n[v]
        self.n[v] = 0
        for dst, c in self.edges[u]:
            self.tally_count(self.depth[u], c, 1)
        self.merged[v] = u
        for f in self.faces_of[v]:
            self.faces[f][0] = u
        self.faces_of[u] = list(reversed(self.faces_of[v])) + self.faces_of[u]
        self.faces_of[v] = []
        self.quotients += 1

    def fold(self, u, v):
        u, v = self.canon(u), self.canon(v)
        if u == v:
            return 0
        pairs = []
        for f in self.faces_of[v]:
            z, tv = self.canon(self.faces[f][1]), self.canon(self.faces[f][2])
            tu = self.extension(u, z)
            if tu is not None and tu != tv:
                pairs.append((tu, tv))
        self.glue(u, v)
        return 1 + sum(self.fold(a, b) for a, b in pairs)

    def dominant(self, v):
        best, bc = None, 0
        for dst, c in self.edges[v]:
            if c > bc or (c == bc and (best is None or dst < best)):
                best, bc = dst, c
        return best

    def quotient(self):
        cands = []
        for v in range(len(self.kind)):
            if self.kind[v] == FACE and self.merged[v] == v and self.n[v] > len(self.edges[v]):
                cands.append((self.last[v], self.dominant(v), -self.n[v], v))
        cands.sort()
        glued, leads, key = 0, [], None
        for last, top, _, v in cands:
            if (last, top) != key:
                key, leads = (last, top), []
            if self.merged[v] != v:
                continue
            for lead in leads:
                if self.canon(lead) == lead and self.compatible(lead, v, True, set()):
                    glued += self.fold(lead, v)
                    break
            else:
                leads.append(v)
        if glued:
            self.act = list(dict.fromkeys(self.canon(v) for v in self.act))
            self.prev = list(dict.fromkeys(self.canon(v) for v in self.prev))
        return glued


def hear(m, text):
    m.reset_wave()
    for ch in text:
        m.step(ch)


def xor_2hop():
    m = Medium()
    pats = ["the", "sae", "sho", "tao"]
    for _ in range(12):
        for p in pats:
            hear(m, p)
    hits = 0
    for p in pats:
        hear(m, p[:2])
        hits += m.step() == p[2]
    print(f"xor_2hop hits={hits}/4 faces={len(m.faces)} births={m.births}")


def compound_3hop():
    m = Medium()
    pats = ["abcx", "abdy", "bbcy", "bbdx"]
    for _ in range(16):
        for p in pats:
            hear(m, p)
    hits = 0
    for p in pats:
        hear(m, p[:3])
        hits += m.step() == p[3]
    compound = sum(1 for u0, u1, _ in m.faces if m.kind[u0] == FACE or m.kind[u1] == FACE)
    print(f"compound_3hop hits={hits}/4 faces={len(m.faces)} compound_faces={compound}")


def quotient_rg():
    m = Medium()
    for _ in range(10):
        for p in ["the", "whe", "sto", "tha", "wha", "stu"]:
            hear(m, p)
    live = lambda: sum(1 for v in range(len(m.kind)) if m.kind[v] == FACE and m.merged[v] == v)
    before = live()
    merged = m.quotient()
    after = live()
    pt, ph, pw, ps = (m.port_v[m.ensure_port(c)] for c in "thws")
    v_th = v_wh = v_st = None
    for u0, u1, target in m.faces:
        if (u0, u1) == (pt, ph):
            v_th = m.canon(target)
        if (u0, u1) == (pw, ph):
            v_wh = m.canon(target)
        if (u0, u1) == (ps, pt):
            v_st = m.canon(target)
    for _ in range(8):
        hear(m, "then")
    hear(m, "whe")
    zs = m.step()
    th_eq_wh = int(v_th is not None and v_th == v_wh)
    sep_st = int(v_th is not None and v_st is not None and v_th != v_st)
    ok = int(th_eq_wh and sep_st and zs == "n")
    print(f"quotient_rg before={before} merged={merged} after={after} th_eq_wh={th_eq_wh} sep_st={sep_st} zero_shot_whe='{zs}' ok={ok}")


def copy_stream():
    m = Medium()
    text = "copy this string whole, please."
    for _ in range(12):
        hear(m, text)
    hear(m, text[0])
    wrote = text[0] + "".join(m.step() for _ in range(len(text) - 1))
    print(f"copy_stream exact={int(wrote == text)} wrote='{wrote}' faces={len(m.faces)}")


def tubes():
    m = Medium()
    for _ in range(6):
        hear(m, "the cat sat on the mat, the rat sat on the hat. ")
    used = [t for t in m.tube.values() if t[0] or t[1]]
    print(f"tubes heard={m.heard} hits={m.hits} captured={m.captured // WAVE}+{m.captured % WAVE}/W classes={len(used)} "
          f"carried={sum(t[0] for t in used)} missed={sum(t[1] for t in used)}")


def mouth():
    PORTS, HEARD = 5, 4096
    m = Medium()
    for p in range(PORTS):
        m.ensure_port(p)

    def drives(t):
        k = (1 + t % 7) * (WAVE >> 3 if t % 4 == 3 else 1)
        return [(1 + (t * (2 * p + 3) + 5 * p) % 61) ** 2 * k if (t + 2 * p) % 7 else 0 for p in range(PORTS)]

    began, heard, exact = m.remainder, [], True
    for t in range(HEARD):
        d, y = drives(t), (t * 7 + 3) % PORTS
        while not d[y]:
            y = (y + 1) % PORTS
        heard.append(y)
        m.take(d, y)
    places = len(m.places)
    for t in reversed(range(HEARD)):
        exact &= m.pick(drives(t)) == heard[t]
    exact &= m.remainder == began and not m.places
    edge, at_edge = 10 * (WAVE - 1), [10, WAVE - 10, 0, 0, 0]
    m.remainder = edge
    m.take(at_edge, 0), m.take(at_edge, 1)
    first, second = m.pick(at_edge), m.pick(at_edge)
    print(f"mouth heard={HEARD} places={places} exact={int(exact)} edge={int(first == 1 and second == 0 and m.remainder == edge and not m.places)}")


if __name__ == "__main__":
    xor_2hop()
    compound_3hop()
    quotient_rg()
    copy_stream()
    tubes()
    mouth()
