#!/usr/bin/env python3
"""A table of primitive cells, read from streams by their counts alone.

An exterior instrument beside Athena, not part of her. Every decision below is an integer or a rational comparison;
nothing is drawn, nothing is seeded, and no octet is given a meaning in advance. Text, code and proof are read as
octets; a drawing as the 3 x 3 neighbourhoods of its lit pixels; a voice as the lag at which a frame meets itself.

    python3 research/periodic_table.py OUT --data DATA [--octets N]

DATA is the private data folder (librispeech, python-codes-25k, gsm8k-test, mnist, fsdd); the repository's own guides,
C and Lean are read from the checkout this file sits in. OUT receives report.md and numbers.json.

What is measured, in order:
  1. cells: a pair of adjacent cells founds a cell when its count passes the binary places of the stream and Pearson's
     statistic of its 2 x 2 table passes them too; a cell whose own uses fall to half that price is dissolved back into
     its parts, and may be founded again later (solve et coagula as a running economy, not an archive);
  2. groups: cells whose left and right neighbours share more than half their mass are pooled, greedily, the most
     similar first; the order of the pooling is an ultrametric on the cells;
  3. charge: ordered pairs of octets whose second closes the first, read off a walk that one raises and one lowers;
  4. agreement of the octet groups between streams, and the groups every stream shares;
  5. decipherment: a stream under an unknown substitution is read back against another stream's pairs;
  6. a word read with its interior shuffled ("defaet"): how often first, last and the multiset of the rest decide it;
  7. primitive cycles of each stream's graph of observed pairs, by Moebius inversion of traces (necklace integrality),
     and the necklaces of a ring of 12 places (pitch-class sets) and of prime rings (Fermat);
  8. drawings: the 3 x 3 neighbourhoods that cover the lit pixels, and the Euler number of each digit;
  9. voices: the lag at which each voiced frame best meets itself, by speaker and by word.
"""
import argparse
import collections
import gzip
import json
import wave
from fractions import Fraction as F
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]


# ---------------------------------------------------------------- display (integers only)

def dec(x, places=3):
    """A rational shown to `places` decimals by integer rounding, half away from zero."""
    x = F(x)
    neg = x < 0
    x = -x if neg else x
    scale = 10 ** places
    q = (x.numerator * scale * 2 + x.denominator) // (x.denominator * 2)
    whole, frac = divmod(q, scale)
    s = f"{whole}.{frac:0{places}d}" if places else f"{whole}"
    return ("-" if neg and q else "") + s


def glyph(b):
    return {32: "␠", 10: "⏎", 9: "⇥", 13: "␍"}.get(b, chr(b) if 33 <= b < 127 else f"\\x{b:02x}")


def spell(bs):
    return "".join(glyph(b) for b in bs)


# ---------------------------------------------------------------- streams

def take(files, n):
    out = bytearray()
    for f in files:
        out += Path(f).read_bytes()
        if len(out) >= n:
            break
    return bytes(out[:n])


def streams(data, n):
    s = {}
    s["prose"] = take(sorted(ROOT.glob("docs/*.md")) + sorted(ROOT.glob("research/*.md")) + [ROOT / "README.md"], n)
    lines, total = [], 0
    with open(data / "librispeech/train-clean-100.manifest.jsonl", encoding="utf-8") as f:
        for line in f:
            t = json.loads(line)["transcript"]
            lines.append(t)
            total += len(t) + 1
            if total >= n:
                break
    s["speech"] = ("\n".join(lines) + "\n").encode()[:n]
    code, total = [], 0
    with open(data / "python-codes-25k/python-codes-25k.jsonl", encoding="utf-8") as f:
        for line in f:
            body = "\n".join(x for x in json.loads(line)["output"].split("\n") if not x.startswith("```"))
            code.append(body)
            total += len(body) + 2
            if total >= n:
                break
    s["python"] = ("\n\n".join(code) + "\n").encode()[:n]
    s["c"] = take(sorted(ROOT.glob("src/*/*.c")), n)
    s["lean"] = take(sorted(ROOT.glob("lean/Holonics/**/*.lean")), n)
    math, total = [], 0
    with open(data / "gsm8k-test/test.jsonl", encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            t = r["question"] + "\n" + r["answer"] + "\n\n"
            math.append(t)
            total += len(t.encode())
            if total >= n:
                break
    s["math"] = "".join(math).encode()[:n]
    return s


# ---------------------------------------------------------------- 1. cells

class Cell:
    __slots__ = ("kids", "spell", "depth", "born", "died", "births", "assoc", "found_count")

    def __init__(self, kids, spell_, depth, born, assoc=None, found_count=0):
        self.kids, self.spell, self.depth, self.born = kids, spell_, depth, born
        self.died, self.births, self.assoc, self.found_count = None, 1, assoc, found_count


def expand(seq, cells):
    memo = {}

    def flat(x):
        if cells[x].died is None:
            return [x]
        if x not in memo:
            a, b = cells[x].kids
            memo[x] = flat(a) + flat(b)
        return memo[x]

    out = []
    for x in seq:
        if cells[x].died is None:
            out.append(x)
        else:
            out.extend(flat(x))
    return out


def condense(stream, per_round=64, rounds=400):
    seq = list(stream)
    cells = [Cell(None, bytes([b]), 0, 0) for b in range(256)]
    by_kids = {}
    price = len(seq).bit_length()          # binary places of the stream: what naming one more cell takes
    log = []
    for r in range(1, rounds + 1):
        n = len(seq) - 1
        pairs = collections.Counter(zip(seq, seq[1:]))
        left = collections.Counter(seq[:-1])
        right = collections.Counter(seq[1:])
        cand = []
        for rank, ((a, b), c) in enumerate(pairs.items()):    # a Counter keeps first occurrence: ties in stream order
            if c <= price:
                continue
            la, rb = left[a], right[b]
            d = c * n - la * rb
            if d <= 0:
                continue
            if n * d * d <= price * la * (n - la) * rb * (n - rb):      # Pearson's statistic against the places
                continue
            cand.append((c, rank, a, b))
        cand.sort(key=lambda t: (-t[0], t[1]))
        used, chosen = set(), {}
        for c, _, a, b in cand:
            if a in used or b in used:
                continue
            used.update((a, b))
            key = (a, b)
            assoc = F(c * n, left[a] * right[b])
            if key in by_kids:
                k = by_kids[key]
                if cells[k].died is not None:
                    cells[k].died, cells[k].born = None, r
                    cells[k].births += 1
                cells[k].assoc, cells[k].found_count = assoc, c
            else:
                k = len(cells)
                cells.append(Cell(key, cells[a].spell + cells[b].spell, max(cells[a].depth, cells[b].depth) + 1, r,
                                  assoc, c))
                by_kids[key] = k
            chosen[key] = k
            if len(chosen) >= per_round:
                break
        if not chosen:
            break
        out, i, size = [], 0, len(seq)
        while i < size:
            if i + 1 < size:
                k = chosen.get((seq[i], seq[i + 1]))
                if k is not None:
                    out.append(k)
                    i += 2
                    continue
            out.append(seq[i])
            i += 1
        seq = out
        uses = collections.Counter(seq)
        dead = [x for x in range(256, len(cells))
                if cells[x].died is None and cells[x].born < r and uses[x] * 2 <= price]
        for x in dead:
            cells[x].died = r
        if dead:
            seq = expand(seq, cells)
        log.append((r, len(chosen), len(dead), len(seq)))
    return cells, seq, log, price


# ---------------------------------------------------------------- 2. groups

def profiles(seq, ids):
    want = set(ids)
    lft = {x: collections.Counter() for x in ids}
    rgt = {x: collections.Counter() for x in ids}
    for a, b in zip(seq, seq[1:]):
        if b in want:
            lft[b][a] += 1
        if a in want:
            rgt[a][b] += 1
    return lft, rgt


def shared(p, q):
    """Σ_c min(p(c), q(c)) of two count profiles made to sum to one: the mass they share (one minus total variation)."""
    np_, nq = sum(p.values()), sum(q.values())
    if not np_ or not nq:
        return F(0)
    s = 0
    small, big = (p, q) if len(p) < len(q) else (q, p)
    for c, v in small.items():
        w = big.get(c)
        if w:
            s += min(v * (nq if small is p else np_), w * (np_ if small is p else nq))
    return F(s, np_ * nq)


def pool(ids, lft, rgt):
    """Pool cells while every pair inside a pool shares more than half its neighbours' mass (complete linkage), the most
    similar pools first. The heights at which pools join are an ultrametric on the cells."""
    import heapq
    pair = {}
    for a in range(len(ids)):
        for b in range(a + 1, len(ids)):
            x, y = ids[a], ids[b]
            pair[(x, y)] = pair[(y, x)] = (shared(lft[x], lft[y]) + shared(rgt[x], rgt[y])) / 2
    groups = {i: [x] for i, x in enumerate(ids)}

    def link(i, j):
        return min(pair[(x, y)] for x in groups[i] for y in groups[j])

    heap = [(-pair[(ids[a], ids[b])], a, b) for a in range(len(ids)) for b in range(a + 1, len(ids))]
    heapq.heapify(heap)
    heights, nxt = [], len(ids)
    while heap:
        s, i, j = heapq.heappop(heap)
        if i not in groups or j not in groups:
            continue
        if -s <= F(1, 2):
            break
        k = nxt
        nxt += 1
        groups[k] = groups.pop(i) + groups.pop(j)
        heights.append((-s, len(groups[k])))
        for o in sorted(groups):
            if o != k:
                heapq.heappush(heap, (-link(k, o), min(k, o), max(k, o)))
    return list(groups.values()), heights


def determinacy(prof):
    n = sum(prof.values())
    return F(sum(v * v for v in prof.values()), n * n) if n else F(0)


def describe(members, lft, rgt, mass):
    L = sum((lft[x] for x in members), collections.Counter())
    R = sum((rgt[x] for x in members), collections.Counter())
    dl, dr = determinacy(L), determinacy(R)
    return {"mass": sum(mass[x] for x in members), "left_kinds": len(L), "right_kinds": len(R),
            "left_det": dl, "right_det": dr, "chirality": (dr - dl) / (dr + dl) if dr + dl else F(0)}


# ---------------------------------------------------------------- 3. charge

def charges(stream, cand):
    """Ordered pairs (x, y) where y closes an x left open: of the y's, the share that found one, with the walk's
    deepest level within the binary places of the pair's count (the counters' bound in CONCEPTS), the two counts
    within a factor of two, and an opening lasting on average fewer places than lie between two openings. Of x then y and y then x, the one whose openings last fewer places is kept."""
    pos = {x: [] for x in cand}
    for i, b in enumerate(stream):
        if b in pos:
            pos[b].append(i)
    out = {}
    for x in cand:
        for y in cand:
            nx, ny = len(pos[x]), len(pos[y])
            if x == y or not nx or not ny or 2 * min(nx, ny) < max(nx, ny):
                continue
            ev = sorted([(i, 1) for i in pos[x]] + [(i, -1) for i in pos[y]])
            stack, deep, closed, held = [], 0, 0, 0
            for i, s_ in ev:
                if s_ < 0:
                    if stack:
                        held += i - stack.pop()
                        closed += 1
                else:
                    stack.append(i)
                    deep = max(deep, len(stack))
            if not closed or deep > min(nx, ny).bit_length() or held * nx >= closed * len(stream):
                continue
            key = (min(x, y), max(x, y))
            row = (F(closed, ny) * F(min(nx, ny), max(nx, ny)), F(held, closed), x, y, deep, nx, ny)
            if key not in out or row[1] < out[key][1]:
                out[key] = row
    return sorted(out.values(), key=lambda t: (-t[0], t[2], t[3]))


# ---------------------------------------------------------------- 5. decipherment

def bigrams(stream):
    a = np.frombuffer(stream, dtype=np.uint8).astype(np.int64)
    m = np.zeros((256, 256), dtype=np.int64)
    np.add.at(m, (a[:-1], a[1:]), 1)
    return m


def unigrams(stream):
    return np.bincount(np.frombuffer(stream, dtype=np.uint8), minlength=256).astype(np.int64)


SIGMA = [(167 * x + 89) % 256 for x in range(256)]     # a fixed substitution; 167 is odd, so it is a bijection
SIGMA_INV = [0] * 256
for _x, _y in enumerate(SIGMA):
    SIGMA_INV[_y] = _x


def ilog2(n, frac=16):
    """log2 of a whole number n >= 1 as a whole number of 2^-frac, read by repeated squaring (truncated)."""
    k = n.bit_length() - 1
    P = 64
    x = (n << P) >> k
    r = k << frac
    for i in range(frac):
        x = (x * x) >> P
        if x >= (2 << P):
            x >>= 1
            r |= 1 << (frac - 1 - i)
    return r


_LOGS = {}


def log_table(ref):
    """LR[a, b] = log2 (R(a, b) + 1) - log2 (R(a) + K): a pair's add-one log share under the reference, in 2^-16, with K
    the kinds the reference holds."""
    if ref not in _LOGS:
        R = bigrams(ref)
        rows = R.sum(axis=1)
        kinds = int((unigrams(ref) > 0).sum())
        logs = {}

        def lg(n):
            if n not in logs:
                logs[n] = ilog2(int(n))
            return logs[n]
        LR = np.array([[lg(R[a, b] + 1) - lg(rows[a] + kinds) for b in range(256)] for a in range(256)], dtype=np.int64)
        _LOGS[ref] = LR
    return _LOGS[ref]


def letter_fold(b):
    return b | 32 if 65 <= b <= 90 or 97 <= b <= 122 else b


def decipher(ref, cipher, passes=8):
    """Read a substituted stream back against a reference: start from frequency ranks, then exchange two readings
    whenever the cipher's pairs become likelier under the reference's pair law (integer logs). The judge knows the
    substitution and counts a letter read in the other case as read right."""
    LR, C = log_table(ref), bigrams(cipher)
    ur, uc = unigrams(ref), unigrams(cipher)
    order_r = sorted(range(256), key=lambda s_: (-int(ur[s_]), s_))
    order_c = sorted(range(256), key=lambda s_: (-int(uc[s_]), s_))
    fa = np.zeros(256, dtype=np.int64)
    for a, b in zip(order_c, order_r):
        fa[a] = b
    total = int(uc.sum())

    def accuracy():
        return F(sum(int(uc[x]) for x in range(256)
                     if uc[x] and letter_fold(int(fa[x])) == letter_fold(SIGMA_INV[x])), total)

    def part(r):
        Gr = LR[fa[r]][:, fa]
        Gc = LR[fa][:, fa[r]]
        Grr = LR[np.ix_(fa[r], fa[r])]
        return int((C[r, :] * Gr).sum() + (C[:, r] * Gc).sum() - (C[np.ix_(r, r)] * Grr).sum())

    base = accuracy()
    present = [x for x in order_c if uc[x]]
    for _ in range(passes):
        moved = False
        for x in present:
            for y in range(256):
                if y == x or (not uc[y] and not ur[fa[y]]):     # a reading goes only to a kind the reference holds
                    continue
                r = np.array([x, y])
                before = part(r)
                fa[x], fa[y] = fa[y], fa[x]
                if part(r) > before:
                    moved = True
                else:
                    fa[x], fa[y] = fa[y], fa[x]
        if not moved:
            break
    fs = np.array(fa)
    found = int((C * LR[np.ix_(fs, fs)]).sum())
    truth = np.array(SIGMA_INV, dtype=np.int64)
    for x in range(256):                    # the true reading, each letter in the case the reference holds more of
        t = int(truth[x])
        if 65 <= t <= 90 or 97 <= t <= 122:
            other = t ^ 32
            if ur[other] > ur[t]:
                truth[x] = other
    true_score = int((C * LR[np.ix_(truth, truth)]).sum())
    return base, accuracy(), found < true_score


# ---------------------------------------------------------------- 6. defaet

def words(stream):
    out, cur = [], bytearray()
    for b in stream:
        if 65 <= b <= 90 or 97 <= b <= 122:
            cur.append(b | 32)
        elif cur:
            out.append(bytes(cur))
            cur = bytearray()
    if cur:
        out.append(bytes(cur))
    return out


def defaet(stream):
    toks = [w for w in words(stream) if len(w) >= 4]
    vocab = collections.Counter(toks)
    sig = collections.Counter()
    for w in vocab:
        sig[(w[0], w[-1], bytes(sorted(w[1:-1])))] += 1
    unique = sum(c for w, c in vocab.items() if sig[(w[0], w[-1], bytes(sorted(w[1:-1])))] == 1)
    swap_ok = 0
    for w, c in vocab.items():
        ok = True
        for i in range(1, len(w) - 2):
            v = w[:i] + w[i + 1:i + 2] + w[i:i + 1] + w[i + 2:]
            if v != w and v in vocab:
                ok = False
                break
        swap_ok += c if ok else 0
    n = sum(vocab.values())
    return {"tokens": n, "types": len(vocab), "shuffle_decided": F(unique, n), "swap_decided": F(swap_ok, n)}


# ---------------------------------------------------------------- 7. primitive cycles

def mobius(n):
    m, k, d = 1, n, 2
    while d * d <= k:
        if k % d == 0:
            k //= d
            if k % d == 0:
                return 0
            m = -m
        d += 1
    return -m if k > 1 else m


def primitive_cycles(adj, top):
    """p_n = (1/n) Σ_{d | n} μ(n/d) tr(A^d): the primitive closed walks of n steps up to rotation (NecklaceIntegrality)."""
    traces, P = [], np.eye(adj.shape[0], dtype=object)
    A = adj.astype(object)
    for _ in range(top):
        P = P.dot(A)
        traces.append(int(np.trace(P)))
    out = []
    for n in range(1, top + 1):
        s = sum(mobius(n // d) * traces[d - 1] for d in range(1, n + 1) if n % d == 0)
        assert s % n == 0, (n, s)             # necklace_dvd: n divides the Moebius sum
        out.append(s // n)
    return out


def necklaces(k, n):
    """Brute force: orbits of the rotation on words of n letters over k, split by least period."""
    seen, by_period = set(), collections.Counter()
    for w in range(k ** n):
        if w in seen:
            continue
        digits = [(w // k ** i) % k for i in range(n)]
        orbit = set()
        for r in range(n):
            rot = digits[r:] + digits[:r]
            orbit.add(sum(d * k ** i for i, d in enumerate(rot)))
        seen |= orbit
        by_period[len(orbit)] += 1
    return by_period


# ---------------------------------------------------------------- 8. drawings

def mnist(path, count):
    with gzip.open(path / "train-images-idx3-ubyte.gz") as f:
        _, n, rows, cols = struct_unpack(f.read(16))
        img = np.frombuffer(f.read(count * rows * cols), dtype=np.uint8).reshape(count, rows, cols)
    with gzip.open(path / "train-labels-idx1-ubyte.gz") as f:
        f.read(8)
        lab = np.frombuffer(f.read(count), dtype=np.uint8)
    return (img >= 128).astype(np.int64), lab


def struct_unpack(b):
    import struct
    return struct.unpack(">IIII", b)


def patches(ink):
    """The 9-bit code of the 3 x 3 neighbourhood of every lit pixel."""
    p = np.pad(ink, ((0, 0), (1, 1), (1, 1)))
    code = np.zeros_like(ink)
    bit = 0
    for dy in (-1, 0, 1):
        for dx in (-1, 0, 1):
            code |= p[:, 1 + dy:1 + dy + ink.shape[1], 1 + dx:1 + dx + ink.shape[2]] << bit
            bit += 1
    return code, ink.astype(bool)


def euler8(ink):
    """Euler number of the lit pixels under 8-connection, by Gray's bit quads: (Q1 - Q3 - 2 QD) / 4."""
    p = np.pad(ink, ((0, 0), (1, 1), (1, 1)))
    a, b, c, d = p[:, :-1, :-1], p[:, :-1, 1:], p[:, 1:, :-1], p[:, 1:, 1:]
    s = a + b + c + d
    q1 = (s == 1).sum(axis=(1, 2))
    q3 = (s == 3).sum(axis=(1, 2))
    qd = ((s == 2) & (a == d)).sum(axis=(1, 2))
    num = q1 - q3 - 2 * qd
    assert (num % 4 == 0).all()
    return num // 4


def coverage_types(counts, share):
    tot = sum(counts.values())
    acc = k = 0
    for _, c in sorted(counts.items(), key=lambda t: (-t[1], t[0])):
        acc += c
        k += 1
        if acc * share.denominator >= share.numerator * tot:
            return k
    return k


# ---------------------------------------------------------------- 9. voices

def voices(folder, per_digit):
    rows = []
    for wav in sorted(folder.glob("*.wav")):
        digit, who, idx = wav.stem.split("_")
        if int(idx) >= per_digit:
            continue
        w = wave.open(str(wav))
        x = np.frombuffer(w.readframes(w.getnframes()), dtype="<i2").astype(np.int64)
        rate = w.getframerate()
        lo, hi, size = rate // 400, rate // 50, 256
        frames = [x[i:i + size + hi] for i in range(0, len(x) - size - hi, size // 2)]
        if not frames:
            continue
        energy = [int((fr[:size] * fr[:size]).sum()) for fr in frames]
        median = sorted(energy)[len(energy) // 2]
        for fr, e in zip(frames, energy):
            if e <= median or e == 0:
                continue
            r = [int((fr[:size] * fr[lag:lag + size]).sum()) for lag in range(lo, hi + 1)]
            best = max(range(len(r)), key=lambda i: (r[i], -i))
            if r[best] * 2 > e:                     # the frame meets itself with more than half its energy
                rows.append((who, digit, lo + best, rate, wav.stem))
    return rows


# ---------------------------------------------------------------- the run

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 18)
    ap.add_argument("--images", type=int, default=10000)
    ap.add_argument("--per-digit", type=int, default=10)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    rep, num = [], {}
    S = streams(args.data, args.octets)
    rep.append(f"# A table of primitive cells\n\nStreams of {args.octets} octets each: " +
               ", ".join(f"{k} ({len(v)})" for k, v in S.items()) + ".\n")

    # 1-3: cells, groups, charge, per stream
    level0 = {}
    for name, st in S.items():
        cells, seq, log, price = condense(st)
        alive = [x for x in range(256, len(cells)) if cells[x].died is None]
        uses = collections.Counter(seq)
        founded = len(cells) - 256
        rebirths = sum(c.births - 1 for c in cells[256:])
        dissolved = sum(1 for c in cells[256:] if c.died is not None) + rebirths
        covered = sum(uses[x] * len(cells[x].spell) for x in alive)
        rep.append(f"\n## {name}\n\nPrice {price} places. {len(log)} rounds; {founded} cells founded, "
                   f"{dissolved} dissolutions, {rebirths} refoundings, {len(alive)} alive. The parse has {len(seq)} "
                   f"cells for {len(st)} octets; alive composites cover {dec(F(covered, len(st)))} of the octets.\n")
        depth = collections.Counter(cells[x].depth for x in alive)
        rep.append("Alive composites by depth (period): " +
                   ", ".join(f"{d}: {depth[d]}" for d in sorted(depth)) + ".\n")
        # octet groups from the raw stream
        ub = collections.Counter(st)
        ids0 = [b for b, c in collections.Counter(st).items() if c > price]   # first occurrence breaks ties, not the octet's value
        l0, r0 = profiles(list(st), ids0)
        g0, h0 = pool(ids0, l0, r0)
        g0.sort(key=lambda g: -sum(ub[x] for x in g))
        level0[name] = (g0, ub, price)
        rep.append("\n| Group (octets) | Mass | Left kinds | Right kinds | Left det. | Right det. | Chirality |\n"
                   "| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
        for g in g0:
            d = describe(g, l0, r0, ub)
            mem = "".join(glyph(x) for x in sorted(g, key=lambda x: (-ub[x], x)))
            rep.append(f"| `{mem[:60]}` | {d['mass']} | {d['left_kinds']} | {d['right_kinds']} | "
                       f"{dec(d['left_det'])} | {dec(d['right_det'])} | {dec(d['chirality'])} |")
        # the table: period (depth of composition) against orientation (which side a cell determines)
        lc_all, rc_all = profiles(seq, alive)

        def side(x):
            dl, dr = determinacy(lc_all[x]), determinacy(rc_all[x])
            return 0 if dl >= 2 * dr else 2 if dr >= 2 * dl else 1
        band = lambda d: min(d, 5)
        table = collections.defaultdict(list)
        for x in alive:
            table[(band(cells[x].depth), side(x))].append(x)
        rep.append("\n| Period (depth) | Binds leftward (its left neighbour is the surer) | Two-sided | Binds rightward |\n"
                   "| --- | --- | --- | --- |")
        for d in range(1, 6):
            row = []
            for o in range(3):
                xs = sorted(table[(d, o)], key=lambda x: (-uses[x], x))
                row.append(f"{len(xs)}: " + " · ".join(f"`{spell(cells[x].spell)}`" for x in xs[:5]) if xs else "")
            rep.append(f"| {d if d < 5 else '5+'} | " + " | ".join(row) + " |")
        top = sorted(alive, key=lambda x: (-uses[x], cells[x].born, x))[:240]
        lc, rc = profiles(seq, top)
        fam, _ = pool(top, lc, rc)
        fam = sorted((g for g in fam if len(g) > 1), key=lambda g: -sum(uses[x] for x in g))
        rep.append("\nFamilies among the 240 most used composites (every pair shares more than half its neighbours): " +
                   "; ".join(" · ".join(f"`{spell(cells[x].spell)}`" for x in sorted(g, key=lambda x: (-uses[x], x))[:6])
                             for g in fam[:12]) + ".\n")
        cand = [b for b, c in ub.most_common(64) if c > price]
        ch = charges(st, cand)[:10]
        rep.append("\nCharged pairs, opener then closer (share of closers that found an open opener, times the balance "
                   "of the counts; mean places an opening lasts; deepest level): " +
                   "; ".join(f"`{glyph(x)}…{glyph(y)}` {dec(sc)}, {dec(held, 1)}, {deep}"
                             for sc, held, x, y, deep, _, _ in ch) + ".\n")
        num[name] = {"price": price, "rounds": len(log), "founded": founded, "dissolutions": dissolved,
                     "refoundings": rebirths, "alive": len(alive), "parse": len(seq),
                     "groups0": [[glyph(x) for x in g] for g in g0]}

    # 4: agreement of octet groups between streams
    names = list(S)
    label = {n: {x: i for i, g in enumerate(level0[n][0]) for x in g} for n in names}
    passing = {n: {b_ for b_, c in level0[n][1].items() if c > level0[n][2]} for n in names}
    rep.append("\n## Agreement between streams\n\nFor each two streams, over the octets that pass the price in both: of the "
               "octet pairs pooled together in either stream, the share pooled together in both, and how many octets "
               "that is.\n\n| | " + " | ".join(names) + " |\n| --- |" + " ---: |" * len(names))
    for a_ in names:
        row = []
        for b_ in names:
            common = sorted(passing[a_] & passing[b_])
            both = either = 0
            for i, x in enumerate(common):
                for y in common[i + 1:]:
                    ta, tb = label[a_][x] == label[a_][y], label[b_][x] == label[b_][y]
                    both += ta and tb
                    either += ta or tb
            row.append(f"{dec(F(both, either))} ({len(common)})" if either else "")
        rep.append(f"| {a_} | " + " | ".join(row) + " |")
    mixed = [n for n in names if n != "speech"]
    common = sorted(set.intersection(*[passing[n] for n in mixed]))
    together = collections.defaultdict(set)
    for i, x in enumerate(common):
        for y in common[i + 1:]:
            if 2 * sum(label[n][x] == label[n][y] for n in mixed) > len(mixed):
                together[x].add(y)
                together[y].add(x)
    comp, seen = [], set()
    for x in common:
        if x in seen or not together[x]:
            continue
        stack, part = [x], set()
        while stack:
            z = stack.pop()
            if z in part:
                continue
            part.add(z)
            stack.extend(together[z] - part)
        seen |= part
        comp.append(sorted(part))
    rep.append(f"\nOf the {len(common)} octets that pass the price in all five mixed-case streams (speech is upper case "
               "only), these are pooled together in more than half of the five, joined: " +
               "; ".join(f"`{''.join(glyph(x) for x in c)}`" for c in comp) + ".\n")
    num["shared_groups"] = [[glyph(x) for x in c] for c in comp]

    # 5: decipherment
    rep.append("\n## Decipherment\n\nEach column's stream is put under one fixed substitution of the 256 octets and "
               "read back against the row's stream. Cells give the share of cipher octets read right (a letter in the "
               "other case counts): by frequency rank alone, then after exchanging readings while the cipher's pairs "
               "grow likelier under the row's pair law. A † marks a search that stopped short: the true reading is likelier "
               "under the row's law than the one found, so the failure is the search's, not the evidence's.\n\n"
               "| Reference \\\\ "
               "cipher | " + " | ".join(names) + " |\n| --- |" + " --- |" * len(names))
    num["decipher"] = {}
    for a in names:
        row = []
        for b in names:
            ref = S[a][: len(S[a]) // 2] if a == b else S[a]
            plain = S[b][len(S[b]) // 2:] if a == b else S[b]
            cipher = bytes(SIGMA[x] for x in plain)
            base, after, short = decipher(ref, cipher)
            row.append(f"{dec(base, 2)} → {dec(after, 2)}{' †' if short else ''}")
            num["decipher"][f"{a}>{b}"] = [str(base), str(after), short]
        rep.append(f"| {a} | " + " | ".join(row) + " |")

    # 6: defaet
    rep.append("\n## A word with its interior shuffled\n\n| Stream | Word tokens (4+ letters) | Types | Decided by first, "
               "last and the rest's letters | Every adjacent interior swap detectable |\n| --- | ---: | ---: | ---: | ---: |")
    for n in ("speech", "prose", "math"):
        d = defaet(S[n])
        rep.append(f"| {n} | {d['tokens']} | {d['types']} | {dec(d['shuffle_decided'])} | {dec(d['swap_decided'])} |")
        num[f"defaet_{n}"] = {k: str(v) for k, v in d.items()}

    # 7: primitive cycles
    rep.append("\n## Primitive cycles\n\nFor each stream, the graph whose edges are the octet pairs it holds more than "
               "once; p_n counts its primitive closed walks of n steps up to rotation, by Moebius inversion of traces "
               "(every n divided its sum, as `necklace_dvd` says). p_8 / p_7 reads the growth of primes a step, the graph's "
               "largest root.\n\n| Stream | Kinds | Edges | p_1 … p_8 | p_8 / p_7 |\n| --- | ---: | ---: | --- | ---: |")
    num["cycles"] = {}
    for n, st in S.items():
        m = bigrams(st)
        kinds = sorted(set(np.nonzero(m.sum(axis=0) + m.sum(axis=1))[0].tolist()))
        sub = (m[np.ix_(kinds, kinds)] > 1).astype(np.int64)
        p = primitive_cycles(sub, 8)
        rep.append(f"| {n} | {len(kinds)} | {int(sub.sum())} | {', '.join(str(v) for v in p)} | {dec(F(p[7], p[6]), 2)} |")
        num["cycles"][n] = p
    twelve = necklaces(2, 12)
    rep.append(f"\nA ring of 12 places with two states (pitch-class sets): {sum(twelve.values())} necklaces, "
               f"{twelve[12]} primitive; the rest by least period: " +
               ", ".join(f"{twelve[d]} of period {d}" for d in sorted(twelve) if d < 12) + ".")
    fermat = []
    for p in (2, 3, 5, 7, 11, 13):
        nk = necklaces(2, p)
        assert nk[p] * p == 2 ** p - 2
        fermat.append(f"{p}: {nk[p]}")
    rep.append("Prime rings of two states, primitive necklaces = (2^p − 2)/p (Fermat): " + ", ".join(fermat) + ".\n")

    # 8: drawings
    ink, lab = mnist(args.data / "mnist", args.images)
    code, lit = patches(ink)
    by_class = collections.defaultdict(collections.Counter)
    for c in range(10):
        vals, cnt = np.unique(code[lab == c][lit[lab == c]], return_counts=True)
        by_class[c].update(dict(zip(vals.tolist(), cnt.tolist())))
    allc = sum(by_class.values(), collections.Counter())
    half_a = sum((by_class[c] for c in range(5)), collections.Counter())
    half_b = sum((by_class[c] for c in range(5, 10)), collections.Counter())
    k90 = coverage_types(half_a, F(9, 10))
    table_a = [t for t, _ in sorted(half_a.items(), key=lambda t: (-t[1], t[0]))[:k90]]
    cov_b = F(sum(half_b[t] for t in table_a), sum(half_b.values()))
    eu = euler8(ink)
    rep.append(f"\n## Drawings\n\n{args.images} MNIST digits, lit where the value is at least 128. Of the 512 possible "
               f"3 x 3 neighbourhoods of a lit pixel, {len(allc)} occur; {coverage_types(allc, F(1, 2))} cover half "
               f"the lit pixels, {coverage_types(allc, F(9, 10))} cover nine tenths and "
               f"{coverage_types(allc, F(99, 100))} cover 99 in 100. The {k90} that cover nine tenths of digits 0-4 "
               f"cover {dec(cov_b)} of digits 5-9.\n\n| Digit | Images | Euler number, most common | Its share | "
               "Others |\n| --- | ---: | ---: | ---: | --- |")
    num["euler"] = {}
    for c in range(10):
        e = collections.Counter(eu[lab == c].tolist())
        (mode, k), rest = e.most_common(1)[0], e.most_common()[1:4]
        rep.append(f"| {c} | {int((lab == c).sum())} | {mode} | {dec(F(k, sum(e.values())))} | " +
                   ", ".join(f"{v}: {n_}" for v, n_ in rest) + " |")
        num["euler"][c] = dict(e)

    # 9: voices
    rows = voices(args.data / "fsdd/src/free-spoken-digit-dataset-master/recordings", args.per_digit)
    rep.append("\n## Voices\n\nFree Spoken Digit recordings at 8 kHz, the first "
               f"{args.per_digit} of each digit by each speaker. A voiced frame is one above its recording's median "
               "energy that meets itself, at some lag between 2.5 and 20 ms, with more than half its energy. The "
               "lag is the frame's own period.\n\n| Speaker | Voiced frames | Most common period (samples) | Share "
               "within one sixteenth of it | Digits whose own most common period is within one sixteenth |\n"
               "| --- | ---: | ---: | ---: | ---: |")
    num["voices"] = {}
    for who in sorted({r[0] for r in rows}):
        per = collections.Counter(r[2] for r in rows if r[0] == who)
        mode = per.most_common(1)[0][0]
        near = sum(c for lag, c in per.items() if abs(lag - mode) * 16 <= mode)
        agree = 0
        for dgt in range(10):
            pd = collections.Counter(r[2] for r in rows if r[0] == who and r[1] == str(dgt))
            if pd and abs(pd.most_common(1)[0][0] - mode) * 16 <= mode:
                agree += 1
        rep.append(f"| {who} | {sum(per.values())} | {mode} | {dec(F(near, sum(per.values())))} | {agree}/10 |")
        num["voices"][who] = {"mode": mode, "frames": sum(per.values()), "digits_agree": agree}
    # who is speaking, from one recording's own median period against each speaker's most common one (leave-one-out
    # is not needed for a mode over hundreds of frames; the recording's frames are a few dozen of them)
    modes = {w: v["mode"] for w, v in num["voices"].items()}
    utter = collections.defaultdict(list)
    for who, dgt, lag, _, stem in rows:
        utter[(who, stem)].append(lag)
    right = 0
    for (who, _), lags in utter.items():
        med = sorted(lags)[len(lags) // 2]
        guess = min(modes, key=lambda w: (abs(modes[w] - med) * 1000 // modes[w], w))
        right += guess == who
    rep.append(f"\nOne recording's median period, read against the six speakers' most common periods, names its speaker "
               f"{right} times of {len(utter)} ({dec(F(right, len(utter)))}; one in six by chance).")
    num["voices_named"] = [right, len(utter)]

    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1, default=str), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
