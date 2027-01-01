#!/usr/bin/env python3
"""What independent placements of a stream share: law against episode, and the spectrum of what is left.

An exterior instrument beside Athena, after the December 31, 2026 series on the arithmetic tensor curve
(github.com/openai/math). There a form is what independent placements of a point share: two placements pair to
||h||^2, their difference holds only their excesses, and the average of n keeps h while the excess is divided by n
(lean/HolonicsResearch/HNN/IndependentLegs.lean). Here a stream is dealt into placements and every element is read
that way. Counts and rationals decide everything in parts 1, 2 and 5; parts 3 and 4 read eigenvalues in floating
point, for reading only, and part 4 checks them against exact integer traces.

    python3 research/placements.py OUT --data DATA [--octets N] [--placements K]

  1. law fraction of an element with counts x_1..x_K on K placements:
         shared = mean over i != j of x_i x_j          (what two placements pair to: the rate squared)
         own    = mean over i of x_i (x_i - 1)          (the same plus the placement's own excess)
     law = shared / own. A Poisson element has law 1; an element heard in one placement alone has law 0.
     Read for words, for morphemes, and for the cells the economy of research/periodic_table.py founds.
  2. the shared Pearson statistic of the octet pair table: the excess counts of two placements paired, over their
     pooled margins, against each placement's own statistic.
  3. the directions of the pair law (singular vectors of the Pearson residuals of one placement) and how much of
     each an independent placement returns; which octets a shared direction separates.
  4. the pair graph's Ihara (non-backtracking) spectrum: the largest root rho and the eigenvalues outside the
     circle of radius sqrt(rho), the graph's own "zeros off the line"; power sums checked against integer traces.
  5. primitive points of the projective line by height: 4 phi(m) of them at height m, counted.
"""
import argparse
import collections
import json
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np

import morpheme_table as M
import periodic_table as P

dec = P.dec


# ---------------------------------------------------------------- 1. law and episode

def deal(stream, k):
    """K placements: the stream cut into K contiguous parts (different passages of one world)."""
    n = len(stream)
    return [stream[i * n // k:(i + 1) * n // k] for i in range(k)]


def law(xs):
    """(shared, own) as exact rationals, and their ratio; None when the element never repeats inside a placement."""
    k = len(xs)
    s = sum(xs)
    sq = sum(x * x for x in xs)
    shared = F(s * s - sq, k * (k - 1))
    own = F(sq - s, k)
    return shared, own, (shared / own if own > 0 else None)


def law_table(counts_by_placement, floor):
    """counts_by_placement: list of Counters. Elements with total above floor, with their law fraction."""
    total = collections.Counter()
    for c in counts_by_placement:
        total.update(c)
    rows = []
    for e, t in total.items():
        if t <= floor:
            continue
        xs = [c.get(e, 0) for c in counts_by_placement]
        sh, own, lf = law(xs)
        if lf is not None:
            rows.append((lf, t, e, xs))
    return rows


def summarize(rows):
    """Mass-weighted shares of elements by law fraction: law (>= 1/2), between, episode (< 1/8)."""
    tot = sum(t for _, t, _, _ in rows)
    hi = sum(t for lf, t, _, _ in rows if 2 * lf >= 1)
    lo = sum(t for lf, t, _, _ in rows if 8 * lf < 1)
    return F(hi, tot), F(tot - hi - lo, tot), F(lo, tot)


# ---------------------------------------------------------------- 2. shared Pearson statistic

def excess(stream):
    C = P.bigrams(stream)
    n = int(C.sum())
    r = C.sum(axis=1)
    c = C.sum(axis=0)
    E = C.astype(object) * n - np.outer(r.astype(object), c.astype(object))      # n C - r c^T, exact
    return C, n, r, c, E


# ---------------------------------------------------------------- 3. directions (floating point, for reading)

def residuals(stream, kinds, r, c, n):
    C = P.bigrams(stream)[np.ix_(kinds, kinds)].astype(np.float64)
    m = C.sum()
    exp = np.outer(r, c) * (m / (n * n))
    return (C - exp) / np.sqrt(np.outer(r, c) * (m / (n * n)))


def directions(a, b, top=8):
    """Singular directions of the first placement's Pearson residuals, and what the second returns of each: u^T R_b v."""
    Ca, Cb = P.bigrams(a), P.bigrams(b)
    tot = Ca + Cb
    price = min(len(a), len(b)).bit_length()           # a kind enters when it passes the price on both placements
    kinds = [k for k in range(256) if min(Ca[k].sum(), Ca[:, k].sum(), Cb[k].sum(), Cb[:, k].sum()) > price]
    sub = tot[np.ix_(kinds, kinds)].astype(np.float64)
    n = sub.sum()
    r, c = sub.sum(axis=1), sub.sum(axis=0)
    Ra, Rb = residuals(a, kinds, r, c, n), residuals(b, kinds, r, c, n)
    U, S, Vt = np.linalg.svd(Ra)
    rows = []
    for k in range(min(top, len(S))):
        back = float(U[:, k] @ Rb @ Vt[k])
        order = np.argsort(U[:, k])
        neg = [kinds[i] for i in order[:6]]
        pos = [kinds[i] for i in order[::-1][:6]]
        rows.append((float(S[k]), back, pos, neg))
    shared = sum(1 for k in range(len(S)) if float(U[:, k] @ Rb @ Vt[k]) * 2 >= S[k] and S[k] > 0)
    return rows, shared, len(kinds)


# ---------------------------------------------------------------- 4. the pair graph's own zeros

def ihara(stream, price):
    C = P.bigrams(stream)
    sym = C + C.T
    kinds = [k for k in range(256) if (sym[k] > price).sum() > 0]
    A = (sym[np.ix_(kinds, kinds)] > price).astype(np.int64)
    np.fill_diagonal(A, 0)
    keep = [i for i in range(len(kinds)) if A[i].sum() > 0]
    A = A[np.ix_(keep, keep)]
    n = len(keep)
    D = np.diag(A.sum(axis=1))
    I = np.eye(n, dtype=np.int64)
    K = np.block([[A, I - D], [I, np.zeros((n, n), dtype=np.int64)]])      # nontrivial non-backtracking spectrum
    ev = np.linalg.eigvals(K.astype(np.float64))
    rho = max(abs(ev))
    out = [e for e in ev if abs(e) > math.sqrt(rho) * (1 + 1e-9) and abs(abs(e) - rho) > 1e-6 * rho]
    real_pos = sum(1 for e in out if abs(e.imag) < 1e-7 and e.real > 0)
    real_neg = sum(1 for e in out if abs(e.imag) < 1e-7 and e.real < 0)
    # exact integer traces against the floating power sums
    Ko, Pk, worst = K.astype(object), np.eye(2 * n, dtype=object), 0.0
    for k in range(1, 9):
        Pk = Pk.dot(Ko)
        exact = int(np.trace(Pk))
        approx = complex((ev ** k).sum()).real
        worst = max(worst, abs(approx - exact) / max(1.0, abs(exact)))
    return {"kinds": n, "edges": int(A.sum() // 2), "rho": float(rho), "outside": len(out),
            "real_pos": real_pos, "real_neg": real_neg, "complex": len(out) - real_pos - real_neg,
            "inside": int(sum(1 for e in ev if abs(e) <= math.sqrt(rho) * (1 + 1e-9))),
            "trace_error": worst}


# ---------------------------------------------------------------- 5. primitive points by height

def primitive_points(top):
    rows = []
    for m in range(1, top + 1):
        pts = set()
        for a in range(-m, m + 1):
            for b in range(-m, m + 1):
                if max(abs(a), abs(b)) == m and math.gcd(a, b) == 1:
                    pts.add((a, b) if (a, b) > (-a, -b) else (-a, -b))
        phi = sum(1 for j in range(1, m + 1) if math.gcd(j, m) == 1)
        rows.append((m, len(pts), 4 * phi))
    return rows


# ---------------------------------------------------------------- the run

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    ap.add_argument("--placements", type=int, default=8)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    K = args.placements
    rep, num = [f"# What independent placements share\n\nStreams of at most {args.octets} octets, dealt into {K} "
                "placements (contiguous parts)."], {}

    # 1. words and morphemes
    rep.append("\n## Law and episode\n\nFor an element with counts x on the placements: shared = mean of x_i x_j over "
               "i ≠ j, own = mean of x_i (x_i − 1), law = shared / own. Mass is split by law ≥ 1/2, between, and "
               "< 1/8.\n\n| Stream | Level | Elements | Mass in law | Between | Mass in episode | Most used law "
               "elements | Most used episodes |\n| --- | --- | ---: | ---: | ---: | ---: | --- | --- |")
    pooled_vs = []
    for name in ("speech", "prose", "math", "python"):
        st = S[name]
        price = len(st).bit_length()
        head = st[:1 << 18]
        groups, _ = M.octet_groups(head, len(head).bit_length())
        sep = M.separators(head, groups, len(head).bit_length())
        inner = set(range(256)) - sep
        vocab = M.words(st, inner)
        seg = M.morphemes(vocab)
        parts = deal(st, K)
        wc = [M.words(p, inner) for p in parts]
        mc = []
        for c in wc:
            m = collections.Counter()
            for w, k in c.items():
                for piece in (seg[w] if w in seg else (w,)):
                    m[piece] += k
            mc.append(m)
        for level, cs in (("words", wc), ("morphemes", mc)):
            rows = law_table(cs, price)
            hi, mid, lo = summarize(rows)
            top_law = sorted((r for r in rows if 2 * r[0] >= 1), key=lambda r: -r[1])[:8]
            top_epi = sorted((r for r in rows if 8 * r[0] < 1), key=lambda r: -r[1])[:8]
            rep.append(f"| {name} | {level} | {len(rows)} | {dec(hi)} | {dec(mid)} | {dec(lo)} | " +
                       " ".join(f"`{P.spell(e)}`" for _, _, e, _ in top_law) + " | " +
                       " ".join(f"`{P.spell(e)}`" for _, _, e, _ in top_epi) + " |")
            num[f"{name}.{level}"] = {"elements": len(rows), "law": str(hi), "between": str(mid), "episode": str(lo)}
            if level == "morphemes":
                lf = {e: l for l, _, e, _ in rows}
                pos, mass = M.positions(vocab, seg)
                prof = M.network(vocab, seg)
                first = {}
                for w in vocab:
                    for m_ in seg[w]:
                        first.setdefault(m_, len(first))
                ids = sorted(prof, key=lambda m_: (-mass[m_], first[m_]))[:300]
                pools, _ = P.pool(ids, prof, prof)
                inp = [lf[m_] for g in pools if len(g) > 1 for m_ in g if m_ in lf]
                outp = [lf[m_] for g in pools if len(g) == 1 for m_ in g if m_ in lf]
                if inp and outp:
                    pooled_vs.append((name, len(inp), sum(inp, F(0)) / len(inp), len(outp), sum(outp, F(0)) / len(outp)))
    rep.append("\n| Stream | Pooled morphemes | Their mean law | Unpooled (of the 300 most used) | Their mean law |\n"
               "| --- | ---: | ---: | ---: | ---: |")
    for name, a, la, b, lb in pooled_vs:
        rep.append(f"| {name} | {a} | {dec(la)} | {b} | {dec(lb)} |")
        num[f"{name}.pooled"] = [a, str(la), b, str(lb)]

    # 1b. cells of the economy: alive against dissolved, by law
    rep.append("\n## Cells that stay and cells that are consumed\n\nCells founded by the economy of "
               "`periodic_table.py` on the first 256 KiB, with the law fraction of each cell's spelling counted on "
               "the placements of the raw stream.\n\n| Stream | Alive: cells | Mean law | Dissolved: cells | Mean law |\n"
               "| --- | ---: | ---: | ---: | ---: |")
    for name in ("speech", "prose", "python"):
        st = S[name][:1 << 18]
        cells, seq, log, price = P.condense(st)
        parts = deal(st, K)
        res = {True: [], False: []}
        for c in cells[256:]:
            xs = [p.count(c.spell) for p in parts]
            _, _, lf = law(xs)
            if lf is not None:
                res[c.died is None].append(lf)
        a, d = res[True], res[False]
        rep.append(f"| {name} | {len(a)} | {dec(sum(a, F(0)) / len(a))} | {len(d)} | "
                   f"{dec(sum(d, F(0)) / len(d)) if d else '-'} |")
        num[f"{name}.cells"] = [len(a), str(sum(a, F(0)) / len(a)), len(d), str(sum(d, F(0)) / len(d)) if d else None]

    # 2 and 3. the pair law on two placements
    rep.append("\n## The pair law on two placements\n\nEach stream's first and second half. Pearson's statistic a "
               "pair (χ² / n) of each half over the pooled margins, and the two halves' excesses paired: what they "
               "share. Then the directions of the first half's residuals: how many return at least half their "
               "strength on the second half, out of the kinds that pass the price on both halves.\n\n| Stream | Own, first half | Own, second half "
               "| Shared | Shared / own | Directions returned | Kinds |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    detail = []
    for name, st in S.items():
        st = st[:1 << 18]
        a, b = st[:len(st) // 2], st[len(st) // 2:]
        aa, bb, ab = pearson_pairing(a, b)
        rows, shared, kinds = directions(a, b)
        rep.append(f"| {name} | {dec(aa)} | {dec(bb)} | {dec(ab)} | {dec(ab * 2 / (aa + bb))} | {shared} | {kinds} |")
        num[f"{name}.pearson"] = [str(aa), str(bb), str(ab), shared, kinds]
        detail.append((name, rows))
    rep.append("\n| Stream | Direction | Strength | Returned by the other half | One side | Other side |\n"
               "| --- | ---: | ---: | ---: | --- | --- |")
    for name, rows in detail:
        for k, (s, back, pos, neg) in enumerate(rows[:4]):
            rep.append(f"| {name} | {k + 1} | {s:.3f} | {back:.3f} | `{''.join(P.glyph(x) for x in pos)}` | "
                       f"`{''.join(P.glyph(x) for x in neg)}` |")

    # 4. Ihara spectrum
    rep.append("\n## The pair graph's own zeros\n\nThe graph on octets with an edge where a pair, in either order, is "
               "heard more often than the price. ρ is the largest root of its non-backtracking walks; a root outside "
               "the circle of radius √ρ is a zero of the graph's Ihara zeta off its critical circle. Floating point, "
               "checked against the exact integer traces of the first eight powers.\n\n| Stream | Kinds | Edges | ρ "
               "| √ρ | Roots outside: real positive | Real negative | Complex | Roots inside | Largest trace error |\n"
               "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for name, st in S.items():
        st = st[:1 << 18]
        r = ihara(st, len(st).bit_length())
        rep.append(f"| {name} | {r['kinds']} | {r['edges']} | {r['rho']:.2f} | {math.sqrt(r['rho']):.2f} | "
                   f"{r['real_pos']} | {r['real_neg']} | {r['complex']} | {r['inside']} | {r['trace_error']:.1e} |")
        num[f"{name}.ihara"] = r

    # 5. primitive points
    pts = primitive_points(48)
    ok = all(a == b for _, a, b in pts)
    rep.append(f"\n## Primitive points by height\n\nPoints of the projective line over ℚ of height m, counted for "
               f"m = 1 … 48: every count equals 4 φ(m): {'yes' if ok else 'no'} "
               f"(for example m = 12: {pts[11][1]}, m = 30: {pts[29][1]}, m = 47: {pts[46][1]}).")
    num["primitive_points_ok"] = ok

    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1, default=str), encoding="utf-8")
    print("\n".join(rep))


def pearson_pairing(a, b):
    """Own and shared Pearson statistics a pair, over pooled margins: exact rationals.

    With E_X = n_X C_X - r_X c_X^T (integers) and pooled shares p_i = r_i / n, q_j = c_j / n:
        <X, Y> = sum_ij (E_X[i,j] / n_X^2) (E_Y[i,j] / n_Y^2) / (p_i q_j).
    <X, X> is the placement's chi-square a pair against its own margins, weighed by the pooled ones."""
    _, na, _, _, EA = excess(a)
    _, nb, _, _, EB = excess(b)
    Ca, Cb = P.bigrams(a), P.bigrams(b)
    tot = Ca + Cb
    n = int(tot.sum())
    r = tot.sum(axis=1)
    c = tot.sum(axis=0)
    aa = bb = ab = F(0)
    for i in range(256):
        if not r[i]:
            continue
        for j in range(256):
            if not c[j]:
                continue
            ea, eb = int(EA[i, j]), int(EB[i, j])
            if not ea and not eb:
                continue
            w = F(n * n, int(r[i]) * int(c[j]))
            aa += w * F(ea * ea, na ** 4)
            bb += w * F(eb * eb, nb ** 4)
            ab += w * F(ea * eb, na * na * nb * nb)
    return aa, bb, ab


if __name__ == "__main__":
    main()
