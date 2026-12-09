#!/usr/bin/env -S python3 -I
"""The next medium's reference arithmetic: outcomes derived before its C, for lines proposed to docs/THE_LAW.md (pair, face, release, fold).

Whole numbers only, and nothing drawn. Each part isolates one mechanism on a medium wired by hand, as the law's experiments are.

  quotient   A fore pile and a back pile dealt through junctions, then met. The heat is what the medium can no longer tell apart:
             2N where both roads lead to one place, nought where they part, and (1 - delta) 2N between, delta being Dobrushin's
             coefficient of the two rows of ratios.
  crossing   Two receptors; the answer is e when one fires and o when both do. A fixed medium of ratios answers at most two of the
             three: the margin for both is the sum of the margins for each. With faces (a contact's width raised while another
             contact carries counts) the medium answers all three, wired by hand and learned from nought by the law's wear (one unit
             moved on a judged miss), which stays small. Wear by every residual count instead grows the widths without end.
  urn        She writes by the dealer with weights count^mu and hears what she writes. mu = 1 keeps her shares; mu = 2 and the top pick
             end on one symbol; mu = 1/2 evens them.
  parity     Every string of ten a's and b's, then a mark: the parity of its a's. A reader of the last six symbols answers half; a
             ring of two places whose brush moves on each a answers all.

  python3 -I reference/medium.py     the lines (reference/MEDIUM.txt is this output)
"""
from fractions import Fraction


def isqrt(x):
    """The greatest whole number whose square is at most x (Newton's steps on whole numbers)."""
    r, y = x, (x + 1) // 2
    while y < r:
        r, y = y, (y + x // y) // 2
    return r


def deal(n, widths, rem):
    """The dealer: n counts, one at a time, each to the exit whose carried remainder is greatest after every exit gains its width
    (the first on a tie); the one chosen gives back the whole. Nothing is split; rem is the dealer's position and is kept."""
    out = [0] * len(widths)
    total = sum(widths)
    if not total:
        return out
    for _ in range(n):
        for k, w in enumerate(widths):
            rem[k] += w
        k = max(range(len(widths)), key=lambda i: (rem[i], -i))
        rem[k] -= total
        out[k] += 1
    return out


def meet(fore, back):
    h = min(fore, back)
    return fore - h, back - h, 2 * h


def quotient(n, rows, hops=1):
    """fore n at A, back n at C; A deals by rows[0] and C by rows[1] over the same exits, `hops` junctions on (each later junction
    passes its pile straight on). Returns heat and the residual left after the meeting."""
    f = deal(n, rows[0], [0] * len(rows[0]))
    b = deal(n, rows[1], [0] * len(rows[1]))
    heat = residual = 0
    for x, y in zip(f, b):
        x, y, h = meet(x, y)
        heat, residual = heat + h, residual + x + y
    delta = Fraction(sum(abs(Fraction(p, sum(rows[0])) - Fraction(q, sum(rows[1]))) for p, q in zip(*rows)), 2)
    return heat, residual, delta


CASES = [(1, 0, "e"), (0, 1, "e"), (1, 1, "o")]


def answer(n, x, y, width, face):
    """Receptors x, y each put n counts on their port; both ports reach the junction J, which deals to e and o by its widths, each
    raised by the coupling of every face whose contact in carried counts. The answer is the port that took more."""
    pile = n * (x + y)
    w = [width[k] + x * face[0][k] + y * face[1][k] for k in range(2)]
    got = deal(pile, w, [0, 0])
    return "e" if got[0] > got[1] else "o" if got[1] > got[0] else "-"


def crossing_learned(n, with_faces, cycles, judged):
    """From widths 1, 1 and no face. Judged (the law's wear): after a trial answered wrong, one unit of width moves from the exit it
    took to the right one at J, and, for each contact in that carried counts, one unit of that face's coupling the same way (a face is
    born at its first unit). Residual: the same move once for every count that took the wrong exit, whatever the answer. Nothing
    falls below nought."""
    width = [1, 1]
    face = [[0, 0], [0, 0]]
    first, right = None, 0
    for c in range(cycles):
        right = 0
        for x, y, s in CASES:
            got = deal(n * (x + y), [width[k] + x * face[0][k] + y * face[1][k] for k in range(2)], [0, 0])
            good = 0 if s == "e" else 1
            ok = got[good] > got[1 - good]
            right += ok
            for _ in range((not ok) if judged else got[1 - good]):
                if width[1 - good]:
                    width[1 - good] -= 1
                width[good] += 1
                for a, on in enumerate((x, y)):
                    if with_faces and on:
                        if face[a][1 - good]:
                            face[a][1 - good] -= 1
                        face[a][good] += 1
        if right == 3 and first is None:
            first = c
    return first, right, width, face


def urn(mu, counts, t):
    c, r = list(counts), [0] * len(counts)
    for _ in range(t):
        if mu == "top":
            w = [1 if i == c.index(max(c)) else 0 for i in range(len(c))]
        else:
            w = {"1/2": [isqrt(x * counts[0] * counts[0]) for x in c], "1": c[:], "2": [x * x for x in c]}[mu]
        k = deal(1, w, r).index(1)
        c[k] += 1
    s = sum(c)
    return [1000 * x // s for x in c]


def parity(length, order):
    strings = [[(s >> i) & 1 for i in range(length)] for s in range(1 << length)]  # 1 is a, 0 is b
    by_suffix = {}
    for s in strings:
        by_suffix.setdefault(tuple(s[-order:]), [0, 0])[sum(s) & 1] += 1
    suffix_right = sum(max(v) for v in by_suffix.values())
    ring_right = 0
    for s in strings:
        brush = 0
        for a in s:
            brush = (brush + a) % 2          # the brush moves one place for each arrival from a; b reaches another ring
        ring_right += brush == sum(s) % 2
    return len(strings), suffix_right, ring_right


def lines():
    out = []
    n = 400
    for name, rows in (("one_place", ([1, 0], [1, 0])), ("parted", ([1, 0], [0, 1])), ("rows_3_1", ([3, 1], [1, 3])),
                       ("rows_2_1_1", ([2, 1, 1], [1, 1, 2])), ("rows_5_3", ([5, 3], [5, 3]))):
        heat, residual, delta = quotient(n, rows)
        out.append(f"quotient {name} n={n} heat={heat} residual={residual} delta={delta} heat_is_(1-delta)2n={heat == (1 - delta) * 2 * n}")
    for n in (12, 48):
        best = 0
        for w in [(a, b, c, d) for a in range(7) for b in range(7) for c in range(7) for d in range(7)]:
            got = 0
            for x, y, s in CASES:  # no face: x's and y's piles dealt by their own fixed ratios
                e = o = 0
                if x:
                    k = deal(n, [w[0], w[1]], [0, 0]); e, o = e + k[0], o + k[1]
                if y:
                    k = deal(n, [w[2], w[3]], [0, 0]); e, o = e + k[0], o + k[1]
                got += ("e" if e > o else "o" if o > e else "-") == s
            best = max(best, got)
        wired = sum(answer(n, x, y, [4, 1], [[0, 2], [0, 2]]) == s for x, y, s in CASES)
        out.append(f"crossing n={n} fixed_ratios_best=3:{best} faces_wired=3:{wired}")
        for judged, faces in ((True, False), (True, True), (False, True)):
            first, right, width, face = crossing_learned(n, faces, 200, judged)
            out.append(f"crossing n={n} wear={'judged' if judged else 'residual'} faces={'yes' if faces else 'no'} "
                       f"all_right_from_cycle={first} cycle_200_right=3:{right} width_e,o={width[0]},{width[1]} "
                       f"face_x={face[0][0]},{face[0][1]} face_y={face[1][0]},{face[1][1]}")
    for mu in ("1/2", "1", "2", "top"):
        out.append(f"urn mu={mu} start=5,3,2 per_mille_after " + " ".join(f"{t}:{','.join(map(str, urn(mu, (5, 3, 2), t)))}"
                                                                         for t in (1000, 10000, 100000)))
    strings, suffix, ring = parity(10, 6)
    out.append(f"parity strings={strings} length=10 last_six_right={suffix} ring_of_two_right={ring}")
    return out


if __name__ == "__main__":
    print("\n".join(lines()))
