"""Exact exterior analysis of the K4 dump (the `§k4dump` lines of a read with `K4_DUMP` set): the port's reading against the field's carrier and joint phase.
All arithmetic is in Fractions; every reading is an exact count, an exact ordering or an integer enclosure."""
import sys
from fractions import Fraction as Q
from collections import defaultdict
rows = []
for line in open(sys.argv[1]):
    if not line.startswith("§k4dump "):
        continue
    head, f, y = line[len("§k4dump "):].split("|")
    t, phase, code = (int(x) for x in head.split())
    rows.append((t, phase, code, [Q(x) for x in f.split()], [Q(x) for x in y.split()]))
G = [Q(1), Q(1), Q(65, 16), Q(65, 16)]
def energy(v):
    return sum(g * x * x for g, x in zip(G, v)) / 2
def floor_cell(q):
    n = q.numerator // q.denominator
    return f"[{n}, {n + 1})"
def solve(A, B):
    """Solve A X = B exactly (A square); None when singular."""
    n = len(A)
    M = [row[:] + b[:] for row, b in zip(A, B)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                k = M[r][c]
                M[r] = [a - k * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]
def fit_linear(train):
    """W* = Y F^T (F F^T)^-1, as the solution of (F F^T) W^T = F Y^T; None when F F^T is singular."""
    d = len(train[0][3])
    FF = [[sum(r[3][i] * r[3][j] for r in train) for j in range(d)] for i in range(d)]
    FY = [[sum(r[3][i] * r[4][j] for r in train) for j in range(len(train[0][4]))] for i in range(d)]
    WT = solve(FF, FY)
    if WT is None:
        return None
    return lambda f: [sum(f[i] * WT[i][j] for i in range(d)) for j in range(len(WT[0]))]
def fit_phase(train):
    """The residue relation: the reading's mean over each field joint-phase class."""
    sums, counts = defaultdict(lambda: None), defaultdict(int)
    for r in train:
        s = sums[r[1]]
        sums[r[1]] = r[4][:] if s is None else [a + b for a, b in zip(s, r[4])]
        counts[r[1]] += 1
    means = {c: [x / counts[c] for x in sums[c]] for c in counts}
    return lambda phase: means.get(phase)
def score(predict, test, by_phase=False):
    below = equal = above = unseen = 0
    for t, phase, code, f, y in test:
        p = predict(phase) if by_phase else predict(f)
        if p is None:
            unseen += 1
            continue
        phi = energy([a - b for a, b in zip(p, y)])
        rest = energy(y)
        if phi < rest: below += 1
        elif phi == rest: equal += 1
        else: above += 1
    return f"below the zero relation at {below}, equal at {equal}, above at {above}, unseen class at {unseen}"
span = lambda a, b: [r for r in rows if a <= r[0] <= b]
print(f"ticks {rows[0][0]}..{rows[-1][0]}: {len(rows)}")
# (a) Single-valuedness of the reading's energy cell on the field's phase class, and on the tone's sample phase.
for name, key in (("field joint phase (mod 14)", lambda r: r[1]), ("tick mod 7", lambda r: r[0] % 7)):
    cells = defaultdict(set)
    for r in span(400, 839):
        cells[key(r)].add(floor_cell(energy(r[4])))
    print(f"(a) 400..839 by {name}: {len(cells)} classes; energy cells per class {sorted((k, sorted(v)) for k, v in cells.items())}")
# (b) The linear relation on the actual carrier, and (c) the residue relation on the field's phase.
for fit_name, train, test_name, test in (
    ("pre-shift 240..359", span(240, 359), "after the last publication 388..839", span(388, 839)),
    ("post-shift 400..619", span(400, 619), "post-shift 620..839", span(620, 839)),
):
    lin = fit_linear(train)
    print(f"(b) carrier relation fitted on {fit_name}: " + ("singular F F^T" if lin is None else f"on {test_name}: " + score(lin, test)))
    print(f"(b) carrier relation in-sample on {fit_name}: " + ("singular" if lin is None else score(lin, train)))
    ph = fit_phase(train)
    print(f"(c) residue relation fitted on {fit_name}: on {test_name}: " + score(ph, test, by_phase=True))
    print(f"(c) residue relation in-sample on {fit_name}: " + score(ph, train, by_phase=True))
