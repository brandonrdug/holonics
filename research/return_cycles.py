"""Exact first-return checks on a heterogeneous rectangular torus. Python 3, no dependencies.

The directed sample space is the integer cover of a 5 by 4 grid.
Every step has total weight 32, including waiting. Tables store
numerators in units of 32^(-time), so renewals use integer convolution.
"""
from collections import Counter
from fractions import Fraction
from math import fsum, log2

X, Y, TIME, DEN = 5, 4, 20, 32
ORIGIN = (0, 0)


def edge(x, y, dx, dy):
    """Periodic unoriented edge conductance, depending on the lower endpoint."""
    i, j = (x + min(0, dx)) % X, (y + min(0, dy)) % Y
    return 1 + ((i + 2*j if dx else 2*i + j) % 3)


def exits(x, y, sign, defect):
    total = 0
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        weight = edge(x, y, dx, dy)
        if sign*dx > 0:
            weight *= 2
        if sign*dy > 0:
            weight *= 3
        # Break the closed-force assumption on one directed bond.
        if defect and (x % X, y % Y, dx, dy) == (0, 0, 1, 0):
            weight += 1
        total += weight
        yield (x+dx, y+dy), weight
    assert total < DEN
    yield (x, y), DEN-total


def paths(sign, absorb, defect=False):
    live = Counter({ORIGIN: 1})
    returns = [Counter() if absorb else live.copy()]
    removed = 0
    for t in range(1, TIME+1):
        after, hit = Counter(), Counter()
        for (x, y), n in live.items():
            for (i, j), mass in exits(x, y, sign, defect):
                if i % X == 0 and j % Y == 0:
                    hit[i//X, j//Y] += n*mass
                    if absorb:
                        continue
                after[i, j] += n*mass
        removed = DEN*removed + (hit.total() if absorb else 0)
        assert removed + after.total() == DEN**t
        live = after
        returns.append(hit)
    return returns


def odds(w, sign):
    q, p = w
    return Fraction(2)**(sign*X*q) * Fraction(3)**(sign*Y*p)


def reverse(w):
    return -w[0], -w[1]


def check_renewal(first, every):
    for t in range(1, TIME+1):
        assembled = Counter()
        for s in range(1, t+1):
            for (q, p), n in first[s].items():
                for (a, b), m in every[t-s].items():
                    assembled[q+a, p+b] += n*m
        assert assembled == every[t]


def discarded(first, label):
    """Count observed cells with strictly positive hidden log loss.

    'preserved_iff' lets us test this exactly, without evaluating any log.
    The compared laws are the first hits and their path reversals.
    """
    cells = {}
    for t, row in enumerate(first):
        for w, weight in row.items():
            ratio = Fraction(weight, row[reverse(w)])
            cells.setdefault(label(t, w), set()).add(ratio)
    return len(cells), sum(len(ratios) > 1 for ratios in cells.values())


def evidence(hits, label):
    """Bits conditional on a hit by TIME. Only this display uses numerical logs."""
    p, q = Counter(), Counter()
    for (t, i, j, c), mass in hits.items():
        p[label(t, i, j, c)] += mass
        q[label(t, -i, -j, -c)] += mass
    assert p.keys() == q.keys() and p.total() == q.total()
    return fsum(p[k]*log2(Fraction(p[k], q[k])) for k in p) / p.total()


def contact_returns(broken):
    """Refine winding by a signed crossing of the altered contact.

    An outward crossing must be the first step and an inward crossing
    must be the last one. Keep the counter independent of the weights.
    """
    live = Counter({(0, 0, 0): 1})
    full, pooled = Counter(), set()
    for t in range(1, TIME+1):
        after, hit, marginal = Counter(), Counter(), Counter()
        for (x, y, c), n in live.items():
            for (i, j), mass in exits(x, y, 1, True):
                d = c
                if y == j and j % Y == 0 and min(x, i) % X == 0:
                    d += i-x
                if i % X == 0 and j % Y == 0:
                    hit[i//X, j//Y, d] += n*mass
                    marginal[i//X, j//Y] += n*mass
                else:
                    after[i, j, d] += n*mass
        assert marginal == broken[t]
        live = after
        for (q, p, c), weight in hit.items():
            assert abs(c) <= 1
            ratio = odds((q, p), 1) * Fraction(3, 2)**c
            assert Fraction(weight, hit[-q, -p, -c]) == ratio
            full[t, q, p, c] = weight * DEN**(TIME-t)
            pooled.add((q, p, c))
    assert full.total() + live.total() == DEN**TIME
    distinct = {odds((q, p), 1)*Fraction(3, 2)**c for q, p, c in pooled}
    assert len(pooled) == len(distinct)
    print('with signed contact | detailed, pooled, distinct odds', len(full), len(pooled), len(distinct))
    for name, label in [('all', lambda t,i,j,c: (t,i,j,c)), ('winding+contact', lambda t,i,j,c: (i,j,c)),
                        ('winding+time', lambda t,i,j,c: (t,i,j)), ('winding', lambda t,i,j,c: (i,j)),
                        ('time', lambda t,i,j,c: t)]:
        print('bits per first hit', name, format(evidence(full, label), '.7f'))


def check():
    for sign in (1, -1):
        first, every = paths(sign, True), paths(sign, False)
        check_renewal(first, every)
        for t, row in enumerate(first):
            for w, weight in row.items():
                assert Fraction(weight, row[reverse(w)]) == odds(w, sign)
        print('drive', sign, 'first-return bins', sum(map(len, first)), 'renewals', TIME)
    plus, minus = paths(1, True), paths(-1, True)
    for t, row in enumerate(plus):
        for w in row:
            rev = reverse(w)
            cross = Fraction(row[w]*minus[t][rev], row[rev]*minus[t][w])
            assert cross == odds(w, 1)**2
    for w in [(1, 0), (0, 1), (1, 1), (1, -1)]:
        t = abs(w[0])*X + abs(w[1])*Y
        ratio = Fraction(plus[t][w], plus[t][reverse(w)])
        print('winding', w, 'first possible tick', t, 'ratios', ratio, ratio**2)
    # Two turns in the minimum time force an earlier one-turn visit.
    every = paths(1, False)
    assert every[2*X][2, 0] == plus[X][1, 0]**2 > 0
    assert plus[2*X][2, 0] == 0
    print('tick', 2*X, 'winding (2,0), all / first numerators',
          every[2*X][2, 0], plus[2*X][2, 0])
    broken = paths(1, True, True)
    ratios = [Fraction(broken[t][1, 0], broken[t][-1, 0]) for t in (X, X+2)]
    assert ratios[0] != ratios[1]
    print('one bond changed, same winding, ratios at ticks', X, X+2, *ratios)
    wind = discarded(plus, lambda t, w: w)
    time = discarded(plus, lambda t, w: t)
    defect = discarded(broken, lambda t, w: w)
    assert wind[1] == 0 and time[1] > 0 and defect[1] > 0
    print('cells, lossy cells | winding', wind, '| time', time, '| altered winding', defect)
    contact_returns(broken)


def tick(a, period):
    """Greenberg-Hastings on a periodic, four-neighbour square grid."""
    h, w = len(a), len(a[0])
    def new(x, y):
        if a[y][x]:
            return (a[y][x]+1) % period
        return int(1 in (a[y-1][x], a[(y+1)%h][x], a[y][x-1], a[y][(x+1)%w]))
    return [[new(x, y) for x in range(w)] for y in range(h)]


def cuts(a, period):
    """An odd phase period makes the shortest signed lift unique."""
    assert period % 2 == 1
    def diff(x, y):
        return (y-x+period//2) % period - period//2
    h, w = len(a), len(a[0])
    east = [[diff(row[x], row[(x+1)%w]) for x in range(w)] for row in a]
    north = [[diff(row[x], a[(y+1)%h][x]) for x in range(w)] for y, row in enumerate(a)]
    wind = [sum(row)//period for row in east]
    charges = []
    for y in range(h):
        jump = 0
        for x in range(w):
            c = east[y][x]+north[y][(x+1)%w]-east[(y+1)%h][x]-north[y][x]
            assert c % period == 0
            if c:
                charges.append((x, y, c//period))
            jump += c//period
        assert jump == wind[y]-wind[(y+1)%h]
    assert sum(z[2] for z in charges) == 0
    return wind, charges


def waves():
    period = 11
    for width in [period-1, period, period+1]:
        start = [list(range(1, period)) + [0]*(width-period+1)]
        a = start
        for _ in range(width):
            a = tick(a, period)
        assert (a == start) == (width >= period)
        print('circuit', width, 'period', period, 'excited after one lap', a[0].count(1))
    for mode in ['full', 'cut']:
        a = [[0]*64 for _ in range(40)]
        for y, row in enumerate(a):
            if mode == 'full' or 10 <= y < 30:
                row[10:20] = range(1, period)
        for t in range(161):
            wind, charges = cuts(a, period)
            if mode == 'full':
                assert set(wind) == {1} and not charges
            else:
                assert set(wind) == {0, 1} and sorted(c for _, _, c in charges) == [-1, 1]
            if t in [0, 40, 160]:
                print(mode, t, 'cut windings', sorted(set(wind)),
                      'cores', charges, 'excited', sum(row.count(1) for row in a))
            a = tick(a, period)


if __name__ == '__main__':
    check()
    waves()
