"""Independent whole-number reading of a path. Direct pairs here, adjacent joins in C."""

Q = 65535


def isqrt(n):
    x = 1 << ((n.bit_length()+1)//2)
    while x*x > n:
        x = (x + n//x)//2
    return x


def release(x, d):
    return x // d if x >= 0 else -((-x) // d)


def row(v):
    high = max(map(abs, v)).bit_length()
    shift = max(0, high - (64 - len(v).bit_length()) // 2)
    w = [release(x, 1 << shift) for x in v]
    n = sum(x*x for x in w)
    scale = isqrt(n-1)+1 if n else 1
    return [release(x*Q, scale) for x in w]


def area(x):
    return [sum(x[s][i]*x[t][j] - x[s][j]*x[t][i] for t in range(len(x)) for s in range(t))
            for j in range(len(x[0])) for i in range(j)]


def chart(x):
    n, m = len(x), len(x[0])
    s = sum(map(sum, x))
    z = [[n*(m*a-sum(r))-m*sum(col)+s for a, col in zip(r, zip(*x))] for r in x]
    clock = isqrt(sum(a*a for r in z for a in r) // (n*m))
    v = [r+[clock] for r in z]
    parts, levels = 1, []
    while parts*4 <= n:
        levels.append(row([a for j in range(parts) for a in area(v[j*n//parts:(j+1)*n//parts])]))
        parts *= 2
    return [row(sum(x, [])), row(sum(z, [])), *levels]


def gram(x, y):
    return [release(sum(a*b for a, b in zip(v, w)), Q) for v, w in zip(x, y)]


def contact(g):
    x = release(g[0]+release(sum(g[2:]), len(g)-2), 2)
    return release(x**3, Q**2)


def trial(paths, labels):
    x = list(map(chart, paths))
    weights = []
    for j, z in enumerate(x):
        scores = [0]*3
        for i, (a, b, w) in enumerate(weights):
            v = release(contact(gram(z, x[i]))*w, Q)
            scores[a] += v
            scores[b] -= v
        print('response', j, *scores)
        if j < len(labels):
            y = labels[j]
            b = max((a for a in range(len(scores)) if a != y), key=scores.__getitem__)
            owed = max(0, Q + scores[b] - scores[y])
            k = contact(gram(z, z))
            w = (((owed+1)//2)*Q+k-1)//k if k else 0
            weights.append((y, b, w))



def preservation():
    """Read a sequence of clamped paths at every scale and compare past forecasts.
    The reference reconstructs the votes from the entire comparison history."""
    def readings(grid):
        levels = chart(grid)[2:]
        values = []
        for i, parts in enumerate([1, 1, 2, len(grid)]):
            totals = [sum(r[j] for r in grid[b*len(grid)//parts:(b+1)*len(grid)//parts])
                      for b in range(parts) for j in range(len(grid[0]))]
            values.append([row(totals), *levels[:i]])
        return values

    def similarity(views, weights):
        raw, *areas = gram(views, weights)
        return release(raw+release(sum(areas), len(areas)), 2) if areas else raw

    def decide(events):
        wins = losses = 0
        last = 0
        for i, (a, b) in enumerate(events, 1):
            if a != b:
                wins += a
                losses += b
                last = i
            if i >= 2*last:
                wins = losses = 0
        return wins > losses + (wins+losses).bit_length()

    rows = [readings([[5, 0] if a == 'a' else [0, 5] for a in word for _ in range(2)])
            for word in ('abba', 'baab')]
    votes = [[] for _ in rows[0]]
    # Two labels give opposite coefficients. Store only the first.
    bank = [[[0]*len(v) for v in arms] for arms in rows[0]]
    remaining = 0
    actions = []
    for t in range(96):
        if not remaining:
            held = bank
            remaining = (t+1).bit_length()
        remaining -= 1
        truth = t%2 if t < 16 or t >= 80 else 0
        kept = 0
        for j in range(1, len(bank)):
            if decide(zip(votes[j], votes[kept])):
                kept = j
        current = rows[t%2]
        actions.append(str(kept))
        fresh = []
        for j, views in enumerate(current):
            votes[j].append(int(similarity(views, held[j]) < 0) == truth)
            score = similarity(views, bank[j])
            debt = max(0, Q + (2 if truth else -2)*score)
            self = similarity(views, views)
            amount = (((debt+1)//2)*Q+self-1)//self if self else 0
            fresh.append([[w + release(v*amount*(-1 if truth else 1), Q) for v, w in zip(vec, old)]
                          for vec, old in zip(views, bank[j])])
        bank = fresh
    print('preserved', ''.join(actions))


def comparisons():
    """Each port keeps a row against all other ports, in signed coordinates."""
    names, edges, winners = [], {}, []
    unit = Q+1
    for i in range(79):
        x = [(i*j+j*j+i*i*j*j) % 37 if i else 0 for j in range(48)]
        r, _, *a = chart([x[k:k+3] for k in range(0, 48, 3)])
        u = isqrt(len(a)*unit*unit)
        z = row([b*u for b in r]+[b*unit for b in sum(a, [])])
        def response(w):
            return release(sum(b*release(v, unit) for b, v in zip(z, w)), unit)
        m = {e: response(w) for e, w in edges.items()}
        def rank(y):
            values = [m[y, j] for j in names if j != y]
            return sum(v > 0 for v in values), -sum(v < 0 for v in values), sum(values)
        winners.append(str(max(names, key=rank)) if names else '-')
        y = [9, 5, 4, 8, 2][(i+i//5) % 5]
        if y not in names:
            for j in names:
                edges[y,j] = [0]*len(z)
                edges[j,y] = [0]*len(z)
            names.append(y)
        for j in names:
            if j == y:
                continue
            step = min(unit, max(0, (unit-m.get((y,j), 0)+1)//2))
            edges[y,j] = [w+step*b for w, b in zip(edges[y,j], z)]
            edges[j,y] = [w-step*b for w, b in zip(edges[j,y], z)]
    lo = sum(abs(v) % unit for a,b in edges if a > b for v in edges[a,b])
    print("comparisons", "".join(winners), "phase", lo)


def apportion():
    lengths = [2, 0, 1, 5, 3, 2]
    total = sum(lengths)
    budget, phase = 37, 1
    points = [phase + budget*sum(lengths[:i]) for i in range(len(lengths)+1)]
    print("quota", *[y//total - x//total for x, y in zip(points, points[1:])],
          "phase", points[-1] % total)


def main():
    x = [[(i*i+j*3+i*j*j) % 11 for j in range(3)] for i in range(9)]
    y = [[a+i+4*j for j, a in enumerate(r)] for i, r in enumerate(x)]
    z = x[::-1]
    comparisons()
    print('area', *area(x))
    print('reverse', *area(z))
    for v in [x, z, y]:
        print('contact', *gram(chart(x), chart(v)))
    assert chart(x)[1:] == chart(y)[1:]
    trial([x, z, y, [[0]*3]*9, x, z], [0, 1, 2, 0])
    preservation()
    apportion()


if __name__ == '__main__':
    main()
