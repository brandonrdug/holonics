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


def main():
    x = [[(i*i+j*3+i*j*j) % 11 for j in range(3)] for i in range(9)]
    y = [[a+i+4*j for j, a in enumerate(r)] for i, r in enumerate(x)]
    z = x[::-1]
    print('area', *area(x))
    print('reverse', *area(z))
    for v in [x, z, y]:
        print('contact', *gram(chart(x), chart(v)))
    assert chart(x)[1:] == chart(y)[1:]
    trial([x, z, y, [[0]*3]*9, x, z], [0, 1, 2, 0])


if __name__ == '__main__':
    main()
