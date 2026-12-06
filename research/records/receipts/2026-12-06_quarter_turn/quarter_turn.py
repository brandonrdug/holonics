"""What the quarter turn fixes on a principally polarized abelian variety of dimension g (python3 -I quarter_turn.py; numpy).

1. Fourier acts on W = H^1(O) + H^0(T) (twists and translations, each a copy U of the tangent space once the polarization
   identifies them) as J(u, u') = (-u', u), and on the 2g^2 - g deformation directions of the derived category, the bivectors of W,
   as the second exterior power of J. Read: its trace, the two eigenspaces, and where the polarized directions (the symmetric
   tensors in U (x) U') and the directions that move the polarization off type (1,1) (the antisymmetric ones) fall.
2. On the two-torsion A[2] = F_2^(2g) with its Weil pairing e, the finite Fourier transform f^(p) = 2^-g sum_q (-1)^e(p,q) f(q).
   Read: the sign of each of the 2^(2g) quadratic forms with polar form e is carried to itself up to one sign, which is +1 on the
   even ones and -1 on the odd ones.
"""
import itertools
import numpy as np

print("1. the quarter turn on the bivectors of W")
print("   g  directions  trace  fixed  flipped  symmetric in fixed  antisymmetric in flipped  diagonal fixed  diagonal flipped")
for g in range(2, 7):
    n = 2 * g
    J = np.zeros((n, n), dtype=int)
    for i in range(g):
        J[g + i, i] = 1      # u in U goes to the same vector of U'
        J[i, g + i] = -1     # u' in U' goes to minus the same vector of U
    pairs = list(itertools.combinations(range(n), 2))
    idx = {p: k for k, p in enumerate(pairs)}
    M = np.zeros((len(pairs), len(pairs)), dtype=int)
    for (a, b), k in idx.items():
        # J e_a ^ J e_b
        ia, sa = int(np.nonzero(J[:, a])[0][0]), int(J[:, a].sum())
        ib, sb = int(np.nonzero(J[:, b])[0][0]), int(J[:, b].sum())
        s = sa * sb
        if ia > ib:
            ia, ib, s = ib, ia, -s
        M[idx[(ia, ib)], k] += s
    assert (M @ M == np.eye(len(pairs), dtype=int)).all()
    tr = int(np.trace(M))
    fixed, flipped = (len(pairs) + tr) // 2, (len(pairs) - tr) // 2

    def vec(terms):
        v = np.zeros(len(pairs), dtype=int)
        for (a, b), c in terms:
            v[idx[(a, b)]] += c
        return v

    sym = [vec([((i, g + j), 1), ((j, g + i), 1)]) for i in range(g) for j in range(i, g)]
    anti = [vec([((i, g + j), 1), ((j, g + i), -1)]) for i in range(g) for j in range(i + 1, g)]
    dplus = [vec([((i, j), 1), ((g + i, g + j), 1)]) for i in range(g) for j in range(i + 1, g)]
    dminus = [vec([((i, j), 1), ((g + i, g + j), -1)]) for i in range(g) for j in range(i + 1, g)]
    ok = lambda vs, s: sum(int((M @ v == s * v).all()) for v in vs)
    print(f"   {g}  {len(pairs):10d}  {tr:5d}  {fixed:5d}  {flipped:7d}  {ok(sym, 1):9d} of {len(sym):2d}"
          f"  {ok(anti, -1):15d} of {len(anti):2d}  {ok(dplus, 1):8d} of {len(dplus):2d}  {ok(dminus, -1):10d} of {len(dminus):2d}")

print()
print("2. the finite Fourier transform on the two-torsion")
print("   g  forms  carried to themselves  with sign +1  with sign -1  sum of a form's signs over the points")
for g in range(1, 5):
    pts = np.array(list(itertools.product((0, 1), repeat=2 * g)), dtype=int)
    a, b = pts[:, :g], pts[:, g:]
    e = (a @ b.T + b @ a.T) % 2
    H = (-1) ** e
    q0 = (a * b).sum(axis=1) % 2
    plus = minus = own = 0
    sums = set()
    for c in pts:
        f = (-1) ** ((q0 + pts @ c) % 2)
        fh = H @ f
        assert (fh % (2 ** g) == 0).all()
        fh //= 2 ** g
        if (fh == f).all():
            plus += 1; own += 1
        elif (fh == -f).all():
            minus += 1; own += 1
        sums.add(int(abs(f.sum())))
    print(f"   {g}  {len(pts):5d}  {own:21d}  {plus:12d}  {minus:12d}  {sorted(sums)}")
