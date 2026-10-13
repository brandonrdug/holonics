"""Exact checks of the hourglass record's identities (October 9).

Rational-function identities are sampled at random rationals using exact Fraction arithmetic.
The script does not certify distinct valid points or polynomial degree bounds; agreement is
finite consistency evidence rather than a proof. Multivariable identities are also consistency
reads. The source-bound focused Lean owners
(`Geometry/KasnerShear`, `Mathematics/Comma`) carry the proofs.
"""
from fractions import Fraction as F
import random

random.seed(1)


def kasner(u):
    d = u * u + u + 1
    return [-u / d, (u + 1) / d, u * (u + 1) / d]


def shear_R(p):
    s = [x - F(1, 3) for x in p]
    return -s[0] * s[1] * s[2]


def legendre_j(lam):
    return 256 * (1 - lam + lam * lam) ** 3 / (lam * lam * (1 - lam) ** 2)


points = [F(random.randint(-500, 500), random.randint(1, 97)) for _ in range(60)]
points = [u for u in points if u not in (0, -1)]
for u in points:
    p = kasner(u)
    d = u * u + u + 1
    assert sum(p) == 1 and sum(x * x for x in p) == 1
    s = [x - F(1, 3) for x in p]
    Q = -F(1, 2) * sum(x * x for x in s)
    R = shear_R(p)
    assert Q == F(-1, 3)
    j = legendre_j(-u)
    assert j * (27 * R + 2) == 6912 == 2**8 * 3**3
    V = (p[0] - p[1]) * (p[1] - p[2]) * (p[2] - p[0])
    assert V == u * (u + 1) * (u + 2) * (u - 1) * (2 * u + 1) / d**3
    D = Q**3 + F(27, 4) * R * R
    assert D == -V * V / 4 == -256 * (j - 1728) / j**2
    assert kasner(1 / u) == [p[0], p[2], p[1]] and kasner(-1 - u) == [p[1], p[0], p[2]]
assert shear_R(kasner(F(1))) == F(2, 27) and shear_R(kasner(F(0))) == F(-2, 27)

for _ in range(40):
    Q = F(random.randint(-50, 50), random.randint(1, 30))
    R = F(random.randint(-50, 50), random.randint(1, 30))
    assert 3 * Q * Q * (-3 * R) + F(27, 2) * R * F(2, 3) * Q * Q == 0
    assert R * R == 4 * (-Q / 3) ** 3 + 4 * (Q**3 + F(27, 4) * R * R) / 27
for _ in range(40):  # restricted Euler on diagonal traceless rates
    a = F(random.randint(-9, 9), random.randint(1, 7))
    b = F(random.randint(-9, 9), random.randint(1, 7))
    e = [a, b, -a - b]
    t2 = sum(x * x for x in e)
    de = [-x * x + t2 / 3 for x in e]
    Q, R = -t2 / 2, -e[0] * e[1] * e[2]
    assert -sum(x * y for x, y in zip(e, de)) == -3 * R
    assert -(de[0] * e[1] * e[2] + e[0] * de[1] * e[2] + e[0] * e[1] * de[2]) == F(2, 3) * Q * Q
for _ in range(40):  # Newman H_t = -H_zz gives v_t + v v_z = -v_zz for v = 2 H_z / H, on jets
    H0, H1, H2, H3 = [F(random.randint(-20, 20), random.randint(1, 9)) for _ in range(4)]
    if H0 == 0:
        continue
    v = 2 * H1 / H0
    vz = 2 * (H2 * H0 - H1**2) / H0**2
    vzz = 2 * (H3 * H0**2 - 3 * H2 * H1 * H0 + 2 * H1**3) / H0**3
    vt = 2 * (-H3 * H0 + H1 * H2) / H0**2
    assert vt + v * vz + vzz == 0
for _ in range(40):  # X = aH + yK + zJ: X^2 = (a^2 + y^2 - z^2) 1 and -det X = a^2 + y^2 - z^2
    a, y, z = [F(random.randint(-9, 9)) for _ in range(3)]
    X = [[a, y - z], [y + z, -a]]
    q = a * a + y * y - z * z
    sq = [[sum(X[i][k] * X[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    assert sq == [[q, 0], [0, q]] and -(X[0][0] * X[1][1] - X[0][1] * X[1][0]) == q

val = (12, 19, 28)
syntonic, pythagorean, diesis = (-4, 4, -1), (-19, 12, 0), (-7, 0, 3)
for m in (syntonic, pythagorean, diesis):
    assert sum(i * j for i, j in zip(val, m)) == 0
cross = (
    syntonic[1] * pythagorean[2] - syntonic[2] * pythagorean[1],
    syntonic[2] * pythagorean[0] - syntonic[0] * pythagorean[2],
    syntonic[0] * pythagorean[1] - syntonic[1] * pythagorean[0],
)
assert cross == val
assert tuple(b - 3 * a for a, b in zip(syntonic, pythagorean)) == diesis
roots = [F(1)]
for step in (F(5, 6), F(4, 3), F(4, 3), F(2, 3)):
    roots.append(roots[-1] * step)
assert roots == [1, F(5, 6), F(10, 9), F(40, 27), F(80, 81)]
assert F(256, 243) ** 2 * F(531441, 524288) == F(9, 8)
print("all hourglass identities hold exactly;", len(points), "Kasner points")
