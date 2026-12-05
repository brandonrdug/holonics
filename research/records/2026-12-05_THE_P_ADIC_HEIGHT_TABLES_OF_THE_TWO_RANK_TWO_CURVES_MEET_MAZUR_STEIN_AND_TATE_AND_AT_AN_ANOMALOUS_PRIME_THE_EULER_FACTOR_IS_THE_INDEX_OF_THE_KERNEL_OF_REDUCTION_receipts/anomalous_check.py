"""433a1 at the anomalous prime 5: the kernel of reduction to the 5-part of E(F_5) has 5-integral heights."""
from fractions import Fraction as F
from padic_heights import Curve, short_E2, height, digits, red, vp

E = Curve([1, 0, 0, 0, 1]); P1, P2 = (F(0), F(1)), (F(-1), F(1)); p = 5


def red_pt(P):
    if P is None or vp(P[0], p) < 0:
        return None
    return (int(P[0].numerator * pow(P[0].denominator, -1, p) % p), int(P[1].numerator * pow(P[1].denominator, -1, p) % p))


def five_part(P):  # 2*P reduced mod 5 lies in the 5-part of E(F_5) (order 10 = 2 * 5)
    return red_pt(E.mul(2, P))


g = five_part(P1)
mult = {}
Q = None
for k in range(5):
    mult[red_pt(Q)] = k
    Q = E.add(Q, E.mul(2, P1))
print("lambda(P1) = 1 (generator 2*P1 mod 5 =", g, "), lambda(P2) =", mult[five_part(P2)])
Pk = E.add(P2, E.neg(E.mul(2, P1)))
print("P' = P2 - 2 P1 =", Pk, "; lambda(P') =", mult[five_part(Pk)])
e2, _ = short_E2(E, p, 14)
h1, m1 = height(E, P1, p, e2, 8)
hk, mk = height(E, Pk, p, e2, 8)
hs, ms = height(E, E.add(P1, Pk), p, e2, 8)
pair = red(hs - h1 - hk, p)
print(f"m(P') = {mk}; <P',P'> = 2h(P') = {digits(2 * hk, p, 6)}")
print(f"<P1,P'> = {digits(pair, p, 6)}")
print(f"Reg from the basis P1, P' = {digits(red(4 * h1 * hk - pair * pair, p), p, 6)}")
