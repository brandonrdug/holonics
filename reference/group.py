#!/usr/bin/env python3
"""Independent integer reference for src/group (bipoles, dihedral rings, CRT tori, radix itinerary, Kirchhoff equilibrium).

Pure Python arbitrary-precision integers only: no float, no true division, no random draw.
"""


def cancel(a, b):
    c = a if a < b else b
    return a - c, b - c, c


def bipole_add(x, y):
    return cancel(x[0] + y[0], x[1] + y[1])


def bipole_flip(x):
    return (x[1], x[0])


def bipole_mul(x, y):
    f, b, _ = cancel(x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    return (f, b)


def bipole_div_rem(x, d, rem):
    f, b, _ = bipole_add(x, rem)
    if f:
        return (f // d, 0), (f % d, 0)
    if b:
        return (0, b // d), (0, b % d)
    return (0, 0), (0, 0)


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def lcm(a, b):
    return (a // gcd(a, b)) * b if a and b else 0


def dihedral_act(shift, flip, d, q):
    s, r = shift % d, q % d
    return (d + s - r) % d if flip else (r + s) % d


def dihedral_compose(g1, g2, d):
    s1, f1 = g1[0] % d, g1[1]
    s2, f2 = g2[0] % d, g2[1]
    if not f1:
        return ((s1 + s2) % d, f2)
    return ((d + s1 - s2) % d, not f2)


def dihedral_inv(g, d):
    s, f = g[0] % d, g[1]
    return (s, True) if f else ((d - s) % d, False)


def kirchhoff(drives, U):
    vals = [x[0] - x[1] for x in drives]
    lo = min(vals)
    v = [x - lo for x in vals]
    p = len(v)
    ord_idx = sorted(range(p), key=lambda i: (-v[i], i))
    k, sum_active, sum_k = 1, v[ord_idx[0]], v[ord_idx[0]]
    for m in range(1, p):
        sum_k += v[ord_idx[m]]
        if sum_k < U + (m + 1) * v[ord_idx[m]]:
            k, sum_active = m + 1, sum_k
        else:
            break
    flow = [0] * p
    given = 0
    for i in range(k):
        idx = ord_idx[i]
        flow[idx] = (k * v[idx] + U - sum_active) // k
        given += flow[idx]
    for i in range(U - given):
        flow[ord_idx[i]] += 1
    return flow


def kirchhoff_rectified(drives, U):
    v = [cancel(x[0], x[1])[0] for x in drives]
    p = len(v)
    pos = [i for i in range(p) if v[i] > 0]
    if not pos:
        return kirchhoff(drives, U)
    pos.sort(key=lambda i: (-v[i], i))
    sum_pos = sum(v[i] for i in pos)
    flow = [0] * p
    given = 0
    for i in pos:
        flow[i] = (v[i] * U) // sum_pos
        given += flow[i]
    for r in range(U - given):
        flow[pos[r % len(pos)]] += 1
    return flow


def main():
    # 1. Bipole annihilation, sign-symmetry, bilinear product
    a, b = (17, 5), (3, 19)
    s_f, s_b, c = bipole_add(a, b)
    p = bipole_mul(a, b)
    pf = bipole_mul(bipole_flip(a), b)
    pff = bipole_mul(bipole_flip(a), bipole_flip(b))
    print(f"bipole add=({s_f},{s_b}) cancelled={c} mul=({p[0]},{p[1]}) flip_eq={int(pf == bipole_flip(p))} dbl_eq={int(pff == p)}")

    # 2. Carried-remainder division zero-drift over 1000 steps
    rem = (0, 0)
    tot_in = (0, 0)
    tot_q = (0, 0)
    d = 7
    for t in range(1, 1001):
        x = (t * 3, 0) if (t % 5) else (0, t * 2)
        tot_in = bipole_add(tot_in, x)[:2]
        q, rem = bipole_div_rem(x, d, rem)
        tot_q = bipole_add(tot_q, q)[:2]
    scaled_q = bipole_mul(tot_q, (d, 0))
    check = bipole_add(scaled_q, rem)[:2]
    print(f"carry_drift steps=1000 in=({tot_in[0]},{tot_in[1]}) q=({tot_q[0]},{tot_q[1]}) rem=({rem[0]},{rem[1]}) exact={int(check == tot_in)}")

    # 3. Conserved leak: kept + released == original at every step
    cur, lrem, released = (1000, 0), (0, 0), (0, 0)
    for _ in range(20):
        lost, lrem = bipole_div_rem(bipole_mul(cur, (1, 0)), 8, lrem)
        cur = bipole_add(cur, bipole_flip(lost))[:2]
        released = bipole_add(released, lost)[:2]
    rejoined = bipole_add(cur, released)[:2]
    print(f"leak_conserved kept=({cur[0]},{cur[1]}) released=({released[0]},{released[1]}) exact={int(rejoined == (1000, 0))}")

    # 4. Dihedral composition, inverse, and odd-ring opposite walkers (Navigators.lean)
    d_ring = 11
    g1, g2 = (4, True), (7, False)
    comp = dihedral_compose(g1, g2, d_ring)
    inv1 = dihedral_inv(g1, d_ring)
    ok_comp = all(dihedral_act(comp[0], comp[1], d_ring, q) == dihedral_act(g1[0], g1[1], d_ring, dihedral_act(g2[0], g2[1], d_ring, q)) for q in range(d_ring))
    ok_inv = all(dihedral_act(inv1[0], inv1[1], d_ring, dihedral_act(g1[0], g1[1], d_ring, q)) == q for q in range(d_ring))
    b1, b2 = 3, 8
    diff = (b2 - b1) % d_ring
    meet = (diff * ((d_ring + 1) // 2)) % d_ring
    ok_meet = ((b1 + meet) % d_ring) == ((b2 - meet) % d_ring)
    print(f"dihedral d={d_ring} comp_ok={int(ok_comp)} inv_ok={int(ok_inv)} meet={meet} meet_ok={int(ok_meet)}")

    # 5. Subgroup fold & CRT torus (PairResonance, ResidueStacks, CrossingsAndFolds)
    dims = (3, 5, 7)
    prod = 3 * 5 * 7
    ok_torus = True
    for step in range(prod):
        residues = (step % 3, step % 5, step % 7)
        if residues != (step % dims[0], step % dims[1], step % dims[2]):
            ok_torus = False
    print(f"torus dims=3,5,7 gcd_12_18={gcd(12, 18)} lcm_12_18={lcm(12, 18)} span={prod} ok={int(ok_torus)}")

    # 6. Radix itinerary (RadixItinerary.lean: 9999 emits digits of S = 3472)
    state, digits = 3472, []
    for _ in range(4):
        digits.append((10 * state) // 9999)
        state = (10 * state) % 9999
    print(f"itinerary q=9999 S=3472 digits={''.join(str(x) for x in digits)} return={state}")

    # 7. Kirchhoff water-filling equilibrium: conservation, sparsity, shift invariance
    drives = [(0, 40), (10, 0), (110, 0), (150, 0), (80, 0)]
    U = 100
    f1 = kirchhoff(drives, U)
    shifted = [bipole_add(x, (37, 0))[:2] for x in drives]
    f2 = kirchhoff(shifted, U)
    shifted_back = [bipole_add(x, (0, 91))[:2] for x in drives]
    f3 = kirchhoff(shifted_back, U)
    print(f"kirchhoff U={U} flow={','.join(str(x) for x in f1)} sum={sum(f1)} shift_eq={int(f1 == f2 and f1 == f3)}")

    # 8. Rectified Kirchhoff current divider: positive cone conservation & scale invariance
    fr1 = kirchhoff_rectified(drives, U)
    scaled = [bipole_mul(x, (3, 0)) for x in drives]
    fr2 = kirchhoff_rectified(scaled, U)
    print(f"kirchhoff_rect U={U} flow={','.join(str(x) for x in fr1)} sum={sum(fr1)} scale_eq={int(fr1 == fr2)}")


if __name__ == "__main__":
    main()
