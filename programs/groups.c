/* groups.c: verifies src/group against reference/GROUPS.txt (reference/group.py). */
#include "group/group.h"

#include <stdio.h>

int main(void) {
    /* 1. Bipole annihilation, sign-symmetry, bilinear product */
    Bipole a = {17, 5}, b = {3, 19};
    size_t c = 0;
    Bipole s = bipole_add(a, b, &c);
    Bipole p = bipole_mul(a, b);
    Bipole pf = bipole_mul(bipole_flip(a), b);
    Bipole pff = bipole_mul(bipole_flip(a), bipole_flip(b));
    Bipole fp = bipole_flip(p);
    printf("bipole add=(%zu,%zu) cancelled=%zu mul=(%zu,%zu) flip_eq=%d dbl_eq=%d\n",
           s.fore, s.back, c, p.fore, p.back,
           pf.fore == fp.fore && pf.back == fp.back,
           pff.fore == p.fore && pff.back == p.back);

    /* 2. Carried-remainder division zero-drift over 1000 steps */
    Bipole rem = bipole_zero(), tot_in = bipole_zero(), tot_q = bipole_zero();
    size_t d = 7;
    for (size_t t = 1; t <= 1000; t++) {
        Bipole x = (t % 5) ? bipole_fore(t * 3) : bipole_back(t * 2);
        tot_in = bipole_add(tot_in, x, NULL);
        Bipole q = bipole_div_rem(x, d, &rem);
        tot_q = bipole_add(tot_q, q, NULL);
    }
    Bipole check = bipole_add(bipole_mul(tot_q, bipole_fore(d)), rem, NULL);
    printf("carry_drift steps=1000 in=(%zu,%zu) q=(%zu,%zu) rem=(%zu,%zu) exact=%d\n",
           tot_in.fore, tot_in.back, tot_q.fore, tot_q.back, rem.fore, rem.back,
           check.fore == tot_in.fore && check.back == tot_in.back);

    /* 3. Conserved leak */
    Bipole cur = bipole_fore(1000), lrem = bipole_zero(), released = bipole_zero();
    for (size_t i = 0; i < 20; i++) {
        Bipole lost = bipole_leak(&cur, 1, 8, &lrem);
        released = bipole_add(released, lost, NULL);
    }
    Bipole rejoined = bipole_add(cur, released, NULL);
    printf("leak_conserved kept=(%zu,%zu) released=(%zu,%zu) exact=%d\n",
           cur.fore, cur.back, released.fore, released.back,
           rejoined.fore == 1000 && rejoined.back == 0);

    /* 4. Dihedral composition, inverse, and odd-ring opposite walkers */
    size_t dr = 11;
    Dihedral g1 = {4, true}, g2 = {7, false};
    Dihedral comp = dihedral_compose(g1, g2, dr);
    Dihedral inv1 = dihedral_inv(g1, dr);
    bool ok_comp = true, ok_inv = true;
    for (size_t q = 0; q < dr; q++) {
        if (dihedral_act(comp, dr, q) != dihedral_act(g1, dr, dihedral_act(g2, dr, q))) ok_comp = false;
        if (dihedral_act(inv1, dr, dihedral_act(g1, dr, q)) != q) ok_inv = false;
    }
    size_t b1 = 3, b2 = 8;
    size_t meet = dihedral_meet_odd(dr, b1, b2);
    bool ok_meet = dihedral_act((Dihedral){b1, false}, dr, meet) == dihedral_act((Dihedral){b2, true}, dr, meet);
    printf("dihedral d=%zu comp_ok=%d inv_ok=%d meet=%zu meet_ok=%d\n", dr, ok_comp, ok_inv, meet, ok_meet);

    /* 5. Subgroup fold & CRT torus */
    size_t dims[3] = {3, 5, 7};
    Torus T = {0};
    torus_init(&T, dims, 3);
    bool ok_torus = true;
    Count idx = {0};
    for (size_t step = 0; step < 105; step++) {
        torus_index(&idx, &T);
        size_t val = idx.n ? (size_t)idx.limb[0] : 0;
        if (val != step) ok_torus = false;
        torus_step(&T, 1);
    }
    count_free(&idx);
    torus_free(&T);
    printf("torus dims=3,5,7 gcd_12_18=%zu lcm_12_18=%zu span=105 ok=%d\n",
           group_gcd(12, 18), group_lcm(12, 18), ok_torus);

    /* 6. Radix itinerary */
    size_t state = 3472, digits[4];
    for (size_t i = 0; i < 4; i++) state = group_itinerary_step(state, 10, 9999, &digits[i]);
    printf("itinerary q=9999 S=3472 digits=%zu%zu%zu%zu return=%zu\n",
           digits[0], digits[1], digits[2], digits[3], state);

    /* 7. Kirchhoff water-filling equilibrium */
    Bipole drives[5] = {{0, 40}, {10, 0}, {110, 0}, {150, 0}, {80, 0}};
    Bipole shifted[5], shifted_back[5];
    for (size_t i = 0; i < 5; i++) {
        shifted[i] = bipole_add(drives[i], bipole_fore(37), NULL);
        shifted_back[i] = bipole_add(drives[i], bipole_back(91), NULL);
    }
    size_t f1[5], f2[5], f3[5];
    group_kirchhoff(drives, 5, 100, f1);
    group_kirchhoff(shifted, 5, 100, f2);
    group_kirchhoff(shifted_back, 5, 100, f3);
    size_t sum = 0;
    bool seq = true;
    for (size_t i = 0; i < 5; i++) {
        sum += f1[i];
        if (f1[i] != f2[i] || f1[i] != f3[i]) seq = false;
    }
    printf("kirchhoff U=100 flow=%zu,%zu,%zu,%zu,%zu sum=%zu shift_eq=%d\n",
           f1[0], f1[1], f1[2], f1[3], f1[4], sum, seq);

    /* 8. Rectified Kirchhoff current divider: positive cone conservation & scale invariance */
    Bipole scaled[5];
    for (size_t i = 0; i < 5; i++) scaled[i] = bipole_mul(drives[i], bipole_fore(3));
    size_t fr1[5], fr2[5];
    group_kirchhoff_rectified(drives, 5, 100, fr1);
    group_kirchhoff_rectified(scaled, 5, 100, fr2);
    size_t rsum = 0;
    bool rseq = true;
    for (size_t i = 0; i < 5; i++) {
        rsum += fr1[i];
        if (fr1[i] != fr2[i]) rseq = false;
    }
    printf("kirchhoff_rect U=100 flow=%zu,%zu,%zu,%zu,%zu sum=%zu scale_eq=%d\n",
           fr1[0], fr1[1], fr1[2], fr1[3], fr1[4], rsum, rseq);
    return 0;
}
