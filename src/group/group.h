/* group.h: oriented count pairs (bipoles), cyclic/dihedral actions, subgroup folds, CRT tori, radix itinerary, and
 * Kirchhoff port equilibrium (docs/COMPLETE_ARCHITECTURE.md, docs/NETWORK.md module `group`).
 *
 * Whole numbers only. Zero floats, zero random draws, and zero signed types: direction is carried by which half-edge of an
 * oriented pair holds the excess (`fore` vs `back`), or by a boolean reflection on a dihedral ring. Swapping orientation swaps
 * `fore` and `back`, so neither polarity is privileged.
 *
 * Inline `Bipole` operations compile identically on host C23 and freestanding NVPTX (`__NVPTX__`).
 */
#ifndef GROUP_H
#define GROUP_H

#include "number/number.h"

#include <stdbool.h>

/* An oriented pair of non-negative counts (Grothendieck pair). After annihilation at least one half is zero. */
typedef struct { size_t fore, back; } Bipole;

static inline Bipole bipole_zero(void) { return (Bipole){0, 0}; }
static inline Bipole bipole_fore(size_t v) { return (Bipole){v, 0}; }
static inline Bipole bipole_back(size_t v) { return (Bipole){0, v}; }
static inline Bipole bipole_flip(Bipole x) { return (Bipole){x.back, x.fore}; }

/* Local annihilation: opposing counts cancel one-for-one. Writes the cancelled pair count to `*cancelled` if non-null. */
static inline Bipole bipole_cancel(Bipole x, size_t *cancelled) {
    size_t c = x.fore < x.back ? x.fore : x.back;
    if (cancelled) *cancelled = c;
    return (Bipole){x.fore - c, x.back - c};
}

static inline size_t bipole_mag(Bipole x) {
    return x.fore >= x.back ? x.fore - x.back : x.back - x.fore;
}

static inline size_t bipole_add_checked(size_t a, size_t b, const char *what) {
    size_t z;
#ifdef __NVPTX__
    (void)what;
    z = ckd_add(&z, a, b) ? SIZE_MAX : z;
#else
    HELD_ADD(&z, a, b, what);
#endif
    return z;
}

static inline size_t bipole_mul_checked(size_t a, size_t b, const char *what) {
    size_t z;
#ifdef __NVPTX__
    (void)what;
    z = ckd_mul(&z, a, b) ? SIZE_MAX : z;
#else
    if (ckd_mul(&z, a, b)) refuse(what);
#endif
    return z;
}

/* Sum with immediate cancellation (avoids intermediate overflow when opposite halves meet). */
static inline Bipole bipole_add(Bipole a, Bipole b, size_t *cancelled) {
    size_t c0 = 0, c1 = 0, c2 = 0;
    a = bipole_cancel(a, &c0);
    b = bipole_cancel(b, &c1);
    Bipole r;
    if (a.fore && b.back) {
        c2 = a.fore < b.back ? a.fore : b.back;
        r = (Bipole){a.fore - c2, b.back - c2};
    } else if (a.back && b.fore) {
        c2 = a.back < b.fore ? a.back : b.fore;
        r = (Bipole){b.fore - c2, a.back - c2};
    } else {
        r = (Bipole){bipole_add_checked(a.fore, b.fore, "a bipole sum"),
                     bipole_add_checked(a.back, b.back, "a bipole sum")};
    }
    if (cancelled) *cancelled = bipole_add_checked(bipole_add_checked(c0, c1, "cancelled mass"), c2, "cancelled mass");
    return r;
}

static inline Bipole bipole_sub(Bipole a, Bipole b) { return bipole_add(a, bipole_flip(b), NULL); }

/* Total order on oriented pairs without signed integers. */
static inline Way bipole_cmp(Bipole a, Bipole b) {
    Bipole d = bipole_sub(a, b);
    return d.fore ? ABOVE : d.back ? BELOW : SAME;
}

/* Sign-symmetric bilinear product: flip(a) * b == flip(a * b), flip(a) * flip(b) == a * b. */
static inline Bipole bipole_mul(Bipole a, Bipole b) {
    a = bipole_cancel(a, NULL);
    b = bipole_cancel(b, NULL);
    if (a.fore && b.fore) return bipole_fore(bipole_mul_checked(a.fore, b.fore, "a bipole product"));
    if (a.back && b.back) return bipole_fore(bipole_mul_checked(a.back, b.back, "a bipole product"));
    if (a.fore && b.back) return bipole_back(bipole_mul_checked(a.fore, b.back, "a bipole product"));
    if (a.back && b.fore) return bipole_back(bipole_mul_checked(a.back, b.fore, "a bipole product"));
    return bipole_zero();
}

/* Carried-remainder division by positive d: adds *rem to x, cancels, divides active half by d, stores exact remainder. */
static inline Bipole bipole_div_rem(Bipole x, size_t d, Bipole *rem) {
    Bipole t = rem ? bipole_add(x, *rem, NULL) : bipole_cancel(x, NULL);
    if (!d) return bipole_zero();
    if (t.fore) {
        if (rem) *rem = bipole_fore(t.fore % d);
        return bipole_fore(t.fore / d);
    }
    if (t.back) {
        if (rem) *rem = bipole_back(t.back % d);
        return bipole_back(t.back / d);
    }
    if (rem) *rem = bipole_zero();
    return bipole_zero();
}

/* Symmetric coincidence dead-zone gate: emits excess past threshold `theta` on whichever half exceeds it. */
static inline Bipole bipole_gate(Bipole x, size_t theta) {
    x = bipole_cancel(x, NULL);
    if (x.fore > theta) return bipole_fore(x.fore - theta);
    if (x.back > theta) return bipole_back(x.back - theta);
    return bipole_zero();
}

/* Symmetric clamp to [-cap, +cap] in oriented form. */
static inline Bipole bipole_clamp(Bipole x, size_t cap) {
    x = bipole_cancel(x, NULL);
    if (x.fore > cap) x.fore = cap;
    if (x.back > cap) x.back = cap;
    return x;
}

/* Conserved leak: releases `num/den` of `x` (returning released amount, updating `*x` to kept remainder) with carried `*rem`. */
static inline Bipole bipole_leak(Bipole *x, size_t num, size_t den, Bipole *rem) {
    Bipole scaled = bipole_mul(*x, bipole_fore(num));
    Bipole lost = bipole_div_rem(scaled, den, rem);
    size_t mag_x = bipole_mag(*x), mag_l = bipole_mag(lost);
    if (mag_l > mag_x) lost = *x;
    *x = bipole_sub(*x, lost);
    return lost;
}

#ifndef __NVPTX__

/* Cyclic ring Z/d with explicit winding count and dihedral orientation (no signed -1). */
typedef struct { size_t d, at; Count turns; bool reversed; } Cycle;

/* Element of the dihedral group D_d: q |-> (flip ? (d + shift - q) : (q + shift)) mod d. */
typedef struct { size_t shift; bool flip; } Dihedral;

/* Product of coprime rings (CRT torus). */
typedef struct { Cycle *ring; size_t k; } Torus;

size_t group_gcd(size_t a, size_t b);
size_t group_lcm(size_t a, size_t b);
void group_coset(size_t x, size_t m, size_t *coset, size_t *fibre);  /* x = fibre * m + coset */

void cycle_init(Cycle *g, size_t d, size_t at, bool reversed);
void cycle_free(Cycle *g);
void cycle_step(Cycle *g, size_t stride);                             /* moves along orientation, winding kept */
void cycle_reflect(Cycle *g);                                         /* reverses orientation without sign */

size_t dihedral_act(Dihedral g, size_t d, size_t q);
Dihedral dihedral_compose(Dihedral g1, Dihedral g2, size_t d);
Dihedral dihedral_inv(Dihedral g, size_t d);
size_t dihedral_meet_odd(size_t d, size_t b1, size_t b2);             /* unique q in Z/d solving 2q == b2 - b1 (d odd) */

size_t group_itinerary_step(size_t state, size_t radix, size_t q, size_t *digit); /* RadixItinerary: b*D = digit*q + next */

void torus_init(Torus *t, const size_t *dims, size_t k);              /* refuses if dims are not pairwise coprime */
void torus_free(Torus *t);
void torus_step(Torus *t, size_t stride);
void torus_index(Count *out, const Torus *t);                         /* unique joint CRT place below prod(dims) */

/* Kirchhoff water-filling equilibrium at P boundary ports: finds unique flow[0..p-1] >= 0 summing exactly to U minimizing
 * quadratic dissipation against oriented drives `drive[0..p-1]`. Shift-invariant, sign-symmetric, zero floats. */
void group_kirchhoff(const Bipole *drive, size_t p, size_t U, size_t *flow);

/* Rectified Kirchhoff port equilibrium: only ports with positive (`fore`) excitation emit flow (zero spontaneous leakage
 * onto unexcited or inhibited ports). If total positive excitation <= U, conserves U proportionally across excited ports;
 * if > U, runs exact water-filling on the positive cone with manifold pressure tau >= 0. */
void group_kirchhoff_rectified(const Bipole *drive, size_t p, size_t U, size_t *flow);

#endif
#endif
