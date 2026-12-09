/* group.c: cyclic/dihedral groups, subgroup folds, CRT tori, radix itinerary, and Kirchhoff port equilibrium (group.h). */
#include "group/group.h"

#include <stdlib.h>
#include <string.h>

size_t group_gcd(size_t a, size_t b) {
    while (b) {
        size_t r = a % b;
        a = b, b = r;
    }
    return a;
}

size_t group_lcm(size_t a, size_t b) {
    if (!a || !b) return 0;
    size_t g = group_gcd(a, b), q = a / g, z;
    if (ckd_mul(&z, q, b)) refuse("a group lcm");
    return z;
}

void group_coset(size_t x, size_t m, size_t *coset, size_t *fibre) {
    if (!m) refuse("a zero subgroup modulus");
    if (coset) *coset = x % m;
    if (fibre) *fibre = x / m;
}

void cycle_init(Cycle *g, size_t d, size_t at, bool reversed) {
    if (!d) refuse("a zero ring");
    *g = (Cycle){d, at % d, {0}, reversed};
}

void cycle_free(Cycle *g) {
    count_free(&g->turns);
    *g = (Cycle){0};
}

void cycle_step(Cycle *g, size_t stride) {
    if (!g->d) refuse("a zero ring");
    size_t full = stride / g->d, rem = stride % g->d;
    if (full) count_add_small(&g->turns, full);
    if (!rem) return;
    if (!g->reversed) {
        if (g->at + rem >= g->d) count_add_small(&g->turns, 1), g->at = g->at + rem - g->d;
        else g->at += rem;
    } else {
        if (rem > g->at) count_add_small(&g->turns, 1), g->at = g->d - (rem - g->at);
        else g->at -= rem;
    }
}

void cycle_reflect(Cycle *g) { g->reversed = !g->reversed; }

size_t dihedral_act(Dihedral g, size_t d, size_t q) {
    if (!d) refuse("a zero ring");
    size_t s = g.shift % d, r = q % d;
    if (!g.flip) return (r + s) % d;
    return (d + s - r) % d;
}

/* Composition: (g1 o g2)(q) = g1(g2(q)).
 * If g1.flip == false: g1(g2(q)) = (g2(q) + s1) mod d => shift = (s2 + s1) mod d, flip = g2.flip.
 * If g1.flip == true:  g1(g2(q)) = (s1 - g2(q)) mod d => shift = (d + s1 - s2) mod d, flip = !g2.flip. */
Dihedral dihedral_compose(Dihedral g1, Dihedral g2, size_t d) {
    if (!d) refuse("a zero ring");
    size_t s1 = g1.shift % d, s2 = g2.shift % d;
    if (!g1.flip) return (Dihedral){(s1 + s2) % d, g2.flip};
    return (Dihedral){(d + s1 - s2) % d, !g2.flip};
}

Dihedral dihedral_inv(Dihedral g, size_t d) {
    if (!d) refuse("a zero ring");
    size_t s = g.shift % d;
    if (g.flip) return (Dihedral){s, true};       /* every reflection is its own inverse */
    return (Dihedral){s ? d - s : 0, false};
}

size_t dihedral_meet_odd(size_t d, size_t b1, size_t b2) {
    if (!d || !(d & 1)) refuse("opposite walkers on an even or empty ring");
    size_t diff = ring_ahead(d, b1 % d, b2 % d);
    size_t half = (d >> 1) + 1;                   /* multiplicative inverse of 2 mod odd d: 2 * ((d+1)/2) == 1 mod d */
    size_t prod;
    if (ckd_mul(&prod, diff, half)) {
        Count a = {0}, b = {0}, p = {0};
        count_of(&a, diff), count_of(&b, half), count_multiply(&p, &a, &b);
        size_t out = count_modulo_small(&p, d);
        count_free(&a), count_free(&b), count_free(&p);
        return out;
    }
    return prod % d;
}

size_t group_itinerary_step(size_t state, size_t radix, size_t q, size_t *digit) {
    if (!q || !radix) refuse("a zero itinerary ring");
    size_t prod;
    if (ckd_mul(&prod, state, radix)) {
        Count a = {0}, b = {0}, p = {0}, m = {0}, quo = {0}, rem = {0};
        count_of(&a, state), count_of(&b, radix), count_of(&m, q);
        count_multiply(&p, &a, &b), count_divide(&quo, &rem, &p, &m);
        size_t d_out = quo.n ? (size_t)quo.limb[0] : 0;
        size_t r_out = rem.n ? (size_t)rem.limb[0] : 0;
        count_free(&a), count_free(&b), count_free(&p), count_free(&m), count_free(&quo), count_free(&rem);
        if (digit) *digit = d_out;
        return r_out;
    }
    if (digit) *digit = prod / q;
    return prod % q;
}

void torus_init(Torus *t, const size_t *dims, size_t k) {
    if (k && !residues_coprime(dims, k)) refuse("torus rings are not coprime");
    t->k = k;
    t->ring = k ? nought(k, sizeof *t->ring) : NULL;
    for (size_t i = 0; i < k; i++) cycle_init(&t->ring[i], dims[i], 0, false);
}

void torus_free(Torus *t) {
    for (size_t i = 0; i < t->k; i++) cycle_free(&t->ring[i]);
    free(t->ring);
    *t = (Torus){0};
}

void torus_step(Torus *t, size_t stride) {
    for (size_t i = 0; i < t->k; i++) cycle_step(&t->ring[i], stride);
}

void torus_index(Count *out, const Torus *t) {
    if (!t->k) { count_of(out, 0); return; }
    size_t *r = nought(t->k, sizeof *r), *m = nought(t->k, sizeof *m);
    for (size_t i = 0; i < t->k; i++) r[i] = t->ring[i].at, m[i] = t->ring[i].d;
    residues_join(out, r, m, t->k);
    free(r), free(m);
}

/* Deterministic insertion/merge sort by descending v[idx], ties broken by smaller index. */
static void sort_desc(size_t *ord, size_t *tmp, const size_t *v, size_t n) {
    for (size_t width = 1; width < n; width <<= 1) {
        for (size_t lo = 0; lo < n; lo += (width << 1)) {
            size_t mid = lo + width < n ? lo + width : n;
            size_t hi = lo + (width << 1) < n ? lo + (width << 1) : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                size_t a = ord[i], b = ord[j];
                if (v[a] > v[b] || (v[a] == v[b] && a < b)) tmp[k++] = ord[i++];
                else tmp[k++] = ord[j++];
            }
            while (i < mid) tmp[k++] = ord[i++];
            while (j < hi) tmp[k++] = ord[j++];
        }
        memcpy(ord, tmp, n * sizeof *ord);
    }
}

void group_kirchhoff(const Bipole *drive, size_t p, size_t U, size_t *flow) {
    if (!p) return;
    if (!U) { memset(flow, 0, p * sizeof *flow); return; }
    Bipole lo = drive[0];
    for (size_t i = 1; i < p; i++)
        if (bipole_cmp(drive[i], lo) == BELOW) lo = drive[i];
    size_t *v = nought(p, sizeof *v), *ord = nought(p, sizeof *ord), *tmp = nought(p, sizeof *tmp);
    for (size_t i = 0; i < p; i++) v[i] = bipole_sub(drive[i], lo).fore, ord[i] = i;
    sort_desc(ord, tmp, v, p);

    /* Find largest active support k >= 1 such that sum_{j<k} v[ord[j]] < U + k * v[ord[k-1]]. */
    size_t k = 1, sum_active = v[ord[0]], sum_k = v[ord[0]];
    for (size_t m = 1; m < p; m++) {
        size_t next_sum, next_k = m + 1, bound;
        HELD_ADD(&next_sum, sum_k, v[ord[m]], "kirchhoff prefix sum");
        sum_k = next_sum;
        if (ckd_mul(&bound, next_k, v[ord[m]])) {
            k = next_k, sum_active = sum_k;
            continue;
        }
        size_t rhs;
        if (ckd_add(&rhs, U, bound) || sum_k < rhs) k = next_k, sum_active = sum_k;
        else break;
    }

    /* Exact conserved allocation: num_i = k * v[ord[i]] + U - sum_active >= 1 for all i < k. */
    memset(flow, 0, p * sizeof *flow);
    size_t given = 0;
    for (size_t i = 0; i < k; i++) {
        size_t idx = ord[i], kv, lhs;
        if (ckd_mul(&kv, k, v[idx]) || ckd_add(&lhs, kv, U)) {
            Count a = {0}, b = {0}, pr = {0}, u = {0}, sa = {0}, num = {0}, kk = {0}, quo = {0}, rem = {0};
            Way w;
            count_of(&a, k), count_of(&b, v[idx]), count_of(&u, U), count_of(&sa, sum_active), count_of(&kk, k);
            count_multiply(&pr, &a, &b), count_add(&pr, &pr, &u), count_difference(&num, &w, &pr, &sa);
            count_divide(&quo, &rem, &num, &kk);
            flow[idx] = quo.n ? (size_t)quo.limb[0] : 0;
            count_free(&a), count_free(&b), count_free(&pr), count_free(&u), count_free(&sa);
            count_free(&num), count_free(&kk), count_free(&quo), count_free(&rem);
        } else {
            flow[idx] = (lhs - sum_active) / k;
        }
        HELD_ADD(&given, given, flow[idx], "kirchhoff total flow");
    }
    /* Distribute exact remainder (< k) deterministically to the top-potential active ports. */
    size_t rem = U - given;
    for (size_t i = 0; i < rem; i++) flow[ord[i]]++;
    free(v), free(ord), free(tmp);
}

void group_kirchhoff_rectified(const Bipole *drive, size_t p, size_t U, size_t *flow) {
    if (!p) return;
    memset(flow, 0, p * sizeof *flow);
    if (!U) return;

    size_t *v = nought(p, sizeof *v), *ord = nought(p, sizeof *ord), *tmp = nought(p, sizeof *tmp);
    size_t n_pos = 0, sum_pos = 0;
    for (size_t i = 0; i < p; i++) {
        Bipole d = bipole_cancel(drive[i], NULL);
        v[i] = d.fore;
        if (v[i]) {
            ord[n_pos++] = i;
            HELD_ADD(&sum_pos, sum_pos, v[i], "rectified excitation sum");
        }
    }
    if (!n_pos) {
        /* No port has positive excitation: fall back to exact unrectified Kirchhoff equilibrium. */
        free(v), free(ord), free(tmp);
        group_kirchhoff(drive, p, U, flow);
        return;
    }

    /* Exact linear Kirchhoff current divider on the positive excitation cone: flow[i] = U * v[i] / sum_pos.
     * Globally Lyapunov-contractive to calibrated P(p|context), scale-invariant, zero baseline inversion. */
    sort_desc(ord, tmp, v, n_pos);
    size_t given = 0;
    for (size_t i = 0; i < n_pos; i++) {
        size_t idx = ord[i], prod;
        if (ckd_mul(&prod, v[idx], U)) {
            Count a = {0}, b = {0}, pr = {0}, sp = {0}, quo = {0}, rem = {0};
            count_of(&a, v[idx]), count_of(&b, U), count_of(&sp, sum_pos);
            count_multiply(&pr, &a, &b), count_divide(&quo, &rem, &pr, &sp);
            flow[idx] = quo.n ? (size_t)quo.limb[0] : 0;
            count_free(&a), count_free(&b), count_free(&pr), count_free(&sp), count_free(&quo), count_free(&rem);
        } else {
            flow[idx] = prod / sum_pos;
        }
        HELD_ADD(&given, given, flow[idx], "rectified total flow");
    }
    size_t rem = U - given;
    for (size_t i = 0; i < rem; i++) flow[ord[i % n_pos]]++;
    free(v), free(ord), free(tmp);
}
