/* number.c: counts and the closings of a graph of places (number.h). */
#include "number.h"

#include <stdbit.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;   /* one product of two places, or a place carried into the next */

static void reserve(Count *x, u32 need) { x->limb = room_for(x->limb, &x->cap, need, sizeof *x->limb); }

static void trim(Count *x) { while (x->n && !x->limb[x->n - 1]) x->n--; }

static void take(Count *z, Count *t) { free(z->limb); *z = *t; }   /* z becomes the count t held, which its maker gives up */

void count_free(Count *x) { free(x->limb); *x = (Count){0}; }

void count_of(Count *x, u64 v) {
    x->n = 0;
    if (v) reserve(x, 1), x->limb[0] = v, x->n = 1;
}

void count_copy(Count *z, const Count *a) {
    if (z == a) return;
    reserve(z, a->n);
    if (a->n) memcpy(z->limb, a->limb, (size_t)a->n * sizeof *a->limb);
    z->n = a->n;
}

u64 count_width(const Count *x) {
    if (!x->n) return 0;
    u64 w = 64 * (u64)(x->n - 1);
    for (u64 top = x->limb[x->n - 1]; top; top >>= 1) w++;
    return w;
}

int count_bit(const Count *x, u64 k) { return k / 64 < x->n ? (int)(x->limb[k / 64] >> (k % 64) & 1) : 0; }

Way count_order(const Count *a, const Count *b) {
    if (a->n != b->n) return a->n < b->n ? BELOW : ABOVE;
    for (u32 i = a->n; i--;)
        if (a->limb[i] != b->limb[i]) return a->limb[i] < b->limb[i] ? BELOW : ABOVE;
    return SAME;
}

/* A sum: place by place, each carry into the next place; the width is the wider one's, plus one where the last carry leaves it. */
void count_add(Count *z, const Count *a, const Count *b) {
    if (a->n < b->n) { const Count *t = a; a = b, b = t; }
    Count s = {0};
    reserve(&s, a->n + 1);
    u64 carry = 0;
    for (u32 i = 0; i < a->n; i++) {
        u64 x = a->limb[i], y = i < b->n ? b->limb[i] : 0, t = x + y, c = t < x, u = t + carry;
        c += u < t;
        s.limb[i] = u, carry = c;
    }
    s.limb[a->n] = carry, s.n = a->n + 1;
    trim(&s), take(z, &s);
}

void count_add_small(Count *z, u64 k) {
    reserve(z, z->n + 1);
    for (u32 i = 0; k && i < z->n; i++) {
        u64 t = z->limb[i] + k;
        k = t < k, z->limb[i] = t;
    }
    if (k) z->limb[z->n++] = k;
}

/* A difference has no sign: the larger less the smaller, with the way a lay from b kept beside it. */
void count_difference(Count *z, Way *way, const Count *a, const Count *b) {
    *way = count_order(a, b);
    if (*way == BELOW) { const Count *t = a; a = b, b = t; }
    Count s = {0};
    reserve(&s, a->n);
    u64 borrow = 0;
    for (u32 i = 0; i < a->n; i++) {
        u64 x = a->limb[i], y = i < b->n ? b->limb[i] : 0, t = x - y, c = x < y, u = t - borrow;
        c += t < borrow;
        s.limb[i] = u, borrow = c;
    }
    s.n = a->n;
    trim(&s), take(z, &s);
}

/* A product: every place of a by every place of b; the widths add. */
void count_multiply(Count *z, const Count *a, const Count *b) {
    Count s = {0};
    u32 n = a->n + b->n;
    reserve(&s, n);
    if (n) memset(s.limb, 0, (size_t)n * sizeof *s.limb);
    for (u32 i = 0; i < a->n; i++) {
        u64 carry = 0;
        for (u32 j = 0; j < b->n; j++) {
            u128 p = (u128)a->limb[i] * b->limb[j] + s.limb[i + j] + carry;
            s.limb[i + j] = (u64)p, carry = (u64)(p >> 64);
        }
        s.limb[i + b->n] = carry;
    }
    s.n = n;
    trim(&s), take(z, &s);
}

/* A release of k binary places: what is above them and what is below, both kept. */
void count_release(Count *q, Count *r, const Count *x, u64 k) {
    u64 whole = k / 64;
    u32 part = (u32)(k % 64);
    Count Q = {0}, R = {0};
    u64 rn = whole + (part != 0);
    if (rn > x->n) rn = x->n;
    reserve(&R, (u32)rn);
    if (rn) memcpy(R.limb, x->limb, (size_t)rn * sizeof *x->limb);
    if (part && whole < x->n) R.limb[whole] &= ((u64)1 << part) - 1;
    R.n = (u32)rn;
    if (whole < x->n) {
        u32 qn = x->n - (u32)whole;
        reserve(&Q, qn);
        for (u32 i = 0; i < qn; i++) {
            u64 at = whole + i, lo = x->limb[at] >> part;
            u64 hi = part && at + 1 < x->n ? x->limb[at + 1] << (64 - part) : 0;
            Q.limb[i] = lo | hi;
        }
        Q.n = qn;
    }
    trim(&Q), trim(&R);
    take(q, &Q), take(r, &R);
}

static void shift_in(Count *x, int bit) {   /* x 2 + bit */
    reserve(x, x->n + 1);
    u64 c = (u64)bit;
    for (u32 i = 0; i < x->n; i++) {
        u64 v = x->limb[i];
        x->limb[i] = v << 1 | c, c = v >> 63;
    }
    x->limb[x->n++] = c;
    trim(x);
}

/* A quotient by long division, one binary place at a time from the top: slow and plain, the check the folds below are held to. */
void count_divide(Count *q, Count *r, const Count *x, const Count *m) {
    if (!m->n) { fputs("number: a division by nought\n", stderr); exit(1); }
    Count Q = {0}, R = {0};
    reserve(&Q, x->n);
    if (x->n) memset(Q.limb, 0, (size_t)x->n * sizeof *Q.limb);
    Q.n = x->n;
    for (u64 k = count_width(x); k--;) {
        shift_in(&R, count_bit(x, k));
        if (count_order(&R, m) != BELOW) {
            Way way;
            count_difference(&R, &way, &R, m);
            Q.limb[k / 64] |= (u64)1 << (k % 64);
        }
    }
    trim(&Q);
    take(q, &Q), take(r, &R);
}

static u64 divide_small(Count *q, const Count *x, u64 m) {   /* q = x over m, returning the remainder; q may be x */
    u64 r = 0;
    for (u32 i = x->n; i--;) {
        u128 v = (u128)r << 64 | x->limb[i];
        if (q) q->limb[i] = (u64)(v / m);
        r = (u64)(v % m);
    }
    if (q) trim(q);
    return r;
}

u64 count_modulo_small(const Count *x, u64 m) { return divide_small(NULL, x, m); }

size_t count_decimal(char *out, size_t size, const Count *x) { /* ten, the reader's radix: a digit a division, the lowest first */
    Count t = {0};
    char *d = NULL;
    u32 n = 0, cap = 0;
    count_copy(&t, x);
    do d = room_for(d, &cap, n + 1, 1), d[n++] = (char)('0' + divide_small(&t, &t, 10)); while (t.n);
    for (u32 i = 0; i < n && i + 1 < size; i++) out[i] = d[n - 1 - i];
    if (size) out[n < size ? n : size - 1] = 0;
    count_free(&t), free(d);
    return n;
}

/* The closing edges of n places, each returning its winding.
 *
 * A path Z/2^n cuts: what lies above the n places is its winding.
 * A ring Z/(2^n - 1) closes its top onto its bottom: x = h 2^n + l = h (2^n - 1) + (h + l), so each fold counts h turns and leaves
 * h + l, until n places hold it; all n places full is nought, one turn more.
 * A twisted ring Z/(2^n + 1) comes back turned, so two of its turns make a ring of 2n places: 2^2n - 1 = (2^n + 1)(2^n - 1). It folds
 * by 2n as a ring does, counting 2^n - 1 of its own turns for each, and then takes its last half turn: y = d1 2^n + d0 =
 * d1 (2^n + 1) + d0 - d1, borrowing one turn when d1 is the larger. No sign enters: the half turn is a comparison and a crossing. */
void count_close(Count *winding, Count *residue, const Count *x, Edge e, u32 n) {
    Count w = {0}, y = {0}, h = {0}, l = {0}, t = {0};
    Way way;
    count_copy(&y, x);
    if (e == PATH) {
        count_release(&w, &y, &y, n);
    } else if (e == RING) {
        while (count_width(&y) > n) count_release(&h, &l, &y, n), count_add(&w, &w, &h), count_add(&y, &h, &l);
        int full = count_width(&y) == n;
        for (u32 k = 0; k < n && full; k++) full = count_bit(&y, k);
        if (full) count_add_small(&w, 1), count_of(&y, 0);
    } else {
        Count ones = {0}, one = {0};
        count_of(&one, 1);
        for (u32 k = 0; k < n; k++) shift_in(&ones, 1);                 /* 2^n - 1 */
        while (count_width(&y) > 2 * (u64)n)
            count_release(&h, &l, &y, 2 * (u64)n), count_multiply(&t, &h, &ones), count_add(&w, &w, &t), count_add(&y, &h, &l);
        count_release(&h, &l, &y, n);                                      /* y = h 2^n + l */
        if (count_order(&l, &h) != BELOW) {
            count_add(&w, &w, &h), count_difference(&y, &way, &l, &h);
        } else {
            count_difference(&t, &way, &h, &one), count_add(&w, &w, &t);   /* h - 1 turns */
            Count m = {0};
            count_add(&m, &ones, &one), count_add_small(&m, 1);            /* 2^n + 1 */
            count_difference(&t, &way, &m, &h), count_add(&y, &l, &t);     /* l + (2^n + 1 - h) */
            count_free(&m);
        }
        count_free(&ones), count_free(&one);
    }
    count_free(&h), count_free(&l), count_free(&t);
    take(winding, &w), take(residue, &y);
}

static u64 gcd(u64 a, u64 b) {
    while (b) { u64 t = a % b; a = b, b = t; }
    return a;
}

int residues_coprime(const u64 *m, u32 k) {
    for (u32 i = 0; i < k; i++)
        for (u32 j = i + 1; j < k; j++)
            if (gcd(m[i], m[j]) != 1) return 0;
    return 1;
}

void residues_of(u64 *r, const Count *x, const u64 *m, u32 k) {
    for (u32 i = 0; i < k; i++) r[i] = count_modulo_small(x, m[i]);
}

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }

/* The inverse of a on a ring of m places, by Euclid's algorithm with its coefficients kept on the ring, so none goes below nought. */
static u64 inverse(u64 a, u64 m) {
    u64 r0 = m, r1 = a % m, t0 = 0, t1 = 1;
    while (r1) {
        u64 q = r0 / r1, r2 = r0 - q * r1, t2 = (t0 + m - mulmod(q % m, t1, m)) % m;
        r0 = r1, r1 = r2, t0 = t1, t1 = t2;
    }
    return t0;
}

/* Joining residues (Garner): the count is c0 + m0 (c1 + m1 (c2 + ...)), a mixed-radix numeral whose radices are the rings. Each digit
 * is what ring i still lacks, carried round its ring by the inverse of the rings before it. */
void residues_join(Count *x, const u64 *r, const u64 *m, u32 k) {
    u64 *c = resized(NULL, k, sizeof *c);
    for (u32 i = 0; i < k; i++) {
        u64 v = 0, p = 1;
        for (u32 j = i; j--;) v = (c[j] + mulmod(m[j] % m[i], v, m[i])) % m[i];
        for (u32 j = 0; j < i; j++) p = mulmod(p, m[j] % m[i], m[i]);
        c[i] = mulmod((r[i] % m[i] + m[i] - v) % m[i], inverse(p, m[i]), m[i]);
    }
    Count t = {0}, radix = {0};
    count_of(&t, k ? c[k - 1] : 0);
    for (u32 j = k - 1; k && j--;) count_of(&radix, m[j]), count_multiply(&t, &t, &radix), count_add_small(&t, c[j]);
    count_free(&radix), free(c);
    take(x, &t);
}

void refuse(const char *what) {
    fprintf(stderr, "number: %s does not fit what holds it\n", what);
    exit(1);
}

void *resized(void *p, size_t n, size_t size) { size_t all; return ckd_mul(&all, n ? n : 1, size) || !(p = realloc(p, all)) ? refuse("memory"), NULL : p; }

void *nought(size_t n, size_t size) { void *p = calloc(n ? n : 1, size); return p ? p : (refuse("memory"), NULL); }

void *room_for(void *p, u32 *cap, size_t need, size_t size) { size_t c = stdc_bit_ceil(need); return need <= *cap ? p : c && (*cap = (u32)c) == c ? resized(p, c, size) : (refuse("a pool"), NULL); }

static Layout layout_of(const size_t *width, size_t none) {
    size_t used[SHAPE_FIELDS] = {0}, spans = 1;   /* the places taken of each span */
    Layout l = {0};
    for (size_t f = 0; f < SHAPE_FIELDS; f++) {
        size_t a = 0;
        l.none[f] = SIZE_MAX;
        if (!width[f]) continue;                 /* no places: nought */
        while (used[a] + width[f] > SPAN_PLACES) a++;
        spans += a == spans;
        l.at[f] = a, l.shift[f] = used[a], l.mask[f] = SIZE_MAX >> (sizeof(size_t) * CHAR_BIT - width[f]), used[a] += width[f];
        if (none >> f & 1) l.none[f] = l.mask[f];
    }
    l.lw = stdc_bit_width(spans - 1);
    return l;
}

Records records_of(size_t fields, size_t none) {
    size_t width[SHAPE_FIELDS] = {0};
    for (size_t f = 0; f < fields; f++) width[f] = 1;
    return (Records){NULL, layout_of(width, none), 0, 0};
}

void records_add(Records *p, size_t k) {
    size_t n;
    if (!k) return;
    HELD_ADD(&n, p->n, k, "a pool's records");
    if (n > p->cap) p->cap = stdc_bit_ceil(n), p->w = resized(p->w, p->cap << p->s.lw, sizeof *p->w);
    memset(p->w + (p->n << p->s.lw), 0, (k << p->s.lw) * sizeof *p->w);
    for (size_t j = p->n; j < n; j++)
        for (size_t f = 0; f < SHAPE_FIELDS; f++)
            if (p->s.none[f] == p->s.mask[f]) p->w[(j << p->s.lw) + p->s.at[f]] |= (span)p->s.mask[f] << p->s.shift[f];
    p->n = n;
}

void records_widen(Records *p, size_t f, size_t v) { /* a field that may hold none needs a place more where v sets every place */
    size_t width[SHAPE_FIELDS], none = 0;
    for (size_t e = 0; e < SHAPE_FIELDS; e++) width[e] = stdc_bit_width(p->s.mask[e]), none |= (size_t)(p->s.none[e] == p->s.mask[e]) << e;
    width[f] = stdc_bit_width(v) + ((none >> f & 1) && !(v & (v + 1)));
    if (width[f] > SPAN_PLACES) refuse("a field past its span");
    Records q = {nought(p->cap << layout_of(width, none).lw, sizeof *p->w), layout_of(width, none), p->n, p->cap};
    for (size_t j = 0; j < p->n; j++) {          /* each record's fields moved to their new places, none kept none */
        const span *a = record_at(p, j);
        span *b = q.w + (j << q.s.lw);
        for (size_t e = 0; e < SHAPE_FIELDS && q.s.mask[e]; e++) {
            size_t x = (size_t)(a[p->s.at[e]] >> p->s.shift[e]) & p->s.mask[e];
            b[q.s.at[e]] |= (span)(x == p->s.none[e] ? q.s.mask[e] : x) << q.s.shift[e];
        }
    }
    free(p->w), *p = q;
}

void records_move(Records *p, size_t to, size_t from, size_t k) {
    if (k) memmove(p->w + (to << p->s.lw), p->w + (from << p->s.lw), (k << p->s.lw) * sizeof *p->w);
}

void records_free(Records *p) { free(p->w), *p = (Records){0}; }

void turning_step(Turning *g, u64 stride) {
    u128 s = (u128)g->at + stride;
    count_add_small(&g->turns, (u64)(s / g->d));
    g->at = (u64)(s % g->d);
}
