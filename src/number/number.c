/* number.c: counts and the closings of a graph of places (number.h). */
#define _DEFAULT_SOURCE /* ftello and fseeko: chunked state framing */
#include "number.h"

#include <stdbit.h>
#include <stdio.h>
#include <malloc.h>
#include <sys/mman.h>
#include <stdlib.h>
#include <string.h>

/* A product of two places is two (the low returned, the high in *high), by places half as wide, the tower's next place down; a
 * remainder below m takes d's places one at a time, the highest first, the quotient's to *q where asked. */
static span product(span a, span b, span *high) {
    span h = SPAN_PLACES >> 1, m = ~(span)0 >> h, low = (a & m) * (b & m), x = (a & m) * (b >> h), y = (a >> h) * (b & m);
    span mid = (low >> h) + (x & m) + (y & m);
    return *high = (a >> h) * (b >> h) + (x >> h) + (y >> h) + (mid >> h), mid << h | (low & m);
}
static span bring_down(span r, span d, span m, span *q) {
    for (size_t k = SPAN_PLACES; k--;) {
        bool past = r >> (SPAN_PLACES - 1);      /* the doubled remainder passes the top: m goes */
        r = r << 1 | (d >> k & 1), past = past || r >= m, r -= past ? m : 0;
        if (q) *q = *q << 1 | (past ? (span)1 : (span)0);
    }
    return r;
}

static void reserve(Count *x, size_t need) { x->limb = room_for(x->limb, &x->cap, need, sizeof *x->limb); }

static void trim(Count *x) { while (x->n && !x->limb[x->n - 1]) x->n--; }

static void take(Count *z, Count *t) { free(z->limb); *z = *t; }   /* z becomes the count t held, which its maker gives up */

void count_free(Count *x) { free(x->limb); *x = (Count){0}; }

void count_of(Count *x, size_t v) {
    x->n = 0;
    if (v) reserve(x, 1), x->limb[0] = v, x->n = 1;
}

void count_copy(Count *z, const Count *a) {
    if (z == a) return;
    reserve(z, a->n);
    if (a->n) memcpy(z->limb, a->limb, (size_t)a->n * sizeof *a->limb);
    z->n = a->n;
}

size_t count_width(const Count *x) {
    if (!x->n) return 0;
    size_t w = SPAN_PLACES * (size_t)(x->n - 1);
    for (size_t top = x->limb[x->n - 1]; top; top >>= 1) w++;
    return w;
}

bool count_bit(const Count *x, size_t k) { return k / SPAN_PLACES < x->n && ((x->limb[k / SPAN_PLACES] >> (k % SPAN_PLACES)) & 1) != 0; }

Way count_order(const Count *a, const Count *b) {
    if (a->n != b->n) return a->n < b->n ? BELOW : ABOVE;
    for (size_t i = a->n; i--;)
        if (a->limb[i] != b->limb[i]) return a->limb[i] < b->limb[i] ? BELOW : ABOVE;
    return SAME;
}

/* A sum: place by place, each carry into the next place; the width is the wider one's, plus one where the last carry leaves it. */
void count_add(Count *z, const Count *a, const Count *b) {
    if (a->n < b->n) { const Count *t = a; a = b, b = t; }
    Count s = {0};
    reserve(&s, a->n + 1);
    size_t carry = 0;
    for (size_t i = 0; i < a->n; i++) {
        size_t x = a->limb[i], y = i < b->n ? b->limb[i] : 0, t = x + y, c = t < x, u = t + carry;
        c += u < t;
        s.limb[i] = u, carry = c;
    }
    s.limb[a->n] = carry, s.n = a->n + 1;
    trim(&s), take(z, &s);
}

void count_add_small(Count *z, size_t k) {
    if (!k) return;
    reserve(z, z->n + 1);
    for (size_t i = 0; k && i < z->n; i++) {
        size_t t = z->limb[i] + k;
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
    size_t borrow = 0;
    for (size_t i = 0; i < a->n; i++) {
        size_t x = a->limb[i], y = i < b->n ? b->limb[i] : 0, t = x - y, c = x < y, u = t - borrow;
        c += t < borrow;
        s.limb[i] = u, borrow = c;
    }
    s.n = a->n;
    trim(&s), take(z, &s);
}

/* A meeting: the lesser half leaves both halves and goes to heat twice, so fore, back and heat together are what came. */
size_t quota_take(Quota *q, size_t weight) {
    if (q->phase >= q->total || weight > q->total) refuse("a weight outside its partition");
    /* A full two-place product plus a residue below the divisor fits.
     * With weight <= total the quotient is at most the budget. */
    unsigned __int128 z = (unsigned __int128)q->budget * weight + q->phase;
    q->phase = (size_t)(z % q->total);
    return (size_t)(z / q->total);
}

void pair_meet(Pair *p, Count *heat) {
    const Count *less = count_order(&p->fore, &p->back) == BELOW ? &p->fore : &p->back;
    count_add(heat, heat, less), count_add(heat, heat, less);
    Count d = {0};
    Way way;
    count_difference(&d, &way, &p->fore, &p->back);
    count_free(&p->fore), count_free(&p->back);
    if (way == ABOVE) p->fore = d; else p->back = d;
}

void pair_free(Pair *p) { count_free(&p->fore), count_free(&p->back); }

/* A product: every place of a by every place of b; the widths add. */
void count_multiply(Count *z, const Count *a, const Count *b) {
    Count s = {0};
    size_t n = a->n + b->n;
    reserve(&s, n);
    if (n) memset(s.limb, 0, (size_t)n * sizeof *s.limb);
    for (size_t i = 0; i < a->n; i++) {
        size_t carry = 0;
        for (size_t j = 0; j < b->n; j++) {
            span high, low = product(a->limb[i], b->limb[j], &high);
            low += s.limb[i + j], high += low < s.limb[i + j], low += carry, high += low < carry;
            s.limb[i + j] = low, carry = high;
        }
        s.limb[i + b->n] = carry;
    }
    s.n = n;
    trim(&s), take(z, &s);
}

/* A release of k binary places: what is above them and what is below, both kept. */
void count_release(Count *q, Count *r, const Count *x, size_t k) {
    size_t whole = k / SPAN_PLACES;
    size_t part = (size_t)(k % SPAN_PLACES);
    Count Q = {0}, R = {0};
    size_t rn = whole + (part != 0);
    if (rn > x->n) rn = x->n;
    reserve(&R, (size_t)rn);
    if (rn) memcpy(R.limb, x->limb, (size_t)rn * sizeof *x->limb);
    if (part && whole < x->n) R.limb[whole] &= ((size_t)1 << part) - 1;
    R.n = (size_t)rn;
    if (whole < x->n) {
        size_t qn = x->n - (size_t)whole;
        reserve(&Q, qn);
        for (size_t i = 0; i < qn; i++) {
            size_t at = whole + i, lo = x->limb[at] >> part;
            size_t hi = part && at + 1 < x->n ? x->limb[at + 1] << (SPAN_PLACES - part) : 0;
            Q.limb[i] = lo | hi;
        }
        Q.n = qn;
    }
    trim(&Q), trim(&R);
    take(q, &Q), take(r, &R);
}

static void shift_in(Count *x, bool bit) {   /* x 2 + bit */
    reserve(x, x->n + 1);
    size_t c = bit ? 1 : 0;
    for (size_t i = 0; i < x->n; i++) {
        size_t v = x->limb[i];
        x->limb[i] = v << 1 | c, c = v >> (SPAN_PLACES - 1);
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
    for (size_t k = count_width(x); k--;) {
        shift_in(&R, count_bit(x, k));
        if (count_order(&R, m) != BELOW) {
            Way way;
            count_difference(&R, &way, &R, m);
            Q.limb[k / SPAN_PLACES] |= (size_t)1 << (k % SPAN_PLACES);
        }
    }
    trim(&Q);
    take(q, &Q), take(r, &R);
}

static size_t divide_small(Count *q, const Count *x, size_t m) {   /* q = x over m, returning the remainder; q may be x */
    size_t r = 0;
    for (size_t i = x->n; i--;) {
        span p = 0;
        r = bring_down(r, x->limb[i], m, q ? &p : NULL);
        if (q) q->limb[i] = p;
    }
    if (q) trim(q);
    return r;
}

size_t count_modulo_small(const Count *x, size_t m) { return divide_small(NULL, x, m); }

size_t count_decimal(char *out, size_t size, const Count *x) { /* ten, the reader's radix: a digit a division, the lowest first */
    Count t = {0};
    char *d = NULL;
    size_t n = 0, cap = 0;
    count_copy(&t, x);
    do d = room_for(d, &cap, n + 1, 1), d[n++] = (char)('0' + divide_small(&t, &t, 10)); while (t.n);
    for (size_t i = 0; i < n && i + 1 < size; i++) out[i] = d[n - 1 - i];
    if (size) out[n < size ? n : size - 1] = (char)0;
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
void count_close(Count *winding, Count *residue, const Count *x, Edge e, size_t n) {
    Count w = {0}, y = {0}, h = {0}, l = {0}, t = {0};
    Way way;
    count_copy(&y, x);
    if (e == PATH) {
        count_release(&w, &y, &y, n);
    } else if (e == RING) {
        while (count_width(&y) > n) count_release(&h, &l, &y, n), count_add(&w, &w, &h), count_add(&y, &h, &l);
        bool full = count_width(&y) == n;
        for (size_t k = 0; k < n && full; k++) full = count_bit(&y, k);
        if (full) count_add_small(&w, 1), count_of(&y, 0);
    } else {
        Count ones = {0}, one = {0};
        count_of(&one, 1);
        for (size_t k = 0; k < n; k++) shift_in(&ones, true);                 /* 2^n - 1 */
        while (count_width(&y) > 2 * (size_t)n)
            count_release(&h, &l, &y, 2 * (size_t)n), count_multiply(&t, &h, &ones), count_add(&w, &w, &t), count_add(&y, &h, &l);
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

size_t common_stride(size_t a, size_t b) {
    while (b) { size_t t = a % b; a = b, b = t; }
    return a;
}

bool residues_coprime(const size_t *m, size_t k) {
    for (size_t i = 0; i < k; i++)
        for (size_t j = i + 1; j < k; j++)
            if (common_stride(m[i],m[j]) != 1) return false;
    return true;
}

void residues_of(size_t *r, const Count *x, const size_t *m, size_t k) {
    for (size_t i = 0; i < k; i++) r[i] = count_modulo_small(x, m[i]);
}

static size_t mulmod(size_t a, size_t b, size_t m) { span high, low = product(a, b, &high); return bring_down(bring_down(0, high, m, NULL), low, m, NULL); }

static size_t less_mod(size_t a, size_t b, size_t m) {
    return a >= b ? a-b : m-(b-a);
}

/* The inverse of a on a ring of m places, by Euclid's algorithm with its coefficients kept on the ring, so none goes below nought. */
static size_t inverse(size_t a, size_t m) {
    size_t r0 = m, r1 = a % m, t0 = 0, t1 = 1;
    while (r1) {
        size_t q = r0 / r1, r2 = r0 - q * r1, t2 = less_mod(t0,mulmod(q % m,t1,m),m);
        r0 = r1, r1 = r2, t0 = t1, t1 = t2;
    }
    return t0;
}

/* Joining residues (Garner): the count is c0 + m0 (c1 + m1 (c2 + ...)), a mixed-radix numeral whose radices are the rings. Each digit
 * is what ring i still lacks, carried round its ring by the inverse of the rings before it. */
void residues_join(Count *x, const size_t *r, const size_t *m, size_t k) {
    size_t *c = resized(NULL, k, sizeof *c);
    for (size_t i = 0; i < k; i++) {
        size_t v = 0, p = 1;
        for (size_t j = i; j--;) {
            size_t x = c[j] % m[i], y = mulmod(m[j] % m[i],v,m[i]);
            v = x >= m[i]-y ? x-(m[i]-y) : x+y;
        }
        for (size_t j = 0; j < i; j++) p = mulmod(p, m[j] % m[i], m[i]);
        c[i] = mulmod(less_mod(r[i] % m[i],v,m[i]), inverse(p, m[i]), m[i]);
    }
    Count t = {0}, radix = {0};
    count_of(&t, k ? c[k - 1] : 0);
    for (size_t j = k - 1; k && j--;) count_of(&radix, m[j]), count_multiply(&t, &t, &radix), count_add_small(&t, c[j]);
    count_free(&radix), free(c);
    take(x, &t);
}

void refuse(const char *what) {
    fprintf(stderr, "number: %s does not fit what holds it\n", what);
    exit(1);
}

void *resized(void *p, size_t n, size_t size) { size_t all; return ckd_mul(&all, n ? n : 1, size) || !(p = realloc(p, all)) ? refuse("memory"), NULL : p; }

void *nought(size_t n, size_t size) { void *p = calloc(n ? n : 1, size); return p ? p : (refuse("memory"), NULL); }

size_t room_past(size_t need) {                 /* the least of 1, 2, 3, 5, 8, ..., each the sum of the two before, at or above need */
    size_t a = 0, b = 1, c;
    while (b < need) {
        if (ckd_add(&c, a, b)) refuse("a pool");
        a = b, b = c;
    }
    return b;
}

void room_given_back(void) { malloc_trim(0); }

void *room_for(void *p, size_t *cap, size_t need, size_t size) { return need <= *cap ? p : resized(p, *cap = room_past(need), size); }

static size_t spans_of(size_t records, size_t spans) { size_t all; return ckd_mul(&all, records, spans) ? refuse("a pool"), 0 : all; }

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
    l.spans = spans;
    return l;
}

void *nought_for(void *p, size_t *cap, size_t need, size_t size) {
    size_t was = *cap;
    p = room_for(p, cap, need, size);
    return memset((char *)p + was * size, 0, (*cap - was) * size), p;
}

Records records_of(size_t fields, size_t none) {
    size_t width[SHAPE_FIELDS] = {0};
    for (size_t f = 0; f < fields; f++) width[f] = 1;
    return (Records){.s=layout_of(width,none)};
}

static void release_view(Records *p) {
    if (p->mapping && munmap(p->mapping,p->extent)) refuse("a table not released");
    p->mapping=NULL, p->extent=p->origin=0;
}

void records_add(Records *p, size_t k) {
    size_t n;
    if (!k) return;
    HELD_ADD(&n, p->n, k, "a pool's records");
    if (p->mapping) {
        if (n>p->cap) p->cap=room_past(n);
        p->w = resized(NULL,spans_of(p->cap,p->s.spans),sizeof *p->w);
        memcpy(p->w,record_data(p),spans_of(p->n,p->s.spans)*sizeof *p->w);
        release_view(p);
    } else if (n > p->cap) p->cap = room_past(n), p->w = resized(p->w, spans_of(p->cap, p->s.spans), sizeof *p->w);
    memset(p->w + p->n * p->s.spans, 0, k * p->s.spans * sizeof *p->w);
    for (size_t j = p->n; j < n; j++)
        for (size_t f = 0; f < SHAPE_FIELDS; f++)
            if (p->s.none[f] == p->s.mask[f]) p->w[j * p->s.spans + p->s.at[f]] |= (span)p->s.mask[f] << p->s.shift[f];
    p->n = n;
}

void records_widen(Records *p, size_t f, size_t v) { /* a field that may hold none needs a place more where v sets every place */
    size_t width[SHAPE_FIELDS], none = 0;
    for (size_t e = 0; e < SHAPE_FIELDS; e++) width[e] = stdc_bit_width(p->s.mask[e]), none |= (size_t)(p->s.none[e] == p->s.mask[e]) << e;
    width[f] = stdc_bit_width(v) + ((none >> f & 1) && !(v & (v + 1)));
    if (width[f] > SPAN_PLACES) refuse("a field past its span");
    Records q = {.s=layout_of(width,none), .n=p->n, .cap=p->cap};
    q.w=nought(spans_of(q.cap,q.s.spans),sizeof *q.w);
    for (size_t j = 0; j < p->n; j++) {          /* each record's fields moved to their new places, none kept none */
        const unsigned char *a = record_at(p,j);
        span *b = q.w + j * q.s.spans;
        for (size_t e = 0; e < SHAPE_FIELDS && q.s.mask[e]; e++) {
            size_t x = (size_t)(record_value(a,p->s.at[e]) >> p->s.shift[e]) & p->s.mask[e];
            b[q.s.at[e]] |= (span)(x == p->s.none[e] ? q.s.mask[e] : x) << q.s.shift[e];
        }
    }
    records_free(p), *p = q;
}

void records_move(Records *p, size_t to, size_t from, size_t k) {
    if (k) memmove(record_at(p,to),record_at(p,from), k * p->s.spans * sizeof *p->w);
}

void records_free(Records *p) { release_view(p), free(p->w), *p = (Records){0}; }

void turning_step(Turning *g, size_t stride) {
    size_t r = stride % g->d, back = g->d - r;   /* at or past `back`, the step passes the ring's end */
    count_add_small(&g->turns, stride / g->d + (g->at >= back));
    g->at = g->at >= back ? g->at - back : g->at + r;
}

static bool reaches_turn(const Turning *a, const Count *turns, size_t at) {
    Way way = count_order(&a->turns,turns);
    return way == ABOVE || (way == SAME && a->at >= at);
}

bool turning_reaches(const Turning *fore, const Turning *back, size_t stride, size_t residue) {
    size_t d = fore->d;
    if (!d || d != back->d || fore->at >= d || back->at >= d || residue >= d) refuse("incompatible turning bounds");
    if (!residue) return true;
    if (!stride) return false;
    size_t opposite = d-residue;
    if ((fore->turns.n || fore->at >= residue) && !(residue%stride)) return true;
    if ((back->turns.n || back->at >= opposite) && !(opposite%stride)) return true;
    if (!fore->turns.n && !back->turns.n) return false;
    /* Divide the common factor before joining phases. In the reduced
     * units the least positive lift is r/g + k*(d/g). Its opposite
     * is at the complementary phase after stride/g - 1 - k turns. */
    size_t g = common_stride(d,stride);
    if (residue%g) return false;
    size_t m[] = {d/g,stride/g}, r[] = {residue/g,0};
    Count x = {0}, q = {0}, rest = {0}, divisor = {0};
    residues_join(&x,r,m,sizeof m/sizeof *m);
    size_t width = stdc_bit_width(m[0]);
    if (m[0] == SIZE_MAX >> (SPAN_PLACES-width)) count_close(&q,&rest,&x,RING,width);
    else count_of(&divisor,m[0]), count_divide(&q,&rest,&x,&divisor);
    if (rest.n != 1 || rest.limb[0] != r[0]) refuse("a lifted phase");
    bool met = reaches_turn(fore,&q,residue);
    if (!met) {
        Way way;
        count_of(&x,m[1]-1), count_difference(&q,&way,&x,&q);
        if (way == BELOW) refuse("a winding outside one joint period");
        met = reaches_turn(back,&q,opposite);
    }
    count_free(&x), count_free(&q), count_free(&rest), count_free(&divisor);
    return met;
}

/* ---- a state written and read by one walk (Io) ---------------------------------------------------------------------------- */

void io_bytes(Io *io, void *p, size_t bytes) {
    if (!bytes) return;
    if (io->out ? fwrite(p, 1, bytes, io->file) != bytes : fread(p, 1, bytes, io->file) != bytes) refuse(io->out ? "a state written" : "a state read");
}

void io_size(Io *io, size_t *x) { io_bytes(io, x, sizeof *x); }

void io_bool(Io *io, bool *x) {
    size_t v = *x ? 1 : 0;
    io_size(io, &v);
    if (v > 1) refuse("a state read: a truth that is neither");
    *x = v != 0;
}

void io_fixed(Io *io, void *at, size_t n, size_t each) {
    void *p;
    memcpy(&p, at, sizeof p);
    size_t bytes;
    if (ckd_mul(&bytes, n, each)) refuse("a state's run");
    if (!io->out) free(p), p = nought(n + 1, each), memcpy(at, &p, sizeof p);
    if (bytes && !p) refuse("a state's run with no room");
    io_bytes(io, p, bytes);
}

void io_sparse_sizes(Io *io, size_t **at, size_t n) {
    size_t nz = 0, wi = 1, wv = 1, max_v = 0, bytes = 0;
    if (io->out) {
        const size_t *p = *at;
        for (size_t i = 0; i < n; i++) if (p[i]) { nz++; if (p[i] > max_v) max_v = p[i]; }
        for (size_t t = n ? n - 1 : 0; t >>= CHAR_BIT; ) wi++;
        for (size_t t = max_v; t >>= CHAR_BIT; ) wv++;
    }
    io_size(io, &nz), io_size(io, &wi), io_size(io, &wv);
    if (nz > n || !wi || wi > sizeof(size_t) || !wv || wv > sizeof(size_t)) refuse("a sparse array past its bound");
    if (!io->out) free(*at), *at = nought(n + 1, sizeof **at);
    if (!nz) return;
    if (ckd_mul(&bytes, nz, wi + wv)) refuse("a sparse array");
    unsigned char *buf = nought(bytes, 1), *q = buf;
    if (io->out) {
        const size_t *p = *at;
        for (size_t i = 0; i < n; i++) if (p[i]) {
            for (size_t b = 0; b < wi; b++) *q++ = (unsigned char)(i >> (b * CHAR_BIT));
            for (size_t b = 0; b < wv; b++) *q++ = (unsigned char)(p[i] >> (b * CHAR_BIT));
        }
        io_bytes(io, buf, bytes);
    } else {
        io_bytes(io, buf, bytes);
        for (size_t k = 0; k < nz; k++) {
            size_t idx = 0, val = 0;
            for (size_t b = 0; b < wi; b++) idx |= (size_t)(*q++) << (b * CHAR_BIT);
            for (size_t b = 0; b < wv; b++) val |= (size_t)(*q++) << (b * CHAR_BIT);
            if (idx >= n) refuse("a sparse index past its bound");
            (*at)[idx] = val;
        }
    }
    free(buf);
}

void io_run(Io *io, void *at, size_t *n, size_t *cap, size_t each) {
    io_size(io, n), io_fixed(io, at, *n, each);
    if (!io->out && cap) *cap = *n + 1;
}

void io_word(Io *io, const char *word) {
    size_t n = strlen(word);
    if (io->out) return io_bytes(io, (void *)word, n + 1);
    char *got = nought(n + 1, 1);
    io_bytes(io, got, n + 1);
    if (memcmp(got, word, n + 1)) fputs("a state of another kind, where one was looked for: ", stderr), fputs(word, stderr), fputc('\n', stderr), refuse("a state of another kind");
    free(got);
}

static void io_chunk_tag(const char *tag, char out[IO_CHUNK_TAG]) {
    size_t n = strlen(tag);
    if (n > IO_CHUNK_TAG) refuse("a chunk tag past its width");
    memset(out, 0, IO_CHUNK_TAG);
    if (n) memcpy(out, tag, n);
}

IoChunk io_chunk_begin(Io *io, const char *tag) {
    char expect[IO_CHUNK_TAG], got[IO_CHUNK_TAG];
    io_chunk_tag(tag, expect);
    if (io->out) {
        io_bytes(io, expect, IO_CHUNK_TAG);
        off_t len_at = ftello(io->file);
        if (len_at < (off_t)0) refuse("a chunk length position");
        size_t zero = 0;
        io_size(io, &zero);
        off_t data_at = ftello(io->file);
        if (data_at < (off_t)0) refuse("a chunk data position");
        return (IoChunk){.len_at = (size_t)len_at, .data_at = (size_t)data_at, .expect = 0};
    }
    io_bytes(io, got, IO_CHUNK_TAG);
    if (memcmp(got, expect, IO_CHUNK_TAG)) {
        fputs("a state of another chunk, expected: ", stderr), fputs(tag, stderr), fputc('\n', stderr);
        refuse("a state of another chunk");
    }
    size_t byte_len = 0;
    io_size(io, &byte_len);
    off_t data_at = ftello(io->file);
    if (data_at < (off_t)0) refuse("a chunk data position");
    return (IoChunk){.len_at = 0, .data_at = (size_t)data_at, .expect = byte_len};
}

void io_chunk_end(Io *io, IoChunk c) {
    off_t end_at = ftello(io->file);
    if (end_at < (off_t)0 || (size_t)end_at < c.data_at) refuse("a chunk end before its start");
    size_t byte_len = (size_t)end_at - c.data_at;
    if (io->out) {
        if (fseeko(io->file, (off_t)c.len_at, SEEK_SET)) refuse("a chunk length seek");
        io_size(io, &byte_len);
        if (fseeko(io->file, end_at, SEEK_SET)) refuse("a chunk end seek");
    } else if (byte_len != c.expect) {
        refuse("a chunk length mismatch");
    }
}

