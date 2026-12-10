/* hold.c: a class held across a stretch of a level's units (hold.h). */
#include "hold/hold.h"

#include <stdckdint.h>
#include <stdlib.h>
#include <string.h>

enum { FRACTION = SPAN_PLACES >> 1 >> 1 }; /* a logarithm's binary places below the point: a quarter span */

static size_t sum(size_t a, size_t b, const char *what) {
    size_t z;
    HELD_ADD(&z, a, b, what);
    return z;
}

static size_t product(size_t a, size_t b, const char *what) {
    size_t z;
    if (ckd_mul(&z, a, b)) refuse(what);
    return z;
}

static size_t places(size_t n) { /* the binary places n uses */
    size_t k = 0;
    for (; n; n >>= 1) k++;
    return k;
}

size_t hold_lg(size_t n) {
    size_t top = places(n) - 1, half = SPAN_PLACES >> 1;
    size_t y = top >= half - 1 ? n >> (top - (half - 1)) : n << ((half - 1) - top), r = top << FRACTION;
    for (size_t i = 0; i < FRACTION; i++) {
        y = (y * y) >> (half - 1);
        if (y >> half) y >>= 1, r |= (size_t)1 << (FRACTION - 1 - i);
    }
    return r;
}

/* A log ratio lg(a) - lg(b), held as which way it goes and how far: up or down, the other nought. */
typedef struct {
    size_t up, down;
} Ratio;

static Ratio ratio_of(size_t a, size_t b) {
    size_t la = hold_lg(a), lb = hold_lg(b);
    return la >= lb ? (Ratio){la - lb, 0} : (Ratio){0, lb - la};
}

static void ratio_add(Ratio *x, Ratio y) { x->up = sum(x->up, y.up, "a score"), x->down = sum(x->down, y.down, "a score"); }

static bool ratio_above(Ratio a, Ratio b) { /* a > b */
    return sum(a.up, b.down, "a comparison") > sum(b.up, a.down, "a comparison");
}

void hold_init(Hold *h) { memset(h, 0, sizeof *h); }

static void by_sym(const Tilt *t, size_t *a, size_t *tmp, size_t n) { /* tilt indices in the order of their symbols, merged */
    if (n <= 1) return;
    size_t mid = n >> 1, i = 0, j = mid, k = 0;
    by_sym(t, a, tmp, mid), by_sym(t, a + mid, tmp + mid, n - mid);
    while (i < mid && j < n) tmp[k++] = t[a[j]].sym < t[a[i]].sym ? a[j++] : a[i++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

static void classes_free(Hold *h) {
    for (size_t c = 0; c < h->n_cls; c++) free(h->cls[c].tilt), free(h->cls[c].by_sym);
    free(h->cls), free(h->trans);
    h->cls = NULL, h->trans = NULL, h->n_cls = 0, h->span = 0, h->surplus = 0;
}

void hold_free(Hold *h) {
    classes_free(h);
    free(h->seq);
    memset(h, 0, sizeof *h);
}

/* ---- the classes ---------------------------------------------------------------------------------------------------------- */

typedef struct {
    size_t *rows, n_rows; /* the stretches it holds */
    size_t *path, n_path; /* the symbols that pay on its path from the first class, in the order they were found */
} Leaf;

typedef struct {
    Leaf *leaf;
    size_t n, cap;
    size_t surplus;
} Leaves;

static void leaves_free(Leaves *L) {
    for (size_t i = 0; i < L->n; i++) free(L->leaf[i].rows), free(L->leaf[i].path);
    free(L->leaf);
    memset(L, 0, sizeof *L);
}

static void leaf_add(Leaves *L, const size_t *rows, size_t n_rows, const size_t *path, size_t n_path) {
    L->leaf = room_for(L->leaf, &L->cap, L->n + 1, sizeof *L->leaf);
    Leaf *f = &L->leaf[L->n++];
    f->rows = nought(n_rows ? n_rows : 1, sizeof *f->rows), f->n_rows = n_rows;
    f->path = nought(n_path ? n_path : 1, sizeof *f->path), f->n_path = n_path;
    if (n_rows) memcpy(f->rows, rows, n_rows * sizeof *rows);
    if (n_path) memcpy(f->path, path, n_path * sizeof *path);
}

/* The counts each symbol has in a set of stretches (on one side, when a side is given). Only the symbols the stretches hold are
 * touched: `sy`, in increasing order. */
static void count_rows(const Hold *h, const size_t *rows, size_t n_rows, size_t span, const bool *side, bool want, size_t *n,
                       const size_t *sy, size_t n_sy) {
    for (size_t j = 0; j < n_sy; j++) n[sy[j]] = 0;
    for (size_t i = 0; i < n_rows; i++)
        if (!side || side[i] == want)
            for (size_t t = rows[i] * span; t < (rows[i] + 1) * span; t++) n[h->seq[t]]++;
}

/* Each symbol's log ratio for one side, and the rest's: the side's share (one count spread by the class's shares) over the class's. */
static void side_tilt(const size_t *n, size_t N, const size_t *nc, size_t Nc, const bool *pay, Ratio *w, const size_t *sy, size_t n_sy) {
    size_t rn = N, rc = Nc;
    for (size_t j = 0; j < n_sy; j++)
        if (pay[sy[j]]) rn -= n[sy[j]], rc -= nc[sy[j]];
    Ratio rest = rn ? ratio_of(sum(product(rc, N, "a side's rest"), rn, "a side's rest"), product(Nc + 1, rn, "a side's rest"))
                    : (Ratio){0, 0};
    for (size_t j = 0; j < n_sy; j++) {
        size_t a = sy[j];
        w[a] = pay[a] ? ratio_of(sum(product(nc[a], N, "a side's share"), n[a], "a side's share"), product(Nc + 1, n[a], "a side's share"))
                      : rest;
    }
}

/* A count, a flag and a ratio for each symbol the hold has heard, shared down one fission and left nought between uses, so a
 * class touches only the symbols its stretches hold; and each stretch's two scores, the class's own. */
typedef struct {
    size_t *n, *nl, *nr, *sq, *one;
    bool *pay;
    Ratio *wl, *wr, *scl, *scr;
} Scratch;

/* The two sides' paying symbols and each stretch's scores under them; false when one side holds every stretch. */
static bool sides(const Hold *h, const size_t *rows, size_t n_rows, size_t span, const bool *side, Scratch *x, size_t *n_pay,
                  const size_t *sy, size_t n_sy) {
    size_t n_left = 0;
    for (size_t i = 0; i < n_rows; i++) n_left += side[i];
    if (!n_left || n_left == n_rows) return false;
    size_t N = n_rows * span, NL = n_left * span, NR = N - NL, at_places = hold_lg(places(N));
    count_rows(h, rows, n_rows, span, side, true, x->nl, sy, n_sy);
    *n_pay = 0;
    for (size_t j = 0; j < n_sy; j++) {
        size_t a = sy[j], na = x->n[a], l = x->nl[a];
        x->nr[a] = na - l, x->pay[a] = false;
        if (!na || na >= N) continue;
        size_t p = product(l, NR, "a symbol's table"), q = product(na - l, NL, "a symbol's table"), det = p > q ? p - q : q - p;
        if (!det) continue;
        size_t lhs = sum(hold_lg(N), sum(hold_lg(det), hold_lg(det), "a statistic"), "a statistic");
        size_t rhs = sum(sum(hold_lg(na), hold_lg(N - na), "a statistic"), sum(hold_lg(NL), hold_lg(NR), "a statistic"), "a statistic");
        if (lhs > sum(rhs, at_places, "a statistic")) x->pay[a] = true, ++*n_pay;
    }
    side_tilt(x->n, N, x->nl, NL, x->pay, x->wl, sy, n_sy);
    side_tilt(x->n, N, x->nr, NR, x->pay, x->wr, sy, n_sy);
    for (size_t i = 0; i < n_rows; i++) {
        x->scl[i] = x->scr[i] = (Ratio){0, 0};
        for (size_t t = rows[i] * span; t < (rows[i] + 1) * span; t++) ratio_add(&x->scl[i], x->wl[h->seq[t]]), ratio_add(&x->scr[i], x->wr[h->seq[t]]);
    }
    return true;
}

static void fission(const Hold *h, const size_t *rows, size_t n_rows, size_t span, const size_t *path, size_t n_path,
                    const size_t *sy, size_t n_sy, const Scratch *shared, Leaves *out) {
    if (n_rows <= 1) {
        leaf_add(out, rows, n_rows, path, n_path);
        return;
    }
    size_t N = n_rows * span;
    Scratch x = *shared;
    x.scl = nought(n_rows, sizeof(Ratio)), x.scr = nought(n_rows, sizeof(Ratio));
    bool *side = nought(n_rows, sizeof *side), *moved = nought(n_rows, sizeof *moved);
    count_rows(h, rows, n_rows, span, NULL, true, x.n, sy, n_sy);
    for (size_t i = 0; i < n_rows; i++) { /* each stretch's squared counts, for how much each symbol varies */
        for (size_t t = rows[i] * span; t < (rows[i] + 1) * span; t++) x.one[h->seq[t]]++;
        for (size_t t = rows[i] * span; t < (rows[i] + 1) * span; t++)
            if (x.one[h->seq[t]]) x.sq[h->seq[t]] = sum(x.sq[h->seq[t]], product(x.one[h->seq[t]], x.one[h->seq[t]], "a square"), "a square"), x.one[h->seq[t]] = 0;
    }
    size_t k = NONE, best = 0;
    for (size_t j = 0; j < n_sy; j++) {
        size_t a = sy[j];
        if (!x.n[a]) continue;
        size_t d = (product(n_rows, x.sq[a], "a spread") - product(x.n[a], x.n[a], "a spread")) / x.n[a];
        if (k == NONE || d > best) k = a, best = d;
    }
    for (size_t i = 0; i < n_rows; i++) {
        size_t c = 0;
        for (size_t t = rows[i] * span; t < (rows[i] + 1) * span; t++) c += h->seq[t] == k;
        side[i] = product(c, n_rows, "a seed") > x.n[k];
    }
    size_t n_pay = 0;
    bool split = true, *kept = nought(n_rows, sizeof *kept);
    Ratio best_scored = {0, 0};
    for (size_t it = 0; it < n_rows && split; it++) { /* stretches move while the sides score them better, and no longer */
        if (!(split = sides(h, rows, n_rows, span, side, &x, &n_pay, sy, n_sy))) break;
        Ratio scored = {0, 0};
        for (size_t i = 0; i < n_rows; i++) ratio_add(&scored, side[i] ? x.scl[i] : x.scr[i]);
        if (it && !ratio_above(scored, best_scored)) {
            memcpy(side, kept, n_rows * sizeof *side);
            break;
        }
        best_scored = scored, memcpy(kept, side, n_rows * sizeof *side);
        bool same = true;
        for (size_t i = 0; i < n_rows; i++) moved[i] = ratio_above(x.scl[i], x.scr[i]), same &= moved[i] == side[i];
        if (same) break;
        memcpy(side, moved, n_rows * sizeof *side);
    }
    free(kept);
    if (split) split = sides(h, rows, n_rows, span, side, &x, &n_pay, sy, n_sy);
    size_t *below = NULL, n_below = n_path, *left = NULL, n_left = 0, *right = NULL, n_right = 0;
    if (split) {
        Ratio gain = {0, 0};
        for (size_t i = 0; i < n_rows; i++) ratio_add(&gain, side[i] ? x.scl[i] : x.scr[i]);
        size_t cost = sum(product(n_rows + n_pay, (size_t)1 << FRACTION, "a split's cost"),
                          product(product(n_pay, places(N), "a split's cost"), (size_t)1 << (FRACTION - 1), "a split's cost"), "a split's cost");
        split = gain.up > sum(gain.down, cost, "a split's worth");
        if (split) {
            below = nought(n_path + n_pay + 1, sizeof *below);
            if (n_path) memcpy(below, path, n_path * sizeof *path);
            for (size_t p = 0; p < n_path; p++) x.pay[path[p]] = false; /* a symbol already on the path keeps its one place there */
            left = nought(n_sy, sizeof *left), right = nought(n_sy, sizeof *right);
            for (size_t j = 0; j < n_sy; j++) {
                size_t a = sy[j];
                if (x.pay[a]) below[n_below++] = a;
                if (x.nl[a]) left[n_left++] = a;
                if (x.nr[a]) right[n_right++] = a;
            }
            out->surplus = sum(out->surplus, gain.up - gain.down - cost, "the surplus");
        }
    }
    for (size_t j = 0; j < n_sy; j++) { /* nought again, for the classes below */
        size_t a = sy[j];
        x.n[a] = x.nl[a] = x.nr[a] = x.sq[a] = 0, x.pay[a] = false;
    }
    free(x.scl), free(x.scr), free(moved);
    if (split) {
        size_t *part = nought(n_rows, sizeof *part), n_part = 0;
        for (size_t i = 0; i < n_rows; i++)
            if (side[i]) part[n_part++] = rows[i];
        fission(h, part, n_part, span, below, n_below, left, n_left, shared, out);
        n_part = 0;
        for (size_t i = 0; i < n_rows; i++)
            if (!side[i]) part[n_part++] = rows[i];
        fission(h, part, n_part, span, below, n_below, right, n_right, shared, out);
        free(below), free(part), free(left), free(right);
    } else leaf_add(out, rows, n_rows, path, n_path);
    free(side);
}

static void grow(Hold *h) {
    size_t n = h->n_seq, best_span = 0, S = h->n_sym;
    Leaves best = {0};
    Scratch x = {nought(S, sizeof(size_t)), nought(S, sizeof(size_t)), nought(S, sizeof(size_t)), nought(S, sizeof(size_t)),
                 nought(S, sizeof(size_t)), nought(S, sizeof(bool)), nought(S, sizeof(Ratio)), nought(S, sizeof(Ratio)), NULL, NULL};
    size_t *sy = nought(S, sizeof *sy);
    for (size_t span = 1; (span <<= 1) <= n >> 1;) { /* a stretch of more than one unit, and two stretches or more */
        size_t n_rows = n / span, *rows = nought(n_rows, sizeof *rows), n_sy = 0;
        for (size_t i = 0; i < n_rows; i++) rows[i] = i;
        for (size_t t = 0; t < n_rows * span; t++) x.one[h->seq[t]] = 1;
        for (size_t a = 0; a < S; a++)
            if (x.one[a]) sy[n_sy++] = a, x.one[a] = 0;
        Leaves L = {0};
        fission(h, rows, n_rows, span, NULL, 0, sy, n_sy, &x, &L);
        free(rows);
        if (!best_span || L.surplus > best.surplus) leaves_free(&best), best = L, best_span = span;
        else leaves_free(&L);
    }
    free(x.n), free(x.nl), free(x.nr), free(x.sq), free(x.one), free(x.pay), free(x.wl), free(x.wr), free(sy);
    classes_free(h);
    if (!best_span || !best.surplus) {
        leaves_free(&best);
        return;
    }
    size_t span = best_span, n_rows = n / span, G = n_rows * span;
    size_t *g = nought(S, sizeof *g), *c = nought(S, sizeof *c), *of = nought(n_rows, sizeof *of);
    for (size_t t = 0; t < G; t++) g[h->seq[t]]++;
    h->span = span, h->surplus = best.surplus, h->n_cls = best.n;
    h->cls = nought(best.n, sizeof *h->cls), h->trans = nought(best.n * best.n, sizeof *h->trans);
    for (size_t i = 0; i < best.n; i++) {
        Leaf *f = &best.leaf[i];
        for (size_t r = 0; r < f->n_rows; r++) {
            of[f->rows[r]] = i;
            for (size_t t = f->rows[r] * span; t < (f->rows[r] + 1) * span; t++) c[h->seq[t]]++;
        }
        size_t Nc = f->n_rows * span, rg = G, rc = Nc;
        Class *k = &h->cls[i];
        k->tilt = nought(f->n_path ? f->n_path : 1, sizeof *k->tilt), k->n_tilt = f->n_path;
        for (size_t p = 0; p < f->n_path; p++) {
            size_t a = f->path[p];
            rg -= g[a], rc -= c[a];
            k->tilt[p] = (Tilt){a, sum(product(c[a], G, "a tilt"), g[a], "a tilt"), product(Nc + 1, g[a], "a tilt")};
        }
        k->by_sym = nought(f->n_path ? f->n_path : 1, sizeof *k->by_sym);
        size_t *tmp = nought(f->n_path ? f->n_path : 1, sizeof *tmp);
        for (size_t p = 0; p < f->n_path; p++) k->by_sym[p] = p;
        by_sym(k->tilt, k->by_sym, tmp, f->n_path);
        free(tmp);
        k->rest_num = rg ? sum(product(rc, G, "a tilt"), rg, "a tilt") : 1;
        k->rest_den = rg ? product(Nc + 1, rg, "a tilt") : 1;
        for (size_t r = 0; r < f->n_rows; r++) /* nought again, for the next class */
            for (size_t t = f->rows[r] * span; t < (f->rows[r] + 1) * span; t++) c[h->seq[t]] = 0;
    }
    for (size_t s = 0; s + 1 < n_rows; s++) h->trans[of[s] * h->n_cls + of[s + 1]]++;
    free(g), free(c), free(of);
    leaves_free(&best);
}

void hold_hear(Hold *h, size_t sym) {
    h->seq = room_for(h->seq, &h->seq_cap, h->n_seq + 1, sizeof *h->seq);
    h->seq[h->n_seq++] = sym;
    if (sym >= h->n_sym) h->n_sym = sym + 1;
    size_t n = h->n_seq;
    if (!(n & (n - 1))) grow(h); /* each time what she heard doubles */
}

/* ---- writing --------------------------------------------------------------------------------------------------------------- */

void hold_ratio(const Hold *h, size_t c, size_t sym, size_t *num, size_t *den) {
    const Class *k = &h->cls[c];
    size_t lo = 0, hi = k->n_tilt;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        const Tilt *t = &k->tilt[k->by_sym[mid]];
        if (t->sym == sym) {
            *num = t->num, *den = t->den;
            return;
        }
        if (t->sym < sym) lo = mid + 1;
        else hi = mid;
    }
    *num = k->rest_num, *den = k->rest_den;
}

size_t hold_begin(const Hold *h, const size_t *recent, size_t n) {
    size_t best = 0;
    Ratio top = {0, 0};
    for (size_t c = 0; c < h->n_cls; c++) {
        Ratio sc = {0, 0};
        for (size_t i = 0; i < n; i++) {
            size_t num, den;
            hold_ratio(h, c, recent[i], &num, &den);
            ratio_add(&sc, ratio_of(num, den));
        }
        if (!c || ratio_above(sc, top)) best = c, top = sc;
    }
    return best;
}

size_t hold_next(const Hold *h, Simplex *mouth, size_t held) {
    size_t *drive = nought(h->n_cls, sizeof *drive);
    for (size_t c = 0; c < h->n_cls; c++) drive[c] = h->trans[held * h->n_cls + c] + 1;
    size_t y = simplex_pick_of(mouth, drive, h->n_cls);
    free(drive);
    return y;
}
