/* hold.c: a class held across a stretch of a level's units (hold.h). */
#include "hold/hold.h"
#include "number/chart.h"

#include <limits.h>
#include <pthread.h>
#include <stdckdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void ratio_add(Ratio *x, Ratio y) { x->up = hold_sum(x->up, y.up, "a score"), x->down = hold_sum(x->down, y.down, "a score"); }

static bool ratio_above(Ratio a, Ratio b) { /* a > b */
    return hold_sum(a.up, b.down, "a comparison") > hold_sum(b.up, a.down, "a comparison");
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
    for (size_t c = 0; c < h->n_cls; c++) free(h->cls[c].tilt), free(h->cls[c].by_sym), bf_free(&h->cls[c].absent);
    free(h->column), h->column = NULL, h->n_columns = 0;
    free(h->cls), class_release(&h->trans);
    h->cls = NULL, h->n_cls = 0, h->span = 0, h->surplus = 0;
}

void hold_free(Hold *h) {
    hold_unindex(h);
    classes_free(h), free(h->tried_surplus), free(h->tried_classes);
    free(h->seq), free(h->flat), free(h->lens), free(h->off);
    for (size_t k = 0; k < h->n_place; k++) free(h->place[k].seq);
    free(h->place);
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
    for (size_t i = 0; L->leaf && i < L->n; i++) free(L->leaf[i].rows), free(L->leaf[i].path);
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
static void count_rows(const Hold *h, const size_t *rows, size_t n_rows, size_t span_len, const bool *side, bool want,
                       unsigned int *nl_u, size_t *nl_w, const size_t *sy, size_t n_sy) {
    if (nl_u) {
        for (size_t j = 0; j < n_sy; j++) nl_u[sy[j]] = 0;
        for (size_t i = 0; i < n_rows; i++) {
            if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
            if (!side || side[i] == want)
                for (size_t t = rows[i]; t < rows[i] + span_len; t++) nl_u[h->flat[t]]++;
        }
    } else {
        for (size_t j = 0; j < n_sy; j++) nl_w[sy[j]] = 0;
        for (size_t i = 0; i < n_rows; i++) {
            if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
            if (!side || side[i] == want)
                for (size_t t = rows[i]; t < rows[i] + span_len; t++) nl_w[h->flat[t]]++;
        }
    }
}

typedef struct {
    unsigned int *n_u, *nl_u;
    unsigned short *one_u;
    size_t *n, *nl, *sq, *one;
    span *pay_bits;
    Ratio *w; /* w: each paying symbol's two sides' tilts, beside each other */
    bool *side, *moved, *kept, narrow;
    size_t row_cap, *lg_base, sy_cap;
} Scratch;
static void *hold_raw(size_t n, size_t size) {
    void *p = malloc(hold_product(n ? n : 1, size, "a room"));
    if (!p) HOLD_REFUSE("out of memory");
    return p;
}

static inline bool scratch_pays(const Scratch *x, size_t a) {
    return ((x->pay_bits[a / SPAN_PLACES] >> (a % SPAN_PLACES)) & 1) != 0;
}

static inline void scratch_set_pay(Scratch *x, size_t a) {
    x->pay_bits[a / SPAN_PLACES] |= (span)1 << (a % SPAN_PLACES);
}

/* The two sides' paying symbols and each stretch's scores under them; false when one side holds every stretch.
 * When prev_side is given, x->nl already holds the counts for prev_side and is updated by the rows that flipped. */
static _Thread_local size_t e33_hlg_tbl[(size_t)1 << CHAR_BIT];
static _Thread_local bool e33_hlg_ready;
static inline size_t e33_hlg(size_t n) {
    if (n - 1 < ((size_t)1 << CHAR_BIT)) {
        if (!e33_hlg_ready) {
            for (size_t i = 1; i <= ((size_t)1 << CHAR_BIT); i++) e33_hlg_tbl[i - 1] = hold_lg(i);
            e33_hlg_ready = true;
        }
        return e33_hlg_tbl[n - 1];
    }
    return hold_lg(n);
}
static inline Ratio e33_h_ratio(size_t a, size_t b) {
    size_t la = e33_hlg(a), lb = e33_hlg(b);
    return la >= lb ? (Ratio){la - lb, 0} : (Ratio){0, lb - la};
}
static bool sides(const Hold *h, const size_t *rows, size_t n_rows, size_t span_len, const bool *side, const bool *prev_side,
                  size_t *n_left_io, const size_t *lg_base, Scratch *x, size_t *n_pay, const size_t *sy, size_t n_sy, bool *moved, Ratio *score) {
    size_t n_left = 0;
    if (!prev_side) {
        for (size_t i = 0; i < n_rows; i++) n_left += side[i];
        if (!n_left || n_left == n_rows) return *n_left_io = n_left, false;
        count_rows(h, rows, n_rows, span_len, side, true, x->n_u ? x->nl_u : NULL, x->nl, sy, n_sy);
    } else {
        n_left = *n_left_io;
        if (x->narrow) {
            unsigned int *nl = x->nl_u;
            for (size_t i = 0; i < n_rows; i++) {
                if (side[i] == prev_side[i]) continue;
                if (side[i]) {
                    n_left++;
                    for (size_t t = rows[i]; t < rows[i] + span_len; t++) nl[h->flat[t]]++;
                } else {
                    n_left--;
                    for (size_t t = rows[i]; t < rows[i] + span_len; t++) nl[h->flat[t]]--;
                }
            }
        } else {
            size_t *nl = x->nl;
            for (size_t i = 0; i < n_rows; i++) {
                if (side[i] == prev_side[i]) continue;
                if (side[i]) {
                    n_left++;
                    for (size_t t = rows[i]; t < rows[i] + span_len; t++) nl[h->flat[t]]++;
                } else {
                    n_left--;
                    for (size_t t = rows[i]; t < rows[i] + span_len; t++) nl[h->flat[t]]--;
                }
            }
        }
        if (!n_left || n_left == n_rows) return *n_left_io = n_left, false;
    }
    *n_left_io = n_left;
    size_t N = n_rows * span_len, NL = n_left * span_len, NR = N - NL, at_places = e33_hlg(hold_places(N));
    size_t lg_n = e33_hlg(N), lg_nl = e33_hlg(NL), lg_nr = e33_hlg(NR), lg_sides = hold_sum(lg_nl, lg_nr, "a statistic");
    size_t lg_n1 = e33_hlg(N - 1);
    bool single_l = hold_sum(lg_n, hold_sum(lg_nr, lg_nr, "a statistic"), "a statistic") > hold_sum(hold_sum(lg_n1, lg_sides, "a statistic"), at_places, "a statistic");
    bool single_r = hold_sum(lg_n, hold_sum(lg_nl, lg_nl, "a statistic"), "a statistic") > hold_sum(hold_sum(lg_n1, lg_sides, "a statistic"), at_places, "a statistic");
    *n_pay = 0;
    size_t rn = N, rl = NL, rr = NR;
    for (size_t j = 0; j < n_sy; j++) {
        size_t a = sy[j], na = x->narrow ? x->n_u[a] : x->n[a], l = x->narrow ? x->nl_u[a] : x->nl[a];
        if (!na || na >= N) continue;
        bool pays = false;
        if (na == 1) {
            pays = l ? single_l : single_r;
        } else {
            size_t p = hold_product(l, NR, "a symbol's table"), q = hold_product(na - l, NL, "a symbol's table"), det = p > q ? p - q : q - p;
            if (det) {
                size_t lg_det = e33_hlg(det), lhs = hold_sum(lg_n, hold_sum(lg_det, lg_det, "a statistic"), "a statistic");
                size_t rhs = hold_sum(lg_base[j], lg_sides, "a statistic");
                pays = lhs > hold_sum(rhs, at_places, "a statistic");
            }
        }
        if (pays) {
            scratch_set_pay(x, a), ++*n_pay;
            rn -= na, rl -= l, rr -= na - l;
        } else if (scratch_pays(x, a)) {
            x->pay_bits[a / SPAN_PLACES] &= ~((span)1 << (a % SPAN_PLACES));
        }
    }
    if (!*n_pay) {
        memset(moved, 0, n_rows * sizeof *moved);
        return true;
    }
    Ratio rest_l = rn ? e33_h_ratio(hold_sum(hold_product(rl, N, "a side's rest"), rn, "a side's rest"), hold_product(NL + 1, rn, "a side's rest")) : (Ratio){0, 0};
    Ratio rest_r = rn ? e33_h_ratio(hold_sum(hold_product(rr, N, "a side's rest"), rn, "a side's rest"), hold_product(NR + 1, rn, "a side's rest")) : (Ratio){0, 0};
    for (size_t j = 0; j < n_sy; j++) {
        size_t a = sy[j];
        if (!scratch_pays(x, a)) continue;
        size_t na = x->narrow ? x->n_u[a] : x->n[a], l = x->narrow ? x->nl_u[a] : x->nl[a], r = na - l;
        x->w[a << 1] = e33_h_ratio(hold_sum(hold_product(l, N, "a side's share"), na, "a side's share"), hold_product(NL + 1, na, "a side's share"));
        x->w[(a << 1) + 1] = e33_h_ratio(hold_sum(hold_product(r, N, "a side's share"), na, "a side's share"), hold_product(NR + 1, na, "a side's share"));
    }
    if (span_len == (1 << 1)) {
        for (size_t i = 0; i < n_rows; i++) { /* specialized pair stretch scoring */
            if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
            size_t r0 = rows[i], a0 = h->flat[r0], a1 = h->flat[r0 + 1];
            bool p0 = scratch_pays(x, a0), p1 = scratch_pays(x, a1);
            size_t lu, ld, ru, rd;
            if (!p0 && !p1) {
                lu = rest_l.up << 1, ld = rest_l.down << 1, ru = rest_r.up << 1, rd = rest_r.down << 1;
            } else if (p0 && p1) {
                const Ratio *q0 = x->w + (a0 << 1), *q1 = x->w + (a1 << 1);
                lu = q0[0].up, ld = q0[0].down, ru = q0[1].up, rd = q0[1].down;
                bool over = ckd_add(&lu, lu, q1[0].up) || ckd_add(&ld, ld, q1[0].down) || ckd_add(&ru, ru, q1[1].up) || ckd_add(&rd, rd, q1[1].down);
                if (over) HOLD_REFUSE("a score");
            } else {
                const Ratio *q = x->w + ((p0 ? a0 : a1) << 1);
                lu = q[0].up, ld = q[0].down, ru = q[1].up, rd = q[1].down;
                bool over = ckd_add(&lu, lu, rest_l.up) || ckd_add(&ld, ld, rest_l.down) || ckd_add(&ru, ru, rest_r.up) || ckd_add(&rd, rd, rest_r.down);
                if (over) HOLD_REFUSE("a score");
            }
            Ratio left = {lu, ld}, right = {ru, rd};
            moved[i] = ratio_above(left, right);
            ratio_add(score, side[i] ? left : right);
        }
    } else {
        for (size_t i = 0; i < n_rows; i++) { /* each stretch scored under both sides at once; a sum that passes a word refused as hold_sum would */
            if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
            size_t lu = 0, ld = 0, ru = 0, rd = 0, non = 0;
            bool over = false;
            for (size_t t = rows[i]; t < rows[i] + span_len; t++) {
                size_t a = h->flat[t];
                if (!scratch_pays(x, a)) { non++; continue; }
                const Ratio *q = x->w + (a << 1);
                over |= ckd_add(&lu, lu, q[0].up), over |= ckd_add(&ld, ld, q[0].down), over |= ckd_add(&ru, ru, q[1].up), over |= ckd_add(&rd, rd, q[1].down);
            }
            if (non) {
                size_t t0, t1, t2, t3;
                over |= ckd_mul(&t0, non, rest_l.up), over |= ckd_mul(&t1, non, rest_l.down);
                over |= ckd_mul(&t2, non, rest_r.up), over |= ckd_mul(&t3, non, rest_r.down);
                over |= ckd_add(&lu, lu, t0), over |= ckd_add(&ld, ld, t1), over |= ckd_add(&ru, ru, t2), over |= ckd_add(&rd, rd, t3);
            }
            if (over) HOLD_REFUSE("a score");
            Ratio left = {lu, ld}, right = {ru, rd};
            moved[i] = ratio_above(left, right);
            ratio_add(score, side[i] ? left : right);
        }
    }
    return true;
}

/* A class's two sides, where it splits: each side's stretches and symbols, and the path below it, the symbols that pay there. */
typedef struct {
    size_t *rows[1 + 1], n[1 + 1], *syms[1 + 1], n_sy[1 + 1], *below, n_below;
} Halves;


/* One class tried: true and its two sides (the seed's first) where the split pays, its worth added to the surplus; false where it
 * stays whole. */
static bool fission_step(const Hold *h, const size_t *rows, size_t n_rows, size_t span_len, const size_t *sy, size_t n_sy, Scratch *shared, size_t *surplus, Halves *v) {
    size_t N = n_rows * span_len;
    if (n_rows > shared->row_cap) {
        shared->side = resized(shared->side, n_rows, sizeof *shared->side);
        shared->moved = resized(shared->moved, n_rows, sizeof *shared->moved);
        shared->kept = resized(shared->kept, n_rows, sizeof *shared->kept);
        shared->row_cap = n_rows;
    }
    if (n_sy > shared->sy_cap) {
        shared->lg_base = resized(shared->lg_base, n_sy, sizeof *shared->lg_base);
        shared->sy_cap = n_sy;
    }
    Scratch x = *shared;
    bool *side = x.side, *moved = x.moved, *kept = x.kept;
    size_t *lg_base = x.lg_base;
    if (x.narrow) {
        unsigned int *nu = x.n_u;
        unsigned short *ou = x.one_u;
        if (span_len == (1 << 1)) { /* single pass: counts and squares together */
            for (size_t i = 0; i < n_rows; i++) {
                if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
                size_t r0 = rows[i], u = h->flat[r0], v1 = h->flat[r0 + 1];
                if (u == v1) nu[u] += 1 << 1, x.sq[u] = hold_sum(x.sq[u], 1 << (1 << 1), "a square");
                else nu[u]++, nu[v1]++, x.sq[u] = hold_sum(x.sq[u], 1, "a square"), x.sq[v1] = hold_sum(x.sq[v1], 1, "a square");
            }
        } else { /* single pass: counts and squares together via (c+1)^2 - c^2 = 2c + 1 */
            for (size_t i = 0; i < n_rows; i++) {
                if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
                size_t r0 = rows[i], end = r0 + span_len;
                for (size_t t = r0; t < end; t++) {
                    size_t a = h->flat[t], c = ou[a]++;
                    nu[a]++, x.sq[a] = hold_sum(x.sq[a], (c << 1) + 1, "a square");
                }
                for (size_t t = r0; t < end; t++) ou[h->flat[t]] = 0;
            }
        }
    } else if (span_len == (1 << 1)) {
        for (size_t i = 0; i < n_rows; i++) {
            if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
            size_t r0 = rows[i], u = h->flat[r0], v1 = h->flat[r0 + 1];
            if (u == v1) x.n[u] += 1 << 1, x.sq[u] = hold_sum(x.sq[u], 1 << (1 << 1), "a square");
            else x.n[u]++, x.n[v1]++, x.sq[u] = hold_sum(x.sq[u], 1, "a square"), x.sq[v1] = hold_sum(x.sq[v1], 1, "a square");
        }
    } else {
        for (size_t i = 0; i < n_rows; i++) {
            if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
            size_t r0 = rows[i], end = r0 + span_len;
            for (size_t t = r0; t < end; t++) {
                size_t a = h->flat[t], c = x.one[a]++;
                x.n[a]++, x.sq[a] = hold_sum(x.sq[a], (c << 1) + 1, "a square");
            }
            for (size_t t = r0; t < end; t++) x.one[h->flat[t]] = 0;
        }
    }
    for (size_t j = 0; j < n_sy; j++) {
        size_t na = x.narrow ? x.n_u[sy[j]] : x.n[sy[j]];
        if (na > 1 && na < N) lg_base[j] = hold_sum(e33_hlg(na), e33_hlg(N - na), "a statistic");
        else lg_base[j] = 0;
    }
    size_t k = NONE, best = 0; /* the seed: the symbol whose count varies most from stretch to stretch, not for its count but in it,
                                * so the first sides each hold many stretches and many symbols can pay on them */
    for (size_t j = 0; j < n_sy; j++) {
        size_t a = sy[j], na = x.narrow ? x.n_u[a] : x.n[a];
        if (!na) continue;
        size_t d = hold_product(n_rows, x.sq[a], "a spread") - hold_product(na, na, "a spread");
        if (k == NONE || d > best) k = a, best = d;
    }
    size_t nk = x.narrow ? x.n_u[k] : x.n[k];
    for (size_t i = 0; i < n_rows; i++) {
        if (i + (1 << (1 << 1)) < n_rows) __builtin_prefetch(&h->flat[rows[i + (1 << (1 << 1))]], 0, 0);
        size_t c = 0;
        for (size_t t = rows[i]; t < rows[i] + span_len; t++) c += h->flat[t] == k;
        side[i] = hold_product(c, n_rows, "a seed") > nk;
    }
    size_t n_pay = 0, n_left = 0;
    bool split = true, *prev_side = NULL;
    Ratio best_scored = {0, 0}, gain = {0, 0};
    bool final = false;
    for (size_t it = 0; it < n_rows; it++) {
        gain = (Ratio){0, 0};
        if (!(split = sides(h, rows, n_rows, span_len, side, prev_side, &n_left, lg_base, &x, &n_pay, sy, n_sy, moved, &gain))) break;
        if (it && !ratio_above(gain, best_scored)) {
            bool *cur = side;
            side = kept, kept = cur; /* kept holds the previous winning side; cur holds what x.nl currently tracks */
            prev_side = cur;
            break;
        }
        best_scored = gain;
        if (!memcmp(side, moved, n_rows * sizeof *side)) { final = true; break; }
        bool *old_kept = kept;
        kept = side, side = moved, moved = old_kept;
        prev_side = kept;
    }
    if (split && !final) {
        gain = (Ratio){0, 0};
        split = sides(h, rows, n_rows, span_len, side, prev_side, &n_left, lg_base, &x, &n_pay, sy, n_sy, moved, &gain);
    }
    if (split) {
        size_t cost = hold_sum(hold_product(n_rows + n_pay, (size_t)1 << HOLD_FRACTION, "a split's cost"),
                          hold_product(hold_product(n_pay, hold_places(N), "a split's cost"), (size_t)1 << (HOLD_FRACTION - 1), "a split's cost"), "a split's cost");
        split = gain.up > hold_sum(gain.down, cost, "a split's worth");
        if (split) {
            *v = (Halves){0};
            /* Every paying symbol belongs to this split. A descendant
             * needs only its own alphabet to decide whether to split. */
            v->below = hold_raw(n_pay + 1, sizeof *v->below);
            v->syms[0] = hold_raw(n_sy, sizeof *v->syms[0]), v->syms[1] = hold_raw(n_sy, sizeof *v->syms[1]);
            for (size_t j = 0; j < n_sy; j++) {
                size_t a = sy[j], l = x.narrow ? x.nl_u[a] : x.nl[a], r = (x.narrow ? x.n_u[a] : x.n[a]) - l;
                if (scratch_pays(&x, a)) v->below[v->n_below++] = a;
                if (l) v->syms[0][v->n_sy[0]++] = a;
                if (r) v->syms[1][v->n_sy[1]++] = a;
            }
            v->rows[0] = hold_raw(n_left + 1, sizeof *v->rows[0]), v->rows[1] = hold_raw(n_rows - n_left + 1, sizeof *v->rows[1]);
            for (size_t i = 0; i < n_rows; i++) v->rows[!side[i]][v->n[!side[i]]++] = rows[i];
            *surplus = hold_sum(*surplus, gain.up - gain.down - cost, "the surplus");
        }
    }
    if (x.narrow) {
        for (size_t j = 0; j < n_sy; j++) {
            size_t a = sy[j];
            x.n_u[a] = x.nl_u[a] = 0, x.sq[a] = 0;
            x.pay_bits[a / SPAN_PLACES] = 0;
        }
    } else {
        for (size_t j = 0; j < n_sy; j++) {
            size_t a = sy[j];
            x.n[a] = x.nl[a] = x.sq[a] = 0;
            x.pay_bits[a / SPAN_PLACES] = 0;
        }
    }
    return split;
}

/* Each place's whole stretches of span units, the places in order and each place's in its own: where each begins in the flat units,
 * into rows (or, rows null, only counted); returns how many. */
static size_t stretches(const Hold *h, size_t span, size_t *rows) {
    size_t n = 0;
    for (size_t q = 0; q < h->n_regions; q++) {
        for (size_t j = 0; j < h->lens[q] / span; j++) {
            if (rows) rows[n] = h->off[q] + j * span;
            n++;
        }
    }
    return n;
}

static const size_t *units_of(const Hold *h, size_t k, size_t *n) {
    if (k == h->here) return *n = h->n_seq, h->seq;
    return *n = k < h->n_place ? h->place[k].n : 0, k < h->n_place ? h->place[k].seq : NULL;
}

static void lay_flat(Hold *h) { /* each place's units in a region of its own, a stretch of every length tried never across two */
    size_t places = h->n_place > h->here ? h->n_place : h->here + 1, longest = 0, n, q = 0, all = 0;
    for (size_t k = 0; k < places; k++) {
        units_of(h, k, &n), q += n != 0, all = hold_sum(all, n, "the units laid out");
        if (n > longest) longest = n;
    }
    h->longest = longest, h->n_regions = q, h->n_flat = all;
    h->flat = room_for(h->flat, &h->flat_cap, all ? all : 1, sizeof *h->flat);
    h->lens = room_for(h->lens, &h->lens_cap, q ? q : 1, sizeof *h->lens), h->off = room_for(h->off, &h->off_cap, q ? q : 1, sizeof *h->off);
    q = all = 0;
    for (size_t k = 0; k < places; k++) {
        const size_t *u = units_of(h, k, &n);
        if (!n) continue;
        memcpy(h->flat + all, u, n * sizeof *h->flat);
        h->off[q] = all, h->lens[q++] = n, all += n;
    }
}

/* Every span is tried at once on the cores, class by class: each core takes the largest class waiting, tries it with a scratch of
 * its own, and leaves its two sides waiting; the cores stop when none waits and none is being tried. Each span's classes are read
 * off its tree, every class's seed side before its other, so which core tried which class, and when, changes nothing: the
 * classes are those of each class tried in turn, its sides after it. (A depth at a time on every core took 31.1 s where a span
 * to a core took 22.6: a span's tree is a long chain of large classes, each depth waiting on the slowest.) */
typedef struct {
    size_t *rows, n_rows, *path, n_path, *sy, n_sy, span, of; /* a class: its stretches, its path, its symbols, its span's index */
    size_t kid;                                              /* its seed side's node (the other the next), or NONE: a leaf */
    size_t surplus;
} Node;

typedef struct {
    const Hold *h;
    pthread_mutex_t lock;
    pthread_cond_t more;
    Node *chunk[sizeof(size_t) * CHAR_BIT]; /* node i in chunk k = the places of i + 1, less one; none ever moves */
    size_t n, *wait, n_wait, wait_cap, busy, waiters; /* the nodes, those waiting (a heap, the largest first), busy, sleeping cores */
    Scratch *x;                             /* each core's, made as it is first used */
    size_t used, spans;                     /* the cores that grow it, and the spans tried */
} Pool;

static Node *node_at(Pool *p, size_t i) {
    size_t k = hold_places(i + 1) - 1;
    return &p->chunk[k][i + 1 - ((size_t)1 << k)];
}

static size_t node_made(Pool *p) { /* a new node's number, under the lock */
    size_t i = p->n++, k = hold_places(i + 1) - 1;
    if (!p->chunk[k]) p->chunk[k] = nought((size_t)1 << k, sizeof(Node));
    return i;
}

static size_t node_work(Pool *p, size_t i) { Node *c = node_at(p, i); return c->n_rows * c->span + c->n_sy; }

static void wait_put(Pool *p, size_t i) { /* under the lock */
    p->wait = room_for(p->wait, &p->wait_cap, p->n_wait + 1, sizeof *p->wait);
    size_t at = p->n_wait++, w = node_work(p, i);
    for (; at && node_work(p, p->wait[(at - 1) >> 1]) < w; at = (at - 1) >> 1) p->wait[at] = p->wait[(at - 1) >> 1];
    p->wait[at] = i;
}

static size_t wait_take(Pool *p) { /* under the lock, some waiting */
    size_t top = p->wait[0], last = p->wait[--p->n_wait], w = node_work(p, last), at = 0;
    for (size_t kid; (kid = (at << 1) + 1) < p->n_wait; at = kid) {
        if (kid + 1 < p->n_wait && node_work(p, p->wait[kid + 1]) > node_work(p, p->wait[kid])) kid++;
        if (node_work(p, p->wait[kid]) <= w) break;
        p->wait[at] = p->wait[kid];
    }
    if (p->n_wait) p->wait[at] = last;
    return top;
}

static void scratch_free(Scratch *x) {
    free(x->n_u), free(x->nl_u), free(x->one_u), free(x->n), free(x->nl), free(x->sq), free(x->one);
    free(x->pay_bits), free(x->w), free(x->side), free(x->moved), free(x->kept), free(x->lg_base);
}

static Scratch *scratch_of(Pool *p, size_t core) {
    Scratch *x = &p->x[core];
    if (!x->sq) {
        size_t S = p->h->n_sym, words = (S + SPAN_PLACES - 1) / SPAN_PLACES;
        bool narrow = p->h->n_flat <= UINT_MAX && p->h->longest <= USHRT_MAX;
        *x = (Scratch){.narrow = narrow, .sq = nought(S, sizeof(size_t)),
                       .pay_bits = nought(words ? words : 1, sizeof(span)), .w = nought(S << 1, sizeof(Ratio))};
        if (narrow) x->n_u = nought(S, sizeof(unsigned int)), x->nl_u = nought(S, sizeof(unsigned int)), x->one_u = nought(S, sizeof(unsigned short));
        else x->n = nought(S, sizeof(size_t)), x->nl = nought(S, sizeof(size_t)), x->one = nought(S, sizeof(size_t));
    }
    return x;
}

static void roots_part(void *ctx, size_t core, size_t from, size_t to) { /* each span's first class: every stretch and symbol, a
                                                                          * span in `used` to a part */
    Pool *p = ctx;
    const Hold *h = p->h;
    Scratch *x = scratch_of(p, core);
    for (size_t u = from; u < to; u++)
        for (size_t i = u; i < p->spans; i += p->used) {
            Node *r = node_at(p, i);
            r->n_rows = stretches(h, r->span, NULL), r->rows = nought(r->n_rows ? r->n_rows : 1, sizeof *r->rows);
            (void)stretches(h, r->span, r->rows);
            r->sy = nought(h->n_sym ? h->n_sym : 1, sizeof *r->sy);
            if (x->narrow) {
                for (size_t q = 0; q < r->n_rows; q++)
                    for (size_t t = r->rows[q]; t < r->rows[q] + r->span; t++) x->one_u[h->flat[t]] = 1;
                for (size_t a = 0; a < h->n_sym; a++)
                    if (x->one_u[a]) r->sy[r->n_sy++] = a, x->one_u[a] = 0;
            } else {
                for (size_t q = 0; q < r->n_rows; q++)
                    for (size_t t = r->rows[q]; t < r->rows[q] + r->span; t++) x->one[h->flat[t]] = 1;
                for (size_t a = 0; a < h->n_sym; a++)
                    if (x->one[a]) r->sy[r->n_sy++] = a, x->one[a] = 0;
            }
        }
}

static void pool_part(void *ctx, size_t core, size_t from, size_t to) { /* a core trying classes till none waits or is tried */
    Pool *p = ctx;
    (void)from, (void)to;
    Scratch *x = scratch_of(p, core);
    size_t next_i = NONE;
    pthread_mutex_lock(&p->lock);
    for (;;) {
        size_t i = next_i;
        next_i = NONE;
        if (i == NONE) {
            while (!p->n_wait && p->busy) {
                p->waiters++;
                pthread_cond_wait(&p->more, &p->lock);
                p->waiters--;
            }
            if (!p->n_wait) break;
            i = wait_take(p);
            p->busy++;
        }
        Node c = *node_at(p, i);
        pthread_mutex_unlock(&p->lock);
        Halves v;
        size_t surplus = 0;
        bool split = c.n_rows > 1 && fission_step(p->h, c.rows, c.n_rows, c.span, c.sy, c.n_sy, x, &surplus, &v);
        /* No later visit needs this node's active alphabet. When a
         * split succeeds the two children already own the partition.
         * These buffers are private while this worker holds the node. */
        free(c.sy);
        if (split) free(c.rows);
        pthread_mutex_lock(&p->lock);
        node_at(p, i)->surplus = surplus, node_at(p, i)->sy = NULL;
        if (split) {
            size_t kid = node_made(p);
            (void)node_made(p);
            Node *parent = node_at(p, i);
            parent->kid = kid;
            parent->rows = NULL, parent->path = v.below, parent->n_path = v.n_below;
            size_t big = v.n[1] > v.n[0] ? 1 : 0, small = big ^ 1;
            for (size_t k = 0; k < 1 + 1; k++) {
                Node *s = node_at(p, kid + k);
                *s = (Node){.rows = v.rows[k], .n_rows = v.n[k], .sy = v.syms[k], .n_sy = v.n_sy[k],
                            .span = c.span, .of = c.of, .kid = NONE};
            }
            /* Keep the smaller child in-thread to halve lock/heap/futex traffic; publish the larger child. */
            wait_put(p, kid + big);
            if (p->waiters && v.n[big] > 1) pthread_cond_signal(&p->more);
            next_i = kid + small;
        } else {
            p->busy--;
            if (!p->n_wait && !p->busy && p->waiters) pthread_cond_broadcast(&p->more);
        }
    }
    if (p->waiters) pthread_cond_broadcast(&p->more);
    pthread_mutex_unlock(&p->lock);
}

/* Only the winning span needs complete paths. Visit its tree in the
 * original order with a single prefix. A symbol's first occurrence
 * on a path owns it through both subtrees. Release just the entries
 * born here on return, including when the other branch also pays. */
static void leaves_read(Pool *p, size_t at, Leaves *out, size_t *path, size_t n, bool *seen) {
    Node *c = node_at(p,at);
    if (c->kid == NONE) {
        out->leaf = room_for(out->leaf,&out->cap,out->n+1,sizeof *out->leaf);
        size_t *copy = nought(n+1,sizeof *copy);
        if (n) memcpy(copy,path,n*sizeof *copy);
        out->leaf[out->n++] = (Leaf){c->rows,c->n_rows,copy,n};
        c->rows = NULL;
        return;
    }
    size_t before = n;
    for (size_t k = 0; k < c->n_path; k++) {
        size_t x = c->path[k];
        if (!seen[x]) seen[x] = true, path[n++] = x;
    }
    leaves_read(p,c->kid,out,path,n,seen);
    leaves_read(p,c->kid+1,out,path,n,seen);
    while (n > before) seen[path[--n]] = false;
}

static void spans_on_cores(const Hold *h, Leaves *by_span, size_t n_spans) {
    /* No more cores than the flat holds a unit for each symbol of each: a core's scratch is five words, a truth and two pairs of
     * ratios a symbol, and the symbols are every unit named; on 24 cores at 1.9 GB heard it held 8 GB more than her state. A class
     * is the same tried on any core. */
    size_t cores = crew_size(h->crew) ? crew_size(h->crew) : 1, used = h->n_flat / (h->n_sym ? h->n_sym : 1);
    used = used < 1 ? 1 : used > cores ? cores : used;
    Pool p = {.h = h, .x = nought(cores, sizeof(Scratch)), .used = used, .spans = n_spans};
    pthread_mutex_init(&p.lock, NULL), pthread_cond_init(&p.more, NULL);
    for (size_t i = 0; i < n_spans; i++) {
        Node *r = node_at(&p, node_made(&p));
        r->span = (size_t)1 << (i + 1), r->of = i, r->kid = NONE;
    }
    crew_run(h->crew, used < n_spans ? used : n_spans, roots_part, &p);
    for (size_t i = 0; i < n_spans; i++) wait_put(&p, i);
    crew_run(h->crew, used, pool_part, &p);
    for (size_t i = 0; i < p.n; i++) {
        Node *c = node_at(&p,i);
        by_span[c->of].n += c->kid == NONE;
        by_span[c->of].surplus = hold_sum(by_span[c->of].surplus, c->surplus, "the surplus");
    }
    for (size_t c = 0; c < cores; c++) scratch_free(p.x+c);
    size_t win = 0;
    for (size_t i = 1; i < n_spans; i++) if (by_span[i].surplus > by_span[win].surplus) win = i;
    if (n_spans && by_span[win].surplus) {
        size_t *path = nought(h->n_sym+1,sizeof *path), n = by_span[win].n;
        bool *seen = nought(h->n_sym+1,sizeof *seen);
        by_span[win].n = 0;
        leaves_read(&p,win,by_span+win,path,0,seen);
        if (n != by_span[win].n) refuse("a different number of classes");
        free(path), free(seen);
    }
    for (size_t i = 0; i < p.n; i++) {
        Node *c = node_at(&p, i);
        free(c->rows), free(c->sy), free(c->path);
    }
    for (size_t k = 0; k < sizeof p.chunk / sizeof *p.chunk; k++) free(p.chunk[k]);
    free(p.x), free(p.wait), pthread_mutex_destroy(&p.lock), pthread_cond_destroy(&p.more);
}

/* ---- the growth on the card ------------------------------------------------------------------------------------------- */

/* The card holds the units, a length's stretches as their symbols and counts, each symbol's counts, tests and log ratios, and each
 * stretch's scores; the processor holds the fission's choices, the same as above, and asks the card for what they rest on. */
typedef struct {
    Card *c;
    HoldOps o;
    size_t lg_cap;          /* slots a length takes: every unit heard */
    Ratio *scl, *scr;       /* the stretches' scores, back from the card */
    size_t *g_nl, *g_nr;    /* the node's symbols' side counts, back from the card */
    bool *g_pay, *on_path;  /* whether each pays; and the symbols on the node's path */
    size_t red[HOLD_REDUCED];
} OnCard;

static void launch(OnCard *g, const char *kernel, size_t lanes) {
    void *args[] = {&g->o};
    card_run(g->c, kernel, lanes, args);
}

static void reduced(OnCard *g, const size_t *from) { /* the reductions' cells set, or (from null) read back */
    if (from) card_put(g->c, g->o.red, from, sizeof g->red);
    else card_get(g->c, g->red, g->o.red, sizeof g->red);
}

/* The sides' paying symbols and each stretch's scores under them, as sides() above; false when one side holds every stretch. */
static bool sides_on_card(OnCard *g, size_t n_rows, size_t span, const bool *side, size_t *n_pay) {
    size_t n_left = 0;
    for (size_t i = 0; i < n_rows; i++) n_left += side[i];
    if (!n_left || n_left == n_rows) return false;
    size_t N = n_rows * span, NL = n_left * span, NR = N - NL;
    HoldOps *o = &g->o;
    card_put(g->c, o->side, side, n_rows * sizeof *side);
    o->zero_all = 0, launch(g, "hold_zero", o->n_sy);
    o->sided = 1, o->want = 1, o->squares = 0, o->into = o->nl, launch(g, "hold_tally", o->lanes);
    size_t nought_red[HOLD_REDUCED] = {0};
    reduced(g, nought_red);
    o->N = N, o->NL = NL, o->NR = NR, o->at_places = hold_lg(hold_places(N)), launch(g, "hold_pay", o->n_sy);
    reduced(g, NULL);
    *n_pay = g->red[HOLD_PAY];
    size_t rn = N - g->red[HOLD_PN], rl = NL - g->red[HOLD_PNL], rr = NR - g->red[HOLD_PNR];
    Ratio l = rn ? hold_ratio_of(hold_sum(hold_product(rl, N, "a side's rest"), rn, "a side's rest"), hold_product(NL + 1, rn, "a side's rest"))
                 : (Ratio){0, 0};
    Ratio r = rn ? hold_ratio_of(hold_sum(hold_product(rr, N, "a side's rest"), rn, "a side's rest"), hold_product(NR + 1, rn, "a side's rest"))
                 : (Ratio){0, 0};
    o->rest_l_up = l.up, o->rest_l_down = l.down, o->rest_r_up = r.up, o->rest_r_down = r.down;
    launch(g, "hold_tilt", o->n_sy);
    launch(g, "hold_unscore", n_rows);
    launch(g, "hold_score", o->lanes);
    card_get(g->c, g->scl, o->scl, n_rows * sizeof *g->scl);
    card_get(g->c, g->scr, o->scr, n_rows * sizeof *g->scr);
    return true;
}

/* fission_step() above, its counting on the card, and the sides tried in turn: the same choices in the same order, so the same
 * classes. */
static void fission_on_card(OnCard *g, const size_t *rows, size_t n_rows, size_t span, const size_t *path, size_t n_path,
                            const size_t *sy, size_t n_sy, Leaves *out) {
    if (n_rows <= 1) {
        leaf_add(out, rows, n_rows, path, n_path);
        return;
    }
    HoldOps *o = &g->o;
    size_t N = n_rows * span;
    card_put(g->c, o->rows, rows, n_rows * sizeof *rows);
    card_put(g->c, o->sy, sy, n_sy * sizeof *sy);
    o->n_rows = n_rows, o->n_sy = n_sy, o->lanes = n_rows * o->width;
    o->sided = 0, o->squares = 1, o->into = o->n, launch(g, "hold_tally", o->lanes);
    size_t seed_red[HOLD_REDUCED] = {0};
    seed_red[HOLD_SEED] = NONE;
    reduced(g, seed_red);
    launch(g, "hold_spread", n_sy), launch(g, "hold_seed", n_sy);
    reduced(g, NULL);
    size_t k = g->red[HOLD_SEED], n_k = 0;
    card_get(g->c, &n_k, o->n + k * sizeof(size_t), sizeof n_k);
    o->k = k, o->n_k = n_k, launch(g, "hold_seed_side", n_rows);
    bool *side = nought(n_rows, sizeof *side), *moved = nought(n_rows, sizeof *moved), *kept = nought(n_rows, sizeof *kept);
    card_get(g->c, side, o->side, n_rows * sizeof *side);
    size_t n_pay = 0;
    bool split = true;
    Ratio best_scored = {0, 0};
    for (size_t it = 0; it < n_rows && split; it++) { /* stretches move while the sides score them better, and no longer */
        if (!(split = sides_on_card(g, n_rows, span, side, &n_pay))) break;
        Ratio scored = {0, 0};
        for (size_t i = 0; i < n_rows; i++) ratio_add(&scored, side[i] ? g->scl[i] : g->scr[i]);
        if (it && !ratio_above(scored, best_scored)) {
            memcpy(side, kept, n_rows * sizeof *side);
            break;
        }
        best_scored = scored, memcpy(kept, side, n_rows * sizeof *side);
        bool same = true;
        for (size_t i = 0; i < n_rows; i++) moved[i] = ratio_above(g->scl[i], g->scr[i]), same &= moved[i] == side[i];
        if (same) break;
        memcpy(side, moved, n_rows * sizeof *side);
    }
    free(kept);
    if (split) split = sides_on_card(g, n_rows, span, side, &n_pay);
    size_t *below = NULL, n_below = n_path, *left = NULL, n_left = 0, *right = NULL, n_right = 0;
    if (split) {
        Ratio gain = {0, 0};
        for (size_t i = 0; i < n_rows; i++) ratio_add(&gain, side[i] ? g->scl[i] : g->scr[i]);
        size_t cost = hold_sum(hold_product(n_rows + n_pay, (size_t)1 << HOLD_FRACTION, "a split's cost"),
                               hold_product(hold_product(n_pay, hold_places(N), "a split's cost"), (size_t)1 << (HOLD_FRACTION - 1), "a split's cost"),
                               "a split's cost");
        split = gain.up > hold_sum(gain.down, cost, "a split's worth");
        if (split) {
            launch(g, "hold_gather", n_sy);
            card_get(g->c, g->g_nl, o->g_nl, n_sy * sizeof *g->g_nl);
            card_get(g->c, g->g_nr, o->g_nr, n_sy * sizeof *g->g_nr);
            card_get(g->c, g->g_pay, o->g_pay, n_sy * sizeof *g->g_pay);
            below = nought(n_path + n_pay + 1, sizeof *below);
            if (n_path) memcpy(below, path, n_path * sizeof *path);
            for (size_t p = 0; p < n_path; p++) g->on_path[path[p]] = true; /* a symbol already on the path keeps its one place there */
            left = nought(n_sy, sizeof *left), right = nought(n_sy, sizeof *right);
            for (size_t j = 0; j < n_sy; j++) {
                if (g->g_pay[j] && !g->on_path[sy[j]]) below[n_below++] = sy[j];
                if (g->g_nl[j]) left[n_left++] = sy[j];
                if (g->g_nr[j]) right[n_right++] = sy[j];
            }
            for (size_t p = 0; p < n_path; p++) g->on_path[path[p]] = false;
            out->surplus = hold_sum(out->surplus, gain.up - gain.down - cost, "the surplus");
        }
    }
    o->zero_all = 1, launch(g, "hold_zero", n_sy); /* nought again, for the classes below */
    free(moved);
    if (split) {
        size_t *part = nought(n_rows, sizeof *part), n_part = 0;
        for (size_t i = 0; i < n_rows; i++)
            if (side[i]) part[n_part++] = rows[i];
        fission_on_card(g, part, n_part, span, below, n_below, left, n_left, out);
        n_part = 0;
        for (size_t i = 0; i < n_rows; i++)
            if (!side[i]) part[n_part++] = rows[i];
        fission_on_card(g, part, n_part, span, below, n_below, right, n_right, out);
        free(below), free(part), free(left), free(right);
    } else leaf_add(out, rows, n_rows, path, n_path);
    free(side);
}

/* A length's stretches on the card: each one's symbols, their counts and how many. */
typedef struct {
    size_t sym, cnt, len;
} Lengths;

static Lengths lengths_alloc(Card *c, size_t n) {
    return (Lengths){card_alloc(c, n * sizeof(size_t)), card_alloc(c, n * sizeof(size_t)), card_alloc(c, n * sizeof(size_t))};
}

static void lengths_free(Card *c, Lengths l) { card_free(c, l.sym), card_free(c, l.cnt), card_free(c, l.len); }

/* Every length on the card, one after another: a length's stretches are the merges of the last length's neighbours. */
static void spans_on_card(const Hold *h, Leaves *by_span, size_t n_spans, const size_t *sy, size_t n_sy) {
    size_t n = h->n_flat, S = h->n_sym;
    OnCard g = {.c = h->card};
    Card *c = h->card;
    HoldOps *o = &g.o;
    o->seq = card_alloc(c, n * sizeof(size_t)), card_put(c, o->seq, h->flat, n * sizeof(size_t));
    Lengths one = lengths_alloc(c, n), other = lengths_alloc(c, n), *cur = &one, *next = &other;
    o->red = card_alloc(c, sizeof g.red);
    o->rows = card_alloc(c, (n >> 1) * sizeof(size_t)), o->side = card_alloc(c, n >> 1);
    o->scl = card_alloc(c, (n >> 1) * sizeof(Ratio)), o->scr = card_alloc(c, (n >> 1) * sizeof(Ratio));
    o->n = card_alloc(c, S * sizeof(size_t)), o->nl = card_alloc(c, S * sizeof(size_t)), o->nr = card_alloc(c, S * sizeof(size_t));
    o->sq = card_alloc(c, S * sizeof(size_t)), o->pay = card_alloc(c, S), o->wl = card_alloc(c, S * sizeof(Ratio));
    o->wr = card_alloc(c, S * sizeof(Ratio)), o->sy = card_alloc(c, S * sizeof(size_t));
    o->g_nl = card_alloc(c, S * sizeof(size_t)), o->g_nr = card_alloc(c, S * sizeof(size_t)), o->g_pay = card_alloc(c, S);
    size_t *zeros = nought(S, sizeof *zeros);
    card_put(c, o->n, zeros, S * sizeof *zeros), card_put(c, o->nl, zeros, S * sizeof *zeros);
    card_put(c, o->nr, zeros, S * sizeof *zeros), card_put(c, o->sq, zeros, S * sizeof *zeros), card_put(c, o->pay, zeros, S);
    free(zeros);
    g.scl = nought(n >> 1, sizeof(Ratio)), g.scr = nought(n >> 1, sizeof(Ratio));
    g.g_nl = nought(S, sizeof(size_t)), g.g_nr = nought(S, sizeof(size_t)), g.g_pay = nought(S, sizeof(bool));
    g.on_path = nought(S, sizeof(bool));
    o->sym2 = cur->sym, o->cnt2 = cur->cnt, o->len2 = cur->len, o->n_rows = n;
    launch(&g, "hold_first", n);
    for (size_t i = 0; i < n_spans; i++) {
        size_t span = (size_t)1 << (i + 1), n_rows = stretches(h, span, NULL), *rows = nought(n_rows, sizeof *rows);
        o->sym = cur->sym, o->cnt = cur->cnt, o->len = cur->len, o->cap = span >> 1;
        o->sym2 = next->sym, o->cnt2 = next->cnt, o->len2 = next->len, o->n_rows = n / span;
        size_t wide[HOLD_REDUCED] = {0};
        reduced(&g, wide);
        launch(&g, "hold_merge", n / span); /* every place's stretches, whole or not: the next length's halves */
        reduced(&g, NULL);
        Lengths *was = cur;
        cur = next, next = was;
        o->sym = cur->sym, o->cnt = cur->cnt, o->len = cur->len, o->cap = span, o->width = g.red[HOLD_WIDTH];
        (void)stretches(h, span, rows);
        for (size_t r = 0; r < n_rows; r++) rows[r] /= span; /* the card's stretches tile each place: a stretch by its number */
        fission_on_card(&g, rows, n_rows, span, NULL, 0, sy, n_sy, &by_span[i]);
        for (size_t f = 0; f < by_span[i].n; f++)
            for (size_t r = 0; r < by_span[i].leaf[f].n_rows; r++) by_span[i].leaf[f].rows[r] *= span; /* and read back by where it begins */
        free(rows);
    }
    card_wait(c);
    lengths_free(c, one), lengths_free(c, other);
    size_t held[] = {o->seq, o->red, o->rows, o->side, o->scl, o->scr, o->n, o->nl, o->nr, o->sq, o->pay, o->wl, o->wr, o->sy,
                     o->g_nl, o->g_nr, o->g_pay};
    for (size_t i = 0; i < sizeof held / sizeof *held; i++) card_free(c, held[i]);
    free(g.scl), free(g.scr), free(g.g_nl), free(g.g_nr), free(g.g_pay), free(g.on_path);
}

void hold_card(Hold *h, Card *card) {
    h->card = card;
    if (card) card_load(card, "hold", hold_lanes);
}

/* For a path symbol a missing from this leaf, the two stored numbers
 * would be g[a] and (Nc+1)g[a]. A membership bit distinguishes this
 * case from a symbol outside the path, which has the pooled rate. */
static size_t *absent_columns(Hold *h, const Leaves *best, const size_t *g, size_t *c) {
    size_t *rank = nought(h->n_sym,sizeof *rank), n = 0, entries = 0;
    for (size_t j = 0; j < best->n; j++) {
        const Leaf *f = best->leaf+j;
        for (size_t i = 0; i < f->n_rows; i++)
            for (size_t x = f->rows[i]; x < f->rows[i]+h->span; x++) c[h->flat[x]] = 1;
        for (size_t i = 0; i < f->n_path; i++) {
            size_t a = f->path[i];
            if (!c[a]) entries++, n += !rank[a], rank[a] = 1;
        }
        for (size_t i = 0; i < f->n_rows; i++)
            for (size_t x = f->rows[i]; x < f->rows[i]+h->span; x++) c[h->flat[x]] = 0;
    }
    size_t words = n ? (n-1)/SPAN_PLACES+1 : 0;
    size_t table = hold_product(n,sizeof *h->column,"the shared ground");
    size_t row = hold_sum(sizeof(size_t),hold_product(words,sizeof(span),"a membership row"),"a membership row");
    table = hold_sum(table,hold_product(best->n,row,"the membership table"),"the membership table");
    if (table >= hold_product(entries,sizeof(Tilt)+sizeof(size_t),"the repeated shares")) return free(rank), NULL;
    h->column = nought(n,sizeof *h->column);
    for (size_t a = 0; a < h->n_sym; a++) if (rank[a]) {
        if (!g[a]) refuse("an absent share without ground");
        h->column[h->n_columns++] = (GroundCount){a,g[a]};
        rank[a] = h->n_columns;
    }
    return rank;
}

static void grow(Hold *h) {
    h->grow_heard = h->heard;
    h->grow_owed = false;
    lay_flat(h);
    size_t n = h->n_flat, best_span = 0, S = h->n_sym, n_spans = 0;
    for (size_t span = 1 + 1; span << 1 <= h->longest; span <<= 1) n_spans++; /* a stretch of more than one unit, while some place
                                                                               * holds two */
    Leaves *tried = nought(n_spans ? n_spans : 1, sizeof *tried);
    size_t slot = sizeof(size_t) + (sizeof(Lengths) << 1) + (sizeof(Ratio) << 1), sym = sizeof(Ratio) << 1 << 1 << 1;
    size_t need = hold_sum(hold_product(n, slot, "the growth's room"), hold_product(S, sym, "the growth's room"), "the growth's room");
    if (h->card && n_spans && h->n_regions <= 1 && crew_size(h->crew) < 1 + 1 && card_spare(h->card) > need) { /* on the card where no crew is given and it
                                                    * has the room (its lengths, rows and sides a stretch each, its counts a symbol each),
                                                    * else on the cores: their pool of classes beat its round trips on the whole rung */
        size_t *sy = nought(S, sizeof *sy), n_sy = 0;
        bool *seen = nought(S, sizeof *seen);
        for (size_t q = 0; q < h->n_regions; q++)
            for (size_t t = h->off[q]; t < h->off[q] + h->lens[q]; t++) seen[h->flat[t]] = true;
        for (size_t a = 0; a < S; a++)
            if (seen[a]) sy[n_sy++] = a;
        spans_on_card(h, tried, n_spans, sy, n_sy);
        free(sy), free(seen);
    } else spans_on_cores(h, tried, n_spans);
    Leaves best = {0};
    h->tried_surplus = resized(h->tried_surplus, n_spans + 1, sizeof *h->tried_surplus), h->tried_classes = resized(h->tried_classes, n_spans + 1, sizeof *h->tried_classes);
    for (size_t i = 0; i < n_spans; i++) h->tried_surplus[i] = tried[i].surplus, h->tried_classes[i] = tried[i].n;
    h->n_tried = n_spans;
    for (size_t i = 0; i < n_spans; i++)
        if (!best_span || tried[i].surplus > best.surplus) leaves_free(&best), best = tried[i], best_span = (size_t)1 << (i + 1);
        else leaves_free(&tried[i]);
    free(tried);
    classes_free(h);
    if (!best_span || !best.surplus) {
        leaves_free(&best);
        free(h->flat), h->flat = NULL, h->flat_cap = h->n_flat = 0;
        return;
    }
    size_t span = best_span, n_rows = stretches(h, span, NULL), G = n_rows * span;
    bool short_of = best.n <= USHRT_MAX;
    size_t *g = nought(S, sizeof *g), *c = nought(S, sizeof *c), *rows = nought(n_rows, sizeof *rows);
    unsigned short *of_s = short_of ? nought(n, sizeof *of_s) : NULL;
    size_t *of = short_of ? NULL : nought(n, sizeof *of);
    (void)stretches(h, span, rows);
    for (size_t r = 0; r < n_rows; r++)
        for (size_t t = rows[r]; t < rows[r] + span; t++) g[h->flat[t]]++;
    h->span = span, h->surplus = best.surplus, h->n_cls = best.n;
    h->cls = nought(best.n, sizeof *h->cls), class_rows(&h->trans,best.n,best.n);
    size_t *rank = absent_columns(h,&best,g,c);
    for (size_t i = 0; i < best.n; i++) {
        Leaf *f = &best.leaf[i];
        if (short_of) {
            for (size_t r = 0; r < f->n_rows; r++) {
                of_s[f->rows[r]] = (unsigned short)i;
                for (size_t t = f->rows[r]; t < f->rows[r] + span; t++) c[h->flat[t]]++;
            }
        } else {
            for (size_t r = 0; r < f->n_rows; r++) {
                of[f->rows[r]] = i;
                for (size_t t = f->rows[r]; t < f->rows[r] + span; t++) c[h->flat[t]]++;
            }
        }
        size_t Nc = f->n_rows * span, rg = G, rc = Nc;
        Class *k = &h->cls[i];
        size_t own = 0;
        for (size_t p = 0; p < f->n_path; p++) own += !rank || c[f->path[p]];
        k->tilt = nought(own+1,sizeof *k->tilt);
        for (size_t p = 0; p < f->n_path; p++) {
            size_t a = f->path[p];
            rg -= g[a], rc -= c[a];
            if (rank && !c[a]) bf_set(&k->absent,rank[a]-1);
            else k->tilt[k->n_tilt++] = (Tilt){a, hold_sum(hold_product(c[a], G, "a tilt"), g[a], "a tilt"), hold_product(Nc + 1, g[a], "a tilt")};
        }
        k->by_sym = nought(own+1,sizeof *k->by_sym);
        size_t *tmp = nought(own+1,sizeof *tmp);
        for (size_t p = 0; p < own; p++) k->by_sym[p] = p;
        by_sym(k->tilt,k->by_sym,tmp,own);
        free(tmp);
        k->rest_num = rg ? hold_sum(hold_product(rc, G, "a tilt"), rg, "a tilt") : 1;
        k->rest_den = rg ? hold_product(Nc + 1, rg, "a tilt") : 1;
        k->unit = hold_product(Nc + 1, G, "a tilt"), k->held = f->n_rows;
        for (size_t r = 0; r < f->n_rows; r++) /* nought again, for the next class */
            for (size_t t = f->rows[r]; t < f->rows[r] + span; t++) c[h->flat[t]] = 0;
    }
    /* A class follows another within a place. Both traversals
     * use exactly these positions, even when a row stays empty. */
    for (size_t pass = 0; pass < (1 << 1); pass++) {
        for (size_t r = 0, rq = 0; r + 1 < n_rows; r++) {
            while (rq + 1 < h->n_regions && h->off[rq + 1] <= rows[r]) rq++;
            size_t rq1 = rq; while (rq1 + 1 < h->n_regions && h->off[rq1 + 1] <= rows[r + 1]) rq1++;
            if (rq != rq1) continue;
            size_t a = short_of ? of_s[rows[r]] : of[rows[r]], b = short_of ? of_s[rows[r + 1]] : of[rows[r + 1]];
            if (pass) class_add(&h->trans, a, b); else class_mark(&h->trans, a, b);
        }
        if (!pass) class_pack(&h->trans);
    }
    free(rank), free(g), free(c), free(of), free(of_s), free(rows), free(h->flat);
    leaves_free(&best);
    h->flat = NULL, h->flat_cap = h->n_flat = 0; /* the units laid out again as the classes next grow */
    room_given_back(); /* the growth's many rooms, freed, not kept from the rest of her */
}

void hold_grow(Hold *h) {
    if (!h) return;
    h->defer_grow = false;
    if (h->heard && (h->grow_owed || h->heard != h->grow_heard)) grow(h);
}

void hold_hear(Hold *h, size_t sym) {
    if (h->past.start) hold_unindex(h);
    h->seq = room_for(h->seq, &h->seq_cap, h->n_seq + 1, sizeof *h->seq);
    h->seq[h->n_seq++] = sym;
    if (h->window && h->here != h->whole && h->n_seq > h->window + h->window) /* the place's last `window` kept, brought to the
                                                                                 * start: hers kept whole, for where her prompt began is
                                                                                 * counted from her first (a lending at a prompt took
                                                                                 * out a raster it had never laid) */
        memmove(h->seq, h->seq + h->n_seq - h->window, h->window * sizeof *h->seq), h->n_seq = h->window;
    if (sym >= h->n_sym) h->n_sym = sym + 1;
    size_t n = ++h->heard;
    if (!(n & (n - 1))) { /* each time what she heard doubles */
        if (h->defer_grow) h->grow_owed = true;
        else grow(h);
    }
}

void hold_heed(Hold *h, size_t sym) {
    h->seq = room_for(h->seq, &h->seq_cap, h->n_seq + 1, sizeof *h->seq);
    h->seq[h->n_seq++] = sym;
}

void hold_hear_places(Hold *h, size_t n, const size_t *place, const size_t *sym) {
    if (!n) return;
    if (n == 1 || (!h->defer_grow && hold_places(h->heard + n) != hold_places(h->heard))) {
        for (size_t i = 0; i < n; i++) hold_enter(h, place[i]), hold_hear(h, sym[i]);
        return;
    }
    if (h->past.start) hold_unindex(h);
    size_t hi = place[n - 1], most = (hi > h->here ? hi : h->here) + 1;
    if (h->n_place < most) {
        h->place = room_for(h->place, &h->place_cap, most, sizeof *h->place);
        memset(h->place + h->n_place, 0, (most - h->n_place) * sizeof *h->place);
        h->n_place = most;
    }
    h->place[h->here] = (HoldPlace){h->seq, h->n_seq, h->seq_cap};
    for (size_t i = 0; i < n; i++) {
        size_t pl = place[i], sy = sym[i];
        HoldPlace *p = &h->place[pl];
        p->seq = room_for(p->seq, &p->cap, p->n + 1, sizeof *p->seq);
        p->seq[p->n++] = sy;
        if (h->window && pl != h->whole && p->n > h->window + h->window)
            memmove(p->seq, p->seq + p->n - h->window, h->window * sizeof *p->seq), p->n = h->window;
        if (sy >= h->n_sym) h->n_sym = sy + 1;
    }
    size_t old = h->heard;
    h->heard += n;
    if (hold_places(h->heard) != hold_places(old)) h->grow_owed = true;
    HoldPlace *cur = &h->place[h->here];
    h->seq = cur->seq, h->n_seq = cur->n, h->seq_cap = cur->cap, *cur = (HoldPlace){0};
}

/* A deficit is measured from the best score after a complete
 * observation. Keep the residue of its release, in spanths. */
void locale_observe(const Hold *h, Crossing *c, size_t u) {
    Locale *r = h->past.locale;
    size_t k = r->classes, s = h->span, *whole = r->total;
    if (u>=h->n_sym || !r->units.total[u]) return;
    size_t mass = r->units.total[u];
    size_t best = NONE;
    c->observations++;
    /* The final account is the unpartitioned population. Use
     * the same units and common origin for this hypothesis. */
    for (size_t i = 0; i <= k; i++) {
        unsigned __int128 t = (unsigned __int128)c->deficit[i]*(s-1)+c->residue[i];
        c->residue[i] = (size_t)(t%s);
        size_t distinct = i == k ? 0 : r->distinct[i];
        size_t count = i==k ? mass : class_count(&r->units,u,i);
        size_t a = hold_sum(count*whole[k],distinct*mass,"a local observation");
        size_t b = hold_sum(whole[i]*whole[k],distinct*whole[k],"a local population");
        size_t cost = hold_lg(b)-hold_lg(a);
        c->deficit[i] = hold_sum((size_t)(t/s),cost,"the price of an observation");
        if (c->deficit[i] < best) best = c->deficit[i];
    }
    for (size_t i = 0; i <= k; i++) c->deficit[i] -= best;
}

void locale_read(const Hold *h, Crossing *c) {
    Locale *r = h->past.locale;
    size_t population = 0, support = 0, best = NONE;
    c->ground = 0;
    if (c->prompt) for (size_t i = 0; i <= r->classes; i++) {
        size_t d = hold_sum(c->prompt[i],c->deficit[i],"a locale prior");
        if (d < best) best = d;
    } else best = 0;
    for (size_t i = 0; i <= r->classes; i++) {
        size_t d = c->prompt ? hold_sum(c->prompt[i],c->deficit[i],"a locale prior")-best : c->deficit[i];
        size_t lo = 0, hi = (size_t)1 << HOLD_FRACTION;
        while (hi > lo) {
            size_t mid = lo + ((hi-lo+1)>>1);
            if (d <= ((size_t)HOLD_FRACTION<<HOLD_FRACTION) - hold_lg(mid)) lo = mid;
            else hi = mid-1;
        }
        if (i < r->classes) {
            size_t size = r->total[i]+r->distinct[i];
            population += size;
            c->weights[i] = lo;
            c->ground += r->distinct[i]*lo;
            support += size*lo;
        } else {
            size_t pooled = population*lo;
            c->stake = support+pooled;
            c->earned = c->observations > 1 && support > pooled ? support-pooled : 0;
        }
    }
}

void hold_enter(Hold *h, size_t k) {
    if (k == h->here) return;
    size_t most = (k > h->here ? k : h->here) + 1;
    if (h->n_place < most) {
        h->place = room_for(h->place, &h->place_cap, most, sizeof *h->place);
        memset(h->place + h->n_place, 0, (most - h->n_place) * sizeof *h->place);
        h->n_place = most;
    }
    h->place[h->here] = (HoldPlace){h->seq, h->n_seq, h->seq_cap};
    HoldPlace *p = &h->place[k];
    h->seq = p->seq, h->n_seq = p->n, h->seq_cap = p->cap, *p = (HoldPlace){0};
    h->here = k;
}

static size_t gcd_of(size_t a, size_t b) {
    while (b) { size_t t = a % b; a = b, b = t; }
    return a;
}

static size_t fib_coprime(size_t n) { /* stride nearest n / phi and coprime to n: Three-Distance low-discrepancy visit */
    if (n <= 1) return 1;
    size_t a = 1, b = 1;
    while (b < n && b <= (NONE >> 1)) { size_t c = a + b; a = b, b = c; }
    size_t s = (size_t)((unsigned __int128)a * n / b);
    if (!s) s = 1;
    while (gcd_of(s, n) != 1) { s = (s + 1) % n; if (!s) s = 1; }
    return s;
}

static size_t golden_phase(size_t step, size_t denom) { /* {step / phi} scaled to [0, denom), exact integer Fibonacci rotor */
    if (denom <= 1) return 0;
    size_t a = 1, b = 1, lim = step > denom ? step : denom;
    while (b <= lim && b <= (NONE >> 1)) { size_t c = a + b; a = b, b = c; }
    size_t rem = (size_t)(((unsigned __int128)step * a) % b);
    return (size_t)((unsigned __int128)rem * denom / b);
}

/* Deterministically thin src[0..n_src-1] in golden-stride order with unbiased interval-scaled golden phase so kept mass
 * tracks goal/total within budget; sets keep[i] = true for kept intervals and returns total kept units. */
static size_t thin_mask(const HoldPlace *src, size_t n_src, size_t total, size_t goal, size_t budget, size_t step, bool *keep) {
    if (!n_src || !total) return 0;
    size_t non = 0;
    for (size_t i = 0; i < n_src; i++) non += src[i].n != 0;
    size_t avg = non && total >= non ? total / non : 1;
    size_t stride = fib_coprime(n_src), start = golden_phase(step, n_src);
    unsigned __int128 bias = (unsigned __int128)golden_phase(step, total) * avg;
    size_t seen = 0, kept = 0;
    for (size_t k = 0; k < n_src; k++) {
        size_t idx = (start + (size_t)((unsigned __int128)k * stride % n_src)) % n_src, len = src[idx].n;
        if (!len) continue;
        unsigned __int128 lhs = (unsigned __int128)(seen + len) * goal + bias;
        unsigned __int128 rhs = (unsigned __int128)(kept + len) * total;
        if (kept + len <= budget && (goal >= total || lhs >= rhs)) keep[idx] = true, kept += len;
        seen += len;
    }
    return kept;
}

/* A place in the hold is a contiguous history, not a processor lane.
 * Keep completed intervals after the live lanes. At a bounded hearing
 * their combined allowance is one window per lane. Once cumulative
 * hearing passes that allowance, thin the new batch and the archive
 * in golden-stride order in proportion to their shares of h->heard,
 * replacing dropped archive slots in place so every earlier epoch keeps
 * its cumulative measure without phase-locking or recency amnesia.
 * The ordinary save walk already records each sequence separately. */
void hold_partition(Hold *h, size_t lanes) {
    if (h->here >= lanes) refuse("a hold outside its partition");
    hold_unindex(h);
    size_t room = h->archive_room ? h->archive_room : (h->window ? hold_product(lanes,h->window,"the earlier intervals") : NONE);
    size_t n = h->n_place > h->here ? h->n_place : h->here+1, live = n < lanes ? n : lanes;
    size_t cap = hold_sum(lanes,n,"the distinct intervals"), used = lanes;
    HoldPlace *src = nought(n,sizeof *src), *next = nought(cap,sizeof *next);
    size_t u_new = 0, u_old = 0;
    for (size_t p = 0; p < n; p++) {
        HoldPlace x = p == h->here ? (HoldPlace){h->seq,h->n_seq,h->seq_cap} : h->place[p];
        if (p < live && h->window && x.n > h->window) {
            memmove(x.seq,x.seq+x.n-h->window,h->window*sizeof *x.seq);
            x.seq = resized(x.seq,h->window,sizeof *x.seq), x.cap = x.n = h->window;
        }
        src[p] = x;
        if (p < live) u_new = hold_sum(u_new,x.n,"the new intervals");
        else u_old = hold_sum(u_old,x.n,"the archived intervals");
    }
    if (!h->window || hold_sum(u_new,u_old,"all intervals") <= room) {
        for (size_t p = 0; p < n; p++)
            if (src[p].n) next[used++] = src[p];
            else free(src[p].seq);
    } else if (h->heard <= room) {
        size_t rem = room;
        for (size_t p = 0; p < n; p++) {
            HoldPlace x = src[p];
            size_t take = x.n < rem ? x.n : rem;
            if (!take) { free(x.seq); continue; }
            if (take < x.n) {
                memmove(x.seq,x.seq+x.n-take,take*sizeof *x.seq);
                x.seq = resized(x.seq,take,sizeof *x.seq), x.cap = x.n = take;
            }
            next[used++] = x, rem -= take;
        }
    } else {
        /* Only a legacy header can have lost the origin. Preserve
         * its clipped estimate for this transition, then establish
         * the next origin exactly. A measured zero is a real zero. */
        size_t u_part = h->part_heard == NONE ? u_new : h->heard - h->part_heard;
        if (u_part > h->heard) u_part = h->heard;
        size_t step = u_part ? h->heard / u_part : 1;
        size_t goal_new = u_old ? (size_t)((unsigned __int128)room * u_part / h->heard) : room;
        if (goal_new > u_new) goal_new = u_new;
        bool *kn = nought(live ? live : 1, sizeof *kn);
        size_t kept_new = thin_mask(src, live, u_new, goal_new, room, step, kn);
        HoldPlace *fresh = nought(live ? live : 1, sizeof *fresh);
        size_t nf = 0;
        for (size_t i = 0; i < live; i++)
            if (kn[i]) fresh[nf++] = src[i];
            else free(src[i].seq);
        size_t n_old = n > live ? n - live : 0;
        if (n_old) {
            bool *ko = nought(n_old, sizeof *ko);
            (void)thin_mask(src + live, n_old, u_old, room - kept_new, room - kept_new, step, ko);
            size_t fi = 0;
            for (size_t i = 0; i < n_old; i++) {
                if (ko[i]) next[used++] = src[live + i];
                else {
                    free(src[live + i].seq);
                    if (fi < nf) next[used++] = fresh[fi++];
                }
            }
            while (fi < nf) next[used++] = fresh[fi++];
            free(ko);
        } else {
            for (size_t i = 0; i < nf; i++) next[used++] = fresh[i];
        }
        free(kn), free(fresh);
    }
    free(src), free(h->place);
    h->seq = NULL, h->n_seq = h->seq_cap = 0;
    h->place = next, h->n_place = used, h->place_cap = cap, h->part_heard = h->heard, h->archive_end = used;
    h->archive_units = 0;
    for (size_t p = lanes; p < used; p++) h->archive_units = hold_sum(h->archive_units, h->place[p].n, "archived intervals");
}

static void archive_thin(Hold *h, size_t live_lanes, size_t room) {
    if (!room || h->n_place <= live_lanes) return;
    size_t n_all = h->n_place - live_lanes, u_all = 0;
    for (size_t i = 0; i < n_all; i++) u_all = hold_sum(u_all, h->place[live_lanes + i].n, "archived intervals");
    if (u_all <= room) { h->archive_units = u_all; return; }
    size_t old_end = h->archive_end > live_lanes && h->archive_end < h->n_place ? h->archive_end : live_lanes;
    size_t n_old = old_end - live_lanes, n_new = h->n_place - old_end;
    size_t tot_m = h->retired_heard ? h->retired_heard : h->heard;
    size_t prev_m = h->retired_heard ? h->retired_at_thin : h->part_heard;
    size_t step = ((tot_m << (1 << 1)) / room) + 1;
    if (!n_old || !n_new || !prev_m || prev_m == NONE || tot_m <= prev_m) {
        bool *ko = nought(n_all, sizeof *ko);
        size_t kept = thin_mask(h->place + live_lanes, n_all, u_all, room, room, step, ko), w = live_lanes;
        for (size_t i = 0; i < n_all; i++) {
            if (ko[i]) h->place[w++] = h->place[live_lanes + i];
            else free(h->place[live_lanes + i].seq), h->place[live_lanes + i] = (HoldPlace){0};
        }
        free(ko), h->n_place = w, h->archive_units = kept, h->archive_end = w, h->part_heard = h->heard, h->retired_at_thin = h->retired_heard;
        return;
    }
    /* Proportional cumulative-measure reservoir compaction using cumulative retired units (concurrency-invariant). */
    size_t u_old = 0, u_new = 0, u_batch = tot_m - prev_m;
    for (size_t i = 0; i < n_old; i++) u_old = hold_sum(u_old, h->place[live_lanes + i].n, "archived intervals");
    for (size_t i = 0; i < n_new; i++) u_new = hold_sum(u_new, h->place[old_end + i].n, "archived intervals");
    size_t goal_new = (size_t)((unsigned __int128)room * u_batch / tot_m);
    if (goal_new > u_new) goal_new = u_new;
    bool *kn = nought(n_new, sizeof *kn), *ko = nought(n_old, sizeof *ko);
    size_t kept_new = thin_mask(h->place + old_end, n_new, u_new, goal_new, room, step, kn), nf = 0;
    HoldPlace *fresh = nought(n_new, sizeof *fresh);
    for (size_t i = 0; i < n_new; i++) {
        if (kn[i]) fresh[nf++] = h->place[old_end + i];
        else free(h->place[old_end + i].seq);
        h->place[old_end + i] = (HoldPlace){0};
    }
    size_t kept_old = thin_mask(h->place + live_lanes, n_old, u_old, room - kept_new, room - kept_new, step, ko), w = live_lanes, fi = 0;
    for (size_t i = 0; i < n_old; i++) {
        if (ko[i]) h->place[w++] = h->place[live_lanes + i];
        else { free(h->place[live_lanes + i].seq); if (fi < nf) h->place[w++] = fresh[fi++]; }
    }
    while (fi < nf) h->place[w++] = fresh[fi++];
    for (size_t i = w; i < old_end; i++) h->place[i] = (HoldPlace){0};
    free(kn), free(ko), free(fresh);
    h->n_place = w, h->archive_units = kept_old + kept_new, h->archive_end = w, h->part_heard = h->heard, h->retired_at_thin = h->retired_heard;
}

static void retire_one_no_thin(Hold *h, size_t p, size_t live_lanes) {
    if (p >= live_lanes) return;
    HoldPlace x = {0};
    if (p == h->here) {
        x = (HoldPlace){h->seq, h->n_seq, h->seq_cap};
        h->seq = NULL, h->n_seq = h->seq_cap = 0;
    } else {
        x = h->place[p];
        h->place[p] = (HoldPlace){0};
    }
    if (!x.n) { free(x.seq); return; }
    if (h->window && x.n > h->window) {
        memmove(x.seq, x.seq + x.n - h->window, h->window * sizeof *x.seq);
        x.seq = resized(x.seq, h->window, sizeof *x.seq), x.cap = x.n = h->window;
    }
    if (!h->archive_units && h->n_place > live_lanes)
        for (size_t i = live_lanes; i < h->n_place; i++) h->archive_units = hold_sum(h->archive_units, h->place[i].n, "archived intervals");
    h->place = room_for(h->place, &h->place_cap, h->n_place + 1, sizeof *h->place);
    h->place[h->n_place++] = x;
    h->archive_units = hold_sum(h->archive_units, x.n, "archived intervals");
    h->retired_heard = hold_sum(h->retired_heard, x.n, "retired intervals");
}

void hold_retire_place(Hold *h, size_t p, size_t live_lanes) {
    if (!live_lanes) live_lanes = 1;
    if (p >= live_lanes) return;
    hold_unindex(h);
    if (h->n_place < live_lanes) {
        h->place = room_for(h->place, &h->place_cap, live_lanes, sizeof *h->place);
        memset(h->place + h->n_place, 0, (live_lanes - h->n_place) * sizeof *h->place);
        h->n_place = live_lanes;
    }
    retire_one_no_thin(h, p, live_lanes);
    size_t room = h->archive_room ? h->archive_room : (h->window ? hold_product(live_lanes, h->window, "the earlier intervals") : 0);
    if (room && h->archive_units > room + (room >> 1 >> 1)) archive_thin(h, live_lanes, room);
}

void hold_retire_places(Hold *h, const size_t *places, size_t n, size_t live_lanes) {
    if (!n) return;
    if (!live_lanes) live_lanes = 1;
    hold_unindex(h);
    if (h->n_place < live_lanes) {
        h->place = room_for(h->place, &h->place_cap, live_lanes, sizeof *h->place);
        memset(h->place + h->n_place, 0, (live_lanes - h->n_place) * sizeof *h->place);
        h->n_place = live_lanes;
    }
    for (size_t i = 0; i < n; i++) retire_one_no_thin(h, places[i], live_lanes);
    size_t room = h->archive_room ? h->archive_room : (h->window ? hold_product(live_lanes, h->window, "the earlier intervals") : 0);
    if (room && h->archive_units > room + (room >> 1 >> 1)) archive_thin(h, live_lanes, room);
}

void hold_clear_precut(Hold *h) {
    if (!h || h->n_cls) return;
    hold_unindex(h);
    free(h->seq), h->seq = NULL, h->n_seq = h->seq_cap = 0;
    for (size_t p = 0; p < h->n_place; p++) free(h->place[p].seq);
    free(h->place), h->place = NULL, h->n_place = h->place_cap = 0;
    h->heard = h->grow_heard = h->part_heard = h->archive_units = h->archive_end = h->retired_heard = h->retired_at_thin = 0;
    h->grow_owed = false;
}

void hold_adapt_places(Hold *h, size_t old_lanes, size_t new_lanes) {
    if (!new_lanes) new_lanes = 1;
    hold_unindex(h);
    size_t n = h->n_place > h->here ? h->n_place : h->here + 1;
    size_t live_old = old_lanes && old_lanes < n ? old_lanes : n;
    size_t cap = hold_sum(new_lanes, n, "adapted intervals"), used = new_lanes;
    HoldPlace *next = nought(cap, sizeof *next);
    size_t u_arch = 0;
    for (size_t p = 0; p < n; p++) {
        HoldPlace x = p == h->here ? (HoldPlace){h->seq, h->n_seq, h->seq_cap} : h->place[p];
        if (!x.n) { free(x.seq); continue; }
        if (p < live_old && h->window && x.n > h->window) {
            memmove(x.seq, x.seq + x.n - h->window, h->window * sizeof *x.seq);
            x.seq = resized(x.seq, h->window, sizeof *x.seq), x.cap = x.n = h->window;
        }
        next[used++] = x;
        u_arch = hold_sum(u_arch, x.n, "archived intervals");
    }
    free(h->place);
    h->seq = NULL, h->n_seq = h->seq_cap = 0, h->here = 0;
    h->place = next, h->n_place = used, h->place_cap = cap;
    h->archive_units = u_arch, h->archive_end = used, h->part_heard = h->heard;
    size_t room = h->archive_room ? h->archive_room : (h->window ? hold_product(new_lanes, h->window, "the earlier intervals") : 0);
    if (room && u_arch > room) archive_thin(h, new_lanes, room);
}

/* ---- writing --------------------------------------------------------------------------------------------------------------- */

static Tilt absent_tilt(const Hold *h, const Class *k, size_t i) {
    GroundCount g = h->column[i];
    size_t n = hold_product(k->held,h->span,"the class size");
    return (Tilt){g.sym,g.count,hold_product(n+1,g.count,"an absent share")};
}

bool hold_member(const Hold *h, size_t c, ClassCursor *cursor, Tilt *out) {
    const Class *k = h->cls+c;
    size_t j = cursor->shared;
    while (j < h->n_columns && !bf_has(&k->absent,j)) j++;
    cursor->shared = j;
    const Tilt *t = cursor->own < k->n_tilt ? k->tilt+k->by_sym[cursor->own] : NULL;
    if (t && (j == h->n_columns || t->sym < h->column[j].sym))
        return *out = *t, cursor->own++, true;
    if (j == h->n_columns) return false;
    return *out = absent_tilt(h,k,j), cursor->shared++, true;
}

size_t hold_members(const Class *k) {
    size_t n = k->n_tilt;
    for (size_t i = 0; i < k->absent.words; i++)
        for (span x = k->absent.w[i]; x; x &= x-1) n++;
    return n;
}

static const Tilt *paying(const Hold *h, const Class *k, size_t sym, Tilt *absent) {
    size_t lo = 0, hi = k->n_tilt;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        const Tilt *t = &k->tilt[k->by_sym[mid]];
        if (t->sym == sym) return t;
        if (t->sym < sym) lo = mid + 1;
        else hi = mid;
    }
    if (!k->absent.words) return NULL;
    lo = 0, hi = h->n_columns;
    while (lo < hi) {
        size_t mid = lo+((hi-lo)>>1);
        if (h->column[mid].sym < sym) lo = mid+1;
        else hi = mid;
    }
    if (lo == h->n_columns || h->column[lo].sym != sym || !bf_has(&k->absent,lo)) return NULL;
    return *absent = absent_tilt(h,k,lo), absent;
}

void hold_ratio(const Hold *h, size_t c, size_t sym, size_t *num, size_t *den) {
    const Class *k = &h->cls[c];
    Tilt absent;
    const Tilt *t = paying(h,k,sym,&absent);
    *num = t ? t->num : k->rest_num, *den = t ? t->den : k->rest_den;
}

static size_t places_over(size_t a, size_t den) { /* a / den to 2^-16, its floor */
    return hold_sum(hold_product(a / den, (size_t)1 << HOLD_FRACTION, "a bag"), hold_product(a % den, (size_t)1 << HOLD_FRACTION, "a bag") / den,
                    "a bag");
}

bool hold_pays(const Hold *h, size_t c, size_t sym) {
    Tilt absent;
    return paying(h,h->cls+c,sym,&absent) != NULL;
}

size_t hold_full_bag(const Hold *h, Tilt t) {
    return places_over(hold_product(h->span,t.num,"a bag"),t.den);
}

size_t hold_bag(const Hold *h, size_t c, size_t sym, size_t drawn) {
    const Class *k = &h->cls[c];
    Tilt absent;
    const Tilt *t = paying(h,k,sym,&absent);
    size_t num = t ? t->num : k->rest_num, den = t ? t->den : k->rest_den;
    size_t full = hold_product(h->span,num,"a bag");
    size_t spent = !t || !k->unit ? 0 : drawn > full/k->unit ? full : drawn*k->unit;
    size_t left = full > spent ? full - spent : 0, least = hold_product(h->span, num < den ? num : den, "a bag");
    return places_over(left > least ? left : least, den); /* never below the lesser share over the whole stretch */
}

static bool hold_begin_ziv_above(const Hold *h, const size_t *recent, size_t n, size_t ca, size_t cb) {
    Count pa = {0}, qa = {0}, pb = {0}, qb = {0}, t = {0};
    count_of(&pa, 1), count_of(&qa, 1), count_of(&pb, 1), count_of(&qb, 1);
    for (size_t i = 0; i < n; i++) {
        size_t nu, de;
        hold_ratio(h, ca, recent[i], &nu, &de), count_of(&t, nu), count_multiply(&pa, &pa, &t), count_of(&t, de), count_multiply(&qa, &qa, &t);
        hold_ratio(h, cb, recent[i], &nu, &de), count_of(&t, nu), count_multiply(&pb, &pb, &t), count_of(&t, de), count_multiply(&qb, &qb, &t);
    }
    EncOrder ord = chart_ziv_log2_cmp(&pa, &qa, &pb, &qb, grain_shift(HOLD_FRACTION), grain_shift(SPAN_PLACES), NULL);
    count_free(&pa), count_free(&qa), count_free(&pb), count_free(&qb), count_free(&t);
    return ord == ENC_ABOVE;
}

size_t hold_begin(const Hold *h, const size_t *recent, size_t n) {
    size_t best = 0;
    Ratio top = {0, 0};
    for (size_t c = 0; c < h->n_cls; c++) {
        Ratio sc = {0, 0};
        for (size_t i = 0; i < n; i++) { size_t num, den; hold_ratio(h, c, recent[i], &num, &den), ratio_add(&sc, hold_ratio_of(num, den)); }
        if (!c || ratio_above(sc, top) || (!ratio_above(top, sc) && hold_begin_ziv_above(h, recent, n, c, best))) best = c, top = sc;
    }
    return best;
}

size_t hold_next(const Hold *h, Simplex *mouth, size_t held) {
    size_t *drive = nought(h->n_cls, sizeof *drive), all = 0, kinds = 0;
    class_unfold(&h->trans,held,drive);
    const size_t *row = drive;
    for (size_t c = 0; c < h->n_cls; c++) all = hold_sum(all, h->cls[c].held, "the stretches"), kinds += row[c] != 0;
    for (size_t c = 0; c < h->n_cls; c++)
        drive[c] = kinds ? hold_sum(hold_product(row[c], all, "a class's drive"), hold_product(kinds, h->cls[c].held, "a class's drive"), "a class's drive") : h->cls[c].held;
    size_t y = simplex_pick_of(mouth, drive, h->n_cls);
    free(drive);
    return y;
}

/* ---- the hold saved and loaded: what it heard and the classes it grew, word for word -------------------------------------------- */

static void put(FILE *f, const void *p, size_t bytes) { if (bytes && fwrite(p, 1, bytes, f) != bytes) refuse("a hold saved"); }
static void get(FILE *f, void *p, size_t bytes) { if (bytes && fread(p, 1, bytes, f) != bytes) refuse("a hold loaded"); }
static void put_le(FILE *f, size_t v, size_t bytes) {
    unsigned char b[sizeof(size_t)]; for (size_t i = 0; i < bytes; i++) b[i] = (unsigned char)(v >> (i * CHAR_BIT)); put(f, b, bytes);
}
static size_t get_le(FILE *f, size_t bytes) {
    unsigned char b[sizeof(size_t)]; size_t v = 0; get(f, b, bytes);
    for (size_t i = 0; i < bytes; i++) v |= (size_t)b[i] << (i * CHAR_BIT);
    return v;
}
static void put_n(FILE *f, size_t n) { put_le(f, n, sizeof n); }
static size_t get_n(FILE *f) { return get_le(f, sizeof(size_t)); }
static void put_szs(FILE *f, const size_t *p, size_t n) { for (size_t i = 0; i < n; i++) put_n(f, p[i]); }
static void get_szs(FILE *f, size_t *p, size_t n) { for (size_t i = 0; i < n; i++) p[i] = get_n(f); }
static void put_spans(FILE *f, const span *p, size_t n) {
    for (size_t i = 0; i < n; i++) {
        unsigned char b[sizeof(span)]; for (size_t j = 0; j < sizeof(span); j++) b[j] = (unsigned char)(p[i] >> (j * CHAR_BIT)); put(f, b, sizeof b);
    }
}
static void get_spans(FILE *f, span *p, size_t n) {
    for (size_t i = 0; i < n; i++) {
        unsigned char b[sizeof(span)]; span v = 0; get(f, b, sizeof b);
        for (size_t j = 0; j < sizeof(span); j++) v |= (span)b[j] << (j * CHAR_BIT); p[i] = v;
    }
}
static bool seq_fits_word(const size_t *seq, size_t n, size_t wlim) { for (size_t i = 0; i < n; i++) if (seq[i] >= wlim) return false; return true; }
static void put_seq(FILE *f, const size_t *seq, size_t n, bool packed32) {
    for (size_t i = 0; i < n; i++) put_le(f, seq[i], packed32 ? sizeof(word) : sizeof(size_t));
}
static void get_seq(FILE *f, size_t *seq, size_t n, bool packed32) {
    for (size_t i = 0; i < n; i++) seq[i] = get_le(f, packed32 ? sizeof(word) : sizeof(size_t));
}

void hold_save(const Hold *h, void *file) {
    FILE *f = file; /* no class growing: the flat units are made again as the classes next grow */
    if (h->part_heard!=NONE && h->part_heard>h->heard) refuse("a future partition origin");
    size_t n_save_place = h->n_place;
    while (n_save_place > h->here + 1 && !h->place[n_save_place - 1].n) n_save_place--;
    if (n_save_place == 1 && !h->place[0].n && !h->n_seq) n_save_place = 0;
    size_t wlim = (size_t)1 << (SPAN_PLACES >> 1);
    bool packed32 = h->n_sym < wlim && seq_fits_word(h->seq, h->n_seq, wlim);
    for (size_t p = 0; p < n_save_place && packed32; p++) packed32 = seq_fits_word(h->place[p].seq, h->place[p].n, wlim);
    size_t head[] = {h->n_seq, h->here, n_save_place, h->heard, h->longest, h->n_sym, h->span, h->n_cls, h->surplus, h->n_columns, h->part_heard, (size_t)packed32};
    put_n(f, sizeof head / sizeof *head), put_szs(f, head, sizeof head / sizeof *head);
    for (size_t i = 0; i < h->n_columns; i++) put_n(f, h->column[i].sym), put_n(f, h->column[i].count);
    put_seq(f, h->seq, h->n_seq, packed32);
    for (size_t p = 0; p < n_save_place; p++) put_n(f, h->place[p].n), put_seq(f, h->place[p].seq, h->place[p].n, packed32);
    for (size_t c = 0; c < h->n_cls; c++) {
        const Class *k = &h->cls[c]; /* field by field: a state is written the same each time it is the same */
        size_t ch[] = {k->n_tilt, k->rest_num, k->rest_den, k->unit, k->held};
        put_szs(f, ch, sizeof ch / sizeof *ch);
        for (size_t i = 0; i < k->n_tilt; i++) put_n(f, k->tilt[i].sym), put_n(f, k->tilt[i].num), put_n(f, k->tilt[i].den);
        put_szs(f, k->by_sym, k->n_tilt);
        if (h->n_columns) put_n(f, k->absent.words), put_spans(f, k->absent.w, k->absent.words);
    }
    if (!h->n_cls) return;
    size_t *row = nought(h->n_cls, sizeof *row);
    for (size_t i = 0; i < h->n_cls; i++) class_unfold(&h->trans, i, row), put_szs(f, row, h->n_cls);
    free(row);
}

void hold_load(Hold *h, void *file) {
    hold_unindex(h);
    FILE *f = file; /* into a hold made (hold_init), its crew and card kept, what it held let go */
    classes_free(h);
    for (size_t k = 0; k < h->n_place; k++) free(h->place[k].seq);
    free(h->place), h->place = NULL;
    size_t n_head = get_n(f), *head = nought(n_head + 1, sizeof *head);
    get_szs(f, head, n_head);
    size_t prior = (1 << 1 << 1 << 1) + 1; /* the original head, with no shared counts */
    size_t pack_idx = prior + (1 << 1);
    if (n_head < prior || n_head > pack_idx + 1) refuse("a hold saved otherwise");
    h->n_seq = head[0], h->here = head[1], h->n_place = head[1 + 1], h->heard = head[1 + 1 + 1], h->longest = head[1 << 1 << 1];
    h->old_header = n_head <= prior+1;
    h->part_heard = h->old_header ? (h->heard ? NONE : 0) : head[prior+1];
    bool packed32 = n_head > pack_idx && head[pack_idx] != 0;
    if (h->part_heard!=NONE && h->part_heard>h->heard) refuse("a future partition origin");
    h->n_sym = head[(1 << 1 << 1) + 1], h->span = head[(1 << 1 << 1) + 1 + 1], h->n_cls = head[(1 << 1 << 1) + 1 + 1 + 1], h->surplus = head[1 << 1 << 1 << 1];
    h->n_columns = n_head > prior ? head[prior] : 0;
    if (n_head==prior+1 && !h->n_columns) refuse("an empty legacy shared ground");
    if (h->n_columns) {
        if (h->n_columns > h->n_sym) refuse("a shared ground of the wrong size");
        h->column = nought(h->n_columns,sizeof *h->column);
        for (size_t i = 0; i < h->n_columns; i++) {
            h->column[i].sym = get_n(f), h->column[i].count = get_n(f);
            if (!h->column[i].count || h->column[i].sym >= h->n_sym || (i && h->column[i-1].sym >= h->column[i].sym)) refuse("an unordered shared ground");
        }
    }
    free(head);
    h->seq_cap = h->n_seq + 1, h->seq = resized(h->seq, h->seq_cap, sizeof *h->seq), get_seq(f, h->seq, h->n_seq, packed32);
    h->place_cap = h->n_place + 1, h->place = nought(h->place_cap, sizeof *h->place);
    for (size_t p = 0; p < h->n_place; p++) {
        h->place[p].n = get_n(f);
        if (h->place[p].n) h->place[p].cap = h->place[p].n + 1, h->place[p].seq = nought(h->place[p].cap, sizeof *h->place[p].seq), get_seq(f, h->place[p].seq, h->place[p].n, packed32);
    }
    h->archive_end = (h->part_heard && h->part_heard != NONE) ? h->n_place : 0;
    h->cls = nought(h->n_cls + 1, sizeof *h->cls);
    for (size_t c = 0; c < h->n_cls; c++) {
        Class *k = &h->cls[c];
        size_t ch[1 + 1 + 1 + 1 + 1];
        get_szs(f, ch, sizeof ch / sizeof *ch);
        *k = (Class){.n_tilt = ch[0], .rest_num = ch[1], .rest_den = ch[1 + 1], .unit = ch[1 + 1 + 1], .held = ch[1 << 1 << 1]};
        k->tilt = nought(k->n_tilt + 1, sizeof *k->tilt), k->by_sym = nought(k->n_tilt + 1, sizeof *k->by_sym);
        for (size_t i = 0; i < k->n_tilt; i++) k->tilt[i].sym = get_n(f), k->tilt[i].num = get_n(f), k->tilt[i].den = get_n(f);
        get_szs(f, k->by_sym, k->n_tilt);
        if (h->n_columns) {
            k->absent.words = get_n(f), k->absent.w = nought(k->absent.words + 1, sizeof *k->absent.w), get_spans(f, k->absent.w, k->absent.words);
            if (k->absent.words > (h->n_columns-1)/SPAN_PLACES+1) refuse("too many membership bits");
            k->absent.cap = k->absent.words+1;
        }
    }
    if (!h->n_cls) { h->grow_heard = h->heard; return; }
    (void)hold_product(h->n_cls,h->n_cls,"the classes' following");
    class_rows(&h->trans,h->n_cls,h->n_cls);
    size_t *row=nought(h->n_cls,sizeof *row), used=0, room=0, *values=NULL;
    for (size_t i=0; i<h->n_cls; i++) {
        get_szs(f, row, h->n_cls);
        for (size_t j=0; j<h->n_cls; j++) if (row[j]) {
            class_mark(&h->trans,i,j), values=room_for(values,&room,used+1,sizeof *values), values[used++]=row[j];
            h->trans.total[i]=hold_sum(h->trans.total[i],row[j],"the transitions from one class");
        }
    }
    class_pack(&h->trans);
    if (h->trans.used!=used) refuse("a transition count without a seat");
    if (used) memcpy(h->trans.count,values,used*sizeof *values);
    free(row), free(values), h->grow_heard = h->heard;
}
