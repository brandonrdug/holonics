/* kind.c: kinds of a level's units, and each kind's ring of last members (kind.h). */
#include "kind/kind.h"

#include <stdlib.h>
#include <string.h>

void kinds_init(Kinds *k) {
    memset(k, 0, sizeof *k);
    k->n = 1, k->reach = 1; /* one kind, a ring of one place, until the kinds are first chosen */
    k->ring = nought(1, sizeof *k->ring), k->ring_n = nought(1, sizeof *k->ring_n), k->slots = nought(1 + 1, sizeof *k->slots);
    simplex_init(&k->path, NULL);
}

void kinds_free(Kinds *k) {
    simplex_free(&k->path);
    free(k->of), free(k->ring), free(k->ring_n), free(k->slots), free(k->lgf), free(k->nlgn), free(k->expected);
    memset(k, 0, sizeof *k);
}

size_t kinds_of(const Kinds *k, size_t unit) { return unit < k->n_units ? k->of[unit] : k->n - 1; }

static size_t lg_factorial(Kinds *k, size_t n) { /* lg n!, the sum of hold_lg(i) for i to n */
    if (n >= k->n_lgf) {
        k->lgf = room_for(k->lgf, &k->lgf_cap, n + 1, sizeof *k->lgf);
        if (!k->n_lgf) k->lgf[k->n_lgf++] = 0;
        for (; k->n_lgf <= n; k->n_lgf++) k->lgf[k->n_lgf] = hold_sum(k->lgf[k->n_lgf - 1], hold_lg(k->n_lgf), "lg of a factorial");
    }
    return k->lgf[n];
}

static size_t nlgn(const Kinds *k, size_t n) { /* n lg n; nought for nought */
    if (n < k->n_nlgn) return k->nlgn[n];
    return hold_product(n, hold_lg(n), "n lg n");
}

/* Keys put in order: a heap, the greatest sifted to the end each time. */
static void sift(size_t *key, size_t at, size_t n) {
    for (size_t kid; (kid = (at << 1) + 1) < n; at = kid) {
        if (kid + 1 < n && key[kid + 1] > key[kid]) kid++;
        if (key[at] >= key[kid]) return;
        size_t x = key[at];
        key[at] = key[kid], key[kid] = x;
    }
}

static void in_order(size_t *key, size_t n) {
    for (size_t at = n >> 1; at-- > 0;) sift(key, at, n);
    for (size_t end = n; end-- > 1;) {
        size_t x = key[0];
        key[0] = key[end], key[end] = x;
        sift(key, 0, end);
    }
}

/* The units that stand beside each unit: for unit u, those from off[u] to off[u + 1], each with how often. */
typedef struct {
    size_t *off, *unit, *count;
} Beside;

static Beside beside(const size_t *seq, size_t n, size_t U, bool after) { /* what follows each unit (after), or comes before it */
    size_t pairs = n ? n - 1 : 0, *key = nought(pairs ? pairs : 1, sizeof *key), runs = 0;
    for (size_t i = 0; i < pairs; i++) key[i] = after ? hold_sum(hold_product(seq[i], U, "a pair of units"), seq[i + 1], "a pair of units")
                                                     : hold_sum(hold_product(seq[i + 1], U, "a pair of units"), seq[i], "a pair of units");
    in_order(key, pairs);
    for (size_t i = 0; i < pairs; i++) runs += !i || key[i] != key[i - 1];
    Beside b = {nought(U + 1, sizeof(size_t)), nought(runs ? runs : 1, sizeof(size_t)), nought(runs ? runs : 1, sizeof(size_t))};
    for (size_t i = 0, r = 0; i < pairs; i++) {
        if (i && key[i] == key[i - 1]) {
            b.count[r - 1]++;
            continue;
        }
        b.unit[r] = key[i] % U, b.count[r] = 1, b.off[key[i] / U + 1]++, r++;
    }
    for (size_t u = 0; u < U; u++) b.off[u + 1] += b.off[u];
    free(key);
    return b;
}

/* One exchange's state: the table of which kind followed which, its rows and columns, each unit's kind, and the units of a batch
 * weighed at once, each core with its own room. */
typedef struct {
    Kinds *k;
    size_t K, *M, *row, *col, *kind, *best, *room;
    const size_t *order;
    const Beside *left, *right;
} Exchange;

/* Unit u's kinds beside it, by kind (lk, rk) and listed (lt, rt), with how often it follows itself (s); into the core's room. */
static void beside_kinds(const Exchange *x, size_t u, size_t *lk, size_t *rk, size_t *lt, size_t *rt, size_t *nl, size_t *nr, size_t *s) {
    *nl = *nr = *s = 0;
    for (size_t e = x->left->off[u]; e < x->left->off[u + 1]; e++) {
        size_t v = x->left->unit[e], c = x->left->count[e], kv = x->kind[v];
        if (v == u) continue;
        if (!lk[kv]) lt[(*nl)++] = kv;
        lk[kv] += c;
    }
    for (size_t e = x->right->off[u]; e < x->right->off[u + 1]; e++) {
        size_t v = x->right->unit[e], c = x->right->count[e], kv = x->kind[v];
        if (v == u) *s = c;
        else {
            if (!rk[kv]) rt[(*nr)++] = kv;
            rk[kv] += c;
        }
    }
}

/* Each unit of a batch weighed alone against the table as the batch began: the kind that leaves the kinds' order cheapest to
 * say with it taken out of its own (its counts taken from the cells as it is weighed, the table untouched), into best. */
static void weighed_part(void *ctx, size_t core, size_t from, size_t to) {
    const Exchange *x = ctx;
    size_t K = x->K, *lk = x->room + core * (K << 1 << 1), *rk = lk + K, *lt = rk + K, *rt = lt + K, nl, nr, s;
    for (size_t i = from; i < to; i++) {
        size_t u = x->order[i], a = x->kind[u], nin = 0, nout = 0;
        beside_kinds(x, u, lk, rk, lt, rt, &nl, &nr, &s);
        for (size_t j = 0; j < nl; j++) nin += lk[lt[j]];
        for (size_t j = 0; j < nr; j++) nout += rk[rt[j]];
        nin += s, nout += s;
        size_t best = a, most_up = 0, most_down = 0;
        for (size_t b = 0; b < K; b++) { /* what the order gains with u in kind b, with no difference taken */
            size_t up = 0, down = 0, c, ra = x->row[b] - (b == a ? nout : 0), ca = x->col[b] - (b == a ? nin : 0);
            for (size_t j = 0; j < nl; j++)
                if (lt[j] != b) c = x->M[lt[j] * K + b] - (b == a ? lk[lt[j]] : 0) - (lt[j] == a ? rk[b] : 0), up += nlgn(x->k, c + lk[lt[j]]) - nlgn(x->k, c);
            for (size_t j = 0; j < nr; j++)
                if (rt[j] != b) c = x->M[b * K + rt[j]] - (b == a ? rk[rt[j]] : 0) - (rt[j] == a ? lk[b] : 0), up += nlgn(x->k, c + rk[rt[j]]) - nlgn(x->k, c);
            c = x->M[b * K + b] - (b == a ? lk[b] + rk[b] + s : 0), up += nlgn(x->k, c + lk[b] + rk[b] + s) - nlgn(x->k, c);
            down = nlgn(x->k, ra + nout) - nlgn(x->k, ra) + nlgn(x->k, ca + nin) - nlgn(x->k, ca);
            if (!b || up + most_down > most_up + down) best = b, most_up = up, most_down = down;
        }
        x->best[u] = best;
        for (size_t j = 0; j < nl; j++) lk[lt[j]] = 0;
        for (size_t j = 0; j < nr; j++) rk[rt[j]] = 0;
    }
}

/* Unit u moved from its kind to kind b in the table, its kinds beside it as they stand. */
static void exchanged(Exchange *x, size_t u, size_t b) {
    size_t K = x->K, a = x->kind[u], *lk = x->room, *rk = lk + K, *lt = rk + K, *rt = lt + K, nl, nr, s, nin = 0, nout = 0;
    beside_kinds(x, u, lk, rk, lt, rt, &nl, &nr, &s);
    for (size_t j = 0; j < nl; j++) x->M[lt[j] * K + a] -= lk[lt[j]], x->M[lt[j] * K + b] += lk[lt[j]], nin += lk[lt[j]], lk[lt[j]] = 0;
    for (size_t j = 0; j < nr; j++) x->M[a * K + rt[j]] -= rk[rt[j]], x->M[b * K + rt[j]] += rk[rt[j]], nout += rk[rt[j]], rk[rt[j]] = 0;
    x->M[a * K + a] -= s, x->M[b * K + b] += s, nin += s, nout += s;
    x->row[a] -= nout, x->col[a] -= nin, x->row[b] += nout, x->col[b] += nin, x->kind[u] = b;
}

/* The units dealt into K kinds by exchange, into kind (a kind a unit); returns what the kinds' order and their members' names
 * then take to say. A pass takes the units heard twice or more, the commonest first, in batches of 1, 2, 4, ... of them: each
 * unit of a batch is weighed against the table as the batch began, all at once (on every core), and then each moves in turn. */
static size_t dealt(Kinds *k, size_t K, const size_t *order, size_t n_order, const size_t *count, const Beside *left, const Beside *right, size_t passes,
                    size_t *kind) {
    size_t *M = nought(hold_product(K, K, "the kinds' order"), sizeof *M), *row = nought(K + K, sizeof *row), *col = row + K, cores = crew_size(k->crew);
    Exchange x = {k, K, M, row, col, kind, nought(k->n_units > n_order ? k->n_units : n_order + 1, sizeof(size_t)),
                  nought(hold_product(cores ? cores : 1, K << 1 << 1, "the exchange's room"), sizeof(size_t)), order, left, right};
    for (size_t i = 0; i < n_order; i++) kind[order[i]] = i < K - 1 ? i : K - 1;
    for (size_t i = 0; i < n_order; i++) {
        size_t u = order[i], a = kind[u];
        for (size_t e = right->off[u]; e < right->off[u + 1]; e++) {
            size_t b = kind[right->unit[e]], c = right->count[e];
            M[a * K + b] += c, row[a] += c, col[b] += c;
        }
    }
    size_t twice = 0;
    while (twice < n_order && count[order[twice]] >= 1 + 1) twice++;
    for (size_t pass = 0; pass < passes; pass++) {
        size_t moved = 0;
        for (size_t from = 0, size = 1; from < twice; from += size, size <<= 1) {
            size_t to = from + size < twice ? from + size : twice;
            Exchange at = x;
            at.order = order + from, crew_run(k->crew, to - from, weighed_part, &at);
            for (size_t i = from; i < to; i++)
                if (x.best[order[i]] != kind[order[i]]) exchanged(&x, order[i], x.best[order[i]]), moved++;
        }
        if (!moved) break;
    }
    free(x.best), free(x.room);
    size_t places = 0, *mass = nought(K + K, sizeof *mass), *members = mass + K;
    for (size_t a = 0; a < K; a++) { /* each row of the kinds' order said over K kinds */
        size_t cells = 0;
        for (size_t b = 0; b < K; b++) cells = hold_sum(cells, lg_factorial(k, M[a * K + b]), "a row's cells");
        places = hold_sum(places, lg_factorial(k, row[a] + K - 1) - lg_factorial(k, K - 1) - cells, "the kinds' places");
    }
    for (size_t i = 0; i < n_order; i++) mass[kind[order[i]]] += count[order[i]], members[kind[order[i]]]++;
    for (size_t a = 0; a < K; a++) /* each kind's tokens said over its members */
        if (members[a]) places = hold_sum(places, lg_factorial(k, mass[a] + members[a] - 1) - lg_factorial(k, members[a] - 1), "the kinds' places");
    free(M), free(row), free(mass);
    return places;
}

void kinds_grow(Kinds *k, const size_t *seq, size_t n) {
    size_t U = 0, n_order = 0;
    for (size_t i = 0; i < n; i++) U = seq[i] >= U ? seq[i] + 1 : U;
    if (!U) return;
    size_t *count = nought(U, sizeof *count), *order = nought(U, sizeof *order), *kind = nought(U + U, sizeof *kind), *best = kind + U;
    for (size_t i = 0; i < n; i++) count[seq[i]]++;
    for (size_t u = 0; u < U; u++) /* the commonest first, and of those as common the first made */
        if (count[u]) order[n_order++] = hold_sum(hold_product(n - count[u], U, "a unit's rank"), u, "a unit's rank");
    in_order(order, n_order);
    for (size_t i = 0; i < n_order; i++) order[i] %= U;
    Beside left = beside(seq, n, U, false), right = beside(seq, n, U, true);
    if (!k->n_nlgn) { /* n lg n for the least n, read and not worked each time */
        k->n_nlgn = (size_t)1 << HOLD_FRACTION, k->nlgn = nought(k->n_nlgn, sizeof *k->nlgn);
        for (size_t x = 1; x < k->n_nlgn; x++) k->nlgn[x] = x * hold_lg(x);
    }
    size_t least = 0, kept = 0, passes = hold_places(n);
    for (size_t K = 1; K <= n_order; K <<= 1) {
        size_t places = dealt(k, K, order, n_order, count, &left, &right, K > 1 ? passes : 0, kind);
        if (kept && places >= least) break;
        least = places, kept = K;
        memcpy(best, kind, U * sizeof *kind);
    }
    free(k->of);
    k->of = nought(U, sizeof *k->of), memcpy(k->of, best, U * sizeof *best), k->n_units = U, k->n = kept, k->places = least;
    for (size_t u = 0; u < U; u++)
        if (!count[u]) k->of[u] = kept - 1;
    free(count), free(order), free(kind), free(left.off), free(left.unit), free(left.count), free(right.off), free(right.unit), free(right.count);
    simplex_free(&k->path), simplex_init(&k->path, NULL);
    free(k->ring), free(k->ring_n), free(k->slots);
    k->reach = hold_places(n), k->heard = 0;
    k->ring = nought(hold_product(k->n, k->reach, "the rings"), sizeof *k->ring), k->ring_n = nought(k->n, sizeof *k->ring_n);
    k->slots = nought(hold_product(k->n, k->reach + 1, "the rings' counts"), sizeof *k->slots);
    for (size_t i = 0; i < n; i++) kinds_hear(k, seq[i]);
}

static size_t place_of(const Kinds *k, size_t kind, size_t unit) { /* where the unit stands in its kind's ring; `reach` where it does not */
    const size_t *r = k->ring + kind * k->reach;
    for (size_t p = 0; p < k->ring_n[kind]; p++)
        if (r[p] == unit) return p;
    return k->reach;
}

static void moved(Kinds *k, size_t kind, size_t unit) { /* the unit to the front of its kind's ring, the last place let go */
    size_t *r = k->ring + kind * k->reach, p = place_of(k, kind, unit);
    if (p == k->reach) p = k->ring_n[kind] < k->reach ? k->ring_n[kind]++ : k->reach - 1;
    memmove(r + 1, r, p * sizeof *r);
    r[0] = unit;
}

void kinds_hear(Kinds *k, size_t unit) {
    size_t kind = kinds_of(k, unit);
    k->slots[kind * (k->reach + 1) + place_of(k, kind, unit)]++;
    (void)simplex_step(&k->path, kind);
    moved(k, kind, unit);
    k->heard++;
}

void kinds_follow(Kinds *k, size_t unit) {
    size_t kind = kinds_of(k, unit);
    simplex_follow(&k->path, kind);
    moved(k, kind, unit);
}

size_t kinds_expect(Kinds *k, const size_t **unit, const size_t **share) {
    Simplex *m = &k->path;
    size_t n = 0, room = hold_product(k->n, k->reach, "the rings");
    k->expected = room_for(k->expected, &k->expected_cap, (room << 1) + 1, sizeof *k->expected);
    size_t *u = k->expected, *f = u + room;
    if (m->n_ports) simplex_flow(m);
    for (size_t port = 0; port < m->n_ports; port++) {
        size_t kind = m->port_sym[port], total = 0;
        const size_t *row = k->slots + kind * (k->reach + 1);
        for (size_t p = 0; p <= k->reach; p++) total += row[p];
        if (!total || !m->flow[port]) continue;
        for (size_t p = 0; p < k->ring_n[kind]; p++) {
            size_t part = hold_product(m->flow[port], row[p], "a member's share") / total;
            if (part) u[n] = k->ring[kind * k->reach + p], f[n++] = part;
        }
    }
    *unit = u, *share = f;
    return n;
}
