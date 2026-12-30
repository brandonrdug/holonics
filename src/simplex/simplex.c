/* simplex.c: the medium (simplex.h). */
#define _DEFAULT_SOURCE
#include "simplex/simplex.h"
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#include <stdio.h>
#include <stdlib.h>
#include <stdbit.h>
#include <string.h>

/* ---- the dealer: n counts to k exits one at a time, each to the exit most owed (sigma-delta herding, Bresenham's line) ---------- */

static size_t sum(size_t a, size_t b, const char *what);

static bool owed_more(const Owed *a, const Owed *b) {
    return sum(a->owed, b->paid, "a dealer's position") > sum(b->owed, a->paid, "a dealer's position");
}

void simplex_deal(size_t *got, size_t n, const size_t *width, Owed *at, size_t k) {
    size_t total = 0;
    for (size_t i = 0; i < k; i++) total = sum(total, width[i], "a dealer's widths");
    if (!total) return;
    for (size_t c = 0; c < n; c++) {
        size_t best = 0;
        for (size_t i = 0; i < k; i++) {
            at[i].owed = sum(at[i].owed, width[i], "a dealer's position");
            if (i && owed_more(&at[i], &at[best])) best = i;
        }
        at[best].paid = sum(at[best].paid, total, "a dealer's position"), got[best] = sum(got[best], 1, "a dealt count");
        size_t met = at[best].owed < at[best].paid ? at[best].owed : at[best].paid;
        at[best].owed -= met, at[best].paid -= met;
    }
}

/* ---- bit fields ---------------------------------------------------------------------------------------------------------- */

static void bf_grow(BitField *b, size_t n_bits) {
    size_t need = n_bits / SPAN_PLACES + (n_bits % SPAN_PLACES != 0);
    if (!need) need = 1;
    if (need > b->cap) {
        size_t old_cap = b->cap, new_cap = room_past(need);
        b->w = resized(b->w, new_cap, sizeof *b->w);
        memset(b->w + old_cap, 0, (new_cap - old_cap) * sizeof *b->w);
        b->cap = new_cap;
    }
    if (need > b->words) {
        memset(b->w + b->words, 0, (need - b->words) * sizeof *b->w);
        b->words = need;
    }
}

void bf_clear(BitField *b) {
    if (b->words) memset(b->w, 0, b->words * sizeof *b->w);
}

void bf_set(BitField *b, size_t idx) {
    if (idx == NONE) refuse("a missing bit address");
    bf_grow(b, idx + 1);
    b->w[idx / SPAN_PLACES] |= ((span)1 << (idx % SPAN_PLACES));
}

static void bf_unset(BitField *b, size_t idx) {
    if (idx / SPAN_PLACES < b->words) b->w[idx / SPAN_PLACES] &= ~((span)1 << (idx % SPAN_PLACES));
}

void bf_free(BitField *b) {
    free(b->w);
    b->w = NULL, b->words = 0, b->cap = 0;
}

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

/* ---- pools --------------------------------------------------------------------------------------------------------------- */

static Tally *tally_at(Simplex *s, size_t depth) {
    if (depth >= s->tally_len) {
        /* Capacity can include an unused row after a load. Initialise
         * every newly live depth, including one already in that room. */
        s->tally = room_for(s->tally, &s->tally_cap, depth + 1, sizeof *s->tally);
        memset(s->tally+s->tally_len,0,(depth+1-s->tally_len)*sizeof *s->tally);
        s->tally_len = depth + 1;
    }
    return &s->tally[depth];
}

static inline size_t vf(const Simplex *s, size_t v, size_t f) { return field_of(&s->vx, v, f); }
static inline void vput(Simplex *s, size_t v, size_t f, size_t x) { field_put(&s->vx, v, f, x); }
static inline size_t e_port(const Simplex *s, size_t e) { return field_of(&s->ex.r, e, E_PORT); }
static inline size_t e_count(const Simplex *s, size_t e) { return field_of(&s->ex.r, e, E_COUNT); }

/* Sparse non-mutating spend overlay: simplex_spend never writes to vx or ex.r so shared
 * immutable rows and MAP_PRIVATE read-only tables stay 100% clean across fibers/workers. */
static size_t spend_find_v(const Simplex *s, size_t v, size_t *pos) {
    size_t lo = 0, hi = s->n_sv;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (s->spent_v[mid].v < v) lo = mid + 1;
        else hi = mid;
    }
    if (pos) *pos = lo;
    return lo < s->n_sv && s->spent_v[lo].v == v ? lo : NONE;
}

static size_t spend_find_e(const Simplex *s, size_t v, size_t e, size_t *pos) {
    size_t lo = 0, hi = s->n_se;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (s->spent_e[mid].v < v || (s->spent_e[mid].v == v && s->spent_e[mid].e < e)) lo = mid + 1;
        else hi = mid;
    }
    if (pos) *pos = lo;
    return lo < s->n_se && s->spent_e[lo].v == v && s->spent_e[lo].e == e ? lo : NONE;
}

static inline size_t v_count(const Simplex *s, size_t v) {
    size_t n = vf(s, v, V_N);
    if (!s->n_sv) return n;
    size_t k = spend_find_v(s, v, NULL);
    return k == NONE ? n : n - s->spent_v[k].total;
}

static inline size_t v_top(const Simplex *s, size_t v) {
    if (!s->n_sv) return vf(s, v, V_TOP);
    size_t k = spend_find_v(s, v, NULL);
    return k == NONE ? vf(s, v, V_TOP) : s->spent_v[k].top;
}

static inline size_t e_eff_count(const Simplex *s, size_t v, size_t e) {
    size_t c = e_count(s, e);
    if (!s->n_se) return c;
    size_t k = spend_find_e(s, v, e, NULL);
    return k == NONE ? c : c - s->spent_e[k].delta;
}

static size_t room_class(size_t room) { /* which of 1, 2, 3, 5, 8, ... a run's room is */
    size_t a = 0, b = 1, k = 0;
    while (b < room) {
        size_t c = sum(a, b, "a pool's room");
        a = b, b = c, k++;
    }
    return k;
}

static size_t blocks_take(Blocks *b, size_t room) {
    size_t k = room_class(room);
    if (k < b->n_spare && b->spare[k].n) return b->spare[k].at[--b->spare[k].n];
    size_t off = b->used;
    b->used = sum(b->used, room, "a pool's records");
    if (b->used > b->r.n) records_add(&b->r, b->used - b->r.n);
    return off;
}

static void blocks_give(Blocks *b, size_t off, size_t room) {
    size_t k = room_class(room);
    if (k >= b->n_spare) {
        b->spare = room_for(b->spare, &b->spare_cap, k + 1, sizeof *b->spare);
        memset(b->spare + b->n_spare, 0, (k + 1 - b->n_spare) * sizeof *b->spare);
        b->n_spare = k + 1;
    }
    Spare *sp = &b->spare[k];
    sp->at = room_for(sp->at, &sp->cap, sp->n + 1, sizeof *sp->at);
    sp->at[sp->n++] = off;
}

static void blocks_free(Blocks *b) {
    for (size_t k = 0; k < b->n_spare; k++) free(b->spare[k].at);
    free(b->spare), records_free(&b->r);
}

/* A run of len records at *off grown by one: moved to a run of the next room where it is full, the old run given back. */
static size_t run_grown(Blocks *b, size_t off, size_t len) {
    size_t room = len ? room_past(len) : 0;
    if (len < room) return off;
    size_t noff = blocks_take(b, room_past(len + 1));
    if (len) records_move(&b->r, noff, off, len), blocks_give(b, off, room);
    return noff;
}

static void links_grown(Simplex *s) { /* the faces' lists, where kept, as long as the vertices */
    if (!s->face || s->n_v <= s->link_cap) return;
    size_t old = s->link_cap;
    s->u0_head = room_for(s->u0_head, &s->link_cap, s->n_v, sizeof *s->u0_head);
    for (size_t v = old; v < s->link_cap; v++) s->u0_head[v] = NONE;
}

static size_t new_vertex(Simplex *s, size_t depth, size_t last) {
    size_t idx = s->n_v++;
    if (s->n_v > s->vx.n) records_add(&s->vx, s->n_v - s->vx.n);
    vput(s, idx, V_DEPTH, depth), vput(s, idx, V_LAST, last);
    if (depth > s->max_depth) s->max_depth = depth;
    links_grown(s);
    if (s->card && s->n_v > s->wave_cap) {
        size_t old = s->wave_cap;
        s->wave_cap = room_past(s->n_v);
        s->v_wave = resized(s->v_wave, s->wave_cap, sizeof *s->v_wave);
        s->prev_wave = resized(s->prev_wave, s->wave_cap, sizeof *s->prev_wave);
        memset(s->v_wave + old, 0, (s->wave_cap - old) * sizeof *s->v_wave);
        memset(s->prev_wave + old, 0, (s->wave_cap - old) * sizeof *s->prev_wave);
    }
    (void)tally_at(s, depth);
    bf_grow(&s->act_v, s->n_v);
    bf_grow(&s->prev_act_v, s->n_v);
    s->card_dirty = true, s->ex_clean = false;
    return idx;
}

/* Split-before-update (COW): copy an immutable shared edge row into a private mutable block. */
static size_t edge_own(Simplex *s, size_t v) {
    size_t off = vf(s, v, V_EDGES), len = vf(s, v, V_EDGE_LEN);
    if (!len || off >= s->ex_shared) return off;
    size_t noff = blocks_take(&s->ex, room_past(len));
    records_move(&s->ex.r, noff, off, len);
    vput(s, v, V_EDGES, noff);
    s->ex_clean = false;
    return noff;
}

static size_t edge_own_at(Simplex *s, size_t v, size_t e) {
    size_t off = vf(s, v, V_EDGES);
    if (off >= s->ex_shared) return e;
    return edge_own(s, v) + (e - off);
}

static size_t edge_at(const Simplex *s, size_t v, size_t port) { /* where port stands among v's edges, found by halving */
    size_t off = vf(s, v, V_EDGES), lo = 0, hi = vf(s, v, V_EDGE_LEN);
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (e_port(s, off + mid) < port) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static size_t edge_find(const Simplex *s, size_t v, size_t port) {
    size_t off = vf(s, v, V_EDGES), len = vf(s, v, V_EDGE_LEN);
    if (v == s->ground && !s->ground_unordered) return port < len ? off + port : NONE;
    size_t at = edge_at(s, v, port);
    return at < len && e_port(s, off + at) == port ? off + at : NONE;
}

/* The ground's counts before its j-th edge, read off its tree of running sums (each node j holds the counts of the lowest set
 * binary place of j's edges ending at j). */
static size_t ground_before(const Simplex *s, size_t j) {
    size_t r = 0;
    for (; j; j &= j - 1) r = sum(r, s->ground_sums[j - 1], "the ground's running sum");
    return r;
}

static void ground_count(Simplex *s, size_t i) { /* one count more on the ground's i-th edge */
    for (size_t j = i + 1, len = vf(s, s->ground, V_EDGE_LEN); j <= len; j += j & (~j + 1))
        s->ground_sums[j - 1] = sum(s->ground_sums[j - 1], 1, "the ground's running sum");
}

static void ground_grown(Simplex *s) { /* the ground's newest edge, holding nought, into its running sums */
    size_t j = vf(s, s->ground, V_EDGE_LEN);
    s->ground_sums = room_for(s->ground_sums, &s->ground_sums_cap, j, sizeof *s->ground_sums);
    s->ground_sums[j - 1] = ground_before(s, j - 1) - ground_before(s, j - (j & (~j + 1)));
}

static void ground_laid(Simplex *s) { /* the ground's running sums laid again whole, an edge having come between two */
    size_t len = vf(s, s->ground, V_EDGE_LEN), off = vf(s, s->ground, V_EDGES);
    s->ground_sums = room_for(s->ground_sums, &s->ground_sums_cap, len, sizeof *s->ground_sums);
    for (size_t j = 1; j <= len; j++) {
        size_t r = 0;
        for (size_t i = j - (j & (~j + 1)); i < j; i++) r = sum(r, e_count(s, off + i), "the ground's running sum");
        s->ground_sums[j - 1] = r;
    }
}

/* An edge v -> port holding nought, among v's in the order of their ports: a junction deals them so, and a hub's running sums are
 * read by halving (where every place standing after a frequent unit summed every edge it held, level 1's moment on the 1 GB gate
 * took 7 seconds a sixteenth at first and 25 by the fourth). */
static size_t edge_new(Simplex *s, size_t v, size_t port) {
    size_t len = vf(s, v, V_EDGE_LEN), old = vf(s, v, V_EDGES), off;
    if (len && old < s->ex_shared) {
        off = blocks_take(&s->ex, room_past(len + 1));
        records_move(&s->ex.r, off, old, len);
    } else {
        off = run_grown(&s->ex, old, len);
    }
    vput(s, v, V_EDGES, off);
    s->ex_clean = false;
    size_t at = edge_at(s, v, port), top = vf(s, v, V_TOP);
    if (v == s->ground && port != at) s->ground_unordered = true;
    records_move(&s->ex.r, off + at + 1, off + at, len - at);
    size_t e = off + at;
    field_put(&s->ex.r, e, E_PORT, port), field_put(&s->ex.r, e, E_COUNT, 0), field_put(&s->ex.r, e, E_EPOCH, s->forgets ? s->moments >> EPOCH_PLACES : 0);
    vput(s, v, V_EDGE_LEN, len + 1);
    if (len && top >= at) vput(s, v, V_TOP, top + 1);
    if (v != s->ground) s->port_held[port]++;
    s->n_edges++;
    if (v == s->ground) at == len ? ground_grown(s) : ground_laid(s);
    return e;
}

static size_t places_of(size_t n) {
    size_t w = 0;
    while (n) n >>= 1, w++;
    return w;
}

static Tube *tube_cell(Simplex *s, size_t w, size_t t) { /* the tube at row w, successors t, made if new */
    if (w >= s->tube_len) {
        s->tube = nought_for(s->tube, &s->tube_cap, w + 1, sizeof *s->tube);
        s->tube_len = w + 1;
    }
    TubeRow *r = &s->tube[w];
    if (t >= r->len) {
        r->at = nought_for(r->at, &r->cap, t + 1, sizeof *r->at);
        r->len = t + 1;
    }
    return &r->at[t];
}

/* The tube of v's class: the places of its depth, of its counts and of its top successor's count, and its successors. */
static void tube_key(const Simplex *s, size_t v, size_t *wp, size_t *tp) {
    size_t t = vf(s, v, V_EDGE_LEN), w = places_of(v_count(s, v)) + (SPAN_PLACES + 1) * (places_of(e_eff_count(s, v, vf(s, v, V_EDGES) + v_top(s, v)))
                                       + (SPAN_PLACES + 1) * places_of(vf(s, v, V_DEPTH)));
    *wp = w, *tp = t;
}

static void tube_place(Simplex *s, size_t v, size_t *wp, size_t *tp) { /* where v's class's tube lies, made if new */
    tube_key(s,v,wp,tp);
    (void)tube_cell(s,*wp,*tp);
}

static Tube *tube_at(Simplex *s, size_t v) {
    size_t w, t;
    tube_place(s, v, &w, &t);
    return &s->tube[w].at[t];
}

/* A count of c entering (in) or leaving its depth's frequencies of frequencies. */
static void tally(Tally *t, size_t c, bool in) {
    size_t *k = c == 1 ? &t->once : c == 1 + 1 ? &t->twice : NULL;
    if (k) *k = in ? *k + 1 : *k - 1;
}

/* Record one spend on (v, e) in the private sparse overlay without mutating vx or ex.r. */
static void spend_overlay_add(Simplex *s, size_t v, size_t e, bool update_tally) {
    size_t pe = 0, ke = spend_find_e(s, v, e, &pe);
    size_t cur = e_count(s, e) - (ke != NONE ? s->spent_e[ke].delta : 0);
    if (update_tally) {
        Tally *t = tally_at(s, vf(s, v, V_DEPTH));
        tally(t, cur, false);
        tally(t, cur - 1, true);
    }
    if (ke != NONE) {
        s->spent_e[ke].delta++;
    } else {
        s->spent_e = room_for(s->spent_e, &s->se_cap, s->n_se + 1, sizeof *s->spent_e);
        if (pe < s->n_se) memmove(s->spent_e + pe + 1, s->spent_e + pe, (s->n_se - pe) * sizeof *s->spent_e);
        s->spent_e[pe] = (SpentE){v, e, 1};
        s->n_se++;
    }
    size_t pv = 0, kv = spend_find_v(s, v, &pv);
    if (kv == NONE) {
        s->spent_v = room_for(s->spent_v, &s->sv_cap, s->n_sv + 1, sizeof *s->spent_v);
        if (pv < s->n_sv) memmove(s->spent_v + pv + 1, s->spent_v + pv, (s->n_sv - pv) * sizeof *s->spent_v);
        s->spent_v[pv] = (SpentV){v, 0, vf(s, v, V_TOP)};
        s->n_sv++;
        kv = pv;
    }
    s->spent_v[kv].total++;
    size_t off = vf(s, v, V_EDGES);
    if (e - off != s->spent_v[kv].top) return;
    size_t top = 0, top_c = e_eff_count(s, v, off);
    for (size_t i = 1, len = vf(s, v, V_EDGE_LEN); i < len; i++) {
        size_t ic = e_eff_count(s, v, off + i);
        if (ic > top_c) top = i, top_c = ic;
    }
    s->spent_v[kv].top = top;
}

size_t simplex_ground_count(const Simplex *s, size_t p, size_t *all) {
    *all = vf(s, s->ground, V_N);
    return p < vf(s, s->ground, V_EDGE_LEN) ? e_count(s, vf(s, s->ground, V_EDGES) + p) : 0;
}

void simplex_spend(Simplex *s, size_t y) {
    if (s->rollout_probe) return;
    s->flow_valid = false;
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i], e = v != s->ground ? edge_find(s, v, y) : NONE;
        if (e == NONE || e_eff_count(s, v, e) <= 1) continue;
        spend_overlay_add(s, v, e, true);
        s->spent = room_for(s->spent, &s->spent_cap, s->n_spent + 1 + 1, sizeof *s->spent);
        s->spent[s->n_spent++] = v, s->spent[s->n_spent++] = e;
    }
}

void simplex_restore(Simplex *s) { /* what writing spent, given back with zero writes to vx/ex.r */
    if (s->n_spent || s->n_se) s->flow_valid = false;
    for (size_t i = 0; i < s->n_se; i++) {
        size_t v = s->spent_e[i].v, e = s->spent_e[i].e, d = s->spent_e[i].delta;
        size_t orig = e_count(s, e), cur = orig - d;
        Tally *t = tally_at(s, vf(s, v, V_DEPTH));
        tally(t, cur, false);
        tally(t, orig, true);
    }
    s->n_spent = s->n_sv = s->n_se = 0;
}

static void count_up(Simplex *s, size_t v, size_t e) {
    s->flow_valid = false;
    e = edge_own_at(s, v, e);
    s->ex_clean = false;
    Tally *t = tally_at(s, vf(s, v, V_DEPTH));
    size_t c = e_count(s, e);
    tally(t, c, false);
    c = sum(c, 1, "an edge's count");
    field_put(&s->ex.r, e, E_COUNT, c);
    tally(t, c, true);
    vput(s, v, V_N, sum(vf(s, v, V_N), 1, "a vertex's counts"));
    size_t off = vf(s, v, V_EDGES), i = e - off, top = vf(s, v, V_TOP), ct = e_count(s, off + top);
    if (c > ct || (c == ct && i < top)) vput(s, v, V_TOP, i);
    if (v == s->ground) ground_count(s, i);
}

/* A vertex's edges taken out of (or put back into) its depth's tallies. */
static bool active_push(Simplex *s, size_t cv, size_t wave) { /* whether it was made active */
    if (!wave || bf_has(&s->act_v, cv) || (s->deep_most && vf(s, cv, V_DEPTH) > s->deep_most)) return false;
    bf_set(&s->act_v, cv);
    s->act_list = room_for(s->act_list, &s->act_cap, s->act_len + 1, sizeof *s->act_list);
    s->act_list[s->act_len++] = cv;
    if (s->v_wave) s->v_wave[cv] = wave;
    return true;
}

/* ---- the faces as they were born ---------------------------------------------------------------------------------------- */


const size_t *simplex_active_at(const Simplex *s, size_t k, size_t *n) {
    const Laid *L = &s->laid;
    if (L->card) return *n = k < L->act_p ? L->act_h[k] : 0, *n ? L->act_h + L->act_p + L->act_p + L->act_h[L->act_p + k] : NULL;
    if (k == s->here) return *n = s->act_len, s->act_list;
    return *n = k < s->n_waves ? s->waves[k].act_len : 0, *n ? s->waves[k].act : NULL;
}

size_t simplex_kind(const Simplex *s, size_t v) {
    if (v == s->ground) return V_GROUND;
    size_t p = vf(s, v, V_LAST);
    return p != NONE && p < s->n_ports && s->port_v[p] == v ? V_PORT : V_FACE;
}

static void face_kept(Simplex *s, size_t u0, size_t u1, size_t target) { /* a face onto the kept list, at the head of its start's */
    size_t f = s->n_faces;
    if (f + 1 > s->face_cap) s->face = resized(s->face, s->face_cap = room_past(f + 1), sizeof *s->face);
    s->face[f] = (Face){.u0 = u0, .u1 = u1, .target = target, .next_u0 = s->u0_head[u0]};
    s->u0_head[u0] = f;
}

static void laid_run(Simplex *s, const char *kernel, size_t lanes);

void simplex_pairs_before(Simplex *s, size_t K, size_t *total, size_t *squares) {
    if (s->laid.card) { /* where it is laid, a lane a vertex, and the ports' pairs brought back */
        Card *card = s->laid.card;
        size_t P = s->n_ports, cells = product(product(P, P, "the pairs"), 1 + 1, "the pairs"), *got = nought(cells, sizeof *got);
        size_t size = product(cells, sizeof *got, "the pairs");
        MomentOps *o = &s->laid.o;
        o->pairs = card_alloc(card, size), o->n_v = s->n_v, o->ports = P;
        card_put(card, o->pairs, got, size);
        laid_run(s, "simplex_moment_pairs", s->n_v);
        card_get(card, got, o->pairs, size), card_free(card, o->pairs), o->pairs = 0;
        for (size_t pb = 0; pb < P; pb++)
            for (size_t px = 0, b = s->port_sym[pb], x; px < P && b < K; px++)
                if ((x = s->port_sym[px]) < K) {
                    const size_t *c = got + ((pb * P + px) << 1);
                    total[b * K + x] = sum(total[b * K + x], c[0], "a pair's counts"), squares[b * K + x] = sum(squares[b * K + x], c[1], "a pair's squares");
                }
        free(got);
        return;
    }
    for (size_t u = 0; u < s->n_v; u++) {
        if (vf(s, u, V_DEPTH) != 1 + 1) continue;
        size_t b = s->port_sym[vf(s, u, V_LAST)];
        for (size_t i = 0, off = vf(s, u, V_FACES), len = vf(s, u, V_FACE_LEN); i < len && b < K; i++) {
            size_t v = field_of(&s->fx.r, off + i, F_CHILD), x = s->port_sym[field_of(&s->fx.r, off + i, F_PORT)], n = vf(s, v, V_N);
            if (x < K)
                total[b * K + x] = sum(total[b * K + x], n, "a pair's counts"), squares[b * K + x] = sum(squares[b * K + x], product(n, n, "a count squared"), "a pair's squares");
        }
    }
}

/* ---- the medium bounded: its cold leaves let go ---------------------------------------------------------------------------- */

/* The medium kept to at most `keep` vertices where it holds more: a context of two symbols or more that leads to no face, holds
 * no place's wave and nothing written, is a leaf, and the deepest leaves are let go first, the fewest counts and the oldest of
 * those first (16 MB of prose kept to 80% of its vertices: 1,847 millibits a letter against 1,843 whole; the fewest counts
 * first over every depth, 1,849, and more of the panel's rows lost).
 * Its counts were credited to the shallower contexts as its edges were born, so every context it leaves says what it said; its
 * edges leave their depth's tallies. The vertices kept are numbered again in order, their runs laid anew. On the cores only. */
static void compact_laid(Simplex *s, size_t keep);
static size_t words(size_t n);

void simplex_compact(Simplex *s, size_t keep) {
    size_t n = s->n_v;
    if (n <= keep) return;
    if (s->laid.card) {
        compact_laid(s, keep);
        return;
    }
    bool *pin = nought(n, sizeof *pin), *gone = nought(n, sizeof *gone), *leaf = nought(n, sizeof *leaf);
    pin[s->ground] = true;
    for (size_t p = 0; p < s->n_ports; p++) pin[s->port_v[p]] = true;
    for (size_t i = 0; i < s->act_len; i++) pin[s->act_list[i]] = true;
    for (size_t i = 0; i < s->prev_len; i++) pin[s->prev_list[i]] = true;
    for (size_t w = 0; w < s->n_waves; w++) {
        for (size_t i = 0; i < s->waves[w].act_len; i++) pin[s->waves[w].act[i]] = true;
        for (size_t i = 0; i < s->waves[w].prev_len; i++) pin[s->waves[w].prev[i]] = true;
    }
    for (size_t i = 0; i < s->n_spent; i += 1 + 1) pin[s->spent[i]] = true;
    size_t deepest = 0; /* the leaves' bins, the deepest first, then the fewest places of counts: whole bins let go, as on the card */
    for (size_t v = 0; v < n; v++) deepest = vf(s, v, V_DEPTH) > deepest ? vf(s, v, V_DEPTH) : deepest;
    const bool *none = s->spelled_by_none; /* a leaf ending in or starting from a unit spelled by none below: the first bin */
    bool *dead_pre = NULL;
    if (none) {
        dead_pre = nought(n, sizeof *dead_pre);
        for (size_t p = 0; p < s->n_ports; p++)
            if (none[p]) {
                size_t v = s->port_v[p], off = vf(s, v, V_FACES), len = vf(s, v, V_FACE_LEN);
                for (size_t i = 0; i < len; i++) dead_pre[field_of(&s->fx.r, off + i, F_CHILD)] = true;
            }
        for (size_t d = 1 + 1; d < deepest; d++)
            for (size_t v = 0; v < n; v++)
                if (dead_pre[v] && vf(s, v, V_DEPTH) == d) {
                    size_t off = vf(s, v, V_FACES), len = vf(s, v, V_FACE_LEN);
                    for (size_t i = 0; i < len; i++) dead_pre[field_of(&s->fx.r, off + i, F_CHILD)] = true;
                }
    }
    size_t half = SPAN_PLACES >> 1;
    size_t n_bins = sum(product((SPAN_PLACES << 1) + 1, deepest + 1, "the leaves' bins"), 1, "the leaves' bins"), *bins = nought(n_bins, sizeof *bins), *bin_of = nought(n, sizeof *bin_of);
    size_t n_ports = s->n_ports, avg_ph = n / (n_ports ? n_ports : 1);
    size_t max_major = (SPAN_PLACES << 1) - 1, rar_cap = CHAR_BIT >> 1, half_b = (size_t)1 << half;
    for (size_t v = 0; v < n; v++)
        if (!pin[v] && vf(s, v, V_DEPTH) > 1 && !vf(s, v, V_FACE_LEN)) {
            size_t vn = vf(s, v, V_N), el = vf(s, v, V_EDGE_LEN), lp = vf(s, v, V_LAST), slope_q = 0, rarity = 0;
            if (el && vn && lp < n_ports) { /* Harder-Narasimhan slope mu = deg / rk (HarderNarasimhanFiltration.lean) */
                size_t vt = vf(s, v, V_EDGES) + vf(s, v, V_TOP), top_c = e_count(s, vt), bv = s->port_v[lp];
                size_t tc = top_c, dv = vn, gain = 1, rep = places_of(top_c + 1);
                while (tc >= half_b) tc >>= 1, dv >>= 1;
                size_t pure = dv ? (tc << CHAR_BIT) / dv : 0, rk = el + 1;
                if (rep > CHAR_BIT) rep = CHAR_BIT;
                if (bv < n && vf(s, bv, V_EDGE_LEN)) {
                    size_t bt_idx = vf(s, bv, V_EDGES) + vf(s, bv, V_TOP), bn = vf(s, bv, V_N), bt = e_count(s, bt_idx);
                    if (e_port(s, vt) != e_port(s, bt_idx)) {
                        gain = 1 + places_of(bn / (bn > bt ? bn - bt : 1));
                        slope_q = (pure * gain * rep) / rk;
                    } else {
                        size_t btc = bt, bdv = bn;
                        while (btc >= half_b) btc >>= 1, bdv >>= 1;
                        size_t bpure = bdv ? (btc << CHAR_BIT) / bdv : 0;
                        /* Zero-recoil redundant leaf matching parent top port within 1/4 purity dissolves first. */
                        if (pure <= bpure + (bpure >> (1 << 1)) && bpure <= pure + (pure >> (1 << 1)))
                            slope_q = 0;
                        else
                            slope_q = (pure * gain * rep) / rk;
                    }
                } else {
                    slope_q = (pure * gain * rep) / rk;
                }
            }
            if (lp < n_ports && s->port_held && s->port_held[lp] < avg_ph) {
                size_t ph = s->port_held[lp];
                rarity = places_of(avg_ph / (ph ? ph : 1));
                if (rarity > rar_cap) rarity = rar_cap;
            }
            size_t major = places_of(slope_q) + rarity;
            if (major > max_major) major = max_major;
            bin_of[v] = none && (none[lp] || dead_pre[v]) ? 1 : major * (deepest + 1) + (deepest - vf(s, v, V_DEPTH)) + 1 + 1;
            bins[bin_of[v] - 1]++;
        }
    size_t need = n - keep, b = 0, had = 0;
    while (b + 1 < n_bins && had + bins[b] < need) had += bins[b++];
    for (size_t v = 0; v < n; v++) gone[v] = bin_of[v] && bin_of[v] - 1 <= b;
    free(dead_pre), free(bins), free(bin_of);
    free(pin), free(leaf);
    size_t *to = nought(n, sizeof *to), kept = 0; /* each vertex kept, its number anew */
    for (size_t v = 0; v < n; v++) to[v] = gone[v] ? NONE : kept++;
    for (size_t v = 0; v < n; v++) { /* a leaf let go leaves its depth's tallies */
        if (!gone[v]) continue;
        Tally *t = tally_at(s, vf(s, v, V_DEPTH));
        for (size_t e = vf(s, v, V_EDGES), end = e + vf(s, v, V_EDGE_LEN); e < end; e++) tally(t, e_count(s, e), false), s->port_held[e_port(s, e)]--;
        s->n_edges -= vf(s, v, V_EDGE_LEN), s->n_faces--, s->port_held[vf(s, v, V_LAST)]--;
    }
    Blocks ex = {.r = records_of(E_FIELDS, 0)}, fx = {.r = records_of(F_FIELDS, 0)};
    for (size_t v = 0; v < n; v++) { /* the runs of those kept laid anew, a face leading to a leaf let go left out */
        if (gone[v]) continue;
        size_t ne = vf(s, v, V_EDGE_LEN), oe = vf(s, v, V_EDGES), nf = 0, of = vf(s, v, V_FACES), lf = vf(s, v, V_FACE_LEN), kept_e = 0;
        size_t at_e = ne ? blocks_take(&ex, room_past(ne)) : 0, now = s->moments >> EPOCH_PLACES, top = 0;
        Tally *t = tally_at(s, vf(s, v, V_DEPTH));
        bool dead = none && v != s->ground && none[vf(s, v, V_LAST)]; /* a context ending in a unit spelled by none: what follows it */
        for (size_t i = 0; i < ne; i++) {
            size_t c = e_count(s, oe + i), p = e_port(s, oe + i);
            if (s->forgets && v != s->ground && ((c == 1 && field_of(&s->ex.r, oe + i, E_EPOCH) < now) || dead || (none && none[p]))) { /* held
                                                                     * once an epoch, or held of a unit spelled by none: let go */
                tally(t, c, false), s->port_held[p]--, s->n_edges--, vput(s, v, V_N, vf(s, v, V_N) - c);
                continue;
            }
            field_put(&ex.r, at_e + kept_e, E_PORT, p), field_put(&ex.r, at_e + kept_e, E_COUNT, c);
            field_put(&ex.r, at_e + kept_e, E_EPOCH, field_of(&s->ex.r, oe + i, E_EPOCH));
            if (!kept_e || c > field_of(&ex.r, at_e + top, E_COUNT)) top = kept_e; /* the least port among the most counts */
            kept_e++;
        }
        vput(s, v, V_EDGE_LEN, kept_e), vput(s, v, V_TOP, top);
        for (size_t i = 0; i < lf; i++) nf += !gone[field_of(&s->fx.r, of + i, F_CHILD)];
        size_t at_f = nf ? blocks_take(&fx, room_past(nf)) : 0;
        for (size_t i = 0, j = 0; i < lf; i++) {
            size_t c = field_of(&s->fx.r, of + i, F_CHILD);
            if (gone[c]) continue;
            field_put(&fx.r, at_f + j, F_CHILD, to[c]), field_put(&fx.r, at_f + j, F_PORT, field_of(&s->fx.r, of + i, F_PORT)), j++;
        }
        vput(s, v, V_EDGES, at_e), vput(s, v, V_FACES, at_f), vput(s, v, V_FACE_LEN, nf);
        if (vf(s, v, V_DEPTH) == 1 && nf < lf) s->port_held[vf(s, v, V_LAST)] -= lf - nf;
    }
    size_t *spent_p = s->n_spent ? nought(s->n_spent >> 1, sizeof *spent_p) : NULL;
    for (size_t i = 0; i < s->n_spent; i += 1 + 1) spent_p[i >> 1] = e_port(s, s->spent[i + 1]);
    blocks_free(&s->ex), blocks_free(&s->fx), s->ex = ex, s->fx = fx;
    s->ex_shared = 0, s->ex_clean = false, s->flow_valid = false;
    for (size_t v = 0; v < n; v++) /* the records of those kept moved down, in order */
        if (!gone[v] && to[v] != v) records_move(&s->vx, to[v], v, 1);
    s->vx.n = kept, s->n_v = kept;
    if (s->epochs) { /* the epochs follow the vertices kept */
        size_t covered = 0;
        for (size_t v = 0; v < n && v < s->epochs_n; v++)
            if (!gone[v]) s->epochs[to[v] << 1] = s->epochs[v << 1], s->epochs[(to[v] << 1) + 1] = s->epochs[(v << 1) + 1], covered = to[v] + 1;
        s->epochs_n = covered;
    }
    for (size_t p = 0; p < s->n_ports; p++) s->port_v[p] = to[s->port_v[p]];
    s->ground = to[s->ground];
    for (size_t i = 0; i < s->act_len; i++) s->act_list[i] = to[s->act_list[i]];
    for (size_t i = 0; i < s->prev_len; i++) s->prev_list[i] = to[s->prev_list[i]];
    for (size_t i = 0; i < s->chain_len; i++) s->chain[i] = s->chain[i] < n ? to[s->chain[i]] : s->chain[i];
    for (size_t w = 0; w < s->n_waves; w++) {
        for (size_t i = 0; i < s->waves[w].act_len; i++) s->waves[w].act[i] = to[s->waves[w].act[i]];
        for (size_t i = 0; i < s->waves[w].prev_len; i++) s->waves[w].prev[i] = to[s->waves[w].prev[i]];
    }
    if (s->n_spent) {
        size_t nw = 0;
        s->n_sv = s->n_se = 0;
        for (size_t i = 0; i < s->n_spent; i += 1 + 1) {
            size_t nv = to[s->spent[i]];
            if (nv == NONE) continue;
            size_t ne = edge_find(s, nv, spent_p[i >> 1]);
            if (ne == NONE) continue;
            s->spent[nw++] = nv, s->spent[nw++] = ne;
            spend_overlay_add(s, nv, ne, false);
        }
        s->n_spent = nw;
        free(spent_p);
    }
    bf_clear(&s->act_v), bf_clear(&s->prev_act_v), bf_clear(&s->seen);
    for (size_t i = 0; i < s->act_len; i++) bf_set(&s->act_v, s->act_list[i]);
    for (size_t i = 0; i < s->prev_len; i++) bf_set(&s->prev_act_v, s->prev_list[i]);
    free(s->face), free(s->u0_head), s->face = NULL, s->u0_head = NULL, s->face_cap = s->link_cap = 0;
    if (s->v_wave) memset(s->v_wave, 0, s->wave_cap * sizeof *s->v_wave), memset(s->prev_wave, 0, s->wave_cap * sizeof *s->prev_wave);
    s->card_dirty = true;
    free(to), free(gone);
}

/* ---- exact immutable edge-row payload sharing with zero persistent index overhead ----------------------------------------- */

typedef struct { size_t v, off, len, p0, c0; } ShareKey;

static inline size_t share_epoch_eff(const Simplex *s, size_t off, size_t c, size_t now) {
    if (!s->forgets || c != 1) return 0;
    return field_of(&s->ex.r, off, E_EPOCH) >= now ? 1 : 0;
}

static bool share_eq(const Simplex *s, const ShareKey *a, const ShareKey *b) {
    if (a->len != b->len || a->p0 != b->p0 || a->c0 != b->c0) return false;
    size_t now = s->forgets ? (s->moments >> EPOCH_PLACES) : 0;
    if (s->forgets && share_epoch_eff(s, a->off, a->c0, now) != share_epoch_eff(s, b->off, b->c0, now)) return false;
    for (size_t i = 1; i < a->len; i++) {
        size_t ca = e_count(s, a->off + i), cb = e_count(s, b->off + i);
        if (e_port(s, a->off + i) != e_port(s, b->off + i) || ca != cb) return false;
        if (s->forgets && share_epoch_eff(s, a->off + i, ca, now) != share_epoch_eff(s, b->off + i, cb, now)) return false;
    }
    return true;
}

/* Strict total weak order on edge rows (stable on equal rows so lowest vertex id leads each class). */
static bool share_le(const Simplex *s, const ShareKey *a, const ShareKey *b) {
    if (a->len != b->len) return a->len < b->len;
    if (a->p0 != b->p0) return a->p0 < b->p0;
    if (a->c0 != b->c0) return a->c0 < b->c0;
    size_t now = s->forgets ? (s->moments >> EPOCH_PLACES) : 0;
    if (s->forgets) {
        size_t ea = share_epoch_eff(s, a->off, a->c0, now), eb = share_epoch_eff(s, b->off, b->c0, now);
        if (ea != eb) return ea < eb;
    }
    for (size_t i = 1; i < a->len; i++) {
        size_t pa = e_port(s, a->off + i), pb = e_port(s, b->off + i);
        if (pa != pb) return pa < pb;
        size_t ca = e_count(s, a->off + i), cb = e_count(s, b->off + i);
        if (ca != cb) return ca < cb;
        if (s->forgets) {
            size_t ea = share_epoch_eff(s, a->off + i, ca, now), eb = share_epoch_eff(s, b->off + i, cb, now);
            if (ea != eb) return ea < eb;
        }
    }
    return true;
}

static void share_sort_seq(const Simplex *s, ShareKey *a, ShareKey *tmp, size_t n) {
    ShareKey *src = a, *dst = tmp;
    for (size_t width = 1; width < n; width <<= 1) {
        for (size_t lo = 0; lo < n; lo += width << 1) {
            size_t mid = lo + width < n ? lo + width : n;
            size_t hi = mid + width < n ? mid + width : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) dst[k++] = share_le(s, src + i, src + j) ? src[i++] : src[j++];
            while (i < mid) dst[k++] = src[i++];
            while (j < hi) dst[k++] = src[j++];
        }
        ShareKey *sw = src;
        src = dst, dst = sw;
    }
    if (src != a) memcpy(a, src, n * sizeof *a);
}

typedef struct {
    const Simplex *s;
    ShareKey *src, *dst;
    size_t n, width, n_runs;
} ShareSortCtx;

static void share_chunk_part(void *ctx, size_t core, size_t from, size_t to) {
    ShareSortCtx *c = ctx;
    (void)core;
    for (size_t r = from; r < to; r++) {
        size_t lo = r * c->width;
        size_t hi = lo + c->width < c->n ? lo + c->width : c->n;
        if (hi > lo + 1) share_sort_seq(c->s, c->src + lo, c->dst + lo, hi - lo);
    }
}

static void share_merge_part(void *ctx, size_t core, size_t from, size_t to) {
    ShareSortCtx *c = ctx;
    (void)core;
    for (size_t p = from; p < to; p++) {
        size_t lo = (p << 1) * c->width;
        size_t mid = lo + c->width < c->n ? lo + c->width : c->n;
        size_t hi = mid + c->width < c->n ? mid + c->width : c->n;
        size_t i = lo, j = mid, k = lo;
        while (i < mid && j < hi) c->dst[k++] = share_le(c->s, c->src + i, c->src + j) ? c->src[i++] : c->src[j++];
        while (i < mid) c->dst[k++] = c->src[i++];
        while (j < hi) c->dst[k++] = c->src[j++];
    }
}

static void share_sort(const Simplex *s, ShareKey *a, ShareKey *tmp, size_t n) {
    size_t cores = s->crew ? crew_size(s->crew) : 1;
    size_t min_par = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1); /* 4096 */
    if (cores <= 1 || n < min_par) {
        share_sort_seq(s, a, tmp, n);
        return;
    }
    size_t runs = cores << 1;
    size_t chunk = (n + runs - 1) / runs;
    if (chunk < 1) chunk = 1;
    runs = (n + chunk - 1) / chunk;
    ShareSortCtx ctx = {s, a, tmp, n, chunk, runs};
    crew_run(s->crew, runs, share_chunk_part, &ctx);
    for (size_t w = chunk; w < n; w <<= 1) {
        size_t pairs = (n + (w << 1) - 1) / (w << 1);
        ctx.width = w, ctx.n_runs = pairs;
        crew_run(s->crew, pairs, share_merge_part, &ctx);
        ShareKey *sw = ctx.src;
        ctx.src = ctx.dst, ctx.dst = sw;
    }
    if (ctx.src != a) memcpy(a, ctx.src, n * sizeof *a);
}

void simplex_share(Simplex *s) {
    if (s->laid.card || !s->n_v || s->ex_clean) return;
    size_t n = s->n_v;
    bool *priv = nought(n, sizeof *priv);
    priv[s->ground] = true;
    for (size_t i = 0; i < s->n_spent; i += 1 + 1) priv[s->spent[i]] = true;

    ShareKey *keys = nought(n, sizeof *keys);
    size_t nk = 0, max_p = 0, max_c = 0, max_e = 0;
    for (size_t v = 0; v < n; v++) {
        size_t len = vf(s, v, V_EDGE_LEN), off = vf(s, v, V_EDGES);
        if (!len) continue;
        for (size_t i = 0; i < len; i++) {
            size_t p = e_port(s, off + i), c = e_count(s, off + i);
            size_t ep = s->forgets ? field_of(&s->ex.r, off + i, E_EPOCH) : 0;
            if (p > max_p) max_p = p;
            if (c > max_c) max_c = c;
            if (ep > max_e) max_e = ep;
        }
        if (!priv[v]) keys[nk++] = (ShareKey){v, off, len, e_port(s, off), e_count(s, off)};
    }
    if (nk > 1) {
        ShareKey *tmp = nought(nk, sizeof *tmp);
        share_sort(s, keys, tmp, nk);
        free(tmp);
    }

    /* Group identical rows and order unique rows canonically by ascending minimum vertex id. */
    size_t *grp_start = nought(n, sizeof *grp_start), *grp_cnt = nought(n, sizeof *grp_cnt);
    size_t shared_edges = 0;
    for (size_t i = 0; i < nk; ) {
        size_t j = i + 1;
        while (j < nk && share_eq(s, keys + i, keys + j)) j++;
        size_t rep = keys[i].v; /* merge sort is stable, so keys[i].v is the minimum vertex id in this class */
        grp_start[rep] = i + 1, grp_cnt[rep] = j - i;
        shared_edges = sum(shared_edges, keys[i].len, "shared edges");
        i = j;
    }

    size_t priv_rooms = 0;
    for (size_t v = 0; v < n; v++) {
        if (!priv[v]) continue;
        size_t len = vf(s, v, V_EDGE_LEN);
        if (len) priv_rooms = sum(priv_rooms, room_past(len), "private edges");
    }

    Blocks nex = {.r = records_of(E_FIELDS, 0)};
    field_room(&nex.r, E_PORT, max_p), field_room(&nex.r, E_COUNT, max_c), field_room(&nex.r, E_EPOCH, max_e);
    size_t total_slots = sum(shared_edges, priv_rooms, "shared edge pool");
    if (total_slots) records_add(&nex.r, total_slots);
    nex.used = shared_edges;

    size_t *new_off = nought(n, sizeof *new_off), at = 0;
    for (size_t v = 0; v < n; v++) {
        if (!grp_start[v]) continue;
        size_t st = grp_start[v] - 1, cnt = grp_cnt[v], off = keys[st].off, len = keys[st].len;
        for (size_t i = 0; i < len; i++) {
            field_set(&nex.r, at + i, E_PORT, e_port(s, off + i));
            field_set(&nex.r, at + i, E_COUNT, e_count(s, off + i));
            field_set(&nex.r, at + i, E_EPOCH, s->forgets ? field_of(&s->ex.r, off + i, E_EPOCH) : 0);
        }
        for (size_t k = 0; k < cnt; k++) new_off[keys[st + k].v] = at;
        at += len;
    }

    size_t *old_off = s->n_spent ? nought(n, sizeof *old_off) : NULL;
    for (size_t v = 0; v < n; v++) {
        if (!priv[v]) continue;
        size_t len = vf(s, v, V_EDGE_LEN), off = vf(s, v, V_EDGES);
        if (!len) continue;
        if (old_off) old_off[v] = off;
        size_t noff = blocks_take(&nex, room_past(len));
        for (size_t i = 0; i < len; i++) {
            field_set(&nex.r, noff + i, E_PORT, e_port(s, off + i));
            field_set(&nex.r, noff + i, E_COUNT, e_count(s, off + i));
            field_set(&nex.r, noff + i, E_EPOCH, s->forgets ? field_of(&s->ex.r, off + i, E_EPOCH) : 0);
        }
        new_off[v] = noff;
    }

    for (size_t v = 0; v < n; v++)
        if (vf(s, v, V_EDGE_LEN)) vput(s, v, V_EDGES, new_off[v]);

    blocks_free(&s->ex);
    s->ex = nex;
    if (s->n_spent) {
        for (size_t i = 0; i < s->n_spent; i += 1 + 1) {
            size_t v = s->spent[i];
            s->spent[i + 1] = new_off[v] + (s->spent[i + 1] - old_off[v]);
        }
        s->n_sv = s->n_se = 0;
        for (size_t i = 0; i < s->n_spent; i += 1 + 1)
            spend_overlay_add(s, s->spent[i], s->spent[i + 1], false);
    }

    s->ex_shared = shared_edges;
    s->ex_clean = !s->n_spent, s->flow_valid = false;
    free(old_off), free(new_off), free(grp_cnt), free(grp_start), free(keys), free(priv);
}

/* Where it is laid, the leaves let go on the card: the deepest bins first and the fewest places of counts in them, whole bins
 * till as many as must go have gone; the vertices kept numbered anew and their records moved down, nothing brought back. */
static void tubes_grown(Simplex *s);
static void span_trim(Laid *L, size_t k, size_t n);

/* A finished moment leaves its waves in the places. Its lane arrays
 * are scratch, independent of the place arrays and the stored pools.
 * Retire them before reserving space for another complete layout. */
static void lanes_retire(Laid *l) {
    if (!l->lanes) return;
    card_free(l->card,l->at_lanes), card_unhost(l->card,l->h);
    l->lanes = l->lane_cap = l->at_lanes = 0, l->h = NULL;
}

static void grow_drain(Simplex *s) {
    Laid *L = &s->laid;
    if (!L->grow_pending) return;
    L->grow_pending = false;
    card_wait_for(L->card, L->grow_gen);
    if (L->h[L->grow_off]) tubes_grown(s);
}

static void pin_room(Card *card, size_t **buf, size_t *cap, size_t need) {
    if (need <= *cap) return;
    if (*cap) card_unhost(card, *buf);
    *cap = room_past(need);
    *buf = card_host(card, words(*cap));
}

static void compact_laid(Simplex *s, size_t keep) {
    Laid *L = &s->laid;
    Card *card = L->card;
    MomentOps *o = &L->o;
    size_t io_prev = card_io_tag(card, CARD_IO_COMPACT);
    grow_drain(s);
    size_t n = s->n_v, lists[L_WORDS], P = L->places;
    card_get(card, lists, o->lists, words(L_WORDS));
    lanes_retire(L);
    size_t deepest = lists[L_DEEPEST], block = (size_t)1 << (SPAN_PLACES >> 1 >> 1), runs = (n + block - 1) / block;
    size_t n_bins = sum(product((SPAN_PLACES << 1) + 1, deepest + 1, "the leaves' bins"), 1, "the leaves' bins");
    size_t room = (n_bins > runs ? n_bins : runs) + 1;
    size_t *bins = nought(room, sizeof *bins);
    o->n_v = n, o->places = P, o->ports = s->n_ports, o->cdepth = deepest, o->cblock = block;
    o->inflect_bin = s->inflect_bin ? 1 : 0;
    o->cmark = card_alloc(card, words(n)), o->cto = card_alloc(card, words(n)), o->cbins = card_alloc(card, words(room)), o->cnone = 0;
    if (s->spelled_by_none && s->n_ports) { /* the ports whose units are spelled by none below, a word each */
        size_t *none = nought(s->n_ports, sizeof *none);
        for (size_t p = 0; p < s->n_ports; p++) none[p] = s->spelled_by_none[p];
        o->cnone = card_alloc(card, words(s->n_ports)), card_put(card, o->cnone, none, words(s->n_ports)), free(none);
    }
    card_put(card, o->cbins, bins, words(room));
    laid_run(s, "simplex_compact_clear", n), laid_run(s, "simplex_compact_hold", P);
    if (o->cnone)
        for (size_t d = 1; d < deepest; d++) o->cbin = d, laid_run(s, "simplex_compact_dead", n);
    laid_run(s, "simplex_compact_bins", n);
    card_get(card, bins, o->cbins, words(n_bins));
    size_t need = n - keep, b = 0, had = 0;
    while (b + 1 < n_bins && had + bins[b] < need) had += bins[b++];
    lists[L_GONE_E] = lists[L_GONE_V] = lists[L_GROW] = 0, card_put(card, o->lists, lists, words(L_WORDS));
    o->cbin = b, laid_run(s, "simplex_compact_gone", n);
    if ((o->forgets = s->forgets)) { /* and the kept ones' edges held once an epoch, their classes' rows long enough */
        laid_run(s, "simplex_compact_edges", n);
        card_get(card, lists + L_GROW, o->lists + words(L_GROW), words(1));
        if (lists[L_GROW]) tubes_grown(s);
    }
    if (o->cnone) card_free(card, o->cnone), o->cnone = 0;
    laid_run(s, "simplex_compact_runs", runs);
    card_get(card, bins, o->cbins, words(runs));
    size_t kept = 0;
    for (size_t r = 0; r < runs; r++) {
        size_t k = bins[r];
        bins[r] = kept, kept += k;
    }
    card_put(card, o->cbins, bins, words(runs));
    laid_run(s, "simplex_compact_ids", runs);
    o->cvx = card_alloc(card, words(product(kept, o->vp.words + 1 + 1, "the vertices kept")));
    laid_run(s, "simplex_compact_faces", n);
    size_t lanes = kept > P ? kept : P;
    o->cbin = kept, laid_run(s, "simplex_compact_back", lanes > s->n_ports ? lanes : s->n_ports);
    card_get(card, lists, o->lists, words(L_WORDS));
    s->n_edges = lists[L_GONE_E] < s->n_edges ? s->n_edges - lists[L_GONE_E] : 0;
    s->n_faces = lists[L_GONE_V] < s->n_faces ? s->n_faces - lists[L_GONE_V] : 0;
    s->n_v = kept, o->n_v = kept, L->fresh_v = kept;
    card_get(card, s->port_v, o->port_v, words(s->n_ports));
    card_free(card, o->cvx), o->cvx = 0;
    span_trim(L, S_VX, product(kept, o->vp.words, "the vertices"));
    size_t vroom = L->held[S_VX] / words(o->vp.words);
    span_trim(L, S_EPOCH, product(vroom, 1 + 1, "the vertices' epochs"));
    /* The pools packed anew independently where either holds half again what is live, freeing the edges' scratch and trimming its
     * span before the faces' scratch is taken, so compaction never holds both pools and both scratch copies at once. */
    size_t pack = (size_t)1 << (SPAN_PLACES >> 1 >> 1 >> 1), packs = (kept + pack - 1) / pack, *rooms = nought((packs << 1) + 1, sizeof *rooms);
    o->cblock = pack, card_free(card, o->cbins), o->cbins = card_alloc(card, words((packs << 1) + 1));
    laid_run(s, "simplex_pack_rooms", packs);
    card_get(card, rooms, o->cbins, words(packs << 1));
    size_t edges = 0, faces = 0;
    for (size_t r = 0; r < packs; r++) {
        size_t e = rooms[r << 1], f = rooms[(r << 1) + 1];
        rooms[r << 1] = edges, rooms[(r << 1) + 1] = faces, edges += e, faces += f;
    }
    card_put(card, o->cbins, rooms, words(packs << 1)), free(rooms);
    bool pack_e = lists[L_USED_E] > edges && lists[L_USED_E] >= sum(edges, edges >> 1, "the edges packed");
    bool pack_f = lists[L_USED_F] > faces && lists[L_USED_F] >= sum(faces, faces >> 1, "the faces packed");
    if (pack_e || pack_f) laid_run(s, "simplex_pack_move", packs);
    size_t none[(SPAN_PLACES << 1) * (SPAN_PLACES >> 1)];
    if (pack_e || pack_f)
        for (size_t k = 0; k < sizeof none / sizeof *none; k++) none[k] = NONE;
    if (pack_e) {
        size_t edge_words = product(edges, o->ep.words, "the edges packed");
        o->cbin = 0, o->cvx = card_alloc(card, words(edge_words));
        o->n_v = kept, o->from = edges, o->to = 0, laid_run(s, "simplex_pack_copy", edges);
        o->from = edge_words, o->to = 0, o->cblock = 0;
        laid_run(s, "simplex_pack_back", edge_words > kept ? edge_words : kept);
        card_put(card, o->free, none, sizeof none);
        card_free(card, o->cvx), o->cvx = 0;
        lists[L_USED_E] = edges;
    }
    card_free(card, o->cmark), o->cmark = 0;
    span_trim(L, S_EX, product(lists[L_USED_E], o->ep.words, "the edges"));
    if (pack_f) {
        o->cbin = 0, o->cvx = card_alloc(card, words(faces));
        o->n_v = kept, o->from = 0, o->to = faces, laid_run(s, "simplex_pack_copy", faces);
        o->from = 0, o->to = faces, o->cblock = 1;
        laid_run(s, "simplex_pack_back", faces > kept ? faces : kept);
        card_put(card, o->free + sizeof none, none, sizeof none);
        card_free(card, o->cvx), o->cvx = 0;
        lists[L_USED_F] = faces;
    }
    span_trim(L, S_FX, lists[L_USED_F]);
    if (pack_e || pack_f) card_put(card, o->lists, lists, words(L_WORDS));
    card_free(card, o->cto), card_free(card, o->cbins);
    o->cto = o->cbins = o->cvx = 0;
    free(bins);
    card_io_tag(card, io_prev);
}

/* ---- the medium saved and loaded, on the cores: what it holds, word for word, and nothing it can make again --------------------- */

static void put(FILE *f, const void *p, size_t bytes) {
    if (bytes && fwrite(p, 1, bytes, f) != bytes) refuse("a medium saved");
}
static void get(FILE *f, void *p, size_t bytes) {
    if (bytes && fread(p, 1, bytes, f) != bytes) refuse("a medium loaded");
}
static void put_n(FILE *f, size_t n) { put(f, &n, sizeof n); }
static size_t get_n(FILE *f) {
    size_t n;
    get(f, &n, sizeof n);
    return n;
}
static void put_run(FILE *f, const void *p, size_t n, size_t each) { put_n(f, n), put(f, p, product(n, each, "a run saved")); }
static void *get_run(FILE *f, size_t *n, size_t each) { /* room for one more than it holds */
    *n = get_n(f);
    void *p = nought(*n + 1, each);
    get(f, p, product(*n, each, "a run loaded"));
    return p;
}

static void records_saved(FILE *f, const Records *r) { put(f, &r->s, sizeof r->s), put_run(f, record_data(r), product(r->n, r->s.spans, "records"), sizeof *r->w); }
/* A published state is replaced by rename. During a read the
 * descriptor then the private mapping keep the same inode.
 * A file without a stable extent uses the ordinary copy. */
static bool mapped_records(FILE *f, Records *r, size_t bytes) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (!page || page==NONE || bytes < page) return false;
    struct stat st;
    off_t pos = ftello(f);
    if (pos<(off_t)0 || fstat(fileno(f),&st) || !S_ISREG(st.st_mode)) return false;
    if (pos>st.st_size || bytes > (size_t)(st.st_size-pos)) refuse("a short table in the state");
    size_t skip = (size_t)pos%page, size = sum(skip,bytes,"a stored table");
    void *base = mmap(NULL,size,PROT_READ|PROT_WRITE,MAP_PRIVATE,fileno(f),pos-(off_t)skip);
    if (base==MAP_FAILED) return false;
    if (fseeko(f,pos+(off_t)bytes,SEEK_SET)) {
        (void)munmap(base,size);
        refuse("the end of a table");
    }
    r->mapping=base, r->extent=size, r->origin=skip;
    return true;
}

static void records_loaded(FILE *f, Records *r, bool reading) {
    records_free(r);
    get(f,&r->s,sizeof r->s);
    size_t n = get_n(f), bytes = product(n,sizeof *r->w,"records");
    if (r->s.spans ? n%r->s.spans : n) refuse("an incomplete record");
    if (!reading || !mapped_records(f,r,bytes)) {
        r->w=nought(sum(n,1,"a table's end"),sizeof *r->w);
        get(f,r->w,bytes);
    }
    r->n = r->cap = r->s.spans ? n/r->s.spans : 0;
}

static void blocks_saved(FILE *f, const Blocks *b) {
    records_saved(f, &b->r), put_n(f, b->used), put_n(f, b->n_spare);
    for (size_t k = 0; k < b->n_spare; k++) put_run(f, b->spare[k].at, b->spare[k].n, sizeof *b->spare[k].at);
}
static void blocks_loaded(FILE *f, Blocks *b, bool reading) {
    blocks_free(b), memset(b, 0, sizeof *b);
    records_loaded(f,&b->r,reading), b->used = get_n(f), b->n_spare = b->spare_cap = get_n(f), b->spare = nought(b->n_spare + 1, sizeof *b->spare);
    for (size_t k = 0; k < b->n_spare; k++) b->spare[k].at = get_run(f, &b->spare[k].n, sizeof *b->spare[k].at), b->spare[k].cap = b->spare[k].n + 1;
}
/* A junction lent, and a stretch, written field by field (their rooms past what they hold, and what was told of them this moment,
 * are not theirs to keep: a state is written the same each time it is the same). */
static void lent_io(Io *io, Lent *l) {
    size_t *word[] = {&l->len, &l->total, &l->held, &l->shift, &l->y, &l->least};
    bool *truth[] = {&l->whole, &l->claims, &l->priced, &l->escape};
    for (size_t i = 0; i < sizeof word / sizeof *word; i++) io_size(io, word[i]);
    for (size_t i = 0; i < sizeof truth / sizeof *truth; i++) io_bool(io, truth[i]);
    io_fixed(io, &l->port, l->len, sizeof *l->port), io_fixed(io, &l->mass, l->len, sizeof *l->mass);
    /* A higher numbered loan can leave a gap with no allocation.
     * Its empty prefix has exactly the same representation as an
     * explicitly cleared loan. Keep the single zero in the stream. */
    if (io->out && !l->len) {
        size_t zero = 0;
        io_size(io,&zero);
    } else io_fixed(io, &l->before, l->len + 1, sizeof *l->before);
    if (!io->out) l->cap = l->len + 1, l->flowed = l->then = NULL, l->flowed_cap = l->then_cap = 0;
}
static void lent_saved(FILE *f, const Lent *l) { lent_io(&(Io){f, true}, (Lent *)l); }
static void lent_loaded(FILE *f, Lent *l) { *l = (Lent){0}, lent_io(&(Io){f, false}, l); }
static void stretch_io(Io *io, Stretch *t) {
    size_t *word[] = {&t->span, &t->at, &t->n, &t->root, &t->n_node, &t->spare, &t->types, &t->once, &t->twice, &t->in, &t->y, &t->held,
                      &t->den, &t->disc, &t->total, &t->shift};
    for (size_t i = 0; i < sizeof word / sizeof *word; i++) io_size(io, word[i]);
    io_fixed(io, &t->ring, t->n, sizeof *t->ring), io_fixed(io, &t->node, t->n_node, sizeof *t->node); /* a node is words alone */
    if (!io->out) t->ring_cap = t->n + 1, t->node_cap = t->n_node + 1;
}
static void stretch_saved(FILE *f, const Stretch *t) { stretch_io(&(Io){f, true}, (Stretch *)t); }
static void stretch_loaded(FILE *f, Stretch *t) { *t = (Stretch){0}, stretch_io(&(Io){f, false}, t); }

static void ports_counted(Simplex *s) { /* each port's holders counted afresh */
    for (size_t p = 0; p < s->n_ports; p++) s->port_held[p] = 0;
    for (size_t v = 0; v < s->n_v; v++) {
        if (v == s->ground) continue;
        for (size_t e = vf(s, v, V_EDGES), end = e + vf(s, v, V_EDGE_LEN); e < end; e++) s->port_held[e_port(s, e)]++;
        if (vf(s, v, V_DEPTH) > 1) s->port_held[vf(s, v, V_LAST)]++;
        else if (vf(s, v, V_DEPTH) == 1) s->port_held[vf(s, v, V_LAST)] += vf(s, v, V_FACE_LEN);
    }
}

const size_t *simplex_ports_held(Simplex *s) {
    if (s->laid.card && s->n_ports) card_wait(s->laid.card), card_get(s->laid.card, s->port_held, s->laid.o.port_held, words(s->n_ports));
    return s->port_held;
}

size_t simplex_followers(const Simplex *s, size_t a, size_t *out) {
    size_t p = a < s->port_of_len ? s->port_of[a] : NONE;
    if (s->laid.card || p == NONE) return 0;
    size_t v = s->port_v[p], off = vf(s, v, V_EDGES), len = vf(s, v, V_EDGE_LEN);
    for (size_t i = 0; i < len; i++) out[i] = e_port(s, off + i);
    return len;
}

size_t simplex_port_holders(const Simplex *s, size_t sym) {
    size_t p = sym < s->port_of_len ? s->port_of[sym] : NONE, n = 0;
    for (size_t v = 0; p != NONE && v < s->n_v; v++) {
        if (v == s->ground) continue;
        n += edge_find(s, v, p) != NONE;
        n += vf(s, v, V_DEPTH) > 1 && vf(s, v, V_LAST) == p;
    }
    if (p != NONE) n += vf(s, s->port_v[p], V_FACE_LEN);
    return n;
}

void simplex_save(const Simplex *s, void *file) {
    FILE *f = file;
    if (s->laid.card) refuse("the medium saved while it is laid on the card");
    size_t head[] = {s->wave, s->ground, s->n_ports, s->port_of_len, s->n_v, s->max_depth, s->n_edges, s->ground_unordered, s->n_faces,
                     s->tally_len, s->tube_len, s->act_len, s->prev_len, s->n_lent, s->n_stretch, s->n_spent, s->n_told,
                     s->n_lent_tubes, s->n_stretch_tubes, s->n_waves, s->here, s->contexts, s->steps, s->heard, s->hits,
                     s->births, s->moments, s->learns, s->heard_flow, s->most_flow, s->remainder, s->n_places, s->captured_hi,
                     s->captured_lo, s->banded, s->band_first, s->ground_sums_cap, s->band_cap, s->ex_shared};
    put_run(f, head, sizeof head / sizeof *head, sizeof *head);
    put(f, s->port_sym, s->n_ports * sizeof *s->port_sym), put(f, s->port_v, s->n_ports * sizeof *s->port_v);
    put(f, s->port_of, s->port_of_len * sizeof *s->port_of);
    records_saved(f, &s->vx), blocks_saved(f, &s->ex), blocks_saved(f, &s->fx);
    size_t gl = s->n_v ? vf(s, s->ground, V_EDGE_LEN) : 0, *gs = nought(s->ground_sums_cap + 1, sizeof *gs); /* the running sums of the
                                                    * ground's edges, and nought past them where the room is the medium's alone */
    if (gl) memcpy(gs, s->ground_sums, (gl < s->ground_sums_cap ? gl : s->ground_sums_cap) * sizeof *gs);
    put(f, gs, s->ground_sums_cap * sizeof *gs), free(gs), put(f, s->tally, s->tally_len * sizeof *s->tally);
    for (size_t r = 0; r < s->tube_len; r++) put_run(f, s->tube[r].at, s->tube[r].len, sizeof *s->tube[r].at);
    put(f, s->act_list, s->act_len * sizeof *s->act_list), put(f, s->prev_list, s->prev_len * sizeof *s->prev_list);
    put_run(f, s->seen.w, s->seen.words, sizeof *s->seen.w);
    for (size_t j = 0; j < s->n_lent; j++) lent_saved(f, &s->lent[j]);
    for (size_t k = 0; k < s->n_stretch; k++) stretch_saved(f, &s->stretch[k]);
    put(f, s->spent, s->n_spent * sizeof *s->spent), put(f, s->told, s->n_told * sizeof *s->told);
    put(f, s->lent_tubes, s->n_lent_tubes * sizeof *s->lent_tubes);
    put(f, s->stretch_tubes, s->n_stretch_tubes * sizeof *s->stretch_tubes), put_run(f, s->stretch_spans, s->n_stretch_tubes, sizeof *s->stretch_spans);
    for (size_t w = 0; w < s->n_waves; w++) {
        const Place *P = &s->waves[w];
        put_run(f, P->act, P->act_len, sizeof *P->act), put_run(f, P->prev, P->prev_len, sizeof *P->prev), put_n(f, P->n_lent);
        for (size_t j = 0; j < P->n_lent; j++) lent_saved(f, &P->lent[j]);
        put_n(f, P->n_stretch);
        for (size_t k = 0; k < P->n_stretch; k++) stretch_saved(f, &P->stretch[k]);
        put_run(f, P->told, P->n_told, sizeof *P->told);
    }
    put(f, s->places, s->n_places * sizeof *s->places);
    put(f, s->band_key, s->band_cap * sizeof *s->band_key), put(f, s->band_w, s->band_cap * sizeof *s->band_w);
    put_run(f, s->epochs, s->epochs ? s->epochs_n << 1 : 0, sizeof *s->epochs);
}

/* Reloading replaces the nested rows as well as their counts.
 * Release these while their old lengths are still known. */
static void release_histories(Simplex *s) {
    for (size_t w = 0; w < s->tube_len; w++) free(s->tube[w].at);
    free(s->tube);
    for (size_t p = 0; p < s->n_waves; p++) { /* the waves put away; the medium's own is freed below */
        Place *w = &s->waves[p];
        for (size_t k = 0; k < w->n_stretch; k++)
            free(w->stretch[k].ring), free(w->stretch[k].node);
        for (size_t j = 0; j < w->n_lent; j++)
            free(w->lent[j].port), free(w->lent[j].mass), free(w->lent[j].before), free(w->lent[j].flowed), free(w->lent[j].then);
        free(w->lent), free(w->stretch), free(w->act), free(w->prev), free(w->act_wave), free(w->told);
    }
    for (size_t k = 0; k < s->n_stretch; k++) free(s->stretch[k].ring), free(s->stretch[k].node);
    for (size_t j = 0; j < s->n_lent; j++)
        free(s->lent[j].port), free(s->lent[j].mass), free(s->lent[j].before), free(s->lent[j].flowed), free(s->lent[j].then);
    free(s->lent), free(s->stretch), free(s->waves);
}

/* The port census visits every vertex. No mapped record has
 * been written yet. Drop those first read faults before any
 * choice acquires its private counts. */
static void cold(const Records *r) {
    if (r->mapping) (void)madvise(r->mapping,r->extent,MADV_DONTNEED);
}

void simplex_load(Simplex *s, void *file) {
    FILE *f = file; /* into a medium made (simplex_init) and on the cores, all it held let go */
    if (s->laid.card) refuse("the medium loaded while it is laid on the card");
    s->flow_valid = false;
    release_histories(s);
    size_t n_head, *head = get_run(f, &n_head, sizeof(size_t)), k = 0;
    size_t unordered, contexts, learns; /* the three truths, as words */
    size_t *fields[] = {&s->wave, &s->ground, &s->n_ports, &s->port_of_len, &s->n_v, &s->max_depth, &s->n_edges, &unordered, &s->n_faces,
                        &s->tally_len, &s->tube_len, &s->act_len, &s->prev_len, &s->n_lent, &s->n_stretch, &s->n_spent, &s->n_told,
                        &s->n_lent_tubes, &s->n_stretch_tubes, &s->n_waves, &s->here, &contexts, &s->steps, &s->heard, &s->hits,
                        &s->births, &s->moments, &learns, &s->heard_flow, &s->most_flow, &s->remainder, &s->n_places, &s->captured_hi,
                        &s->captured_lo, &s->banded, &s->band_first, &s->ground_sums_cap, &s->band_cap, &s->ex_shared};
    size_t nf = sizeof fields / sizeof *fields;
    if (n_head != nf && n_head != nf - 1) refuse("a medium saved otherwise");
    s->ex_shared = 0;
    for (k = 0; k < n_head; k++) *fields[k] = head[k];
    s->ground_unordered = unordered, s->contexts = contexts, s->learns = learns;
    free(head);
    s->port_cap = s->n_ports + 1, s->port_sym = resized(s->port_sym, s->port_cap, sizeof *s->port_sym), s->port_v = resized(s->port_v, s->port_cap, sizeof *s->port_v);
    get(f, s->port_sym, s->n_ports * sizeof *s->port_sym), get(f, s->port_v, s->n_ports * sizeof *s->port_v);
    s->port_of = resized(s->port_of, s->port_of_len + 1, sizeof *s->port_of), get(f, s->port_of, s->port_of_len * sizeof *s->port_of);
    records_loaded(f,&s->vx,s->read_tables), blocks_loaded(f,&s->ex,s->read_tables), blocks_loaded(f,&s->fx,s->read_tables);
    s->ground_sums = resized(s->ground_sums, s->ground_sums_cap + 1, sizeof *s->ground_sums), get(f, s->ground_sums, s->ground_sums_cap * sizeof *s->ground_sums);
    s->tally_cap = s->tally_len + 1, s->tally = resized(s->tally, s->tally_cap, sizeof *s->tally), get(f, s->tally, s->tally_len * sizeof *s->tally);
    s->tube_cap = s->tube_len + 1, s->tube = nought(s->tube_cap, sizeof *s->tube);
    for (size_t r = 0; r < s->tube_len; r++) s->tube[r].at = get_run(f, &s->tube[r].len, sizeof *s->tube[r].at), s->tube[r].cap = s->tube[r].len + 1;
    s->act_cap = s->act_len + 1, s->act_list = resized(s->act_list, s->act_cap, sizeof *s->act_list), get(f, s->act_list, s->act_len * sizeof *s->act_list);
    s->prev_cap = s->prev_len + 1, s->prev_list = resized(s->prev_list, s->prev_cap, sizeof *s->prev_list), get(f, s->prev_list, s->prev_len * sizeof *s->prev_list);
    free(s->seen.w), s->seen.w = get_run(f, &s->seen.words, sizeof *s->seen.w), s->seen.cap = s->seen.words + 1;
    bf_clear(&s->act_v), bf_clear(&s->prev_act_v);
    for (size_t i = 0; i < s->act_len; i++) bf_set(&s->act_v, s->act_list[i]);
    for (size_t i = 0; i < s->prev_len; i++) bf_set(&s->prev_act_v, s->prev_list[i]);
    s->lent_cap = s->n_lent + 1, s->lent = nought(s->lent_cap, sizeof *s->lent);
    for (size_t j = 0; j < s->n_lent; j++) lent_loaded(f, &s->lent[j]);
    s->stretch_cap = s->n_stretch + 1, s->stretch = nought(s->stretch_cap, sizeof *s->stretch);
    for (size_t j = 0; j < s->n_stretch; j++) stretch_loaded(f, &s->stretch[j]);
    s->spent_cap = s->n_spent + 1, s->spent = resized(s->spent, s->spent_cap, sizeof *s->spent), get(f, s->spent, s->n_spent * sizeof *s->spent);
    s->n_sv = s->n_se = 0;
    for (size_t i = 0; i < s->n_spent; i += 1 + 1)
        spend_overlay_add(s, s->spent[i], s->spent[i + 1], false);
    size_t glen = s->n_v ? vf(s, s->ground, V_EDGE_LEN) : 0;
    size_t expect_used = sum(s->ex_shared, glen ? room_past(glen) : 0, "shared edges");
    s->ex_clean = s->ex_shared && !s->n_spent && !s->ex.n_spare && s->ex.used == expect_used;
    s->told_cap = s->n_told + 1, s->told = resized(s->told, s->told_cap, sizeof *s->told), get(f, s->told, s->n_told * sizeof *s->told);
    s->lent_tubes_cap = s->n_lent_tubes + 1, s->lent_tubes = resized(s->lent_tubes, s->lent_tubes_cap, sizeof *s->lent_tubes);
    get(f, s->lent_tubes, s->n_lent_tubes * sizeof *s->lent_tubes);
    s->stretch_tubes_cap = s->n_stretch_tubes + 1, s->stretch_tubes = resized(s->stretch_tubes, s->stretch_tubes_cap, sizeof *s->stretch_tubes);
    get(f, s->stretch_tubes, s->n_stretch_tubes * sizeof *s->stretch_tubes);
    size_t n_spans;
    free(s->stretch_spans), s->stretch_spans = get_run(f, &n_spans, sizeof *s->stretch_spans), s->stretch_spans_cap = n_spans + 1;
    s->waves_cap = s->n_waves + 1, s->waves = nought(s->waves_cap, sizeof *s->waves);
    for (size_t w = 0; w < s->n_waves; w++) {
        Place *P = &s->waves[w];
        P->act = get_run(f, &P->act_len, sizeof *P->act), P->act_cap = P->act_len + 1;
        P->prev = get_run(f, &P->prev_len, sizeof *P->prev), P->prev_cap = P->prev_len + 1;
        P->n_lent = get_n(f), P->lent_cap = P->n_lent + 1, P->lent = nought(P->lent_cap, sizeof *P->lent);
        for (size_t j = 0; j < P->n_lent; j++) lent_loaded(f, &P->lent[j]);
        P->n_stretch = get_n(f), P->stretch_cap = P->n_stretch + 1, P->stretch = nought(P->stretch_cap, sizeof *P->stretch);
        for (size_t j = 0; j < P->n_stretch; j++) stretch_loaded(f, &P->stretch[j]);
        P->told = get_run(f, &P->n_told, sizeof *P->told), P->told_cap = P->n_told + 1;
        if (w == s->here) {
            for (size_t j = 0; j < P->n_stretch; j++) free(P->stretch[j].ring), free(P->stretch[j].node);
            for (size_t j = 0; j < P->n_lent; j++)
                free(P->lent[j].port), free(P->lent[j].mass), free(P->lent[j].before), free(P->lent[j].flowed), free(P->lent[j].then);
            free(P->act), free(P->prev), free(P->lent), free(P->stretch), free(P->told);
            *P = (Place){0};
        }
    }
    s->places_cap = s->n_places + 1, s->places = resized(s->places, s->places_cap, sizeof *s->places), get(f, s->places, s->n_places * sizeof *s->places);
    s->band_key = resized(s->band_key, s->band_cap + 1, sizeof *s->band_key), s->band_w = resized(s->band_w, s->band_cap + 1, sizeof *s->band_w);
    get(f, s->band_key, s->band_cap * sizeof *s->band_key), get(f, s->band_w, s->band_cap * sizeof *s->band_w);
    size_t n_ep;
    free(s->epochs), s->epochs = get_run(f, &n_ep, sizeof *s->epochs), s->epochs_cap = n_ep + 1, s->epochs_n = n_ep >> 1;
    if (!n_ep) free(s->epochs), s->epochs = NULL, s->epochs_cap = s->epochs_n = 0;
    free(s->face), free(s->u0_head), s->face = NULL, s->u0_head = NULL, s->face_cap = s->link_cap = 0, s->card_dirty = true;
    s->port_held = resized(s->port_held, s->port_cap, sizeof *s->port_held), ports_counted(s); /* counted afresh, not saved */
    cold(&s->vx), cold(&s->ex.r), cold(&s->fx.r);
    if (s->n_ports > s->scratch_ports) { /* the flows' room, a port each, as a port made gives it */
        size_t ncap = room_past(s->n_ports);
        free(s->flow), s->flow = nought(ncap, sizeof *s->flow), s->scratch_ports = ncap;
    }
}

/* Every face, laid out in the order born (a face's vertex is born with it, so face f's vertex is the f-th face vertex), each at
 * the head of its start's list: kept from here on. */
const Face *simplex_faces(Simplex *s) {
    if (s->face) return s->face;
    size_t *parent = nought(s->n_v + 1, sizeof *parent), n = s->n_faces;
    for (size_t u = 0; u < s->n_v; u++)
        for (size_t i = 0, off = vf(s, u, V_FACES), len = vf(s, u, V_FACE_LEN); i < len; i++)
            parent[field_of(&s->fx.r, off + i, F_CHILD)] = u;
    s->face_cap = room_past(n + 1), s->face = nought(s->face_cap, sizeof *s->face);
    links_grown(s);
    s->n_faces = 0;
    for (size_t v = 0; v < s->n_v; v++)
        if (simplex_kind(s, v) == V_FACE) face_kept(s, parent[v], s->port_v[vf(s, v, V_LAST)], v), s->n_faces++;
    if (s->n_faces != n) refuse("the faces as they were born");
    free(parent);
    return s->face;
}

/* ---- the card's face sweep ----------------------------------------------------------------------------------------------- */

static void card_release_bufs(Simplex *s) {
    if (!s->card || !s->d_v_cap) return;
    card_free(s->card, s->d_prev_bf), card_free(s->card, s->d_act_bf);
    card_free(s->card, s->d_prev_wave), card_free(s->card, s->d_v_wave);
    card_free(s->card, s->d_f_u0), card_free(s->card, s->d_f_u1), card_free(s->card, s->d_f_out);
    s->d_v_cap = s->d_f_cap = s->d_bf_cap = 0;
}

static void card_sync(Simplex *s) {
    size_t v_need = s->n_v ? s->n_v : 1, f_need = s->n_faces ? s->n_faces : 1;
    size_t bf_need = s->act_v.words ? s->act_v.words : 1;
    if (v_need > s->d_v_cap || f_need > s->d_f_cap || bf_need > s->d_bf_cap) {
        card_release_bufs(s);
        s->d_v_cap = room_past(v_need), s->d_f_cap = room_past(f_need), s->d_bf_cap = room_past(bf_need);
        s->d_prev_bf = card_alloc(s->card, s->d_bf_cap * sizeof(span));
        s->d_act_bf = card_alloc(s->card, s->d_bf_cap * sizeof(span));
        s->d_prev_wave = card_alloc(s->card, s->d_v_cap * sizeof(size_t));
        s->d_v_wave = card_alloc(s->card, s->d_v_cap * sizeof(size_t));
        s->d_f_u0 = card_alloc(s->card, s->d_f_cap * sizeof(size_t));
        s->d_f_u1 = card_alloc(s->card, s->d_f_cap * sizeof(size_t));
        s->d_f_out = card_alloc(s->card, s->d_f_cap * sizeof(size_t));
        s->card_dirty = true;
    }
    if (s->card_dirty && s->n_faces) {
        if (s->n_faces > s->f_cap) {
            s->f_cap = room_past(s->n_faces);
            s->f_u0 = resized(s->f_u0, s->f_cap, sizeof *s->f_u0), s->f_u1 = resized(s->f_u1, s->f_cap, sizeof *s->f_u1);
        }
        for (size_t f = 0; f < s->n_faces; f++)
            s->f_u0[f] = s->face[f].u0, s->f_u1[f] = s->face[f].u1;
        card_put(s->card, s->d_f_u0, s->f_u0, s->n_faces * sizeof(size_t));
        card_put(s->card, s->d_f_u1, s->f_u1, s->n_faces * sizeof(size_t));
    }
    s->card_dirty = false;
}

static void writes_free(Simplex *s);

/* ---- lifecycle ----------------------------------------------------------------------------------------------------------- */

void simplex_init(Simplex *s, Card *card) {
    memset(s, 0, sizeof *s);
    s->wave = (size_t)1 << (SPAN_PLACES >> 1);
    s->remainder = s->wave;
    s->card = card;
    s->vx = records_of(V_FIELDS, (size_t)1 << V_LAST);
    s->ex.r = records_of(E_FIELDS, 0), s->fx.r = records_of(F_FIELDS, 0);
    if (card) card_load(card, "simplex", simplex_lanes);
    s->ground = new_vertex(s, 0, NONE);
    if (card) (void)simplex_faces(s); /* the card sweeps every face */
    s->card_dirty = true;
}

static void laid_free(Simplex *s);

void simplex_free(Simplex *s) {
    laid_free(s), card_release_bufs(s), writes_free(s);
    free(s->port_sym), free(s->port_v), free(s->port_held), free(s->port_of), free(s->band_key), free(s->band_w), free(s->by_mass), free(s->by_mark);
    records_free(&s->vx), blocks_free(&s->ex), blocks_free(&s->fx);
    free(s->u0_head), free(s->v_wave), free(s->prev_wave);
    free(s->ground_sums);
    free(s->face), free(s->f_u0), free(s->f_u1);
    free(s->tally);
    release_histories(s);
    bf_free(&s->act_v), bf_free(&s->prev_act_v), bf_free(&s->seen);
    free(s->act_list), free(s->prev_list), free(s->chain), free(s->chain_in), free(s->chain_y), free(s->flow), free(s->subset);
    free(s->places), free(s->spent), free(s->spent_v), free(s->spent_e), free(s->epochs);
    free(s->lent_tubes), free(s->stretch_tubes), free(s->stretch_spans), free(s->changes);
    free(s->told);
    memset(s, 0, sizeof *s);
}

static void stretches_clear(Simplex *s);

void simplex_reset_wave(Simplex *s) { /* by the lists, as a hop moves the field: only what is active holds a wave */
    s->flow_valid = false;
    stretches_clear(s);
    for (size_t j = 0; j < s->n_lent; j++) s->lent[j].len = 0, s->lent[j].total = 0, s->lent[j].held = 0, s->lent[j].escape = false;
    s->n_told = 0;
    for (size_t i = 0; i < s->act_len; i++) {
        bf_unset(&s->act_v, s->act_list[i]);
        if (s->v_wave) s->v_wave[s->act_list[i]] = 0;
    }
    for (size_t i = 0; i < s->prev_len; i++) {
        bf_unset(&s->prev_act_v, s->prev_list[i]);
        if (s->prev_wave) s->prev_wave[s->prev_list[i]] = 0;
    }
    s->act_len = s->prev_len = 0;
}

size_t simplex_ensure_port(Simplex *s, size_t sym) {
    if (sym < s->port_of_len && s->port_of[sym] != NONE) return s->port_of[sym];
    if (sym >= s->port_of_len) { /* the table of ports grows to the largest symbol heard */
        size_t old = s->port_of_len, len = room_past(sum(sym, 1, "a symbol"));
        s->port_of = resized(s->port_of, len, sizeof *s->port_of);
        for (size_t k = old; k < len; k++) s->port_of[k] = NONE;
        s->port_of_len = len;
    }
    size_t p = s->n_ports;
    s->port_of[sym] = p;
    if (p + 1 > s->port_cap) {
        size_t new_cap = room_past(p + 1);
        s->port_sym = resized(s->port_sym, new_cap, sizeof *s->port_sym);
        s->port_v = resized(s->port_v, new_cap, sizeof *s->port_v), s->port_held = resized(s->port_held, new_cap, sizeof *s->port_held);
        s->port_cap = new_cap;
    }
    s->port_held[p] = 0;
    s->port_sym[p] = sym, s->port_v[p] = s->laid.card ? s->n_v++ : new_vertex(s, 1, p); /* laid, the card makes it */
    s->n_ports++, s->flow_valid = false;
    if (s->n_ports > s->scratch_ports) {
        size_t ncap = room_past(s->n_ports), old = s->scratch_ports;
        s->flow = resized(s->flow, ncap, sizeof *s->flow);
        memset(s->flow + old, 0, (ncap - old) * sizeof *s->flow);
        s->scratch_ports = ncap;
    }
    return p;
}

/* Where among v's faces in the order of their ports the first at or past `port` lies. */
static size_t face_at(const Simplex *s, size_t v, size_t port) {
    size_t lo = 0, hi = vf(s, v, V_FACE_LEN), off = vf(s, v, V_FACES);
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (field_of(&s->fx.r, off + mid, F_PORT) < port) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static void face_index(Simplex *s, size_t v, size_t child, size_t port) { /* a face into v's in the order of their ports */
    size_t len = vf(s, v, V_FACE_LEN), off = run_grown(&s->fx, vf(s, v, V_FACES), len);
    vput(s, v, V_FACES, off);
    size_t at = face_at(s, v, port);
    records_move(&s->fx.r, off + at + 1, off + at, len - at);
    field_put(&s->fx.r, off + at, F_CHILD, child), field_put(&s->fx.r, off + at, F_PORT, port);
    vput(s, v, V_FACE_LEN, len + 1);
}

/* The vertex face (cu0, cu1) leads to, or NONE: cu1 is a port's vertex, and the face is found by halving cu0's. */
static size_t child_of(const Simplex *s, size_t cu0, size_t cu1) {
    size_t port = vf(s, cu1, V_LAST), at = face_at(s, cu0, port), off = vf(s, cu0, V_FACES);
    return at < vf(s, cu0, V_FACE_LEN) && field_of(&s->fx.r, off + at, F_PORT) == port ? field_of(&s->fx.r, off + at, F_CHILD) : NONE;
}

size_t simplex_context(const Simplex *s, const size_t *symbols, size_t n) {
    if (s->laid.card) refuse("a context read while laid on the card");
    size_t v = s->ground;
    for (size_t i = 0; i < n; i++) {
        size_t x = symbols[i];
        if (x >= s->port_of_len || s->port_of[x] == NONE) return NONE;
        size_t port = s->port_v[s->port_of[x]];
        v = i ? child_of(s, v, port) : port;
        if (v == NONE) return NONE;
    }
    return v;
}

static size_t face_dual(Simplex *s, size_t u0, size_t u1) { /* the vertex of face (u0, u1), born if new */
    size_t cu0 = u0, cu1 = u1, t = child_of(s, cu0, cu1);
    if (t != NONE) return t;
    size_t d0 = vf(s, cu0, V_DEPTH), d1 = vf(s, cu1, V_DEPTH), port = vf(s, cu1, V_LAST);
    size_t vd = new_vertex(s, (d0 > d1 ? d0 : d1) + 1, port);
    face_index(s, cu0, vd, port), s->port_held[port]++;
    if (d0 == 1) s->port_held[vf(s, cu0, V_LAST)]++;
    if (s->face) face_kept(s, cu0, cu1, vd);
    s->n_faces++;
    s->births++;
    s->card_dirty = true;
    return vd;
}

/* ---- one hop: the faces fire ---------------------------------------------------------------------------------------------- */

static void propagate_hop(Simplex *s) {
    if (s->card && s->n_faces) {
        card_sync(s);
        card_put(s->card, s->d_prev_bf, s->prev_act_v.w, s->prev_act_v.words * sizeof(span));
        card_put(s->card, s->d_prev_wave, s->prev_wave, s->n_v * sizeof(size_t));
        size_t *fout = nought(s->n_faces, sizeof *fout);
        for (bool changed = true; changed;) {
            changed = false;
            card_put(s->card, s->d_act_bf, s->act_v.w, s->act_v.words * sizeof(span));
            card_put(s->card, s->d_v_wave, s->v_wave, s->n_v * sizeof(size_t));
            SimplexOps ops = {s->n_faces, s->act_v.words, s->d_prev_bf, s->d_act_bf, s->d_prev_wave, s->d_v_wave,
                              s->d_f_u0, s->d_f_u1, s->d_f_out};
            void *args[] = {&ops};
            card_run(s->card, "simplex_propagate_faces", s->n_faces, args);
            card_get(s->card, fout, s->d_f_out, s->n_faces * sizeof(size_t));
            for (size_t f = 0; f < s->n_faces; f++) {
                if (!fout[f]) continue;
                size_t cd = s->face[f].target;
                if (!bf_has(&s->act_v, cd) && active_push(s, cd, fout[f])) changed = true;
            }
        }
        free(fout);
        return;
    }
    if (s->act_len == 1 && simplex_kind(s, s->act_list[0]) == V_PORT) {
        /* Every face joins a past context to the port that followed it, one face a pair: the port that fired meets each
         * past context in at most one face, and what that face lights lights no other. The sweep below, read once. */
        size_t port = s->act_list[0];
        for (size_t i = 0; i < s->prev_len; i++) {
            size_t t = child_of(s, s->prev_list[i], port);
            if (t != NONE && !bf_has(&s->act_v, t)) active_push(s, t, s->wave);
        }
        return;
    }
    (void)simplex_faces(s);
    for (bool changed = true; changed;) { /* every wave is one pulse W: a face fires where its two vertices are active */
        changed = false;
        for (size_t i = 0; i < s->prev_len; i++) {
            size_t cu0 = s->prev_list[i];
            for (size_t f = s->u0_head[cu0]; f != NONE; f = s->face[f].next_u0) {
                size_t cu1 = s->face[f].u1;
                if (!bf_has(&s->act_v, cu1)) continue;
                size_t cd = s->face[f].target;
                if (bf_has(&s->act_v, cd)) continue;
                if (active_push(s, cd, s->wave)) changed = true;
            }
        }
    }
}

/* ---- the wave: deepest active vertex to the ground to every port ------------------------------------------------------- */

typedef struct { size_t depth, v; } Deep; /* an active vertex with its depth, read once */

static bool deeper(Deep a, Deep b) { return a.depth != b.depth ? a.depth > b.depth : a.v < b.v; }

static void sort_deepest(Deep *a, Deep *tmp, size_t n) { /* each vertex's depth read once, not at every comparison */
    if (n <= 1) return;
    size_t mid = n >> 1;
    sort_deepest(a, tmp, mid);
    sort_deepest(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = deeper(a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

static void make_chain(Simplex *s) {
    s->chain = room_for(s->chain, &s->chain_cap, s->act_len + 1, sizeof *s->chain);
    Deep *d = nought(s->act_len + 1, sizeof *d), *tmp = nought(s->act_len + 1, sizeof *tmp);
    for (size_t i = 0; i < s->act_len; i++) d[i] = (Deep){vf(s, s->act_list[i], V_DEPTH), s->act_list[i]};
    sort_deepest(d, tmp, s->act_len);
    for (size_t i = 0; i < s->act_len; i++) s->chain[i] = d[i].v;
    free(d), free(tmp);
    s->chain[s->act_len] = s->ground;
    s->chain_len = s->act_len + 1;
}

/* What one junction passes to its successors. Its successor w is owed c(w) - D, D = N1 / (N1 + 2 N2) at its depth, of n: by those
 * alone it would hold (n - D T) / n of the wave, as interpolated Kneser-Ney does. That ratio is its tube's first K of evidence; the
 * tube of its class then holds (carried + that) / (carried + missed + K), what the world's returning flow has credited it with
 * (tubes_return). What it holds is dealt as the c(w) - D, each successor given the floor of the running share at its end less the
 * floor at its start, so the shares tile what it holds; the rest goes on (where a product would pass half a span, both sides of the
 * ratio release the same low places). With `only` a port, returns that port's share and passes nothing. */

/* Junction v met by a wave: what it holds and how it deals it, or false where it has nothing to deal. */
static bool deal_at(const Simplex *s, size_t v, size_t wave, Deal *d, const Tube *tb) {
    size_t n = v_count(s, v), len = vf(s, v, V_EDGE_LEN);
    const Tally *t = &s->tally[vf(s, v, V_DEPTH)];
    size_t den = sum(t->once, t->twice << 1, "a depth's tallies"), disc = t->once, total = 0, shift = 0;
    if (!disc) den = 1, disc = 1; /* no edge of the depth holds one count: one count is held back, not nothing (where places hear
                                   * the same text every count comes in pairs, and nothing was left for what was never seen) */
    total = product(n, den, "a junction's total") - product(disc, len, "a junction's total"); /* every edge holds a count: its counts'
                                                                                                * less a discount an edge */
    if (!total) return false;
    size_t all = product(n, den, "a junction's counts");
    while ((all >> shift) >> (SPAN_PLACES >> 1)) shift++;
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1), first = product(K, total >> shift, "a tube's first") / (all >> shift);
    size_t hc = sum(tb->carried, first, "a tube"), ht = sum(sum(tb->carried, tb->missed, "a tube"), K, "a tube"), hs = 0;
    while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
    *d = (Deal){.held = product(wave, hc >> hs, "a tube's hold") / (ht >> hs), .den = den, .disc = disc, .total = total};
    while ((total >> d->shift) >> (SPAN_PLACES >> 1)) d->shift++;
    return true;
}

static bool deal_of(Simplex *s, size_t v, size_t wave, Deal *d) {
    return deal_at(s,v,wave,d,tube_at(s,v));
}

/* What a junction has dealt by the time its successors' discounted counts have run to `run`: the floor of its running share. */
static size_t dealt(const Deal *d, size_t run) {
    return product(d->held, run >> d->shift, "a share") / (d->total >> d->shift);
}

static size_t owed(const Deal *d, size_t c) { return product(c, d->den, "an edge's conductance") - d->disc; }

/* The ground's discounted counts before its j-th edge (its edges in port order, each holding a count). */
static size_t ground_run(const Simplex *s, const Deal *d, size_t j) {
    return product(d->den, ground_before(s, j), "the ground's run") - product(d->disc, j, "the ground's run");
}

/* The ground's share of port p, off its running sums. */
static size_t ground_share(const Simplex *s, const Deal *d, size_t p) {
    if (p >= vf(s, s->ground, V_EDGE_LEN)) return 0;
    size_t lo = ground_run(s, d, p);
    return dealt(d, lo + owed(d, e_count(s, vf(s, s->ground, V_EDGES) + p))) - dealt(d, lo);
}

static bool ground_in_order(const Simplex *s) { return !s->ground_unordered; }

static inline size_t distribute(Simplex *s, size_t v, Deal d, size_t only, FaceVisit visit, void *ctx) {
    if (only != NONE && v == s->ground && ground_in_order(s)) return ground_share(s, &d, only);
    size_t run = 0, done = 0;
    for (size_t e = vf(s, v, V_EDGES), end = e + vf(s, v, V_EDGE_LEN); e < end; e++) {
        size_t c = e_eff_count(s, v, e), p = e_port(s, e);
        if (!c) continue;
        run = sum(run, owed(&d, c), "a junction's run");
        size_t upto = dealt(&d, run);
        if (visit) {
            if (upto != done) visit(ctx,v,s->port_sym[p],upto-done);
        } else if (only == NONE) s->flow[p] = sum(s->flow[p], upto - done, "a port's flow");
        else if (p == only) return upto - done;
        done = upto;
    }
    return only == NONE ? done : 0;
}

static size_t junction(Simplex *s, size_t v, size_t wave, size_t only) {
    Deal d;
    return deal_of(s,v,wave,&d) ? distribute(s,v,d,only,NULL,NULL) : 0;
}

/* ---- stretches ---------------------------------------------------------------------------------------------------------- */

/* The ports a stretch holds: a tree in port order, balanced by height, each node with its subtree's counts and ports. */
static size_t held_height(const Stretch *st, size_t x) { return x == NONE ? 0 : st->node[x].height; }
static size_t held_counts(const Stretch *st, size_t x) { return x == NONE ? 0 : st->node[x].counts; }
static size_t held_ports(const Stretch *st, size_t x) { return x == NONE ? 0 : st->node[x].ports; }

static void held_pull(Stretch *st, size_t x) {
    Held *a = &st->node[x];
    size_t l = held_height(st, a->left), r = held_height(st, a->right);
    a->height = (l > r ? l : r) + 1;
    a->counts = held_counts(st, a->left) + held_counts(st, a->right) + a->count;
    a->ports = held_ports(st, a->left) + held_ports(st, a->right) + 1;
}

static size_t held_turn(Stretch *st, size_t x, bool right) { /* x's child on the other side raised in its place */
    Held *a = &st->node[x];
    size_t y = right ? a->left : a->right;
    if (right) a->left = st->node[y].right, st->node[y].right = x;
    else a->right = st->node[y].left, st->node[y].left = x;
    held_pull(st, x), held_pull(st, y);
    return y;
}

static size_t held_balance(Stretch *st, size_t x) {
    held_pull(st, x);
    Held *a = &st->node[x];
    size_t l = held_height(st, a->left), r = held_height(st, a->right);
    if (l > r + 1) {
        const Held *b = &st->node[a->left];
        if (held_height(st, b->right) > held_height(st, b->left)) a->left = held_turn(st, a->left, false);
        return held_turn(st, x, true);
    }
    if (r > l + 1) {
        const Held *b = &st->node[a->right];
        if (held_height(st, b->left) > held_height(st, b->right)) a->right = held_turn(st, a->right, true);
        return held_turn(st, x, false);
    }
    return x;
}

static size_t held_least(Stretch *st, size_t x, size_t *least) { /* x's subtree without its least node, which goes to *least */
    if (st->node[x].left == NONE) {
        *least = x;
        return st->node[x].right;
    }
    size_t l = held_least(st, st->node[x].left, least);
    st->node[x].left = l;
    return held_balance(st, x);
}

static size_t held_add(Stretch *st, size_t x, size_t p, bool in, size_t *c) { /* one count of p more or less; *c, p's count after */
    if (x == NONE) {
        if (!in) refuse("a stretch letting go of a port it does not hold");
        if (st->spare != NONE) x = st->spare, st->spare = st->node[x].left;
        else st->node = room_for(st->node, &st->node_cap, st->n_node + 1, sizeof *st->node), x = st->n_node++;
        st->node[x] = (Held){p, 1, NONE, NONE, 1, 1, 1};
        *c = 1;
        return x;
    }
    size_t q = st->node[x].port;
    if (p != q) {
        size_t k = held_add(st, p < q ? st->node[x].left : st->node[x].right, p, in, c);
        if (p < q) st->node[x].left = k;
        else st->node[x].right = k;
        return held_balance(st, x);
    }
    Held *a = &st->node[x];
    *c = a->count = in ? a->count + 1 : a->count - 1;
    if (a->count) return held_balance(st, x);
    size_t l = a->left, r = a->right, m;
    a->left = st->spare, st->spare = x; /* given back */
    if (l == NONE || r == NONE) return l == NONE ? r : l;
    r = held_least(st, r, &m);
    st->node[m].left = l, st->node[m].right = r;
    return held_balance(st, m);
}

static size_t held_count(const Stretch *st, size_t p) {
    for (size_t x = st->root; x != NONE;) {
        const Held *a = &st->node[x];
        if (p == a->port) return a->count;
        x = p < a->port ? a->left : a->right;
    }
    return 0;
}

static void held_before(const Stretch *st, size_t p, size_t *counts, size_t *ports) { /* the counts and ports it holds below p */
    *counts = *ports = 0;
    for (size_t x = st->root; x != NONE;) {
        const Held *a = &st->node[x];
        if (p <= a->port) x = a->left;
        else *counts += held_counts(st, a->left) + a->count, *ports += held_ports(st, a->left) + 1, x = a->right;
    }
}

static void stretch_count(Stretch *st, size_t p, bool in) { /* port p entering the stretch, or leaving it */
    size_t c = held_count(st, p), after;
    if (c == 1) st->once--;
    else if (c == 1 + 1) st->twice--;
    st->root = held_add(st, st->root, p, in, &after);
    if (after == 1) st->once++;
    else if (after == 1 + 1) st->twice++;
    if (in ? after == 1 : !after) st->types = in ? st->types + 1 : st->types - 1;
}

static void meet_tubes(Simplex *s) { /* the wave in the medium holds a lent junction and a stretch for each tube there is */
    if (s->n_lent < s->n_lent_tubes) {
        s->lent = room_for(s->lent, &s->lent_cap, s->n_lent_tubes, sizeof *s->lent);
        memset(s->lent + s->n_lent, 0, (s->n_lent_tubes - s->n_lent) * sizeof *s->lent);
        s->n_lent = s->n_lent_tubes;
    }
    s->stretch = room_for(s->stretch, &s->stretch_cap, s->n_stretch_tubes + 1, sizeof *s->stretch);
    for (; s->n_stretch < s->n_stretch_tubes; s->n_stretch++) {
        size_t span = s->stretch_spans[s->n_stretch];
        s->stretch[s->n_stretch] = (Stretch){.span = span, .root = NONE, .spare = NONE};
    }
}

static void stretch_laid(Simplex *s, size_t k);

void simplex_stretch(Simplex *s, size_t span) {
    if (!span) return;
    s->flow_valid = false;
    s->stretch_spans = room_for(s->stretch_spans, &s->stretch_spans_cap, s->n_stretch_tubes + 1, sizeof *s->stretch_spans);
    s->stretch_tubes = room_for(s->stretch_tubes, &s->stretch_tubes_cap, s->n_stretch_tubes + 1, sizeof *s->stretch_tubes);
    s->stretch_spans[s->n_stretch_tubes] = span, s->stretch_tubes[s->n_stretch_tubes++] = (Tube){0, 0};
    if (s->laid.card) stretch_laid(s, s->n_stretch_tubes - 1);
    else meet_tubes(s);
}

void simplex_enter(Simplex *s, size_t k) {
    if (k == s->here) return;
    s->flow_valid = false;
    if (s->laid.card) { /* the waves are on the card: only what is lent next goes to the place */
        s->here = k;
        return;
    }
    size_t top = sum(k > s->here ? k : s->here, 1, "a place");
    if (top > s->n_waves) {
        s->waves = room_for(s->waves, &s->waves_cap, top, sizeof *s->waves);
        memset(s->waves + s->n_waves, 0, (top - s->n_waves) * sizeof *s->waves);
        s->n_waves = top;
    }
    Place *o = &s->waves[s->here], *w = &s->waves[k];
    if (s->v_wave) o->act_wave = room_for(o->act_wave, &o->act_wave_cap, s->act_len + 1, sizeof *o->act_wave);
    for (size_t i = 0; i < s->act_len; i++) {
        bf_unset(&s->act_v, s->act_list[i]);
        if (s->v_wave) o->act_wave[i] = s->v_wave[s->act_list[i]], s->v_wave[s->act_list[i]] = 0;
    }
    for (size_t i = 0; i < s->prev_len; i++) bf_unset(&s->prev_act_v, s->prev_list[i]);
    o->act = s->act_list, o->act_len = s->act_len, o->act_cap = s->act_cap;
    o->prev = s->prev_list, o->prev_len = s->prev_len, o->prev_cap = s->prev_cap;
    o->lent = s->lent, o->n_lent = s->n_lent, o->lent_cap = s->lent_cap;
    o->stretch = s->stretch, o->n_stretch = s->n_stretch, o->stretch_cap = s->stretch_cap;
    o->told = s->told, o->n_told = s->n_told, o->told_cap = s->told_cap;
    s->act_list = w->act, s->act_len = w->act_len, s->act_cap = w->act_cap;
    s->prev_list = w->prev, s->prev_len = w->prev_len, s->prev_cap = w->prev_cap;
    s->lent = w->lent, s->n_lent = w->n_lent, s->lent_cap = w->lent_cap;
    s->stretch = w->stretch, s->n_stretch = w->n_stretch, s->stretch_cap = w->stretch_cap;
    s->told = w->told, s->n_told = w->n_told, s->told_cap = w->told_cap;
    bf_grow(&s->prev_act_v, s->n_v), bf_grow(&s->act_v, s->n_v);
    for (size_t i = 0; i < s->act_len; i++) {
        bf_set(&s->act_v, s->act_list[i]);
        if (s->v_wave) s->v_wave[s->act_list[i]] = w->act_wave[i];
    }
    w->act = w->prev = NULL, w->act_len = w->act_cap = w->prev_len = w->prev_cap = 0;
    w->lent = NULL, w->n_lent = w->lent_cap = 0, w->stretch = NULL, w->n_stretch = w->stretch_cap = 0;
    w->told = NULL, w->n_told = w->told_cap = 0;
    s->here = k;
    for (size_t i = 0; i < s->prev_len; i++) bf_set(&s->prev_act_v, s->prev_list[i]);
    meet_tubes(s);
}

static void stretches_push(Simplex *s, size_t y) { /* the port that moved the medium on, into each stretch */
    s->flow_valid = false;
    for (size_t k = 0; k < s->n_stretch; k++) {
        Stretch *st = &s->stretch[k];
        if (st->n == st->span) {
            stretch_count(st, st->ring[st->at], false);
            st->ring[st->at] = y;
            st->at = st->at + 1 == st->span ? 0 : st->at + 1;
        } else st->ring = room_for(st->ring, &st->ring_cap, st->n + 1, sizeof *st->ring), st->ring[st->n++] = y;
        stretch_count(st, y, true);
    }
}

static void stretches_empty(Stretch *t, size_t n) {
    for (size_t k = 0; k < n; k++) {
        Stretch *st = t+k;
        for (size_t i = 0; i < st->n; i++) stretch_count(st, st->ring[i], false);
        st->n = 0, st->at = 0;
    }
}

static void stretches_clear(Simplex *s) { stretches_empty(s->stretch,s->n_stretch); }

/* Clear parked waves in place. Entering each of them would allocate
 * every absent lending at every place simply to discard its contents. */
static void retire_laid(Simplex *s, const size_t *places, size_t n);

void simplex_partition(Simplex *s) {
    if (s->laid.card) {
        Laid *L = &s->laid;
        L->n_lend = L->n_lend_w = L->n_lend_w_out = L->n_tell_h = L->n_rows = 0;
        if (L->places) {
            size_t *all = nought(L->places, sizeof *all);
            for (size_t k = 0; k < L->places; k++) all[k] = k;
            retire_laid(s, all, L->places);
            free(all);
        }
        s->flow_valid = false;
        return;
    }
    simplex_restore(s), simplex_reset_wave(s);
    for (size_t k = 0; k < s->n_waves; k++) {
        Place *p = s->waves+k;
        p->act_len = p->prev_len = 0;
        stretches_empty(p->stretch,p->n_stretch);
    }
}

void simplex_retire_places(Simplex *s, const size_t *places, size_t n) {
    if (!n) return;
    if (s->laid.card) {
        retire_laid(s, places, n);
        return;
    }
    simplex_restore(s);
    for (size_t i = 0; i < n; i++) {
        size_t pl = places[i];
        if (pl == s->here) {
            simplex_reset_wave(s);
        } else if (pl < s->n_waves) {
            Place *p = s->waves + pl;
            p->act_len = p->prev_len = 0;
            stretches_empty(p->stretch, p->n_stretch);
        }
    }
}

/* A stretch met by a wave, as a junction is (deal_of): its successors' discounted counts and what its tube holds. */
static void stretch_deal(Simplex *s, Stretch *st, size_t wave) {
    st->in = wave, st->y = 0, st->held = 0;
    if (!st->n || !wave) return;
    size_t n = st->n, types = st->types;
    const Tube *tb = &s->stretch_tubes[st - s->stretch];
    size_t den = sum(st->once, st->twice << 1, "a stretch's tallies"), disc = st->once;
    if (!disc) den = 1, disc = 1; /* no edge of the depth holds one count: one count is held back, not nothing (where places hear
                                   * the same text every count comes in pairs, and nothing was left for what was never seen) */
    size_t total = product(n, den, "a stretch's total") - product(disc, types, "a stretch's total"), shift = 0;
    if (!total) return;
    size_t all = product(n, den, "a stretch's counts");
    while ((all >> shift) >> (SPAN_PLACES >> 1)) shift++;
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1), first = product(K, total >> shift, "a tube's first") / (all >> shift);
    size_t hc = sum(tb->carried, first, "a tube"), ht = sum(sum(tb->carried, tb->missed, "a tube"), K, "a tube"), hs = 0;
    while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
    st->held = product(wave, hc >> hs, "a tube's hold") / (ht >> hs), st->den = den, st->disc = disc, st->total = total, st->shift = 0;
    while ((total >> st->shift) >> (SPAN_PLACES >> 1)) st->shift++;
}

static Deal stretch_as_deal(const Stretch *st) { return (Deal){st->held, st->den, st->disc, st->total, st->shift}; }

/* A stretch's discounted counts before port p, and its share of p. */
static size_t stretch_run(const Stretch *st, size_t p) {
    size_t counts, ports;
    held_before(st, p, &counts, &ports);
    return product(st->den, counts, "a stretch's run") - product(st->disc, ports, "a stretch's run");
}

static size_t stretch_share(const Stretch *st, size_t p) {
    if (!st->held) return 0;
    size_t c = held_count(st, p);
    if (!c) return 0;
    Deal d = stretch_as_deal(st);
    size_t lo = stretch_run(st, p);
    return dealt(&d, lo + owed(&d, c)) - dealt(&d, lo);
}

/* The stretches met in turn: what each holds leaves the wave; with y a port, where its arc starts is added to *lo. */
static void stretches_meet(Simplex *s, size_t *wave, size_t y, size_t *lo) {
    for (size_t k = 0; k < s->n_stretch; k++) {
        Stretch *st = &s->stretch[k];
        stretch_deal(s, st, *wave);
        if (!st->held) continue;
        *wave -= st->held;
        if (y == NONE) continue;
        Deal d = stretch_as_deal(st);
        *lo = sum(*lo, dealt(&d, stretch_run(st, y)), "an arc's start");
        st->y = stretch_share(st, y);
    }
}

static void held_flow(Simplex *s, const Stretch *st, size_t x, const Deal *d, size_t *run, size_t *done) { /* in port order */
    if (x == NONE) return;
    const Held *a = &st->node[x];
    held_flow(s, st, a->left, d, run, done);
    size_t upto = dealt(d, *run = sum(*run, owed(d, a->count), "a stretch's run"));
    s->flow[a->port] = sum(s->flow[a->port], upto - *done, "a port's flow");
    *done = upto;
    held_flow(s, st, a->right, d, run, done);
}

static void stretches_flow(Simplex *s) { /* every port's share from the stretches, into the flow */
    for (size_t k = 0; k < s->n_stretch; k++) {
        Stretch *st = &s->stretch[k];
        if (!st->held) continue;
        Deal d = stretch_as_deal(st);
        size_t run = 0, done = 0;
        held_flow(s, st, st->root, &d, &run, &done);
    }
}

static void held_spread(const Stretch *st, size_t x, size_t *count, bool on) { /* each port's count laid out, or nought again */
    if (x == NONE) return;
    held_spread(st, st->node[x].left, count, on), count[st->node[x].port] = on ? st->node[x].count : 0;
    held_spread(st, st->node[x].right, count, on);
}

static size_t stretches_give(const Simplex *s, size_t p) { /* the stretches' share of port p */
    size_t f = 0;
    for (size_t k = 0; k < s->n_stretch; k++) f = sum(f, stretch_share(&s->stretch[k], p), "a port's flow");
    return f;
}

/* The stretches' tubes credited with what they gave the world's symbol, as the junctions' are; returns the returning flow so far. */
static void change(Simplex *s, size_t x) { /* one more of a moment's changes */
    s->changes = room_for(s->changes, &s->changes_cap, s->n_changes + 1, sizeof *s->changes);
    s->changes[s->n_changes++] = x;
}

enum { CLASS_TUBE, LENT_TUBE, STRETCH_TUBE, CREDIT = 1 + 1 + 1 + 1 + 1 }; /* a credit: whose tube, where, what it carried, missed */

static size_t credit(Simplex *s, size_t kind, size_t a, size_t b, size_t gave, size_t fy, size_t before) {
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    change(s, kind), change(s, a), change(s, b);
    change(s, product(gave, K, "a tube's credit") / fy), change(s, product(fy - before - gave, K, "a tube's debit") / fy);
    return sum(before, gave, "the returning flow");
}

static size_t stretches_credit(Simplex *s, size_t fy, size_t before, size_t *n) {
    for (size_t k = 0; k < s->n_stretch; k++)
        if (s->stretch[k].held) before = credit(s, STRETCH_TUBE, k, 0, s->stretch[k].y, fy, before), ++*n;
    return before;
}

static size_t stretch_place(const Simplex *s) { return s->chain_len - 1; } /* they meet the wave just before the ground */

/* ---- what the level above lends ----------------------------------------------------------------------------------------- */

static void lent_tubes_laid(Simplex *s, size_t n);
static size_t *lend_laid(Simplex *s, size_t j, const size_t *port, const size_t *mass, size_t n);

/* Masses on ports, a port once with its masses summed, in the ports' order, into out_p and out_m; returns how many. Each mass is
 * added at its port in the medium's room and the port marked, a binary place a port; the marks are read off in order, and the
 * room is left nought. No pair is sorted: what is touched is read where it lies. */
static size_t by_port(Simplex *s, const size_t *port, const size_t *mass, size_t n, size_t *out_p, size_t *out_m) {
    size_t np = s->n_ports + 1, words = np / SPAN_PLACES + 1, m = 0;
    s->by_mass = nought_for(s->by_mass, &s->by_mass_cap, np, sizeof *s->by_mass);
    s->by_mark = nought_for(s->by_mark, &s->by_mark_cap, words, sizeof *s->by_mark);
    for (size_t i = 0; i < n; i++)
        if (mass[i]) {
            s->by_mark[port[i] / SPAN_PLACES] |= (span)1 << (port[i] % SPAN_PLACES);
            s->by_mass[port[i]] = sum(s->by_mass[port[i]], mass[i], "a port's mass");
        }
    for (size_t w = 0; w < words; w++)
        for (; s->by_mark[w]; s->by_mark[w] &= s->by_mark[w] - 1) {
            size_t p = w * SPAN_PLACES + stdc_trailing_zeros(s->by_mark[w]);
            out_p[m] = p, out_m[m++] = s->by_mass[p], s->by_mass[p] = 0;
        }
    return m;
}

void simplex_lend(Simplex *s, size_t j, const size_t *port, const size_t *mass, size_t n) {
    if (j >= s->n_lent_tubes) {
        if (s->laid.card) lent_tubes_laid(s, j + 1);
        else {
            s->lent_tubes = room_for(s->lent_tubes, &s->lent_tubes_cap, j + 1, sizeof *s->lent_tubes);
            memset(s->lent_tubes + s->n_lent_tubes, 0, (j + 1 - s->n_lent_tubes) * sizeof *s->lent_tubes);
            s->n_lent_tubes = j + 1;
        }
    }
    if (s->laid.card) {
        (void)lend_laid(s, j, port, mass, n);
        return;
    }
    s->flow_valid = false;
    meet_tubes(s);
    Lent *l = &s->lent[j];
    l->whole = l->claims = l->priced = false;
    size_t c = l->cap, c2 = l->cap;
    l->port = room_for(l->port, &c, n + 1, sizeof *l->port);
    l->mass = room_for(l->mass, &c2, n + 1, sizeof *l->mass);
    l->before = room_for(l->before, &l->cap, n + 1, sizeof *l->before);
    l->total = 0, l->len = by_port(s, port, mass, n, l->port, l->mass); /* in the ports' order, as every junction deals them */
    for (size_t i = 0; i < l->len; i++) l->before[i] = l->total, l->total = sum(l->total, l->mass[i], "a lent mass");
    l->before[l->len] = l->total;
}

void simplex_lend_share(Simplex *s, size_t j, const size_t *port, const size_t *mass, size_t n) {
    if (!s->laid.card) {
        simplex_lend(s, j, port, mass, n), s->lent[j].claims = true, s->flow_valid = false;
        return;
    }
    simplex_lend(s, j, NULL, NULL, 0); /* its tube, laid */
    size_t *r = lend_laid(s, j, port, mass, n);
    if (r) r[JIN_LEN_FL] |= (size_t)1 << (SPAN_PLACES >> 1);
}

void simplex_lend_escape(Simplex *s, size_t j, const size_t *port, const size_t *mass, size_t n) {
    if (!s->laid.card) {
        simplex_lend_share(s, j, port, mass, n), s->lent[j].escape = true;
        return;
    }
    simplex_lend(s, j, NULL, NULL, 0); /* its tube, laid */
    size_t *r = lend_laid(s, j, port, mass, n);
    if (r) r[JIN_LEN_FL] |= ((size_t)1 << (SPAN_PLACES >> 1)) | ((size_t)1 << ((SPAN_PLACES >> 1) + 1));
}

void simplex_hold_share(Simplex *s, size_t j) {
    if (s->laid.card || j >= s->n_lent || j >= SIMPLEX_TOLD || !s->lent[j].claims ||
        s->lent[j].whole || s->lent[j].escape || s->lent[j].total > (size_t)1 << (SPAN_PLACES >> 1 >> 1))
        refuse("an invalid priced share");
    s->lent[j].priced = true, s->flow_valid = false;
}

void simplex_hold_whole(Simplex *s, size_t j) {
    s->lent[j].priced = false, s->lent[j].whole = true, s->lent[j].least = 0, s->flow_valid = false;
}

static size_t lent_find(const Lent *l, size_t p) { /* the first of its ports not below p */
    size_t lo = 0, hi = l->len;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (l->port[mid] < p) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static size_t lent_class(const Lent *l) { return places_of(l->total) < SPAN_PLACES ? places_of(l->total) : SPAN_PLACES; }

static size_t lent_part(const Lent *l, size_t i) { /* its share of its i-th port */
    Deal d = {l->held, 1, 0, l->total, l->shift};
    return dealt(&d, l->before[i] + l->mass[i]) - dealt(&d, l->before[i]);
}

static size_t lent_share(const Lent *l, size_t p) { size_t i = l->held ? lent_find(l, p) : l->len; return i == l->len || l->port[i] != p ? 0 : lent_part(l, i); }

size_t simplex_lent_gives(const Simplex *s, size_t j, size_t p) { return j < s->n_lent ? lent_share(&s->lent[j], p) : 0; }

static size_t lents_give(const Simplex *s, size_t p) {
    size_t f = 0;
    for (size_t j = 0; j < s->n_lent; j++) f = sum(f, lent_share(&s->lent[j], p), "a port's flow");
    return f;
}

/* The lent junctions the wave meets: those told (simplex_tell) come first, the last told first; then priced shares
 * (already priced against the full lower flow including L1 lendings); then unpriced L1 lendings. */

/* Each lent junction takes of the wave what its tube holds, before the contexts; with y, its part of y's arc's start and its share
 * of y. */
static void lent_meets(Simplex *s, size_t j, size_t *wave, size_t y, size_t *lo);

static void lents_meet(Simplex *s, size_t *wave, size_t y, size_t *lo) {
    for (size_t j = 0; j < s->n_lent; j++) s->lent[j].held = 0, s->lent[j].y = 0; /* one not met this moment holds nothing */
    size_t lim = s->n_lent < SIMPLEX_TOLD ? s->n_lent : SIMPLEX_TOLD;
    for (size_t k = 0; k < s->n_told; k++) {
        size_t j = s->told[s->n_told - 1 - k];
        if (!s->lent[j].escape) lent_meets(s, j, wave, y, lo);
    }
    for (size_t j = 0; j < lim; j++)
        if (s->lent[j].priced && !s->lent[j].escape) lent_meets(s, j, wave, y, lo);
    for (size_t j = 0; j < lim; j++)
        if (!s->lent[j].priced && !s->lent[j].escape) lent_meets(s, j, wave, y, lo);
}

static void escapes_meet(Simplex *s, size_t *wave, size_t y, size_t *lo) { /* those lent at the escape, after the contexts */
    for (size_t j = 0; j < s->n_lent; j++)
        if (s->lent[j].escape) lent_meets(s, j, wave, y, lo);
}

static void lent_meets(Simplex *s, size_t j, size_t *wave, size_t y, size_t *lo) {
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    {
        Lent *l = &s->lent[j];
        if (!l->total || !*wave) return;
        const Tube *tb = &s->lent_tubes[j][lent_class(l)];
        size_t t = l->total, all = sum(t, l->len, "a lent mass"), sh = 0, as = 0;
        while ((t >> sh) >> (SPAN_PLACES >> 1)) sh++;
        while ((all >> as) >> (SPAN_PLACES >> 1)) as++;
        size_t first = product(K, t >> as, "a tube's first") / (all >> as); /* its masses over them and the ports it names: a vertex's
                                                                             * share before its tube has learned, as Witten and Bell */
        if (l->claims) first = t < K ? t : K; /* a share: before its tube has learned, it holds what its masses claim */
        size_t hc = sum(tb->carried, first, "a tube"), ht = sum(sum(tb->carried, tb->missed, "a tube"), K, "a tube"), hs = 0;
        while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
        l->held = product(*wave, hc >> hs, "a tube's hold") / (ht >> hs), l->shift = sh;
        if (l->priced) l->held = product(*wave,t,"a priced share") / K;
        else if (l->whole) { /* told whole: what the tilt moves over all, B / (the least tilt + B) */
            size_t all = sum(product(l->least, K, "a told hold"), t, "a told hold"), ws = 0;
            while ((all >> ws) >> (SPAN_PLACES >> 1)) ws++;
            l->held = product(*wave, t >> ws, "a told hold") / (all >> ws);
        }
        *wave -= l->held;
        if (y == NONE) return;
        Deal d = {l->held, 1, 0, t, sh};
        *lo = sum(*lo, dealt(&d, l->before[lent_find(l, y)]), "an arc's start");
        l->y = lent_share(l, y);
    }
}

static void lents_flow(Simplex *s) {
    for (size_t j = 0; j < s->n_lent; j++)
        for (size_t i = 0; i < s->lent[j].len && s->lent[j].held; i++)
            s->flow[s->lent[j].port[i]] = sum(s->flow[s->lent[j].port[i]], lent_part(&s->lent[j], i), "a port's flow");
}

static size_t lent_share_at(const Lent *l, size_t held, size_t p) { /* its share of port p were it holding `held` */
    size_t i = held ? lent_find(l, p) : l->len, sh = 0;
    if (i == l->len || l->port[i] != p) return 0;
    while ((l->total >> sh) >> (SPAN_PLACES >> 1)) sh++;
    Deal d = {held, 1, 0, l->total, sh};
    return dealt(&d, l->before[i] + l->mass[i]) - dealt(&d, l->before[i]);
}

/* The lent junctions' tubes credited for port y. A junction told after another was told the flow with the other's in it, so of
 * what it gives the symbol the other's share of that flow is the other's too: each told junction is credited with what it gave
 * and with its part of what those told after it gave, against the symbol's whole flow. */
static size_t lents_credit(Simplex *s, size_t y, size_t fy, size_t before, size_t *n) {
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1), nt = s->n_told, *gave = nought(nt ? nt : 1, sizeof *gave);
    for (size_t x = nt; x-- > 0;) {
        const Lent *l = &s->lent[s->told[x]];
        gave[x] = l->held ? l->y : 0;
        for (size_t z = x + 1; z < nt; z++) {
            const Lent *o = &s->lent[s->told[z]];
            size_t i = lent_find(o, y), was = i < o->len && o->port[i] == y ? o->flowed[i] >> 1 : 0;
            if (was) gave[x] = sum(gave[x], product(gave[z], lent_share_at(l, o->then[x], y) >> 1, "a told share") / was, "a told share");
        }
        if (gave[x] > fy) gave[x] = fy;
    }
    for (size_t x = nt; x-- > 0;) {
        const Lent *l = &s->lent[s->told[x]];
        if (!l->held && !gave[x]) continue;
        size_t qk = s->wave ? product(l->held, K, "a tube's exposure") / s->wave : 0;
        size_t pk = product(gave[x], K, "a tube's credit") / fy, wk = qk > pk ? qk : pk;
        change(s, LENT_TUBE), change(s, s->told[x]), change(s, lent_class(l));
        change(s, product(wk, gave[x], "a tube's credit") / fy), change(s, product(wk, fy - gave[x], "a tube's debit") / fy);
        before = sum(before, l->held ? l->y : 0, "the returning flow"), ++*n;
    }
    free(gave);
    for (size_t j = 0; j < s->n_lent && j < SIMPLEX_TOLD; j++) {
        const Lent *l = &s->lent[j];
        if (!l->held || l->escape || !l->priced) continue;
        /* The returning amount has still passed through this share.
         * Its own receiver already charges the realised observation. */
        before = sum(before, l->y, "the priced return");
    }
    for (size_t j = 0; j < s->n_lent && j < SIMPLEX_TOLD; j++) {
        const Lent *l = &s->lent[j];
        if (!l->held || l->escape || l->priced) continue;
        before = credit(s, LENT_TUBE, j, lent_class(l), l->y, fy, before), ++*n;
    }
    return before;
}

static size_t escapes_credit(Simplex *s, size_t fy, size_t before, size_t *n) { /* those lent at the escape, where they were met */
    for (size_t j = 0; j < s->n_lent; j++)
        if (s->lent[j].held && s->lent[j].escape) before = credit(s, LENT_TUBE, j, lent_class(&s->lent[j]), s->lent[j].y, fy, before), ++*n;
    return before;
}

/* Either the whole wave, or a few of its ports. For a sparse read, gather
 * only the non-ground junctions. A ground in port order already has its
 * prefix sums. No floor moves across a port boundary in the sparse case. */
static void flow_at(Simplex *s, const size_t *ports, size_t n, size_t *out) {
    size_t np = s->n_ports;
    make_chain(s);
    if (!np) {
        for (size_t i = 0; i < n; i++) out[i] = 0;
        return;
    }
    bool sparse = ports && ground_in_order(s), ground_deals = false;
    Deal g = {0};
    if (sparse) {
        for (size_t i = 0; i < n; i++) if (ports[i] < np) s->flow[ports[i]] = 0;
        for (size_t i = 0; i + 1 < s->chain_len; i++)
            for (size_t e = vf(s, s->chain[i], V_EDGES), end = e + vf(s, s->chain[i], V_EDGE_LEN); e < end; e++)
                s->flow[e_port(s, e)] = 0;
    } else memset(s->flow, 0, np * sizeof *s->flow);
    size_t wave = s->wave;
    s->chain_in = room_for(s->chain_in, &s->chain_in_cap, s->chain_len, sizeof *s->chain_in);
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        if (!i) lents_meet(s, &wave, NONE, NULL);
        if (i == stretch_place(s)) stretches_meet(s, &wave, NONE, NULL), escapes_meet(s, &wave, NONE, NULL);
        s->chain_in[i] = wave;
        if (!vf(s, v, V_N) || !wave) continue;
        if (sparse && v == s->ground) {
            if ((ground_deals = deal_of(s, v, wave, &g))) wave -= g.held;
        } else wave -= junction(s, v, wave, NONE);
    }
    size_t base = wave / np, rest = wave % np;
    if (sparse) {
        for (size_t i = 0; i < n; i++) {
            size_t p = ports[i];
            if (p >= np) { out[i] = 0; continue; }
            size_t f = s->flow[p] + base + (p < rest ? 1 : 0);
            if (ground_deals) f += ground_share(s, &g, p);
            out[i] = f + stretches_give(s, p) + lents_give(s, p);
        }
        return;
    }
    stretches_flow(s);
    lents_flow(s);
    for (size_t p = 0; p < np; p++) s->flow[p] = sum(s->flow[p], base + (p < rest ? 1 : 0), "a port's flow");
    for (size_t i = 0; i < n; i++) out[i] = ports[i] < np ? s->flow[ports[i]] : 0;
}

void simplex_flow(Simplex *s) {
    if (s->flow_valid) return;
    flow_at(s, NULL, 0, NULL);
    if (s->n_ports) s->flow_valid = true;
}

/* Exact integer Q16 Fisher susceptibility I_t = Var_P(h) and mean entropy mu_t = E_P[h]
 * on the active wave (AdaptiveBandwidthCascade.lean, zero floats, zero literals > 1). */
static size_t q16_lg(size_t n) {
    typedef unsigned _BitInt(SPAN_PLACES << 1) Wide;
    if (!n) return 0;
    size_t p = SPAN_PLACES - 1, k = places_of(n) - 1, q = SPAN_PLACES >> 1 >> 1, frac = 0, norm = n << (p - k);
    for (size_t b = q; b-- > 0;) { Wide sq = ((Wide)norm * norm) >> p; if (sq >> SPAN_PLACES) sq >>= 1, frac |= (size_t)1 << b; norm = (size_t)sq; }
    return (k << q) | frac;
}
size_t simplex_wave_susceptibility(const size_t *dist, size_t np, size_t wave, size_t *mean_q16) {
    typedef unsigned _BitInt(SPAN_PLACES << 1) Wide;
    if (!dist || !np || !wave) { if (mean_q16) *mean_q16 = 0; return 0; }
    size_t lgW = q16_lg(wave), q = SPAN_PLACES >> 1 >> 1;
    Wide sum_fh = 0, sum_var = 0;
    for (size_t p = 0; p < np; p++) if (dist[p]) { size_t h = lgW > q16_lg(dist[p]) ? lgW - q16_lg(dist[p]) : 0; sum_fh += (Wide)dist[p] * h; }
    size_t mu = (size_t)(sum_fh / wave);
    if (mean_q16) *mean_q16 = mu;
    for (size_t p = 0; p < np; p++) if (dist[p]) { size_t h = lgW > q16_lg(dist[p]) ? lgW - q16_lg(dist[p]) : 0, d = h > mu ? h - mu : mu - h; sum_var += (Wide)dist[p] * (size_t)(((Wide)d * d) >> q); }
    return (size_t)(sum_var / wave);
}

size_t simplex_susceptibility(Simplex *s, size_t *mean_q16) {
    if (!s || !s->n_ports) {
        if (mean_q16) *mean_q16 = 0;
        return 0;
    }
    if (!s->laid.card) simplex_flow(s);
    if (!s->flow) {
        if (mean_q16) *mean_q16 = 0;
        return 0;
    }
    return simplex_wave_susceptibility(s->flow, s->n_ports, s->wave, mean_q16);
}

static bool stretch_deal_at(const Simplex *s, size_t k, size_t n, size_t types, size_t once, size_t twice,
                            size_t wave, Deal *d) {
    if (!n || !wave) return false;
    const Tube *tb = &s->stretch_tubes[k];
    size_t den = sum(once, twice << 1, "a stretch's tallies"), disc = once;
    if (!disc) den = 1, disc = 1;
    size_t total = product(n, den, "a stretch's total") - product(disc, types, "a stretch's total"), shift = 0;
    if (!total) return false;
    size_t all = product(n, den, "a stretch's counts");
    while ((all >> shift) >> (SPAN_PLACES >> 1)) shift++;
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1), first = product(K, total >> shift, "a tube's first") / (all >> shift);
    size_t hc = sum(tb->carried, first, "a tube"), ht = sum(sum(tb->carried, tb->missed, "a tube"), K, "a tube"), hs = 0;
    while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
    *d = (Deal){.held = product(wave, hc >> hs, "a tube's hold") / (ht >> hs), .den = den, .disc = disc, .total = total};
    while ((total >> d->shift) >> (SPAN_PLACES >> 1)) d->shift++;
    return d->held != 0;
}

static void held_visit_virtual(const Simplex *s, const Stretch *st, size_t x, const Deal *d,
                               size_t add_p, size_t drop_p, bool *add_done,
                               size_t *run, size_t *done, FaceVisit visit, void *ctx) {
    if (x == NONE) return;
    const Held *a = &st->node[x];
    held_visit_virtual(s, st, a->left, d, add_p, drop_p, add_done, run, done, visit, ctx);
    if (add_p != NONE && !*add_done && add_p < a->port) {
        size_t upto = dealt(d, *run = sum(*run, owed(d, 1), "a stretch's run"));
        if (upto != *done) visit(ctx, NONE, s->port_sym[add_p], upto - *done);
        *done = upto, *add_done = true;
    }
    size_t c = a->count;
    if (a->port == add_p) c++, *add_done = true;
    if (a->port == drop_p) c--;
    if (c) {
        size_t upto = dealt(d, *run = sum(*run, owed(d, c), "a stretch's run"));
        if (upto != *done) visit(ctx, NONE, s->port_sym[a->port], upto - *done);
        *done = upto;
    }
    held_visit_virtual(s, st, a->right, d, add_p, drop_p, add_done, run, done, visit, ctx);
}

size_t simplex_visit_after(const Simplex *s, size_t pending_sym, bool depth1, bool stretches,
                           FaceVisit visit, void *ctx) {
    if (!visit || s->laid.card) refuse("a host face reading");
    if (!s->n_ports) return 0;
    size_t pending_p = pending_sym != NONE && pending_sym < s->port_of_len ? s->port_of[pending_sym] : NONE;
    Simplex view = *s;
    size_t *v_act = NULL;
    if (pending_sym != NONE) {
        size_t v_len = 0;
        if (pending_p != NONE) {
            v_act = nought(s->act_len + 1 + 1, sizeof *v_act);
            size_t pv = s->port_v[pending_p];
            v_act[v_len++] = pv;
            for (size_t i = 0; i < s->act_len; i++) {
                size_t t = child_of(s, s->act_list[i], pv);
                if (t != NONE) v_act[v_len++] = t;
            }
        }
        view.act_list = v_act, view.act_len = v_len;
    }
    view.chain = NULL, view.chain_cap = 0;
    make_chain(&view);
    size_t wave = s->wave;
    if (pending_sym == NONE && s->n_lent) {
        view.lent = nought(s->n_lent, sizeof *s->lent);
        memcpy(view.lent, s->lent, s->n_lent * sizeof *s->lent);
        lents_meet(&view, &wave, NONE, NULL);
        free(view.lent);
    }
    size_t entry = wave;
    for (size_t i = 0; i + 1 < view.chain_len && wave; i++) {
        size_t v = view.chain[i];
        if (!depth1 && vf(s, v, V_DEPTH) <= 1) break;
        if (!vf(s, v, V_N)) continue;
        size_t w, t;
        tube_key(s, v, &w, &t);
        const Tube *tb = w < s->tube_len && t < s->tube[w].len ? s->tube[w].at + t : &(Tube){0};
        Deal d;
        if (deal_at(s, v, wave, &d, tb)) wave -= distribute(&view, v, d, NONE, visit, ctx);
    }
    if (stretches && wave) {
        for (size_t k = 0; k < s->n_stretch && wave; k++) {
            const Stretch *st = &s->stretch[k];
            size_t n = st->n, types = st->types, once = st->once, twice = st->twice;
            size_t add_p = pending_p;
            size_t drop_p = add_p != NONE && st->n == st->span ? st->ring[st->at] : NONE;
            if (add_p == drop_p) add_p = drop_p = NONE;
            if (drop_p != NONE) {
                size_t c = held_count(st, drop_p);
                if (c) {
                    if (c == 1) once--, types--;
                    else if (c == 1 + 1) twice--, once++;
                    else if (c == 1 + 1 + 1) twice++;
                    n--;
                }
            }
            if (add_p != NONE) {
                size_t c = held_count(st, add_p);
                if (!c) types++, once++;
                else if (c == 1) once--, twice++;
                else if (c == 1 + 1) twice--;
                n++;
            }
            Deal d;
            if (!stretch_deal_at(s, k, n, types, once, twice, wave, &d)) continue;
            size_t run = 0, done = 0;
            bool add_done = add_p == NONE;
            held_visit_virtual(s, st, st->root, &d, add_p, drop_p, &add_done, &run, &done, visit, ctx);
            if (!add_done) {
                size_t upto = dealt(&d, run = sum(run, owed(&d, 1), "a stretch's run"));
                if (upto != done) visit(ctx, NONE, s->port_sym[add_p], upto - done);
                done = upto;
            }
            wave -= done;
        }
    }
    free(view.chain), free(v_act);
    return entry - wave;
}

size_t simplex_visit_faces(const Simplex *s, FaceVisit visit, void *ctx) {
    return simplex_visit_after(s, NONE, false, false, visit, ctx);
}

void simplex_flow_subset(Simplex *s, const size_t *ports, size_t n, size_t *out) {
    if (!n) return;
    if (s->laid.card) refuse("a sparse read of a medium on the card");
    if (s->flow_valid) {
        size_t np = s->n_ports;
        for (size_t i = 0; i < n; i++) out[i] = ports[i] < np ? s->flow[ports[i]] : 0;
        return;
    }
    size_t *full = s->flow;
    s->subset = room_for(s->subset, &s->subset_cap, s->n_ports + 1, sizeof *s->subset);
    s->flow = s->subset;
    flow_at(s, ports, n, out);
    s->flow = full;
}

/* ---- the one step ------------------------------------------------------------------------------------------------------- */

static bool shallower(const Simplex *s, size_t a, size_t b) {
    size_t da = vf(s, a, V_DEPTH), db = vf(s, b, V_DEPTH);
    if (da != db) return da < db;
    return a < b;
}

/* Division: each symbol heard, the shallowest context of two moments ago not yet followed by the last symbol is extended by it, and
 * the new vertex takes the world's symbol: one face a symbol heard. */
static void divided(const Simplex *s, size_t *u0, size_t *u1) { /* the context to divide and the port it is divided by, or NONE */
    *u0 = *u1 = NONE;
    for (size_t i = 0; i < s->act_len; i++)
        if (simplex_kind(s, s->act_list[i]) == V_PORT) *u1 = s->act_list[i];
    if (*u1 == NONE || !s->prev_len) return;
    for (size_t i = 0; i < s->prev_len; i++) {
        size_t cu = s->prev_list[i];
        if (child_of(s, cu, *u1) != NONE) continue;
        if (*u0 == NONE || shallower(s, cu, *u0)) *u0 = cu;
    }
}

static void divide(Simplex *s, size_t y) {
    s->flow_valid = false;
    size_t u0, u1;
    divided(s, &u0, &u1);
    if (u0 == NONE) return;
    size_t vd = face_dual(s, u0, u1);
    count_up(s, vd, edge_new(s, vd, y));
}

/* The tubes' return: the world's symbol's flow goes back along the junctions it came through. Each junction's class is credited with
 * the part of that flow the junction gave, and debited with the part that reached it and was given further on, in parts of K of the
 * whole: a tube widens with what it carried of the world. */
static void tubes_credit(Simplex *s, size_t y, size_t fy, const size_t *a) { /* a: what each junction gave the world's symbol y; kept, with
                                                                    * their number first, to be met at the moment's end */
    size_t before = 0, at = s->n_changes, n = 0, K = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    change(s, 0);
    for (size_t x = 0; !fy && x < s->n_told; x++) { /* the world's symbol had no flow: debit each telling by its wave exposure */
        const Lent *l = &s->lent[s->told[x]];
        if (l->held) {
            size_t qk = s->wave ? product(l->held, K, "a tube's exposure") / s->wave : 0;
            change(s, LENT_TUBE), change(s, s->told[x]), change(s, lent_class(l)), change(s, 0), change(s, qk), n++;
        }
    }
    for (size_t i = 0; fy && i < s->chain_len; i++) {
        size_t v = s->chain[i], w, t;
        if (!i) before = lents_credit(s, y, fy, before, &n);
        if (i == stretch_place(s)) before = stretches_credit(s, fy, before, &n), before = escapes_credit(s, fy, before, &n);
        if (!vf(s, v, V_N) || !s->chain_in[i]) continue;
        tube_place(s, v, &w, &t);
        before = credit(s, CLASS_TUBE, w, t, a[i], fy, before), n++;
    }
    s->changes[at] = n;
}

static size_t meet_credits(Simplex *s, size_t at) { /* the credits kept from `at`, met; where the next change lies */
    for (size_t n = s->changes[at++]; n; n--, at += CREDIT) {
        const size_t *c = s->changes + at;
        Tube *tb = c[0] == CLASS_TUBE ? &s->tube[c[1]].at[c[1 + 1]] : c[0] == LENT_TUBE ? &s->lent_tubes[c[1]][c[1 + 1]]
                                                                                         : &s->stretch_tubes[c[1]];
        tb->carried = sum(tb->carried, c[CREDIT - 1 - 1], "a tube"), tb->missed = sum(tb->missed, c[CREDIT - 1], "a tube");
    }
    return at;
}

static void tubes_return(Simplex *s, size_t y) {
    s->flow_valid = false;
    s->chain_y = room_for(s->chain_y, &s->chain_y_cap, s->chain_len, sizeof *s->chain_y);
    for (size_t i = 0; i < s->chain_len; i++)
        s->chain_y[i] = vf(s, s->chain[i], V_N) && s->chain_in[i] ? junction(s, s->chain[i], s->chain_in[i], y) : 0;
    for (size_t k = 0; k < s->n_stretch; k++) s->stretch[k].y = stretch_share(&s->stretch[k], y);
    for (size_t j = 0; j < s->n_lent; j++) s->lent[j].y = lent_share(&s->lent[j], y);
    size_t at = s->n_changes;
    tubes_credit(s, y, s->flow[y], s->chain_y);
    (void)meet_credits(s, at);
    s->n_changes = at;
}

/* The return: the world's symbol enters the deepest active vertex; a new edge sends one count to the next shallower, an old one
 * stops it. */
static void counts_return(Simplex *s, size_t y) {
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i], e = edge_find(s, v, y);
        bool fresh = e == NONE;
        if (fresh) e = edge_new(s, v, y);
        count_up(s, v, e);
        if (!fresh) return;
    }
}

/* One hop on: what is active becomes what was, and port y fires the faces. */
static void hop(Simplex *s, size_t y) {
    s->flow_valid = false;
    for (size_t j = 0; j < s->n_lent; j++) s->lent[j].len = 0, s->lent[j].total = 0, s->lent[j].held = 0, s->lent[j].escape = false; /* lent for
                                                                                                                       * one moment */
    s->n_told = 0;
    bf_grow(&s->prev_act_v, s->n_v), bf_grow(&s->act_v, s->n_v);
    for (size_t i = 0; i < s->prev_len; i++) bf_unset(&s->prev_act_v, s->prev_list[i]); /* the field moves by its lists: a moment
                                                                                         * costs what is active, not every vertex */
    s->prev_len = s->act_len;
    s->prev_list = room_for(s->prev_list, &s->prev_cap, s->prev_len + 1, sizeof *s->prev_list);
    if (s->prev_len) memcpy(s->prev_list, s->act_list, s->prev_len * sizeof *s->act_list);
    for (size_t i = 0; i < s->prev_len; i++) {
        if (s->v_wave) s->prev_wave[s->prev_list[i]] = s->v_wave[s->prev_list[i]];
        bf_set(&s->prev_act_v, s->prev_list[i]);
    }
    for (size_t i = 0; i < s->act_len; i++) {
        if (s->v_wave) s->v_wave[s->act_list[i]] = 0;
        bf_unset(&s->act_v, s->act_list[i]);
    }
    s->act_len = 0;
    if (y != NONE) {
        active_push(s, s->port_v[y], s->wave);
        propagate_hop(s);
    }
    if (s->prev_wave)
        for (size_t i = 0; i < s->prev_len; i++) s->prev_wave[s->prev_list[i]] = 0;
}

static void push(Simplex *s, size_t lo, size_t arc); /* the mouth crossed by hearing: the arc [lo, lo + arc) taken in */

static size_t top_port(const Simplex *s, size_t v) { return e_port(s, vf(s, v, V_EDGES) + v_top(s, v)); }

static void heard(Simplex *s, size_t y, size_t best, size_t fy) {
    if (!s->steps) return;
    s->heard++;
    if (best == y) s->hits++;
    s->captured_lo = sum(s->captured_lo, fy, "captured flow");
    if (s->captured_lo >= s->wave) s->captured_hi++, s->captured_lo -= s->wave;
}

/* Hearing in time that does not grow with what she has heard: the world's symbol's flow, where its arc starts, and the flows of
 * what her contexts would say, read off the active junctions' edges, the ground's running sums and the even rest in closed form.
 * The same numbers simplex_flow lays out for every port; after it the flow array holds nothing to read (heard_flow, most_flow). */
/* A place hears port y: the deal read off the medium as the moment began (np ports then), the mouth crossed, and what it changes
 * kept to be met at the moment's end (meet): the tubes' credits, the contexts whose counts return, the context it divides. */
static Heard listen(Simplex *s, size_t y, size_t np, bool mouth, bool carry) {
    s->flow_valid = false;
    make_chain(s);
    size_t wave = s->wave, lo = 0, fy = 0, best = NONE, most = 0;
    bool fresh = y >= np, ground_deals = false;
    Deal g = {0};
    s->chain_in = room_for(s->chain_in, &s->chain_in_cap, s->chain_len, sizeof *s->chain_in);
    s->chain_y = room_for(s->chain_y, &s->chain_y_cap, s->chain_len, sizeof *s->chain_y);
    for (size_t i = 0; i + 1 < s->chain_len; i++) {
        for (size_t e = vf(s, s->chain[i], V_EDGES), end = e + vf(s, s->chain[i], V_EDGE_LEN); e < end; e++) s->flow[e_port(s, e)] = 0;
    }
    if (vf(s, s->ground, V_N)) s->flow[top_port(s, s->ground)] = 0; /* the flow array gathers the active contexts' shares, the ground's
                                                                * commonest among them */
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        Deal d;
        if (!i) lents_meet(s, &wave, y, &lo);
        if (i == stretch_place(s)) stretches_meet(s, &wave, y, &lo), escapes_meet(s, &wave, y, &lo);
        s->chain_in[i] = wave, s->chain_y[i] = 0;
        if (!vf(s, v, V_N) || !wave || !deal_of(s, v, wave, &d)) continue;
        wave -= d.held;
        if (v == s->ground) {
            size_t len = vf(s, v, V_EDGE_LEN);
            g = d, ground_deals = true;
            lo = sum(lo, dealt(&d, ground_run(s, &d, y < len ? y : len)), "an arc's start");
            s->chain_y[i] = ground_share(s, &d, y);
            continue;
        }
        size_t run = 0, done = 0;
        for (size_t e = vf(s, v, V_EDGES), end = e + vf(s, v, V_EDGE_LEN); e < end; e++) {
            size_t p = e_port(s, e), upto = dealt(&d, run = sum(run, owed(&d, e_count(s, e)), "a junction's run"));
            s->flow[p] = sum(s->flow[p], upto - done, "a port's flow");
            if (p < y) lo = sum(lo, upto - done, "an arc's start");
            else if (p == y) s->chain_y[i] = upto - done;
            done = upto;
        }
    }
    size_t base = np ? wave / np : 0, rest = np ? wave % np : 0;
    lo = sum(lo, sum(product(base, y, "an arc's start"), y < rest ? y : rest, "an arc's start"), "an arc's start");
    if (!fresh) {
        fy = base + (y < rest ? 1 : 0);
        for (size_t i = 0; i < s->chain_len; i++) fy = sum(fy, s->chain_y[i], "the world's symbol's flow");
        for (size_t k = 0; k < s->n_stretch; k++) fy = sum(fy, s->stretch[k].y, "the world's symbol's flow");
        for (size_t j = 0; j < s->n_lent; j++) fy = sum(fy, s->lent[j].y, "the world's symbol's flow");
    }
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        if (!vf(s, v, V_N)) continue;
        size_t p = top_port(s, v), f = sum(base + (p < rest ? 1 : 0), s->flow[p], "a port's flow");
        f = sum(f, ground_deals ? ground_share(s, &g, p) : 0, "a port's flow");
        f = sum(f, stretches_give(s, p), "a port's flow");
        f = sum(f, lents_give(s, p), "a port's flow");
        if (best == NONE || f > most || (f == most && p < best)) best = p, most = f;
    }
    if (carry && fy) push(s, lo, fy);
    if (mouth) heard(s, y, best, fy);
    change(s, y);
    tubes_credit(s, y, fy, s->chain_y);
    size_t at = s->n_changes;
    change(s, 0);
    for (size_t i = 0; i < s->chain_len; i++) { /* the return: the world's symbol enters the deepest active vertex; a new edge
                                                 * sends one count to the next shallower, an old one stops it */
        change(s, s->chain[i]), s->changes[at]++;
        if (edge_find(s, s->chain[i], y) != NONE) break;
    }
    size_t u0 = NONE, u1 = NONE;
    if (!s->lane_skip || !s->lane_skip_n) divided(s, &u0, &u1);
    change(s, u0), change(s, u1);
    return (Heard){best != NONE ? s->port_sym[best] : NONE, fy, most};
}

/* One place's changes, kept from `at`, met; where the next place's lie. */
static size_t meet(Simplex *s, size_t at) {
    size_t y = s->changes[at];
    at = meet_credits(s, at + 1);
    for (size_t n = s->changes[at++]; n; n--, at++) {
        size_t v = s->changes[at], e = edge_find(s, v, y);
        count_up(s, v, e != NONE ? e : edge_new(s, v, y));
    }
    size_t u0 = s->changes[at], u1 = s->changes[at + 1];
    if (u0 != NONE) {
        size_t vd = face_dual(s, u0, u1), e = edge_find(s, vd, y);
        count_up(s, vd, e != NONE ? e : edge_new(s, vd, y));
    }
    return at + 1 + 1;
}

static void record_cpu_epochs(Simplex *s, size_t fy) {
    if (!s->inflect_bin) return;
    size_t half = SPAN_PLACES >> 1, mask = ((size_t)1 << half) - 1, inc_inf = (size_t)1 << half;
    size_t ep_now = s->moments >> EPOCH_PLACES;
    bool inflect = fy < (s->wave >> 1);
    if (s->n_v > s->epochs_n) {
        s->epochs = room_for(s->epochs, &s->epochs_cap, (s->n_v << 1) + 1, sizeof *s->epochs);
        for (size_t v = s->epochs_n; v < s->n_v; v++) s->epochs[v << 1] = NONE, s->epochs[(v << 1) + 1] = 0;
        s->epochs_n = s->n_v;
    }
    for (size_t k = 0; k < s->act_len; k++) {
        size_t v = s->act_list[k];
        if (s->epochs[v << 1] != ep_now) {
            s->epochs[v << 1] = ep_now;
            if ((s->epochs[(v << 1) + 1] & mask) < mask) s->epochs[(v << 1) + 1]++;
        }
        if (inflect && (s->epochs[(v << 1) + 1] >> half) < mask) s->epochs[(v << 1) + 1] += inc_inf;
    }
}

static void move_on(Simplex *s, size_t y) {
    stretches_push(s, y);
    hop(s, y);
    s->steps++;
}

static size_t hear(Simplex *s, size_t world_sym, bool mouth) {
    size_t np = s->n_ports, y = simplex_ensure_port(s, world_sym), at = s->n_changes;
    Heard h = listen(s, y, np, mouth, mouth);
    (void)meet(s, at);
    s->n_changes = at;
    move_on(s, y), record_cpu_epochs(s, h.flow), s->moments++;
    s->heard_flow = h.flow, s->most_flow = h.most;
    return h.said;
}

static void moment_launched(Simplex *s, size_t n, const size_t *place, const size_t *sym);
static void moment_finished(Simplex *s, Heard *out);
static void moment_fetch(Simplex *s);
static void moment_finish_after_wait(Simplex *s, Heard *out);

void simplex_moment_begin(Simplex *s, size_t n, const size_t *place, const size_t *sym) {
    if (s->laid.card && n) moment_launched(s, n, place, sym);
    s->begun_n = n, s->begun_place = place, s->begun_sym = sym;
}

void simplex_moment_end(Simplex *s, Heard *out) {
    size_t n = s->begun_n;
    s->begun_n = 0;
    if (!n) return;
    if (s->laid.card) moment_finished(s, out);
    else simplex_moment(s, n, s->begun_place, s->begun_sym, out);
}

void simplex_moment_pair_end(Simplex *s0, Heard *out0, Simplex *s1, Heard *out1) {
    if (!s0->laid.card || !s1->laid.card || !s0->begun_n || !s1->begun_n) {
        simplex_moment_end(s0, out0);
        simplex_moment_end(s1, out1);
        return;
    }
    s0->begun_n = 0, s1->begun_n = 0;
    moment_fetch(s0), moment_fetch(s1);
    card_wait(s0->laid.card);
    if (s0->laid.card != s1->laid.card) {
        moment_finish_after_wait(s0, out0);
        card_wait(s1->laid.card);
        moment_finish_after_wait(s1, out1);
        return;
    }
    moment_finish_after_wait(s0, out0);
    moment_finish_after_wait(s1, out1);
}

void simplex_moment(Simplex *s, size_t n, const size_t *place, const size_t *sym, Heard *out) {
    if (s->laid.card) {
        if (n) moment_launched(s, n, place, sym), moment_finished(s, out);
        return;
    }
    size_t here = s->here, np = s->n_ports, at = s->n_changes;
    if (n == 1) { /* one place is one step */
        const bool *saved_skip = s->lane_skip;
        size_t saved_n = s->lane_skip_n;
        bool sk = saved_skip && saved_n && saved_skip[0];
        s->lane_skip = sk ? saved_skip : NULL, s->lane_skip_n = sk ? 1 : 0;
        simplex_enter(s, place[0]);
        out[0].said = simplex_step(s, sym[0]), out[0].flow = s->heard_flow, out[0].most = s->most_flow;
        simplex_enter(s, here);
        s->lane_skip = saved_skip, s->lane_skip_n = saved_n;
        return;
    }
    simplex_restore(s);
    if (!ground_in_order(s)) refuse("places with the ground out of order");
    for (size_t i = 0; i < n; i++) (void)simplex_ensure_port(s, sym[i]); /* the ports first, in the places' order */
    const bool *saved_skip = s->lane_skip;
    size_t saved_n = s->lane_skip_n;
    for (size_t i = 0; i < n; i++) {
        bool sk = saved_skip && i < saved_n && saved_skip[i];
        s->lane_skip = sk ? saved_skip : NULL, s->lane_skip_n = sk ? 1 : 0;
        simplex_enter(s, place[i]), out[i] = listen(s, s->port_of[sym[i]], np, true, true);
    }
    s->lane_skip = saved_skip, s->lane_skip_n = saved_n;
    for (size_t i = 0, c = at; i < n; i++) c = meet(s, c);
    for (size_t i = 0; i < n; i++) simplex_enter(s, place[i]), move_on(s, s->port_of[sym[i]]), record_cpu_epochs(s, out[i].flow);
    simplex_enter(s, here);
    s->n_changes = at, s->moments++;
    s->heard_flow = out[n - 1].flow, s->most_flow = out[n - 1].most;
}

static size_t on_circle(const Simplex *s, size_t run, size_t total, size_t shift);

/* ---- the medium laid on the card --------------------------------------------------------------------------------------- */

static size_t words(size_t n) { return product(n ? n : 1, sizeof(size_t), "the card's room"); }

static void span_holds(Laid *L, size_t k, size_t n) { /* span k holds at least n words (the card's grain more at most) */
    if (words(n) > L->held[k]) L->held[k] = card_hold(L->card, L->span[k], words(n));
}

static void span_trim(Laid *L, size_t k, size_t n) { /* release unused physical memory past n words */
    if (words(n) < L->held[k]) L->held[k] = card_trim(L->card, L->span[k], words(n));
}

static size_t carve(size_t *at, size_t n) { /* n words more of a room laid out in parts */
    size_t a = *at;
    *at = sum(*at, words(n), "the card's room");
    return a;
}

static void laid_run(Simplex *s, const char *kernel, size_t lanes);

static void laid_run_most(Simplex *s, const char *kernel, size_t most) { /* a striding kernel: as many lanes as the card holds, or fewer */
    size_t r = card_resident(s->laid.card, kernel);
    laid_run(s, kernel, most < r ? most : r);
}

static void laid_run(Simplex *s, const char *kernel, size_t lanes) {
    if (!lanes) return;
    void *args[] = {&s->laid.o};
    card_run(s->laid.card, kernel, lanes, args);
}

static void vertices_hold(Simplex *s, size_t n) { /* room on the card for n vertices, what is new of it made fresh */
    Laid *L = &s->laid;
    span_holds(L, S_VX, product(n, L->o.vp.words, "the vertices"));
    size_t room = L->held[S_VX] / words(L->o.vp.words);
    span_holds(L, S_EPOCH, product(room, 1 + 1, "the vertices' epochs"));
    if (room <= L->fresh_v) return;
    L->o.from = L->fresh_v, L->o.to = room;
    laid_run(s, "simplex_moment_fresh", room - L->fresh_v);
    L->fresh_v = room;
}

static size_t tube_side(size_t most) { return sum(places_of(most), 1 + 1, "the tubes' table"); }

/* The card's tubes taken into the cores' rows, by the places of a junction's counts, of its top successor's and of its depth. */
static size_t tube_rows(const MomentOps *o) { return product(product(o->tube_p, o->tube_p, "the tubes"), o->tube_d, "the tubes"); }

static size_t cores_row(const MomentOps *o, size_t r) { /* the cores' row of the card's row r */
    size_t pn = r % o->tube_p, pt = r / o->tube_p % o->tube_p, pd = r / o->tube_p / o->tube_p;
    return pn + (SPAN_PLACES + 1) * (pt + (SPAN_PLACES + 1) * pd);
}

static void tubes_down(Simplex *s) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    size_t rows = tube_rows(o), *rt = nought(rows << 1, sizeof *rt);
    card_get(L->card, rt, o->tube_row, words(rows << 1));
    size_t cells = 0; /* the room the rows reach: a table widened on the card keeps its cells where they lay, its last row not last */
    for (size_t r = 0; r < rows; r++) {
        size_t end = sum(rt[r << 1], rt[(r << 1) + 1], "the tubes");
        cells = end > cells ? end : cells;
    }
    size_t *t = nought(sum(cells, 1, "the tubes") << 1, sizeof *t);
    card_get(L->card, t, o->tube, words(sum(cells, 1, "the tubes") << 1));
    for (size_t r = 0; r < rows; r++)
        for (size_t tt = 0, c = rt[r << 1]; tt < rt[(r << 1) + 1]; tt++, c++)
            if (t[c << 1] || t[(c << 1) + 1]) *tube_cell(s, cores_row(o, r), tt) = (Tube){t[c << 1], t[(c << 1) + 1]};
    free(rt), free(t);
}

/* The cores' tubes laid on the card in a table whose sides hold the most counts and depths the medium may reach, each row as long
 * as the cores' (room_past of it, so that a row grows seldom), and what each row must hold once a moment ends, nought. */
static void tubes_up(Simplex *s) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    o->tube_p = tube_side(L->most_n), o->tube_d = tube_side(sum(L->deepest, 1, "a depth")), o->deep_most = s->deep_most;
    for (size_t w = 0; w < s->tube_len; w++) { /* sides as wide as any tube the cores hold */
        size_t pn = w % (SPAN_PLACES + 1), pt = w / (SPAN_PLACES + 1) % (SPAN_PLACES + 1), pd = w / (SPAN_PLACES + 1) / (SPAN_PLACES + 1);
        if (!s->tube[w].len) continue;
        if (pn >= o->tube_p) o->tube_p = pn + 1;
        if (pt >= o->tube_p) o->tube_p = pt + 1;
        if (pd >= o->tube_d) o->tube_d = pd + 1;
    }
    size_t rows = tube_rows(o), *rt = nought(rows << 1, sizeof *rt), cells = 0;
    for (size_t r = 0; r < rows; r++) {
        size_t w = cores_row(o, r), len = w < s->tube_len ? s->tube[w].len : 0;
        rt[r << 1] = cells, rt[(r << 1) + 1] = len ? room_past(len) : 0, cells = sum(cells, rt[(r << 1) + 1], "the tubes");
    }
    size_t *t = nought(sum(cells, 1, "the tubes") << 1, sizeof *t);
    for (size_t r = 0; r < rows; r++) {
        size_t w = cores_row(o, r);
        for (size_t tt = 0; w < s->tube_len && tt < s->tube[w].len; tt++)
            t[(rt[r << 1] + tt) << 1] = s->tube[w].at[tt].carried, t[((rt[r << 1] + tt) << 1) + 1] = s->tube[w].at[tt].missed;
    }
    o->tube = card_alloc(L->card, words(sum(cells, 1, "the tubes") << 1)), o->tube_row = card_alloc(L->card, words(rows << 1));
    o->tube_need = card_alloc(L->card, words(rows));
    card_put(L->card, o->tube, t, words(sum(cells, 1, "the tubes") << 1)), card_put(L->card, o->tube_row, rt, words(rows << 1));
    memset(rt, 0, words(rows)), card_put(L->card, o->tube_need, rt, words(rows));
    free(rt), free(t);
}

/* The table's sides widened on the card as the most counts or the deepest pass a binary place: its cells stay where they lie, each
 * row's place and room read off the old table into the new by its places of counts, of its top successor's and of its depth. Taken
 * onto the cores and laid again whole, the 1.5 GiB of cells was held there twice over, and in f4 a run passed its 20 GB. */
static void tubes_widened(Simplex *s) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    size_t p = o->tube_p, d = o->tube_d, old_rows = tube_rows(o), *rt = nought(sum(old_rows, 1, "the tubes") << 1, sizeof *rt);
    card_get(L->card, rt, o->tube_row, words(old_rows << 1));
    size_t np = tube_side(L->most_n), nd = tube_side(sum(L->deepest, 1, "a depth"));
    o->tube_p = np > p ? np : p, o->tube_d = nd > d ? nd : d;
    size_t rows = tube_rows(o), *to = nought(sum(rows, 1, "the tubes") << 1, sizeof *to);
    for (size_t r = 0; r < old_rows; r++) { /* its places in the old sides, its row in the new */
        size_t pn = r % p, pt = r / p % p, pd = r / p / p, q = pn + o->tube_p * (pt + o->tube_p * pd);
        to[q << 1] = rt[r << 1], to[(q << 1) + 1] = rt[(r << 1) + 1];
    }
    card_free(L->card, o->tube_row), card_free(L->card, o->tube_need);
    o->tube_row = card_alloc(L->card, words(rows << 1)), o->tube_need = card_alloc(L->card, words(rows));
    card_put(L->card, o->tube_row, to, words(rows << 1));
    memset(to, 0, words(rows)), card_put(L->card, o->tube_need, to, words(rows));
    free(rt), free(to);
}

static void tubes_free(Simplex *s) {
    MomentOps *o = &s->laid.o;
    card_free(s->laid.card, o->tube), card_free(s->laid.card, o->tube_row), card_free(s->laid.card, o->tube_need);
}

static void laid_run(Simplex *s, const char *kernel, size_t lanes);

/* The rows a moment's junctions outgrew, made as long as they must be (room_past of it), and the table laid again on the card, a
 * lane a cell. */
static void tubes_grown(Simplex *s) {
    Card *card = s->laid.card;
    MomentOps *o = &s->laid.o;
    size_t rows = tube_rows(o), *need = nought(rows, sizeof *need), *was = nought(rows << 1, sizeof *was), *to = nought(rows << 1, sizeof *to);
    card_get(card, need, o->tube_need, words(rows)), card_get(card, was, o->tube_row, words(rows << 1));
    size_t cells = 0;
    size_t floor_len = (!s->forgets && o->ports <= ((size_t)1 << (CHAR_BIT + 1))) ? room_past(sum(o->ports, 1, "the tubes")) : room_past(o->tube_p << 1 << 1 << 1);
    for (size_t r = 0; r < rows; r++) {
        if (need[r]) (void)tube_cell(s, cores_row(o, r), need[r] - 1); /* the cores' row as long, should the table be laid again */
        size_t old_len = was[(r << 1) + 1], len = old_len;
        if (need[r] > old_len || !old_len) {
            size_t want = old_len ? (old_len << 1 << 1 << 1 << 1) : floor_len;
            if (floor_len > want) want = floor_len;
            if (need[r] > want) want = need[r] << 1;
            if (old_len && want < old_len) want = old_len;
            len = want == floor_len ? floor_len : room_past(want);
        }
        to[r << 1] = cells, to[(r << 1) + 1] = len, cells = sum(cells, len, "the tubes");
    }
    o->tube_row_to = card_alloc(card, words(rows << 1)), o->tube_to = card_alloc(card, words(sum(cells, 1, "the tubes") << 1)), o->n_cells = cells;
    card_put(card, o->tube_row_to, to, words(rows << 1));
    laid_run(s, "simplex_moment_regrow", cells);
    card_free(card, o->tube), card_free(card, o->tube_row);
    o->tube = o->tube_to, o->tube_row = o->tube_row_to;
    memset(need, 0, words(rows)), card_put(card, o->tube_need, need, words(rows));
    free(need), free(was), free(to);
}

/* The lent junctions' tubes: from the card into the cores' rows, and (n, at least those there are) laid on the card again. */
static void lent_tubes_down(Simplex *s) {
    MomentOps *o = &s->laid.o;
    if (!o->lent_room) return;
    size_t cells = product(s->n_lent_tubes, SPAN_PLACES + 1, "the lent tubes"), *t = nought(cells << 1, sizeof *t);
    card_get(s->laid.card, t, o->lent_tube, words(cells << 1));
    for (size_t c = 0; c < cells; c++) s->lent_tubes[c / (SPAN_PLACES + 1)][c % (SPAN_PLACES + 1)] = (Tube){t[c << 1], t[(c << 1) + 1]};
    free(t);
}

static void lent_tubes_laid(Simplex *s, size_t n) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    if (n <= o->lent_room && n <= s->n_lent_tubes) return;
    lent_tubes_down(s);
    if (n > s->n_lent_tubes) {
        s->lent_tubes = room_for(s->lent_tubes, &s->lent_tubes_cap, n, sizeof *s->lent_tubes);
        memset(s->lent_tubes + s->n_lent_tubes, 0, (n - s->n_lent_tubes) * sizeof *s->lent_tubes);
        s->n_lent_tubes = n;
    }
    if (o->lent_room) card_free(L->card, o->lent_tube);
    o->lent_room = room_past(s->n_lent_tubes);
    size_t cells = product(o->lent_room, SPAN_PLACES + 1, "the lent tubes"), *t = nought(cells << 1, sizeof *t);
    for (size_t c = 0; c < s->n_lent_tubes * (SPAN_PLACES + 1); c++) {
        const Tube *tb = &s->lent_tubes[c / (SPAN_PLACES + 1)][c % (SPAN_PLACES + 1)];
        t[c << 1] = tb->carried, t[(c << 1) + 1] = tb->missed;
    }
    o->lent_tube = card_alloc(L->card, words(cells << 1));
    card_put(L->card, o->lent_tube, t, words(cells << 1));
    free(t);
}

/* A junction lent to the place she is at, for the next moment: compact JIN_WORDS header + packed (port,mass)
 * body unpacked on-card by simplex_moment_lent_unpack (eliminating 9 zeroed header words, off/cnt uploads,
 * and redundant single-threaded sorting when inputs arrive in ascending port/tube order). */
static size_t *lend_laid(Simplex *s, size_t j, const size_t *port, const size_t *mass, size_t n) { /* its record, or none */
    Laid *L = &s->laid;
    size_t half = SPAN_PLACES >> 1, lim = (size_t)1 << half, mask = lim - 1;
    size_t len = 0, total = 0, prev_p = 0;
    bool sorted = true, pack_pm = true;
    for (size_t i = 0; i < n; i++) {
        if (!mass[i]) continue;
        if (len && port[i] <= prev_p) sorted = false;
        prev_p = port[i];
        if (port[i] >= lim || mass[i] >= lim) pack_pm = false;
        total = sum(total, mass[i], "a lent mass");
        len++;
    }
    if (!len) return NULL;
    if (s->here >= lim || j >= lim || len >= lim) refuse("a lent junction past half-span");
    if (total >= lim) pack_pm = false;
    size_t w_in = pack_pm ? len : (len << 1) + 1;
    size_t w_out = (len << 1) + 1;
    L->lend = room_for(L->lend, &L->lend_cap, product(L->n_lend + 1, JIN_WORDS, "what is lent"), sizeof *L->lend);
    L->lend_w = room_for(L->lend_w, &L->lend_w_cap, sum(L->n_lend_w, w_in, "what is lent"), sizeof *L->lend_w);
    size_t at = L->n_lend++;
    for (; at && (L->lend[(at - 1) * JIN_WORDS + JIN_PL_TUBE] & mask) == s->here &&
                 (L->lend[(at - 1) * JIN_WORDS + JIN_PL_TUBE] >> half) > j; at--)
        memcpy(L->lend + at * JIN_WORDS, L->lend + (at - 1) * JIN_WORDS, JIN_WORDS * sizeof *L->lend);
    size_t *r = L->lend + at * JIN_WORDS;
    r[JIN_PL_TUBE] = s->here | (j << half);
    r[JIN_LEN_FL] = len | (pack_pm ? ((size_t)1 << (half + 1 + 1)) : 0);
    r[JIN_TOTAL] = total;
    r[JIN_OFF_IN] = L->n_lend_w;
    r[JIN_OFF_OUT] = L->n_lend_w_out;
    size_t *pw = L->lend_w + L->n_lend_w;
    if (pack_pm) {
        if (sorted) {
            for (size_t i = 0, k = 0; i < n; i++)
                if (mass[i]) pw[k++] = (port[i] << half) | mass[i];
        } else {
            for (size_t i = 0, k = 0; i < n; i++) {
                if (!mass[i]) continue;
                size_t pk = (port[i] << half) | mass[i], pos = k++;
                for (; pos && (pw[pos - 1] >> half) > port[i]; pos--) pw[pos] = pw[pos - 1];
                pw[pos] = pk;
            }
        }
    } else {
        size_t *mw = pw + len, k = 0, run = 0;
        for (size_t i = 0; i < n; i++) {
            if (!mass[i]) continue;
            size_t pos = k++;
            for (; pos && pw[pos - 1] > port[i]; pos--) pw[pos] = pw[pos - 1], mw[pos] = mw[pos - 1];
            pw[pos] = port[i], mw[pos] = mass[i];
        }
        for (size_t i = 0; i < len; i++) {
            size_t m = mw[i];
            mw[i] = run, run = sum(run, m, "a lent mass");
        }
        mw[len] = run;
    }
    L->n_lend_w += w_in, L->n_lend_w_out += w_out;
    return r;
}

/* A telling for the place she is at, for the next moment on the card: its tilts a port each as a row, kept once however many places
 * tell it, the least of them, and whose. Its masses are formed there from the place's flow (simplex_moment_told), as told() forms
 * them on the cores. */
static bool row_before(const size_t *a, const size_t *b) { /* keys (whose, least, sum): a's before b's */
    for (size_t f = 0; f < 1 + 1 + 1; f++)
        if (a[f] != b[f]) return a[f] < b[f];
    return false;
}

static void told_laid(Simplex *s, size_t k, const size_t *tilt, size_t n_sym, bool floored) {
    Laid *L = &s->laid;
    size_t np = s->n_ports, half = SPAN_PLACES >> 1 >> 1, one = (size_t)1 << half, top = one << half, least = top, all = 0;
    if (L->n_tell_h && L->tell_h[(L->n_tell_h - 1) * (TELL_WORDS + 1)] > s->here) refuse("a telling to a place out of the moment's order");
    size_t row_stk[(size_t)1 << CHAR_BIT];
    size_t *row = np <= ((size_t)1 << CHAR_BIT) ? row_stk : (L->rows_h = room_for(L->rows_h, &L->rows_cap, product(L->n_rows + 1, np, "the tilt rows"), sizeof *L->rows_h), L->rows_h + L->n_rows * np);
    size_t single_flag = (size_t)1 << (SPAN_PLACES - 1);
    size_t hot_n = 0, hot_p = 0, hot_over = 0;
    const size_t *ps = s->port_sym;
    for (size_t p = 0; p < np; p++) {
        size_t t = ps[p] < n_sym ? tilt[ps[p]] : one;
        row[p] = t, least = t < least ? t : least, all = sum(all, t, "a row's sum");
    }
    if (floored) least = 0;
    for (size_t p = 0; p < np && hot_n <= 1; p++) {
        size_t capped = row[p] < top ? row[p] : top;
        if (capped > least) hot_n++, hot_p = p, hot_over = capped - least;
    }
    if (hot_n == 1 && hot_p < single_flag) {
        L->tell_h = room_for(L->tell_h, &L->tell_h_cap, product(L->n_tell_h + 1, TELL_WORDS + 1, "the tellings"), sizeof *L->tell_h);
        size_t *t = L->tell_h + L->n_tell_h++ * (TELL_WORDS + 1);
        t[0] = s->here, t[1 + TELL_K] = k, t[1 + TELL_ROW] = single_flag | hot_p, t[1 + TELL_LEAST] = hot_over;
        if (SIMPLEX_TOLD + k + 1 > s->n_lent_tubes) lent_tubes_laid(s, SIMPLEX_TOLD + k + 1);
        return;
    }
    if (row == row_stk) {
        L->rows_h = room_for(L->rows_h, &L->rows_cap, product(L->n_rows + 1, np, "the tilt rows"), sizeof *L->rows_h);
        memcpy(L->rows_h + L->n_rows * np, row_stk, np * sizeof *row_stk);
        row = L->rows_h + L->n_rows * np;
    }
    size_t key[1 + 1 + 1] = {k, least, all}, lo = 0, hi = L->n_rows, r = NONE; /* rows by key, a row's index after its key */
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (row_before(L->row_key + (mid << 1 << 1), key)) lo = mid + 1;
        else hi = mid;
    }
    for (size_t at = lo; at < L->n_rows && r == NONE && !row_before(key, L->row_key + (at << 1 << 1)); at++) {
        size_t q = L->row_key[(at << 1 << 1) + 1 + 1 + 1];
        if (!memcmp(L->rows_h + q * np, row, np * sizeof *row)) r = q;
    }
    if (r == NONE) {
        L->row_key = room_for(L->row_key, &L->row_key_cap, (L->n_rows + 1) << 1 << 1, sizeof *L->row_key);
        memmove(L->row_key + ((lo + 1) << 1 << 1), L->row_key + (lo << 1 << 1), ((L->n_rows - lo) << 1 << 1) * sizeof *L->row_key);
        L->row_key[lo << 1 << 1] = k, L->row_key[(lo << 1 << 1) + 1] = least, L->row_key[(lo << 1 << 1) + 1 + 1] = all;
        L->row_key[(lo << 1 << 1) + 1 + 1 + 1] = r = L->n_rows++;
    }
    L->tell_h = room_for(L->tell_h, &L->tell_h_cap, product(L->n_tell_h + 1, TELL_WORDS + 1, "the tellings"), sizeof *L->tell_h);
    size_t *t = L->tell_h + L->n_tell_h++ * (TELL_WORDS + 1);
    t[0] = s->here, t[1 + TELL_K] = k, t[1 + TELL_ROW] = r, t[1 + TELL_LEAST] = least;
    if (SIMPLEX_TOLD + k + 1 > s->n_lent_tubes) lent_tubes_laid(s, SIMPLEX_TOLD + k + 1);
}

/* ---- each place's stretches on the card -------------------------------------------------------------------------------- */

static size_t str_words(size_t span) { return sum(R_HEAD + 1, span << 1 << 1, "a stretch's room"); }

static void held_lay(const Stretch *st, size_t x, size_t *port, size_t *count, size_t *j) { /* its ports in order, their counts */
    if (x == NONE) return;
    held_lay(st, st->node[x].left, port, count, j);
    port[*j] = st->node[x].port, count[(*j)++] = st->node[x].count;
    held_lay(st, st->node[x].right, port, count, j);
}

static Stretch *place_stretch(Simplex *s, size_t pl, size_t k) { /* place pl's stretch k on the cores, if it has one */
    if (pl == s->here) return k < s->n_stretch ? &s->stretch[k] : NULL;
    return pl < s->n_waves && k < s->waves[pl].n_stretch ? &s->waves[pl].stretch[k] : NULL;
}

static void str_tubes_down(Simplex *s) { /* the stretches' tubes, from the card into the cores' rows */
    MomentOps *o = &s->laid.o;
    if (!o->n_str) return;
    size_t *t = nought(o->n_str << 1, sizeof *t);
    card_get(s->laid.card, t, o->str_tube, words(o->n_str << 1));
    for (size_t k = 0; k < o->n_str; k++) s->stretch_tubes[k] = (Tube){t[k << 1], t[(k << 1) + 1]};
    free(t);
}

static void str_table_laid(Simplex *s) { /* where each stretch's places lie and its span, and the tubes, laid again */
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    str_tubes_down(s);
    if (o->n_str) card_free(L->card, o->str), card_free(L->card, o->str_tube);
    size_t n = s->n_stretch_tubes, *t = nought(n << 1, sizeof *t);
    for (size_t k = 0; k < n; k++) t[k << 1] = s->stretch_tubes[k].carried, t[(k << 1) + 1] = s->stretch_tubes[k].missed;
    o->str = card_alloc(L->card, words(n << 1)), o->str_tube = card_alloc(L->card, words(n << 1));
    card_put(L->card, o->str, L->str, words(n << 1)), card_put(L->card, o->str_tube, t, words(n << 1));
    free(t);
    o->n_str = n;
}

/* Stretch k's room for P places on the card: the first `had` as the card held them, the others from the cores' or empty. */
static void str_region(Simplex *s, size_t k, size_t P, size_t had) {
    Laid *L = &s->laid;
    size_t span = s->stretch_spans[k], w = str_words(span), *buf = nought(product(P, w, "a stretch's room"), sizeof *buf);
    L->str = room_for(L->str, &L->str_cap, (k + 1) << 1, sizeof *L->str);
    if (had) card_get(L->card, buf, L->str[k << 1], words(product(had, w, "a stretch's room"))), card_free(L->card, L->str[k << 1]);
    for (size_t pl = had; pl < P; pl++) {
        const Stretch *st = place_stretch(s, pl, k);
        size_t *r = buf + pl * w, *ring = r + R_HEAD, *port = ring + span, *count = port + span, *before = count + span, j = 0;
        if (!st || !st->n) continue;
        r[R_N] = st->n, r[R_AT] = st->at, r[R_TYPES] = st->types, r[R_ONCE] = st->once, r[R_TWICE] = st->twice;
        memcpy(ring, st->ring, st->n * sizeof *ring);
        held_lay(st, st->root, port, count, &j);
        for (size_t m = 0; m < j; m++) before[m + 1] = before[m] + count[m];
    }
    L->str[k << 1] = card_alloc(L->card, words(product(P, w, "a stretch's room"))), L->str[(k << 1) + 1] = span;
    card_put(L->card, L->str[k << 1], buf, words(product(P, w, "a stretch's room")));
    free(buf);
}

static void stretch_laid(Simplex *s, size_t k) { /* a stretch born while the medium is laid: empty at every place */
    str_region(s, k, s->laid.places, 0);
    str_table_laid(s);
    s->laid.str_places = s->laid.places;
}

static void stretches_free(Stretch *st, size_t n) {
    for (size_t k = 0; k < n; k++) free(st[k].ring), free(st[k].node);
    free(st);
}

static void stretches_laid(Simplex *s) { /* every place's stretches laid on the card, and let go on the cores */
    Laid *L = &s->laid;
    for (size_t k = 0; k < s->n_stretch_tubes; k++) str_region(s, k, L->places, 0);
    if (s->n_stretch_tubes) str_table_laid(s);
    L->str_places = L->places;
    stretches_free(s->stretch, s->n_stretch), s->stretch = NULL, s->n_stretch = s->stretch_cap = 0;
    for (size_t pl = 0; pl < s->n_waves; pl++) {
        Place *w = &s->waves[pl];
        stretches_free(w->stretch, w->n_stretch), w->stretch = NULL, w->n_stretch = w->stretch_cap = 0;
    }
}

static void stretches_grown(Simplex *s, size_t P) { /* room for P places in every stretch */
    Laid *L = &s->laid;
    if (!L->o.n_str || P <= L->str_places) return;
    for (size_t k = 0; k < L->o.n_str; k++) str_region(s, k, P, L->str_places);
    str_table_laid(s);
    L->str_places = P;
}

/* Every place's stretches brought back to the cores: each one's ring as the card held it, its counts heard again. */
static void stretches_down(Simplex *s) {
    Laid *L = &s->laid;
    size_t n = L->o.n_str, P = L->str_places;
    if (!n) return;
    str_tubes_down(s);
    Stretch **at = nought(P, sizeof *at);
    for (size_t pl = 0; pl < P; pl++) {
        at[pl] = nought(n + 1, sizeof **at);
        for (size_t k = 0; k < n; k++) at[pl][k] = (Stretch){.span = s->stretch_spans[k], .root = NONE, .spare = NONE};
    }
    for (size_t k = 0; k < n; k++) {
        size_t span = s->stretch_spans[k], w = str_words(span), *buf = nought(product(P, w, "a stretch's room"), sizeof *buf);
        card_get(L->card, buf, L->str[k << 1], words(product(P, w, "a stretch's room")));
        for (size_t pl = 0; pl < P; pl++) {
            const size_t *r = buf + pl * w;
            Stretch *st = &at[pl][k];
            if (!r[R_N]) continue;
            st->ring = room_for(NULL, &st->ring_cap, r[R_N], sizeof *st->ring), st->n = r[R_N], st->at = r[R_AT];
            memcpy(st->ring, r + R_HEAD, st->n * sizeof *st->ring);
            for (size_t e = 0; e < st->n; e++) stretch_count(st, st->ring[e], true);
        }
        free(buf);
    }
    for (size_t pl = 0; pl < P; pl++) {
        if (pl == s->here) s->stretch = at[pl], s->n_stretch = n, s->stretch_cap = n + 1;
        else s->waves[pl].stretch = at[pl], s->waves[pl].n_stretch = n, s->waves[pl].stretch_cap = n + 1;
    }
    free(at);
}

/* Room on the card for P places of `cap` active vertices each, what they held kept (from the card, or first from the cores). */
static void places_room(Simplex *s, size_t P, size_t cap) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    if (P <= L->places && cap <= o->cap) return;
    if (P < L->places) P = L->places;
    if (cap < o->cap) cap = o->cap;
    size_t room = product(P, cap, "the places' room"), *act = nought(room, sizeof *act), *prev = nought(room, sizeof *prev);
    size_t *alen = nought(P, sizeof *alen), *plen = nought(P, sizeof *plen);
    if (L->places) {
        size_t oc = o->cap, op = L->places, *a = nought(op * oc, sizeof *a), *b = nought(op * oc, sizeof *b);
        card_get(L->card, a, o->act, words(op * oc)), card_get(L->card, b, o->prev, words(op * oc));
        card_get(L->card, alen, o->alen, words(op)), card_get(L->card, plen, o->plen, words(op));
        for (size_t k = 0; k < op; k++)
            memcpy(act + k * cap, a + k * oc, alen[k] * sizeof *a), memcpy(prev + k * cap, b + k * oc, plen[k] * sizeof *b);
        free(a), free(b);
        card_free(L->card, L->at_places);
    } else
        for (size_t k = 0; k < P; k++) {
            const size_t *ka = k == s->here ? s->act_list : k < s->n_waves ? s->waves[k].act : NULL;
            const size_t *kp = k == s->here ? s->prev_list : k < s->n_waves ? s->waves[k].prev : NULL;
            alen[k] = k == s->here ? s->act_len : k < s->n_waves ? s->waves[k].act_len : 0;
            plen[k] = k == s->here ? s->prev_len : k < s->n_waves ? s->waves[k].prev_len : 0;
            if (alen[k]) memcpy(act + k * cap, ka, alen[k] * sizeof *act);
            if (plen[k]) memcpy(prev + k * cap, kp, plen[k] * sizeof *prev);
        }
    size_t all = 0;
    o->act = carve(&all, room), o->prev = carve(&all, room), o->alen = carve(&all, P), o->plen = carve(&all, P);
    L->at_places = card_alloc(L->card, all);
    o->act += L->at_places, o->prev += L->at_places, o->alen += L->at_places, o->plen += L->at_places;
    card_put(L->card, o->act, act, words(room)), card_put(L->card, o->prev, prev, words(room));
    card_put(L->card, o->alen, alen, words(P)), card_put(L->card, o->plen, plen, words(P));
    free(act), free(prev), free(alen), free(plen);
    L->places = P, o->cap = cap;
    stretches_grown(s, P);
}

/* Room on the card for the lanes of a moment of n places: each one's port and place, its flow over the ports, its wave's path,
 * what it heard and what it changes, and the edges and faces a moment asks for; on the processor, what crosses each moment. */
static void lanes_room(Simplex *s, size_t n) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    if (n <= L->lanes && L->lane_cap == o->cap) return;
    grow_drain(s);
    if (n < L->lanes) n = L->lanes;
    lanes_retire(L);
    size_t lanes = room_past(n), path = product(lanes, o->cap + 1, "the lanes' room"), asks = product(lanes, o->cap + 1 + 1, "the lanes' room");
    size_t all = 0;
    o->y = carve(&all, lanes << 1), o->heard = carve(&all, product(lanes, H_WORDS, "the lanes' room"));
    o->chain_len = carve(&all, lanes), o->left = carve(&all, lanes);
    o->chain = carve(&all, path), o->chain_y = carve(&all, path), o->counted = carve(&all, path);
    o->part = carve(&all, path), o->has = carve(&all, path), o->tops = carve(&all, path), o->topflow = carve(&all, path);
    o->deal = carve(&all, product(path, sizeof(Deal) / sizeof(size_t), "the lanes' room"));
    o->credit = carve(&all, product(path, C_WORDS, "the lanes' room"));
    o->n_credit = carve(&all, lanes), o->n_counted = carve(&all, lanes), o->u0 = carve(&all, lanes), o->u1 = carve(&all, lanes);
    o->creator = carve(&all, lanes), o->rank = carve(&all, lanes), o->rank_to = carve(&all, lanes), o->vid = carve(&all, lanes);
    o->fnext = carve(&all, lanes), o->freed = carve(&all, product(sum(asks, lanes, "the lanes' room"), 1 + 1 + 1, "the lanes' room"));
    o->next = carve(&all, asks), o->rv = carve(&all, asks), o->ry = carve(&all, asks), o->rp = carve(&all, asks), o->re = carve(&all, asks);
    o->edge_at = carve(&all, product(asks, EA_WORDS, "the lanes' room")), o->erank = carve(&all, asks);
    o->face_at = carve(&all, product(lanes, FA_WORDS, "the lanes' room"));
    o->lane_at = carve(&all, path), o->lane_first = carve(&all, lanes);
    o->touched = carve(&all, sum(product(asks, 1 + 1 + 1, "the lanes' room"), lanes, "the lanes' room")); /* asked, faces asked, counted */
    L->at_lanes = card_alloc(L->card, all);
    size_t *field[] = {&o->y, &o->heard, &o->chain_len, &o->left, &o->part, &o->has, &o->tops, &o->topflow, &o->deal, &o->chain, &o->chain_y, &o->counted, &o->credit, &o->n_credit,
                       &o->n_counted, &o->u0, &o->u1, &o->creator, &o->rank, &o->rank_to, &o->vid, &o->fnext, &o->next, &o->rv,
                       &o->ry, &o->rp, &o->re, &o->edge_at, &o->erank, &o->face_at, &o->touched, &o->freed, &o->lane_at, &o->lane_first};
    for (size_t k = 0; k < sizeof field / sizeof *field; k++) *field[k] += L->at_lanes;

    L->h = card_host(L->card, words(sum(lanes << 1, sum(L_WORDS, product(lanes, H_WORDS, "the lanes' room"), "the lanes' room"), "the lanes' room")));
    L->lanes = lanes, L->lane_cap = o->cap;
}

static void laid_free(Simplex *s) {
    Laid *L = &s->laid;
    if (!L->card) return;
    card_wait(L->card);
    for (size_t k = 0; k < S_SPANS; k++) card_unspan(L->card, L->span[k]);
    tubes_free(s), card_free(L->card, L->o.lists), card_free(L->card, L->o.free);
    if (L->o.lent_room) card_free(L->card, L->o.lent_tube);
    for (size_t k = 0; k < L->o.n_str; k++) card_free(L->card, L->str[k << 1]);
    if (L->o.n_str) card_free(L->card, L->o.str), card_free(L->card, L->o.str_tube);
    if (L->str_lanes) card_free(L->card, L->o.str_lane);
    if (L->edge_room) card_free(L->card, L->o.edge_tmp);
    if (L->face_room) card_free(L->card, L->o.face_tmp);
    if (L->lend_h_cap) card_unhost(L->card, L->lend_h);
    if (L->tell_pin_cap) card_unhost(L->card, L->tell_pin);
    if (L->retire_cap) card_unhost(L->card, L->retire_h);
    free(L->lend), free(L->lend_w), free(L->str), free(L->tell_h), free(L->rows_h), free(L->row_key);
    if (L->places) card_free(L->card, L->at_places);
    lanes_retire(L);
    if (L->act_h_room) card_unhost(L->card, L->act_h);
    if (L->o.pack_room) card_free(L->card, L->o.pack_at);
    Card *loaded = L->loaded, *own = L->own_stream;
    if (own && loaded == own) loaded = NULL;
    *L = (Laid){.loaded = loaded};
    if (own) card_close(own);
}

/* ---- the vertices and edges packed on the card ----------------------------------------------------------------------------- */

/* Each field whole within a word: the widest first, each into the first word with room for it, a word more where none has. */
static Pack pack_of(const size_t *width, size_t fields) {
    Pack p = {0, {0}, {0}, {0}};
    size_t used[M_FIELDS] = {0};
    bool laid[M_FIELDS] = {false};
    for (size_t n = 0; n < fields; n++) {
        size_t f = fields;
        for (size_t g = 0; g < fields; g++)
            if (!laid[g] && (f == fields || width[g] > width[f])) f = g;
        size_t w = 0;
        while (w < p.words && used[w] + width[f] > SPAN_PLACES) w++;
        if (w == p.words) p.words++;
        p.at[f] = w, p.shift[f] = used[w], p.mask[f] = width[f] < SPAN_PLACES ? ((size_t)1 << width[f]) - 1 : ~(size_t)0;
        used[w] += width[f], laid[f] = true;
    }
    return p;
}

/* Records laid again in fields packed anew where they lie (the span holding them grown in place first): where a record keeps its
 * words, all at once; where it takes more, from the last back, each step's records written only past every record not yet read. */
static void packed_again(Simplex *s, const char *kernel, RepackOps *ro, size_t room, size_t was, size_t now) {
    for (size_t b = room; b;) {
        size_t a = now == was ? 0 : (product(b, was, "a step") + now - 1) / now;
        if (a == b) a = b - 1;
        ro->from = a, ro->to = b;
        void *args[] = {ro};
        if (b - a) card_run(s->laid.card, kernel, b - a, args);
        b = a;
    }
}

static size_t packed(const Pack *p, const size_t *field, size_t fields, size_t *w) { /* the fields packed into w; its words */
    for (size_t k = 0; k < p->words; k++) w[k] = 0;
    for (size_t f = 0; f < fields; f++) {
        size_t x = field[f] == NONE ? p->mask[f] : field[f];
        if (field[f] != NONE && x >= p->mask[f]) refuse("a field packed in too few places");
        w[p->at[f]] |= x << p->shift[f];
    }
    return p->words;
}

static void unpacked(const Pack *p, const size_t *w, size_t fields, size_t none, size_t *field) { /* none: a bit a field that may */
    for (size_t f = 0; f < fields; f++) {
        size_t x = (w[p->at[f]] >> p->shift[f]) & p->mask[f];
        field[f] = (none >> f & 1) && x == p->mask[f] ? NONE : x;
    }
}

enum { V_NONE = (1 << M_LAST) | (1 << M_ASKED) | (1 << M_FACES_ASKED) };

static size_t places_past(size_t bound) { return places_of(sum(bound, 1, "a field")) + 1; } /* a field's places: twice room */

/* The places each field may need through the next moment: the deepest vertex, the ports, the most counts, the pools' room, the
 * lanes' asks (each with room to double; with `least`, none). */
static void widths_needed(const Simplex *s, size_t *vw, size_t *ew, bool least) {
    const Laid *L = &s->laid;
    size_t np = s->n_ports, asks = product(L->lanes, sum(L->o.cap, 1 + 1, "a place's room"), "the asks");
    size_t pools_e = L->held[S_EX] / words(L->o.ep.words ? L->o.ep.words : 1), pools_f = L->held[S_FX] / words(1);
    size_t bound[M_FIELDS] = {[M_DEPTH] = L->deepest + 1 + 1, [M_LAST] = np, [M_N] = L->most_n, [M_TOP] = np, [M_EDGES] = pools_e,
                              [M_EDGE_LEN] = np, [M_SORTED] = np, [M_FACES] = pools_f, [M_FACE_LEN] = np, [M_ASKED] = asks, [M_FACES_ASKED] = L->lanes};
    for (size_t f = 0; f < M_FIELDS; f++) vw[f] = places_past(bound[f]) - least;
    ew[X_PORT] = places_past(np) - least, ew[X_COUNT] = ew[X_SUM] = places_past(L->most_n) - least;
    ew[X_EPOCH] = places_past(sum(s->moments >> EPOCH_PLACES, 1, "an epoch")) - least; /* a running sum is a vertex's
                                                                                                       * counts at most */
}

/* Each field packed in as many places as it may need: where one needs more, the vertices or the edges laid again on the card, a
 * lane a record (the edges' free rooms let go, as their links were laid in the old). */
static void packs_hold(Simplex *s) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    size_t vw[M_FIELDS], ew[X_FIELDS], vl[M_FIELDS], el[X_FIELDS];
    bool vmore = false, emore = false;
    widths_needed(s, vw, ew, false), widths_needed(s, vl, el, true); /* laid again only where a field is full, then with room */
    for (size_t f = 0; f < M_FIELDS; f++)
        if (vl[f] > L->vwidth[f]) vmore = true;
        else vw[f] = L->vwidth[f];
    for (size_t f = 0; f < X_FIELDS; f++)
        if (el[f] > L->ewidth[f]) emore = true;
        else ew[f] = L->ewidth[f];
    if (vmore) {
        Pack was = o->vp;
        size_t room = L->fresh_v;
        o->vp = pack_of(vw, M_FIELDS), memcpy(L->vwidth, vw, sizeof vw);
        if (o->vp.words < was.words) o->vp.words = was.words; /* a record never takes fewer words than it had */
        span_holds(L, S_VX, product(room ? room : 1, o->vp.words, "the vertices"));
        RepackOps ro = {.vx = o->vx, .vx_to = o->vx, .vp = o->vp, .vq = was};
        packed_again(s, "simplex_moment_vpack", &ro, room, was.words, o->vp.words);
    }
    if (emore) {
        Pack was = o->ep;
        size_t room = L->held[S_EX] / words(was.words);
        o->ep = pack_of(ew, X_FIELDS), memcpy(L->ewidth, ew, sizeof ew);
        if (o->ep.words < was.words) o->ep.words = was.words;
        span_holds(L, S_EX, product(room ? room : 1, o->ep.words, "the edges"));
        RepackOps ro = {.ex = o->ex, .ex_to = o->ex, .ep = o->ep, .eq = was};
        packed_again(s, "simplex_moment_epack", &ro, room, was.words, o->ep.words);
        size_t none[(SPAN_PLACES << 1) * (SPAN_PLACES >> 1)]; /* the edges' free rooms let go */
        for (size_t k = 0; k < sizeof none / sizeof *none; k++) none[k] = NONE;
        card_put(L->card, o->free, none, sizeof none);
    }
}

typedef struct {
    const Simplex *s;
    const Pack *vp, *ep;
    size_t v0, e0, f0, n_v;
    const size_t *ue, *uf;
    size_t *pv, *pe, *fx;
} LayWork;

static void lay_part(void *ctx, size_t core, size_t a, size_t z) {
    const LayWork *w = ctx;
    const Simplex *s = w->s;
    (void)core;
    size_t rec[M_FIELDS + X_FIELDS];
    for (size_t j = a; j < z; j++) {
        size_t v = w->v0 + j, el = vf(s, v, V_EDGE_LEN), fl = vf(s, v, V_FACE_LEN);
        size_t ue = w->ue[j], uf = w->uf[j], *r = rec;
        for (size_t f = 0; f < M_FIELDS; f++) r[f] = 0;
        r[M_DEPTH] = vf(s, v, V_DEPTH), r[M_LAST] = vf(s, v, V_LAST), r[M_N] = vf(s, v, V_N), r[M_TOP] = vf(s, v, V_TOP);
        r[M_EDGES] = ue, r[M_EDGE_LEN] = r[M_SORTED] = el, r[M_FACES] = uf, r[M_FACE_LEN] = fl;
        r[M_ASKED] = r[M_FACES_ASKED] = NONE;
        (void)packed(w->vp, r, M_FIELDS, w->pv + j * w->vp->words);
        for (size_t i = 0, e = vf(s, v, V_EDGES); i < el; i++) {
            size_t *x = rec + M_FIELDS;
            x[X_PORT] = e_port(s, e + i), x[X_COUNT] = e_count(s, e + i), x[X_EPOCH] = field_of(&s->ex.r, e + i, E_EPOCH), x[X_SUM] = 0;
            for (size_t k = i + 1, b = k - (k & (~k + 1)); b < k; b++) x[X_SUM] = sum(x[X_SUM], e_count(s, e + b), "a running sum");
            (void)packed(w->ep, x, X_FIELDS, w->pe + (ue - w->e0 + i) * w->ep->words);
        }
        for (size_t i = 0, f = vf(s, v, V_FACES); i < fl; i++)
            if ((w->fx[uf - w->f0 + i] = field_of(&s->fx.r, f + i, F_CHILD)) >= w->n_v || vf(s, w->fx[uf - w->f0 + i], V_LAST) != field_of(&s->fx.r, f + i, F_PORT))
                refuse("a face whose port is not its vertex's last");
    }
}

static void lay(Simplex *s, Card *card) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    simplex_restore(s);
    if (!ground_in_order(s)) refuse("the medium laid on the card with its ground out of order");
    L->card = card;
    for (size_t k = 0; k < S_SPANS; k++) L->span[k] = card_span(card), L->held[k] = 0;
    o->vx = L->span[S_VX], o->ex = L->span[S_EX], o->fx = L->span[S_FX], o->tally = L->span[S_TALLY];
    o->gsums = L->span[S_GSUMS], o->port_v = L->span[S_PORT_V], o->port_held = L->span[S_PORT_HELD], o->ground = s->ground, o->wave = s->wave, o->epochs = L->span[S_EPOCH];
    size_t n_v = s->n_v, used_e = 0, used_f = 0;
    for (size_t v = 0; v < n_v; v++) { /* the edges' and faces' room in the cores' order, and the most counts */
        size_t el = vf(s, v, V_EDGE_LEN), fl = vf(s, v, V_FACE_LEN);
        used_e = sum(used_e, el ? room_past(el) : 0, "the edges"), used_f = sum(used_f, fl ? room_past(fl) : 0, "the faces");
        if (vf(s, v, V_N) > L->most_n) L->most_n = vf(s, v, V_N);
    }
    if (L->loaded != card) card_load(card, "moment", moment_lanes), L->loaded = card;
    L->deepest = s->max_depth, L->lanes = 0;
    size_t vw[M_FIELDS], ew[X_FIELDS];
    o->ep.words = 1, L->held[S_EX] = words(used_e), L->held[S_FX] = words(used_f);
    widths_needed(s, vw, ew, false), memcpy(L->vwidth, vw, sizeof vw), memcpy(L->ewidth, ew, sizeof ew), L->held[S_EX] = L->held[S_FX] = 0;
    o->vp = pack_of(vw, M_FIELDS), o->ep = pack_of(ew, X_FIELDS);
    L->fresh_v = n_v, vertices_hold(s, n_v), span_holds(L, S_EX, product(used_e, o->ep.words, "the edges")), span_holds(L, S_FX, used_f);
    o->epochs = L->span[S_EPOCH], o->n_v = n_v;
    if (s->epochs) { /* the vertices laid with the epochs they were crossed in, those born since in none */
        s->epochs = room_for(s->epochs, &s->epochs_cap, (n_v << 1) + 1, sizeof *s->epochs);
        for (size_t v = s->epochs_n; v < n_v; v++) s->epochs[v << 1] = NONE, s->epochs[(v << 1) + 1] = 0;
        card_put(card, o->epochs, s->epochs, words(n_v << 1));
    }
    else laid_run(s, "simplex_epochs_clear", n_v);
    /* The vertices, their edges and faces packed in parallel across s->crew in large runs to minimize syncs. */
    size_t run = (size_t)1 << ((SPAN_PLACES >> 1 >> 1) + 1 + 1), e_at = 0, f_at = 0, nil[1] = {0};
    size_t *pv = nought(product(run, o->vp.words, "the vertices"), sizeof *pv), *pe = NULL, *fx = NULL, pe_cap = 0, fx_cap = 0;
    size_t *ue = nought(run, sizeof *ue), *uf = nought(run, sizeof *uf);
    for (size_t v0 = 0; v0 < n_v; v0 += run) {
        size_t n = n_v - v0 < run ? n_v - v0 : run, e0 = e_at, f0 = f_at;
        for (size_t j = 0; j < n; j++) {
            size_t v = v0 + j, el = vf(s, v, V_EDGE_LEN), fl = vf(s, v, V_FACE_LEN);
            ue[j] = e_at, uf[j] = f_at;
            e_at = sum(e_at, el ? room_past(el) : 0, "the edges"), f_at = sum(f_at, fl ? room_past(fl) : 0, "the faces");
        }
        pe = room_for(pe, &pe_cap, product(e_at - e0 ? e_at - e0 : 1, o->ep.words, "the edges"), sizeof *pe);
        fx = room_for(fx, &fx_cap, f_at - f0 ? f_at - f0 : 1, sizeof *fx);
        memset(pe, 0, product(e_at - e0 ? e_at - e0 : 1, o->ep.words, "the edges") * sizeof *pe), memset(fx, 0, (f_at - f0 ? f_at - f0 : 1) * sizeof *fx);
        LayWork lw = {s, &o->vp, &o->ep, v0, e0, f0, n_v, ue, uf, pv, pe, fx};
        crew_run(s->crew, n, lay_part, &lw);
        card_put(card, o->vx + product(product(v0, o->vp.words, "the vertices"), sizeof(size_t), "the vertices"), pv, product(product(n, o->vp.words, "the vertices"), sizeof(size_t), "the vertices"));
        card_put(card, o->ex + product(product(e0, o->ep.words, "the edges"), sizeof(size_t), "the edges"), pe, product(product(e_at - e0, o->ep.words, "the edges"), sizeof(size_t), "the edges"));
        card_put(card, o->fx + product(f0, sizeof(size_t), "the faces"), fx, product(f_at - f0, sizeof(size_t), "the faces"));
    }
    if (!n_v) card_put(card, o->vx, nil, words(0)); /* none: a word of nought, as each was put whole */
    if (!used_e) card_put(card, o->ex, nil, words(0));
    if (!used_f) card_put(card, o->fx, nil, words(0));
    free(ue), free(uf), free(pv), free(pe), free(fx);
    L->deepest = s->max_depth, L->tally_words = (s->tally_len > L->deepest ? s->tally_len : L->deepest + 1) << 1;
    size_t *tally = nought(L->tally_words, sizeof *tally);
    for (size_t d = 0; d < s->tally_len; d++) tally[d << 1] = s->tally[d].once, tally[(d << 1) + 1] = s->tally[d].twice;
    span_holds(L, S_TALLY, L->tally_words), card_put(card, o->tally, tally, words(L->tally_words)), free(tally);
    size_t gl = vf(s, s->ground, V_EDGE_LEN);
    span_holds(L, S_GSUMS, gl), span_holds(L, S_PORT_V, s->n_ports), span_holds(L, S_PORT_HELD, s->n_ports);
    if (gl) card_put(card, o->gsums, s->ground_sums, words(gl));
    if (s->n_ports) card_put(card, o->port_v, s->port_v, words(s->n_ports)), card_put(card, o->port_held, s->port_held, words(s->n_ports));
    for (size_t v = 0, w, t; v < n_v; v++) /* every junction's tube there to be laid */
        if (vf(s, v, V_N)) tube_place(s, v, &w, &t);
    tubes_up(s), lent_tubes_laid(s, s->n_lent_tubes);
    size_t widest = s->act_len > s->prev_len ? s->act_len : s->prev_len, P = s->here + 1 > s->n_waves ? s->here + 1 : s->n_waves;
    for (size_t k = 0; k < s->n_waves; k++) {
        if (s->waves[k].act_len > widest) widest = s->waves[k].act_len;
        if (s->waves[k].prev_len > widest) widest = s->waves[k].prev_len;
    }
    L->widest = widest;
    places_room(s, P, room_past(sum(widest, 1 + 1, "a place's room")));
    size_t lists[L_WORDS] = {0};
    lists[L_DEEPEST] = L->deepest, lists[L_WIDEST] = widest, lists[L_USED_E] = used_e, lists[L_USED_F] = used_f;
    o->lists = card_alloc(card, words(L_WORDS));
    card_put(card, o->lists, lists, words(L_WORDS));
    size_t none[(SPAN_PLACES << 1 << 1) * (SPAN_PLACES >> 1)]; /* no run let go yet, of any room */
    for (size_t k = 0; k < sizeof none / sizeof *none; k++) none[k] = NONE;
    o->free = card_alloc(card, sizeof none), card_put(card, o->free, none, sizeof none);
    stretches_laid(s);
}

typedef struct { /* a part of the vertices brought back: their words off the card, their edges (packed) and faces gathered, each
                  * one's runs on the cores and where its gathered ones begin */
    Simplex *s;
    size_t *vx;
    size_t *ex, *fx;
    size_t from, *at, *st;
    const Pack *ep;
} Back;

static void back_part(void *ctx, size_t core, size_t a, size_t z) { /* the part's vertices a..z laid in their records */
    Back *b = ctx;
    Simplex *s = b->s;
    (void)core;
    for (size_t j = a; j < z; j++) {
        const size_t *r = b->vx + j * M_FIELDS;
        size_t v = b->from + j, el = r[M_EDGE_LEN], fl = r[M_FACE_LEN], eo = b->at[j << 1], fo = b->at[(j << 1) + 1], top = NONE;
        size_t sorted = r[M_SORTED] < el ? r[M_SORTED] : el, nt = el - sorted, *tail = nt ? nought(nt * (1 + 1 + 1), sizeof *tail) : NULL;
        field_set(&s->vx, v, V_DEPTH, r[M_DEPTH]), field_set(&s->vx, v, V_LAST, r[M_LAST]), field_set(&s->vx, v, V_N, r[M_N]);
        field_set(&s->vx, v, V_EDGES, eo), field_set(&s->vx, v, V_EDGE_LEN, el);
        field_set(&s->vx, v, V_FACES, fo), field_set(&s->vx, v, V_FACE_LEN, fl);
        for (size_t i = 0, x[X_FIELDS]; i < el; i++) { /* the card's run in its ports' order, its tail put in order aside */
            unpacked(b->ep, b->ex + b->st[j << 1] + i * b->ep->words, X_FIELDS, 0, x);
            if (i == r[M_TOP]) top = x[X_PORT];
            if (i < sorted) {
                field_set(&s->ex.r, eo + i, E_PORT, x[X_PORT]), field_set(&s->ex.r, eo + i, E_COUNT, x[X_COUNT]);
                field_set(&s->ex.r, eo + i, E_EPOCH, x[X_EPOCH]);
                continue;
            }
            size_t at = i - sorted, w = 1 + 1 + 1;
            for (; at && tail[(at - 1) * w] > x[X_PORT]; at--)
                for (size_t q = 0; q < w; q++) tail[at * w + q] = tail[(at - 1) * w + q];
            tail[at * w] = x[X_PORT], tail[at * w + 1] = x[X_COUNT], tail[at * w + 1 + 1] = x[X_EPOCH];
        }
        for (size_t k = el, in = sorted, t = nt, w = 1 + 1 + 1; t; k--) /* the tail merged in from the back, as the cores keep them */
            if (in && field_of(&s->ex.r, eo + in - 1, E_PORT) > tail[(t - 1) * w]) records_move(&s->ex.r, eo + k - 1, eo + in - 1, 1), in--;
            else {
                const size_t *x = tail + (t - 1) * w;
                field_set(&s->ex.r, eo + k - 1, E_PORT, x[0]), field_set(&s->ex.r, eo + k - 1, E_COUNT, x[1]), field_set(&s->ex.r, eo + k - 1, E_EPOCH, x[1 + 1]), t--;
            }
        size_t at = 0;
        while (at < el && field_of(&s->ex.r, eo + at, E_PORT) != top) at++;
        field_set(&s->vx, v, V_TOP, at < el ? at : 0), free(tail);
        for (size_t i = 0; i < fl; i++) field_set(&s->fx.r, fo + i, F_CHILD, b->fx[b->st[(j << 1) + 1] + i]);
    }
}

static void ports_part(void *ctx, size_t core, size_t a, size_t z) { /* each face's port, its vertex's last */
    Simplex *s = ctx;
    (void)core;
    for (size_t v = a; v < z; v++)
        for (size_t i = 0, fo = vf(s, v, V_FACES); i < vf(s, v, V_FACE_LEN); i++)
            field_set(&s->fx.r, fo + i, F_PORT, vf(s, field_of(&s->fx.r, fo + i, F_CHILD), V_LAST));
}

/* The medium brought back to the cores: its vertices, their edges and faces laid in runs again, the tallies, the ground's sums, the
 * tubes and each place's wave; what the card's face sweep and her writing laid from it, laid again when next asked. */
static void take_back(Simplex *s) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    Card *card = L->card;
    grow_drain(s);
    card_wait(card);
    lanes_retire(L);
    size_t lists[L_WORDS], n_v = s->n_v;
    card_get(card, lists, o->lists, words(L_WORDS));
    /* Exact deterministic packed pool extents via simplex_pack_rooms so s->vx bit-widths
     * never vary with GPU free-list scheduling or compute capability. */
    size_t pack = (size_t)1 << (SPAN_PLACES >> 1 >> 1 >> 1), packs = (n_v + pack - 1) / pack;
    size_t det_e = 0, det_f = 0;
    if (packs) {
        size_t *rooms = nought((packs << 1) + 1, sizeof *rooms);
        o->n_v = n_v, o->cblock = pack, o->cbins = card_alloc(card, words((packs << 1) + 1));
        laid_run(s, "simplex_pack_rooms", packs);
        card_get(card, rooms, o->cbins, words(packs << 1));
        card_free(card, o->cbins), o->cbins = 0;
        for (size_t r = 0; r < packs; r++)
            det_e = sum(det_e, rooms[r << 1], "the edges"), det_f = sum(det_f, rooms[(r << 1) + 1], "the faces");
        free(rooms);
    }
    records_free(&s->vx), blocks_free(&s->ex), blocks_free(&s->fx);
    s->vx = records_of(V_FIELDS, (size_t)1 << V_LAST);
    s->ex = (Blocks){.r = records_of(E_FIELDS, 0)}, s->fx = (Blocks){.r = records_of(F_FIELDS, 0)};
    s->ex_shared = 0, s->ex_clean = false, s->flow_valid = false;
    s->n_edges = s->n_faces = 0;
    size_t np = s->n_ports, most = sum(L->most_n, 1, "the most counts"), part = (n_v >> (1 + 1 + 1 + 1 + 1)) + 1; /* 32 coarse chunks instead of 256 tiny syncs */
    size_t field[] = {V_DEPTH, lists[L_DEEPEST], V_N, most, V_EDGES, det_e, V_EDGE_LEN, np, V_FACES, det_f, V_FACE_LEN, np, V_TOP, np, V_LAST, np};
    for (size_t k = 0; k < sizeof field / sizeof *field; k += 1 + 1) field_room(&s->vx, field[k], field[k + 1]); /* size before allocating n_v */
    records_add(&s->vx, n_v);
    field_room(&s->ex.r, E_PORT, np), field_room(&s->ex.r, E_COUNT, most), field_room(&s->ex.r, E_EPOCH, sum(s->moments >> EPOCH_PLACES, 1, "an epoch")), field_room(&s->fx.r, F_CHILD, n_v), field_room(&s->fx.r, F_PORT, np);
    Back b = {s, nought(product(part, M_FIELDS, "the vertices"), sizeof(size_t)), NULL, NULL, 0, nought(part << 1, sizeof(size_t)),
              nought(part << 1, sizeof(size_t)), &o->ep};
    size_t *pv = nought(product(part, o->vp.words, "the vertices"), sizeof *pv);
    size_t se_cap = 0, sf_cap = 0;
    o->stage_at = card_alloc(card, words(part << 1)), o->stage_e = o->stage_f = 0;
    for (size_t from = 0; from < n_v; from += part) {
        size_t to = from + part < n_v ? from + part : n_v, ne = 0, nf = 0;
        card_get(card, pv, o->vx + product(product(from, o->vp.words, "the vertices"), sizeof(size_t), "the vertices"), words(product(to - from, o->vp.words, "the vertices")));
        for (size_t v = from; v < to; v++) unpacked(&o->vp, pv + (v - from) * o->vp.words, M_FIELDS, V_NONE, b.vx + (v - from) * M_FIELDS);
        for (size_t v = from; v < to; v++) { /* each run's room, in the vertices' order, and where its runs gather */
            const size_t *r = b.vx + (v - from) * M_FIELDS;
            b.at[(v - from) << 1] = r[M_EDGE_LEN] ? blocks_take(&s->ex, room_past(r[M_EDGE_LEN])) : 0;
            b.at[((v - from) << 1) + 1] = r[M_FACE_LEN] ? blocks_take(&s->fx, room_past(r[M_FACE_LEN])) : 0;
            b.st[(v - from) << 1] = ne, b.st[((v - from) << 1) + 1] = nf;
            ne = sum(ne, product(r[M_EDGE_LEN], o->ep.words, "the edges"), "the edges"), nf = sum(nf, r[M_FACE_LEN], "the faces");
            s->n_edges += r[M_EDGE_LEN], s->n_faces += r[M_FACE_LEN];
        }
        card_put(card, o->stage_at, b.st, words((to - from) << 1));
        if (ne > se_cap) {
            if (se_cap) card_free(card, o->stage_e);
            se_cap = room_past(ne), o->stage_e = card_alloc(card, words(se_cap));
        }
        if (nf > sf_cap) {
            if (sf_cap) card_free(card, o->stage_f);
            sf_cap = room_past(nf), o->stage_f = card_alloc(card, words(sf_cap));
        }
        o->from = from, o->to = to, laid_run(s, "simplex_moment_stage", to - from); /* the part's runs gathered on the card */
        b.ex = resized(b.ex, ne ? ne : 1, sizeof *b.ex), b.fx = resized(b.fx, nf ? nf : 1, sizeof *b.fx);
        if (ne) card_get(card, b.ex, o->stage_e, words(ne));
        if (nf) card_get(card, b.fx, o->stage_f, words(nf));
        b.from = from, crew_run(s->crew, to - from, back_part, &b);
    }
    if (se_cap) card_free(card, o->stage_e), o->stage_e = 0;
    if (sf_cap) card_free(card, o->stage_f), o->stage_f = 0;
    card_free(card, o->stage_at);
    free(b.vx), free(b.at), free(b.st), free(b.ex), free(b.fx), free(pv), room_given_back();
    crew_run(s->crew, n_v, ports_part, s);
    s->max_depth = lists[L_DEEPEST];
    (void)tally_at(s, s->max_depth);
    size_t *tally = nought(s->tally_len << 1, sizeof *tally);
    card_get(card, tally, o->tally, words(s->tally_len << 1));
    s->epochs = room_for(s->epochs, &s->epochs_cap, (n_v << 1) + 1, sizeof *s->epochs), card_get(card, s->epochs, o->epochs, words(n_v << 1));
    if (s->n_ports) card_get(card, s->port_held, o->port_held, words(s->n_ports)); /* each port's holders, as the card counted them */
    s->epochs_n = n_v;
    for (size_t d = 0; d < s->tally_len; d++) s->tally[d] = (Tally){tally[d << 1], tally[(d << 1) + 1]};
    free(tally);
    size_t gl = vf(s, s->ground, V_EDGE_LEN);
    s->ground_sums = room_for(s->ground_sums, &s->ground_sums_cap, gl, sizeof *s->ground_sums);
    if (gl) card_get(card, s->ground_sums, o->gsums, words(gl));
    tubes_down(s), lent_tubes_down(s);
    size_t P = L->places, cap = o->cap, pc = product(P, cap, "the places' waves"), *act = nought(pc, sizeof *act), *prev = nought(pc, sizeof *prev);
    size_t *alen = nought(P, sizeof *alen), *plen = nought(P, sizeof *plen);
    card_get(card, act, o->act, words(P * cap)), card_get(card, prev, o->prev, words(P * cap));
    card_get(card, alen, o->alen, words(P)), card_get(card, plen, o->plen, words(P));
    if (P > s->n_waves) {
        s->waves = room_for(s->waves, &s->waves_cap, P, sizeof *s->waves);
        memset(s->waves + s->n_waves, 0, (P - s->n_waves) * sizeof *s->waves);
        s->n_waves = P;
    }
    if (s->card) {
        s->wave_cap = room_past(n_v);
        s->v_wave = resized(s->v_wave, s->wave_cap, sizeof *s->v_wave), s->prev_wave = resized(s->prev_wave, s->wave_cap, sizeof *s->prev_wave);
        memset(s->v_wave, 0, s->wave_cap * sizeof *s->v_wave), memset(s->prev_wave, 0, s->wave_cap * sizeof *s->prev_wave);
    }
    for (size_t k = 0; k < P; k++) {
        bool here = k == s->here;
        size_t **a = here ? &s->act_list : &s->waves[k].act, **b = here ? &s->prev_list : &s->waves[k].prev;
        size_t *ac = here ? &s->act_cap : &s->waves[k].act_cap, *bc = here ? &s->prev_cap : &s->waves[k].prev_cap;
        *a = room_for(*a, ac, alen[k] + 1, sizeof **a), *b = room_for(*b, bc, plen[k] + 1, sizeof **b);
        memcpy(*a, act + k * cap, alen[k] * sizeof **a), memcpy(*b, prev + k * cap, plen[k] * sizeof **b);
        if (here) s->act_len = alen[k], s->prev_len = plen[k];
        else s->waves[k].act_len = alen[k], s->waves[k].prev_len = plen[k];
        if (!here && s->card) {
            Place *w = &s->waves[k];
            w->act_wave = room_for(w->act_wave, &w->act_wave_cap, alen[k] + 1, sizeof *w->act_wave);
            for (size_t i = 0; i < alen[k]; i++) w->act_wave[i] = s->wave;
        }
    }
    free(act), free(prev), free(alen), free(plen);
    stretches_down(s);
    bf_grow(&s->act_v, n_v), bf_grow(&s->prev_act_v, n_v), bf_clear(&s->act_v), bf_clear(&s->prev_act_v);
    for (size_t i = 0; i < s->act_len; i++) {
        bf_set(&s->act_v, s->act_list[i]);
        if (s->v_wave) s->v_wave[s->act_list[i]] = s->wave;
    }
    for (size_t i = 0; i < s->prev_len; i++) bf_set(&s->prev_act_v, s->prev_list[i]);
    laid_free(s);
    if (s->face) { /* the faces as they were born, laid out again */
        free(s->face), free(s->u0_head);
        s->face = NULL, s->u0_head = NULL, s->face_cap = s->link_cap = 0;
        (void)simplex_faces(s);
    }
    s->card_dirty = true;
}

void simplex_lay(Simplex *s, Card *card) {
    if (card == s->laid.parent_card && (card || !s->laid.card)) return;
    if (s->laid.card) {
        Card *was = s->laid.card;
        bool owned = s->laid.own_stream != NULL;
        size_t prev = card_io_tag(was, CARD_IO_TAKE_BACK);
        take_back(s);
        if (!owned) card_io_tag(was, prev);
    }
    if (card) {
        Card *use = card;
        if (s->forgets && !card_stands_in(card)) {
            use = card_stream(card);
            card_rollup_to(use, card);
            s->laid.own_stream = use;
        }
        s->laid.parent_card = card;
        size_t prev = card_io_tag(use, CARD_IO_LAY);
        lay(s, use);
        card_io_tag(use, prev);
    }
}


/* A moment heard on the card: the ports first heard made, each lane's listening, the changes met in the places' order, and the
 * waves moved on; the lists and what each lane heard read back once, for the room the runs that move need and for the mouth. */
/* This moment's tellings to the card: each lane's first and how many, each telling's whose, row and least, the rows; and room for
 * the junctions told, nought told yet. */
static void told_sent(Simplex *s, size_t n, const size_t *place) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    size_t io_prev = card_io_tag(L->card, CARD_IO_TELL);
    size_t np = o->np, N = L->n_tell_h, M = o->most_told;
    size_t raw_tell = product(N, TELL_WORDS + 1, "the tellings");
    size_t raw_rows = product(L->n_rows, np, "the tellings");
    size_t in_w = sum(raw_tell, raw_rows, "the tellings");
    size_t dev_w = sum(in_w, sum(n << 1, product(N, TELL_WORDS, "the tellings"), "the tellings"), "the tellings");
    pin_room(L->card, &L->tell_pin, &L->tell_pin_cap, in_w);
    size_t *b = L->tell_pin;
    for (size_t t = 0, i = 0; t < N; t++) {
        size_t pl = L->tell_h[t * (TELL_WORDS + 1)];
        while (place[i] < pl) i++;
        if (i >= n || place[i] != pl) refuse("a telling to a place out of the moment's order");
        b[t * (TELL_WORDS + 1)] = i;
        memcpy(b + t * (TELL_WORDS + 1) + 1, L->tell_h + t * (TELL_WORDS + 1) + 1, TELL_WORDS * sizeof *b);
    }
    if (raw_rows) memcpy(b + raw_tell, L->rows_h, raw_rows * sizeof *b);
    span_holds(L, S_TELL, dev_w), card_send(L->card, L->span[S_TELL], b, words(in_w));
    o->n_tell = N;
    o->tell_in = L->span[S_TELL];
    o->tell_rows = o->tell_in + words(raw_tell);
    o->tell_off = o->tell_rows + words(raw_rows);
    o->tell_n = o->tell_off + words(n);
    o->tell = o->tell_n + words(n);
    size_t room = 0;
    o->told_n = carve(&room, n), o->told_rec = carve(&room, product(product(n, M, "what is told"), J_WORDS, "what is told"));
    o->told_then = carve(&room, product(product(n, M, "what is told"), M, "what is told")), o->told_flowed = carve(&room, product(n, M, "what is told"));
    o->told_flow = carve(&room, product(n, np, "what is told"));
    o->told_held = carve(&room, product(n, sum(o->cap, 1, "what is told"), "what is told")), o->told_left = carve(&room, n), o->told_y = carve(&room, n);
    span_holds(L, S_TOLD, room / sizeof(size_t));
    size_t *field[] = {&o->told_n, &o->told_rec, &o->told_then, &o->told_flowed, &o->told_flow, &o->told_held, &o->told_left, &o->told_y};
    for (size_t f = 0; f < sizeof field / sizeof *field; f++) *field[f] += L->span[S_TOLD];
    L->n_tell_h = L->n_rows = 0; /* told for one moment (tell_off/tell_n/told_n cleared on-card in simplex_moment_lanes) */
    card_io_tag(L->card, io_prev);
}

/* A laid moment in two halves: launched (its kernels up to the asks, none waited on) and finished (the asks read back, the edges
 * and faces made, the counts, the tops, and what each place heard), so that the host's own work may go on while the card works. */
static void moment_launched(Simplex *s, size_t n, const size_t *place, const size_t *sym) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    Card *card = L->card;
    size_t np = s->n_ports;
    if (!n) return;
    places_room(s, place[n - 1] + 1, room_past(sum(L->widest, 1 + 1, "a place's room")));
    for (size_t i = 0; i < n; i++) {
        size_t sy = sym[i];
        if (sy >= s->port_of_len || s->port_of[sy] == NONE) (void)simplex_ensure_port(s, sy);
    }
    grow_drain(s);
    lanes_room(s, n);
    size_t *h = L->h;
    const size_t *po = s->port_of;
    size_t y_half = SPAN_PLACES >> 1, port_bits = y_half - 1;
    bool pack_y = s->n_ports < ((size_t)1 << port_bits) && place[n - 1] < ((size_t)1 << y_half);
    if (pack_y) {
        bool has_sk = s->lane_skip && s->lane_skip_n >= n;
        for (size_t i = 0; i < n; i++) {
            size_t sk = has_sk && s->lane_skip[i] ? (size_t)1 : 0;
            h[i] = po[sym[i]] | (sk << port_bits) | (place[i] << y_half);
        }
    } else {
        for (size_t i = 0; i < n; i++) h[i] = po[sym[i]], h[n + i] = place[i];
    }
    L->most_n = sum(L->most_n, n, "the most counts");
    packs_hold(s); /* each field's places enough for the moment */
    vertices_hold(s, sum(s->n_v, n, "the vertices"));
    span_holds(L, S_GSUMS, s->n_ports), span_holds(L, S_PORT_V, s->n_ports), span_holds(L, S_PORT_HELD, s->n_ports);
    size_t tw = (L->deepest + 1 + 1) << 1;
    if (tw > L->tally_words) { /* a depth's tallies start at nought */
        span_holds(L, S_TALLY, tw);
        size_t *zero = nought(tw - L->tally_words, sizeof *zero);
        card_put(card, o->tally + words(L->tally_words), zero, words(tw - L->tally_words));
        free(zero);
        L->tally_words = tw;
    }
    if (tube_side(L->most_n) > o->tube_p || tube_side(sum(L->deepest, 1, "a depth")) > o->tube_d) tubes_widened(s);
    o->places = n, o->np = np, o->ports = s->n_ports, o->n_v = s->n_v, o->n_lent = L->n_lend, o->most_told = 0, o->n_tell = 0;
    o->epoch = s->moments >> EPOCH_PLACES, o->epochs = L->span[S_EPOCH]; /* an epoch: a byte's places of moments */
    o->inflect_bin = s->inflect_bin ? 1 : 0;
    o->y_packed = pack_y ? 1 : 0;
    for (size_t t = 0, i = 0, c = 0; t < L->n_tell_h; t++) { /* the most tellings a lane has */
        while (i < n && place[i] < L->tell_h[t * (TELL_WORDS + 1)]) i++, c = 0;
        if (i == n || place[i] != L->tell_h[t * (TELL_WORDS + 1)]) refuse("a telling to a place the moment does not hear");
        if (++c > o->most_told) o->most_told = c;
    }
    if (L->n_lend || o->most_told) { /* compact JIN_WORDS upload, unpacked on-card by simplex_moment_lent_unpack */
        size_t half = SPAN_PLACES >> 1, mask = ((size_t)1 << half) - 1;
        size_t R = L->n_lend, W_in = L->n_lend_w, W_out = L->n_lend_w_out;
        size_t in_w = sum(product(R, JIN_WORDS, "what is lent"), W_in, "what is lent");
        size_t told = product(product(n, o->most_told, "what is told"), sum(np << 1, 1, "what is told"), "what is told");
        size_t dev_w = sum(in_w, sum(R ? (n << 1) : 0, sum(product(R, J_WORDS, "what is lent"), sum(W_out, told, "what is lent"), "what is lent"), "what is lent"), "what is lent");
        size_t io_prev = card_io_tag(card, CARD_IO_LENT);
        span_holds(L, S_LENT, dev_w);
        if (R) {
            for (size_t r = 0, i = 0; r < R; r++) {
                size_t pl = L->lend[r * JIN_WORDS + JIN_PL_TUBE] & mask;
                while (i < n && place[i] < pl) i++;
                if (i == n || place[i] != pl) refuse("a junction lent to a place out of the moment's order");
                L->lend[r * JIN_WORDS + JIN_PL_TUBE] = i | (L->lend[r * JIN_WORDS + JIN_PL_TUBE] & ~mask);
            }
            pin_room(card, &L->lend_h, &L->lend_h_cap, in_w);
            memcpy(L->lend_h, L->lend, R * JIN_WORDS * sizeof *L->lend);
            if (W_in) memcpy(L->lend_h + R * JIN_WORDS, L->lend_w, W_in * sizeof *L->lend_w);
            card_send(card, L->span[S_LENT], L->lend_h, words(in_w));
        }
        card_io_tag(card, io_prev);
        o->lent_in = L->span[S_LENT];
        o->lent_win = o->lent_in + words(product(R, JIN_WORDS, "what is lent"));
        o->lent_off = o->lent_win + words(W_in);
        o->lent_n = o->lent_off + words(R ? n : 0);
        o->lent = o->lent_n + words(R ? n : 0);
        o->lent_w = o->lent + words(product(R, J_WORDS, "what is lent"));
        o->told_w = W_out;
        L->n_lend = L->n_lend_w = L->n_lend_w_out = 0; /* lent for one moment */
    }
    bool told_has_rows = L->n_rows > 0;
    if (o->most_told) told_sent(s, n, place);
    if (o->n_str && product(L->lanes, o->n_str, "the lanes' stretches") > L->str_lanes) { /* each lane's stretches this moment */
        if (L->str_lanes) card_free(card, o->str_lane);
        L->str_lanes = product(L->lanes, o->n_str, "the lanes' stretches");
        o->str_lane = card_alloc(card, words(product(L->str_lanes, T_WORDS, "the lanes' stretches")));
    }
    size_t io_step = card_io_tag(card, CARD_IO_STEP);
    card_send(card, o->y, h, words(pack_y ? n : (n << 1)));
    card_io_tag(card, io_step);
    laid_run(s, "simplex_moment_lanes", n); /* clears lent_off/lent_n & told_n on-card, builds path lane map */
    if (o->n_lent || o->most_told) laid_run(s, "simplex_moment_unpack", sum(o->n_lent, o->most_told ? o->n_tell : 0, "unpack"));
    size_t path_lanes = product(n, o->cap + 1, "the lanes' room");
    o->n_lanes = path_lanes;
    laid_run_most(s, "simplex_moment_order", path_lanes); /* each place's path in order, told and walked */
    for (o->told_round = 0; o->told_round < o->most_told; o->told_round++) { /* told in turn */
        laid_run(s, "simplex_moment_told_meet", n);
        if (told_has_rows)
            laid_run_most(s, "simplex_moment_told_flow", product(n, np, "what is told")), laid_run(s, "simplex_moment_told_rec", n);
    }
    o->stride = (size_t)1 << (places_of(n) >> 1); /* the ranking's blocks: about as many as the lanes in each */
    laid_run(s, "simplex_moment_path", n);
    laid_run_most(s, "simplex_moment_flows", path_lanes), laid_run(s, "simplex_moment_heard", n), laid_run(s, "simplex_moment_count", n), laid_run(s, "simplex_moment_faces", n);
    laid_run(s, "simplex_moment_blocks", n / o->stride + 1), laid_run(s, "simplex_moment_rank", n);
    laid_run(s, "simplex_moment_divide", n);
    size_t asks = product(n, o->cap + 1 + 1, "the lanes' room");
    laid_run(s, "simplex_moment_firsts", sum(asks, n, "the lanes' room")); /* the asks */
    laid_run(s, "simplex_moment_need", sum(asks, n, "the lanes' room"));
    size_t fblk = n / o->stride + 1, eblk = asks / o->stride + 1;
    o->from = fblk;
    laid_run(s, "simplex_moment_efblocks", sum(fblk, eblk, "the blocks"));
    laid_run(s, "simplex_moment_efrank", sum(n, asks, "the ranks"));
    L->pend_n = n;
}

static void moment_fetch(Simplex *s) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    Card *card = L->card;
    size_t io_prev = card_io_tag(card, CARD_IO_STEP);
    size_t n = L->pend_n, *h = L->h, *lists = h + (n << 1), *heard_h = lists + L_WORDS;
    card_fetch(card, lists, o->lists, words(L_WORDS)), card_fetch(card, heard_h, o->heard, words(product(n, H_WORDS, "the heard")));
    card_io_tag(card, io_prev);
}

static void moment_finish_after_wait(Simplex *s, Heard *out) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    Card *card = L->card;
    size_t n = L->pend_n, *h = L->h, *lists = h + (n << 1), *heard_h = lists + L_WORDS;
    span_holds(L, S_EX, product(sum(lists[L_USED_E], lists[L_NEED_E], "the edges"), o->ep.words, "the edges"));
    span_holds(L, S_FX, sum(lists[L_USED_F], lists[L_NEED_F], "the faces"));
    packs_hold(s); /* and the runs' places, as the pools have grown */
    size_t aside = product(lists[L_ELANES], sum(o->ep.words, 1, "the edges"), "the edges"); /* the old edges copied aside, then the
                                                                                            * tails' and new ports in order */
    if (aside > L->edge_room) {
        if (L->edge_room) card_free(card, o->edge_tmp);
        L->edge_room = room_past(aside), o->edge_tmp = card_alloc(card, words(L->edge_room));
    }
    laid_run(s, "simplex_moment_made", sum(lists[L_ETOUCH], lists[L_FTOUCH], "the asked"));
    if (lists[L_FLANES] > L->face_room) { /* room for the old faces copied aside */
        if (L->face_room) card_free(card, o->face_tmp);
        L->face_room = room_past(lists[L_FLANES]), o->face_tmp = card_alloc(card, words(L->face_room));
    }
    size_t ef_lanes = sum(lists[L_ELANES], lists[L_FLANES], "ef lanes");
    laid_run(s, "simplex_moment_efcopy", ef_lanes);
    laid_run(s, "simplex_moment_etail_fmerge", ef_lanes);
    laid_run(s, "simplex_moment_emerge_onward", sum(lists[L_ELANES], product(n, o->cap, "the lanes"), "emerge onward"));
    laid_run(s, "simplex_moment_place", lists[L_REQ]);
    size_t moving = sum(lists[L_ETOUCH], lists[L_FTOUCH], "the asked"), lanes = lists[L_REQ] > n ? lists[L_REQ] : n;
    laid_run(s, "simplex_moment_move", moving > lanes ? moving : lanes);
    laid_run(s, "simplex_moment_tops", sum(product(n, o->cap + 1, "the lanes"), lists[L_REQ], "the counted"));
    laid_run(s, "simplex_moment_touched", sum(lists[L_TOUCHED], lists[L_REQ], "the counted"));
    if (lists[L_ELANES]) {
        size_t egroups = (lists[L_ELANES] - 1) / SPAN_PLACES + 1;
        laid_run(s, "simplex_moment_esums_local", egroups);
        laid_run(s, "simplex_moment_esums_top", egroups);
    }
    s->n_v = sum(s->n_v, lists[L_BORN], "the vertices"), s->births += lists[L_BORN], s->n_faces += lists[L_BORN];
    L->deepest = lists[L_DEEPEST], L->widest = lists[L_WIDEST];
    if (s->contexts) { /* each place's count of active vertices, for a knower that reads them */
        size_t need = sum(L->places, L->places, "the places' room");
        if (need > L->act_h_room) {
            if (L->act_h_room) card_unhost(card, L->act_h);
            L->act_h_room = room_past(need), L->act_h = card_host(card, words(L->act_h_room));
        }
        card_fetch(card, L->act_h, o->alen, words(L->places));
        card_fetch(card, lists + L_GROW, o->lists + words(L_GROW), words(1)), card_wait(card);
        size_t P = L->places, all = 0;
        for (size_t k = 0; k < P; k++) L->act_h[P + k] = all, all = sum(all, L->act_h[k], "the active vertices");
        need = sum(P + P, all, "the places' room");
        if (need > L->act_h_room) {
            size_t *was = L->act_h;
            L->act_h = card_host(card, words(room_past(need))), memcpy(L->act_h, was, words(P + P)), card_unhost(card, was);
            L->act_h_room = room_past(need);
        }
        if (P + all > o->pack_room) {
            if (o->pack_room) card_free(card, o->pack_at);
            o->pack_room = room_past(P + all), o->pack_at = card_alloc(card, words(o->pack_room)), o->pack = o->pack_at + words(P);
        }
        o->pack = o->pack_at + words(P), o->packs = P, card_send(card, o->pack_at, L->act_h + P, words(P));
        laid_run(s, "simplex_moment_pack", P), card_fetch(card, L->act_h + P + P, o->pack, words(all)), card_wait(card);
        L->act_p = P;
        if (lists[L_GROW]) tubes_grown(s); /* a row some junction outgrew, longer before the next moment */
    } else {
        size_t io_prev = card_io_tag(card, CARD_IO_STEP);
        card_fetch(card, lists + L_GROW, o->lists + words(L_GROW), words(1));
        card_io_tag(card, io_prev);
        L->grow_off = (n << 1) + L_GROW, L->grow_gen = card_mark(card), L->grow_pending = true;
    }
    size_t half = SPAN_PLACES >> 1, mask32 = ((size_t)1 << half) - 1;
    size_t port_mask = ((size_t)1 << (half - 1)) - 1;
    size_t best_mask = ((size_t)1 << (half - (1 + 1))) - 1;
    size_t fy_full = (size_t)1 << (SPAN_PLACES - (1 + 1)), most_full = (size_t)1 << (SPAN_PLACES - 1);
    for (size_t i = 0; i < n; i++) { /* the mouth crossed by each place in turn */
        const size_t *hd = heard_h + i * H_WORDS;
        size_t fl = hd[H_FLOW_LO], mb = hd[H_MOST_BEST];
        size_t fy = (mb & fy_full) ? o->wave : (fl & mask32);
        size_t lo = fl >> half;
        size_t most = (mb & most_full) ? o->wave : (mb & mask32);
        size_t bp = (mb >> half) & best_mask;
        size_t best = bp == best_mask ? NONE : bp;
        size_t yp = o->y_packed ? (h[i] & port_mask) : h[i];
        out[i] = (Heard){best != NONE ? s->port_sym[best] : NONE, fy, most};
        if (fy) push(s, lo, fy);
        heard(s, yp, best, fy);
    }
    s->steps = sum(s->steps, n, "the steps"), s->moments++;
    s->heard_flow = out[n - 1].flow, s->most_flow = out[n - 1].most;
}

static void moment_finished(Simplex *s, Heard *out) {
    moment_fetch(s);
    card_wait(s->laid.card);
    moment_finish_after_wait(s, out);
}

static void retire_laid(Simplex *s, const size_t *places, size_t n) {
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    Card *card = L->card;
    size_t m = 0;
    for (size_t i = 0; i < n; i++)
        if (places[i] < L->places) m++;
    if (!m) return;
    if (L->retire_gen) card_wait_for(card, L->retire_gen);
    lanes_room(s, m);
    pin_room(card, &L->retire_h, &L->retire_cap, m);
    size_t *h = L->retire_h, w = 0;
    for (size_t i = 0; i < n; i++)
        if (places[i] < L->places) h[w++] = places[i];
    card_send(card, o->y, h, words(m));
    o->places = m, o->packs = L->places;
    laid_run(s, "simplex_moment_retire", m);
    L->retire_gen = card_mark(card);
}

void simplex_laid_probe(Simplex *s, size_t n_fibers, size_t stride, size_t *act, size_t *meta, size_t *out) {
    if (!s->laid.card) refuse("laid probe on a medium not laid on the card");
    if (!n_fibers || !stride) return;
    Laid *L = &s->laid;
    MomentOps *o = &L->o;
    Card *card = L->card;
    grow_drain(s);
    size_t act_w = product(n_fibers, stride, "probe acts");
    size_t meta_w = n_fibers << 1 << 1;
    size_t out_w = product(n_fibers, (1 << 1 << 1) + 1, "probe outs");
    o->stage_at = card_alloc(card, words(act_w));
    o->stage_e = card_alloc(card, words(meta_w));
    o->stage_f = card_alloc(card, words(out_w));
    card_put(card, o->stage_at, act, words(act_w));
    card_put(card, o->stage_e, meta, words(meta_w));
    o->from = n_fibers, o->to = stride, o->np = s->n_ports, o->ports = s->n_ports, o->n_v = s->n_v;
    laid_run(s, "simplex_moment_probe", n_fibers);
    card_get(card, out, o->stage_f, words(out_w));
    card_get(card, act, o->stage_at, words(act_w));
    card_get(card, meta, o->stage_e, words(meta_w));
    card_free(card, o->stage_at), card_free(card, o->stage_e), card_free(card, o->stage_f);
    o->stage_at = o->stage_e = o->stage_f = 0;
}

/* ---- her writing on the card ------------------------------------------------------------------------------------------- */

void simplex_write_on(Simplex *s, Card *card) {
    /* These arrays belong to the old device. A question can
     * detach after a saying has already used that device. */
    if (s->writes.card != card) writes_free(s), s->writes = (Writes){0};
    s->writes.card = card;
    if (card && card != s->card) card_load(card, "simplex", simplex_lanes);
}

static void writes_launch(Simplex *s, const char *kernel, size_t lanes, WriteOps *o) {
    void *args[] = {o};
    card_run(s->writes.card, kernel, lanes, args);
}

static void card_room(Card *c, size_t *a, size_t *b, size_t *cap, size_t need) { /* room on the card for `need` in each, kept */
    if (need <= *cap) return;
    if (*cap) card_free(c, *a), card_free(c, *b);
    *cap = room_past(need), *a = card_alloc(c, *cap * sizeof(size_t)), *b = card_alloc(c, *cap * sizeof(size_t));
}

static void room_free(Writes *w) { /* the room laid a port and a stretch each */
    if (!w->card || !w->ports) return;
    size_t held[] = {w->flow, w->drive, w->tilt, w->ground_run, w->blocks, w->red, w->stretch_run, w->stretch_len, w->stretch_deal, w->weigh_key};
    for (size_t i = 0; i < sizeof held / sizeof *held; i++) card_free(w->card, held[i]);
}

static void writes_free(Simplex *s) {
    Writes *w = &s->writes;
    room_free(w);
    if (w->card && w->sparse) card_free(w->card, w->sp_port), card_free(w->card, w->sp_flow);
    if (w->card && w->gathers) card_free(w->card, w->gather), card_free(w->card, w->gathered);
    if (w->card && w->weight_cap) card_free(w->card, w->weight);
    free(w->key), free(w->sp_port_h), free(w->sp_flow_h), free(w->run_h);
}

/* A depth's discount, as deal_of reads it. */
static void discount(size_t once, size_t twice, size_t *den, size_t *disc) {
    *den = sum(once, twice << 1, "a depth's tallies"), *disc = once;
    if (!*disc) *den = 1, *disc = 1; /* none holding one count: one count held back */
}

/* Counts' discounted runs before each of np ports, a port of no count adding nothing, as junction() runs them: into run_h. */
static void runs_of(Writes *w, const size_t *count, size_t len, size_t np, size_t once, size_t twice) {
    size_t den, disc, run = 0;
    discount(once, twice, &den, &disc);
    w->run_h = room_for(w->run_h, &w->run_cap, np + 1, sizeof *w->run_h), w->run_h[0] = 0;
    for (size_t p = 0; p < np; p++) {
        size_t c = p < len ? count[p] : 0;
        if (c) run = sum(run, owed(&(Deal){.den = den, .disc = disc}, c), "a junction's run");
        w->run_h[p + 1] = run;
    }
}

/* The ground's and each stretch's discounted counts before each port, laid on the card again where hearing has changed them. */
static void writes_lay(Simplex *s) {
    Writes *w = &s->writes;
    Card *c = w->card;
    size_t np = s->n_ports, g = s->ground, ns = s->n_stretch, glen = vf(s, g, V_EDGE_LEN), fields = 1 + 1 + 1 + 1 + 1 + 1, n_key = 0;
    const Tally *t = &s->tally[vf(s, g, V_DEPTH)];
    size_t *key = nought(fields + ns * fields, sizeof *key);
    key[n_key++] = np, key[n_key++] = vf(s, g, V_N), key[n_key++] = t->once, key[n_key++] = t->twice, key[n_key++] = ns,
    key[n_key++] = glen;
    for (size_t k = 0; k < ns; k++) {
        const Stretch *st = &s->stretch[k];
        key[n_key++] = st->n, key[n_key++] = st->once, key[n_key++] = st->twice, key[n_key++] = st->types, key[n_key++] = st->at,
        key[n_key++] = st->span;
    }
    if (n_key == w->n_key && !memcmp(key, w->key, n_key * sizeof *key)) {
        free(key);
        return;
    }
    free(w->key), w->key = key, w->n_key = n_key;
    if (np + 1 > w->ports || ns > w->stretches) { /* room for every port and stretch, laid out again */
        room_free(w);
        w->ports = room_past(np + 1), w->stretches = room_past(ns ? ns : 1), w->tilted = false, w->keyed = 0;
        size_t *port_bufs[] = {&w->flow, &w->drive, &w->tilt, &w->ground_run, &w->weigh_key};
        for (size_t i = 0; i < sizeof port_bufs / sizeof *port_bufs; i++) *port_bufs[i] = card_alloc(c, w->ports * sizeof(size_t));
        w->blocks = card_alloc(c, (w->ports + w->ports + w->ports) * sizeof(size_t)), w->red = card_alloc(c, sizeof(size_t) << 1);
        w->stretch_run = card_alloc(c, product(w->stretches, w->ports, "the stretches' runs") * sizeof(size_t));
        w->stretch_len = card_alloc(c, w->stretches * sizeof(size_t)), w->stretch_deal = card_alloc(c, w->stretches * sizeof(Deal));
    }
    size_t g_off = vf(s, g, V_EDGES), *gc = nought(glen ? glen : 1, sizeof *gc);
    for (size_t p = 0; p < glen; p++) gc[p] = e_count(s, g_off + p);
    runs_of(w, gc, glen, np, t->once, t->twice);
    free(gc);
    w->g_run = w->run_h[np];
    card_put(c, w->ground_run, w->run_h, (np + 1) * sizeof(size_t));
    size_t *lens = nought(ns ? ns : 1, sizeof *lens);
    size_t *spread = nought(np ? np : 1, sizeof *spread);
    for (size_t k = 0; k < ns; k++) {
        Stretch *st = &s->stretch[k];
        held_spread(st, st->root, spread, true);
        runs_of(w, spread, np, np, st->once, st->twice);
        held_spread(st, st->root, spread, false);
        lens[k] = np;
        card_put(c, w->stretch_run + k * w->ports * sizeof(size_t), w->run_h, (np + 1) * sizeof(size_t));
    }
    card_put(c, w->stretch_len, lens, (ns ? ns : 1) * sizeof *lens);
    free(lens), free(spread);
}

static void sparse_give(Writes *w, size_t p, size_t f) { /* one of the moment's few shares */
    if (!f) return;
    if (w->n_sp == w->sp_cap) {
        w->sp_cap = room_past(w->n_sp + 1);
        w->sp_port_h = resized(w->sp_port_h, w->sp_cap, sizeof *w->sp_port_h);
        w->sp_flow_h = resized(w->sp_flow_h, w->sp_cap, sizeof *w->sp_flow_h);
    }
    w->sp_port_h[w->n_sp] = p, w->sp_flow_h[w->n_sp++] = f;
}

/* simplex_flow on the card: the path's junctions other than the ground, and the lent ones, dealt here as their few shares; the
 * ground's and the stretches' over every port there. The flow is then the card's, not s->flow. */
static void flow_on_card(Simplex *s, WriteOps *o) {
    Writes *w = &s->writes;
    size_t np = s->n_ports, wave = s->wave, g_held = 0, g_total = 1, g_shift = 0;
    writes_lay(s);
    make_chain(s);
    w->n_sp = 0;
    s->chain_in = room_for(s->chain_in, &s->chain_in_cap, s->chain_len, sizeof *s->chain_in);
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        if (!i) lents_meet(s, &wave, NONE, NULL);
        if (i == stretch_place(s)) stretches_meet(s, &wave, NONE, NULL), escapes_meet(s, &wave, NONE, NULL);
        s->chain_in[i] = wave;
        Deal d;
        if (!vf(s, v, V_N) || !wave || !deal_of(s, v, wave, &d)) continue;
        if (v == s->ground) { /* what it deals is what its whole run comes to; every port's share of it is the card's */
            g_held = d.held, g_total = d.total, g_shift = d.shift;
            wave -= dealt(&d, w->g_run);
            continue;
        }
        size_t run = 0, done = 0;
        for (size_t e = vf(s, v, V_EDGES), end = e + vf(s, v, V_EDGE_LEN); e < end; e++) {
            size_t c = e_eff_count(s, v, e);
            if (!c) continue;
            size_t upto = dealt(&d, run = sum(run, owed(&d, c), "a junction's run"));
            sparse_give(w, e_port(s, e), upto - done);
            done = upto;
        }
        wave -= done;
    }
    for (size_t j = 0; j < s->n_lent; j++)
        for (size_t i = 0; i < s->lent[j].len && s->lent[j].held; i++)
            sparse_give(w, s->lent[j].port[i], lent_part(&s->lent[j], i));
    size_t ns = s->n_stretch;
    Deal *deals = nought(ns ? ns : 1, sizeof *deals);
    for (size_t k = 0; k < ns; k++) deals[k] = stretch_as_deal(&s->stretch[k]);
    card_put(w->card, w->stretch_deal, deals, (ns ? ns : 1) * sizeof *deals);
    free(deals);
    card_room(w->card, &w->sp_port, &w->sp_flow, &w->sparse, w->n_sp);
    if (w->n_sp) card_put(w->card, w->sp_port, w->sp_port_h, w->n_sp * sizeof(size_t)), card_put(w->card, w->sp_flow, w->sp_flow_h, w->n_sp * sizeof(size_t));
    *o = (WriteOps){.n_ports = np, .flow = w->flow, .drive = w->drive, .ground_run = w->ground_run,
                    .ground_len = vf(s, s->ground, V_EDGE_LEN), .g_held = g_held, .g_total = g_total, .g_shift = g_shift,
                    .stretch_run = w->stretch_run, .stride = w->ports, .stretch_len = w->stretch_len,
                    .stretch_deal = w->stretch_deal, .n_stretch = ns, .base = wave / np, .rest = wave % np, .sp_port = w->sp_port,
                    .sp_flow = w->sp_flow, .n_sp = w->n_sp, .blocks = w->blocks, .red = w->red};
    writes_launch(s, "simplex_write_flow", np, o);
    if (w->n_sp) writes_launch(s, "simplex_write_add", w->n_sp, o);
}

/* The mouth over the card's drives: simplex_pick_of, its running sums a block at a time, a block's ports read back only where the
 * remainder falls. */
static size_t pick_on_card(Simplex *s, WriteOps *o) {
    Writes *w = &s->writes;
    size_t np = s->n_ports, block = (size_t)1 << (places_of(np) >> 1), n_blocks = np / block + (np % block != 0), half = SPAN_PLACES >> 1;
    o->block = block, o->n_blocks = n_blocks;
    writes_launch(s, "simplex_write_blocks", n_blocks, o);
    size_t *bsum = nought(n_blocks + n_blocks + n_blocks, sizeof *bsum), *bmax = bsum + n_blocks, *bmost = bmax + n_blocks;
    card_get(w->card, bsum, w->blocks, (n_blocks + n_blocks + n_blocks) * sizeof *bsum);
    size_t total = 0, most = 0, shift = 0, y = 0;
    for (size_t b = 0; b < n_blocks; b++) {
        total = sum(total, bsum[b], "the drives");
        if (bmax[b] > bmax[most]) most = b;
    }
    most = bmost[most];
    if (!total || (!(s->remainder >> half) && !s->n_places)) {
        free(bsum);
        return total ? most : 0;
    }
    while (total >> shift > s->wave) shift++;
    size_t r = s->remainder & (s->wave - 1), run = 0, lo = 0, hi = 0, b = 0;
    for (; b < n_blocks; b++) {
        size_t end = on_circle(s, run + bsum[b], total, shift);
        if (r < end) break;
        run += bsum[b], lo = end;
    }
    size_t from = b * block, len = from + block < np ? block : np - from, *d = nought(len, sizeof *d);
    card_get(w->card, d, w->drive + from * sizeof(size_t), len * sizeof *d);
    for (y = 0; y < len; y++) {
        run += d[y];
        hi = on_circle(s, run, total, shift);
        if (r < hi) break;
        lo = hi;
    }
    y += from;
    free(d), free(bsum);
    s->remainder = sum(product(hi - lo, s->remainder >> half, "the remainder narrowed"), r - lo, "the remainder");
    while (!(s->remainder >> half) && s->n_places) s->remainder = s->remainder << half | s->places[--s->n_places];
    return y;
}

void simplex_weigh(Simplex *s, const size_t *key, size_t n, const size_t *weight, size_t k) {
    s->weigh_key = key, s->n_weigh = key ? n : 0, s->weight = key ? weight : NULL, s->n_weight = key ? k : 0;
}

/* Each kind's weight on the mouth as she writes, from f, the kinds' flows (simplex.h, the mouth by bands). */
static void band_weigh(Simplex *s, const size_t *f) {
    size_t K = s->banded, np = s->n_ports, half = SPAN_PLACES >> 1 >> 1, met = 0, banded = 0, all = 0;
    s->band_key = room_for(s->band_key, &s->band_cap, (np > K ? np : K) + 1, sizeof *s->band_key);
    s->band_w = resized(s->band_w, s->band_cap, sizeof *s->band_w);
    for (size_t x = 0; x < K; x++) all += f[x] >> half;
    for (size_t x = 0; x < K; x++) { /* each kind its flow times the pixel's: the pixel's drive shared by the kinds' flows */
        size_t fx = f[x] >> half, d = fx * all;
        s->band_w[x + 1] = fx ? (d << half) / (fx * fx) : 0, met += fx * fx, banded += d;
    }
    s->band_w[0] = (size_t)1 << half; /* the kinds together drive as their flows met by themselves: only how they share it moves */
    for (size_t x = 0; x < K && banded; x++) s->band_w[x + 1] = product(s->band_w[x + 1], met, "a kind's weight") / banded;
    for (size_t p = 0; p < np; p++) s->band_key[p] = s->port_sym[p] - s->band_first < K ? s->port_sym[p] - s->band_first + 1 : 0;
    simplex_weigh(s, s->band_key, np, s->band_w, K + 1);
}

/* Driven plain, every symbol by its flow alone but a pixel: a pixel is a turn that closes on itself, so the kinds together drive as
 * their flow met by itself, each kind its share by its flow: each kind weighed by the band's flow over the wave. Where the band
 * has little flow (the ground's escape inside prose, which is mostly pixels) a pixel has its square's little; inside a raster,
 * where the band holds nearly all, its kinds drive by their flows as a letter does (Brandon, December 16: pixels flooded prose). */
static void band_closed(Simplex *s, const size_t *f) {
    size_t K = s->banded, np = s->n_ports, half = SPAN_PLACES >> 1 >> 1, all = 0;
    s->band_key = room_for(s->band_key, &s->band_cap, (np > K ? np : K) + 1, sizeof *s->band_key);
    s->band_w = resized(s->band_w, s->band_cap, sizeof *s->band_w);
    for (size_t x = 0; x < K; x++) all = sum(all, f[x], "the band's flow");
    s->band_w[0] = (size_t)1 << half;
    for (size_t x = 0; x < K; x++) s->band_w[x + 1] = (all >> half) < ((size_t)1 << half) ? all >> half : (size_t)1 << half;
    for (size_t p = 0; p < np; p++) s->band_key[p] = s->port_sym[p] - s->band_first < K ? s->port_sym[p] - s->band_first + 1 : 0;
    simplex_weigh(s, s->band_key, np, s->band_w, K + 1);
}

static size_t weighed(const Simplex *s, const size_t *tilt, size_t p) { /* port p's tilt, weighed by its key's weight, to 2^-16 */
    size_t t = tilt ? tilt[p] : (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    if (!s->weight) return t;
    if (p >= s->n_weigh || s->weigh_key[p] >= s->n_weight) refuse("a port weighed with no key");
    return simplex_weighed(t, s->weight[s->weigh_key[p]]);
}

static size_t corroboration(Agreement a) {
    size_t all = product(a.mass,a.mass,"pairs of votes");
    if (all < a.diagonal) refuse("a vote larger than its population");
    return all-a.diagonal;
}

/* The entrance and the distribution within a turn have their own
 * witnesses. A historical spelling can divide the outside budget,
 * never move the boundary. In particular a digit she just wrote
 * cannot borrow earlier figures to start its own turn.
 *
 * Reserve one interval per live outside port. Each pair of distinct
 * places supporting the same exit spends the product of their weights.
 * Disagreement and every self-pair preserve the proportions of the
 * previous decision on the spare outside intervals. */
static void corroborated(const Simplex *s, size_t *drive, const Agreement *votes) {
    typedef unsigned __int128 Wide;
    size_t n = 0, agreed = 0, live = 0, budget = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        if (s->port_sym[p]-s->band_first < s->banded) continue;
        Agreement a = votes[s->port_sym[p]];
        n = sum(n,a.mass,"a crossing");
        budget += drive[p], live += drive[p] != 0;
        if (drive[p]) agreed = sum(agreed,corroboration(a),"the agreeing pairs");
    }
    if (!agreed || budget == live) return;
    size_t pairs = product(n,n,"pairs at a crossing"), given = 0, phase = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        if (s->port_sym[p]-s->band_first < s->banded || !drive[p]) continue;
        size_t count = corroboration(votes[s->port_sym[p]]);
        Wide u = phase + (Wide)count*(budget-live) + (Wide)(pairs-agreed)*(drive[p]-1);
        drive[p] = 1+(size_t)(u/pairs), phase = (size_t)(u%pairs);
        given = sum(given,drive[p],"a corroborated choice");
    }
    if (phase || given != budget) refuse("a missing return");
}

/* Greatest integer strictly below (g/d)² for positive g and d.
 * The margin g can already occupy two spans. Write g = qd + r,
 * qr = md + c. The square has q²+2m whole units, then r² and
 * two copies of cd in units of d². Carry without ever adding
 * two full remainders. The result is below the square of the
 * departure count since g/d is at most that count. */
static unsigned __int128 strict_square(unsigned __int128 g, size_t d) {
    typedef unsigned __int128 Wide;
    Wide q = g/d, r = g%d, m = q*r/d, piece = (q*r%d)*d;
    Wide whole = q*q+m+m, phase = r*r, turn = (Wide)d*d;
    for (size_t k = 0; k <= 1; k++) {
        if (phase >= turn-piece) phase -= turn-piece, whole++;
        else phase += piece;
    }
    return whole - (phase == 0);
}

/* A place with x departures in y trials removes at most
 * (total-exits)*x from the positive margin since y >= x. Cauchy
 * bounds the sum of x over any k places by sqrt(k*diagonal).
 * This is a sufficient certificate for deleting complete places. */
size_t simplex_exit_radius(const Departures *a, size_t exits, size_t total) {
    typedef unsigned __int128 Wide;
    if (a->exits > a->trials || exits > total || a->diagonal < a->exits ||
        a->diagonal > (Wide)a->exits*a->exits) refuse("an impossible departure count");
    Wide x = (Wide)a->exits*total, y = (Wide)a->trials*exits;
    if (x <= y) return 0;
    return (size_t)(strict_square(x-y,total-exits)/a->diagonal);
}

/* Repetitions reached from a known beginning have their own remaining
 * lifetime. Release excess continuation only if the higher departure
 * rate survives the loss of at least one whole place. Give the present
 * decision one voice beside each certified withdrawal. */
static void depart(const Simplex *s, size_t *drive) {
    typedef unsigned __int128 Wide;
    const Departures *a = s->waiting;
    if (!a->exits || s->repeated >= s->port_of_len) return;
    size_t at = s->port_of[s->repeated];
    if (at == NONE || drive[at] <= 1 || s->repeated-s->band_first < s->banded) return;
    size_t returning = drive[at]-1, outside = 0, other = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        if (p == at || !drive[p] || s->port_sym[p]-s->band_first < s->banded) continue;
        outside += drive[p]-1, other += drive[p];
    }
    if (!other) return;
    size_t spare = returning+outside;
    size_t r = simplex_exit_radius(a,outside,spare);
    if (!r) return;
    Wide gap = (Wide)spare*a->exits - (Wide)outside*a->trials;
    /* r < exits <= trials. Retain ceil(gap/(r+1)) before dividing
     * by trials, so the product r*gap never has to fit. */
    Wide kept = gap/(r+1) + (gap%(r+1) != 0);
    size_t give = (size_t)((gap-kept)/a->trials);
    if (!give) return;
    if (give > returning) refuse("an overdrawn return");
    drive[at] -= give;
    Quota q = {give,other,0};
    for (size_t p = 0; p < s->n_ports; p++)
        if (p != at && drive[p] && s->port_sym[p]-s->band_first >= s->banded)
            drive[p] += quota_take(&q,drive[p]);
    if (q.phase) refuse("an unfinished departure");
}

/* Two different live ports can meet in every phase where either
 * is open. Their duration is the greater of the two flows. Sum
 * over peers in one descending sweep. Earlier peers supply their
 * own widths. Each later one supplies the current width. */
static void durations(const Simplex *s, size_t *drive, size_t live) {
    Deep *order = nought(live,sizeof *order), *tmp = nought(live,sizeof *tmp);
    size_t n = 0, earlier = 0;
    for (size_t p = 0; p < s->n_ports; p++)
        if (s->flow[p]) order[n++] = (Deep){s->flow[p],p};
        else drive[p] = 0;
    sort_deepest(order,tmp,live);
    for (size_t i = 0; i < live; i++) {
        size_t f = order[i].depth;
        drive[order[i].v] = live == 1 ? 1 : earlier+(live-i-1)*f;
        earlier += f;
    }
    free(tmp), free(order);
}

/* A distinct cell certified a whole unit. All its letters share
 * one allowance to differ. Reserve one position at each live exit.
 * In the remaining text keep floor(outside / clock) on the other
 * ports in their current proportions. Keep the sensory band intact. */
static void spelling(const Simplex *s, size_t *drive) {
    size_t keep = s->spell_port;
    if (keep >= s->n_ports || !drive[keep] || s->port_sym[keep]-s->band_first < s->banded) return;
    size_t outside = 0;
    for (size_t p = 0; p < s->n_ports; p++)
        if (p != keep && drive[p] && s->port_sym[p]-s->band_first >= s->banded)
            outside += drive[p]-1;
    if (!outside) return;
    Quota q = {outside/s->spell_time,outside,0};
    for (size_t p = 0; p < s->n_ports; p++)
        if (p != keep && drive[p] && s->port_sym[p]-s->band_first >= s->banded)
            drive[p] = 1+quota_take(&q,drive[p]-1);
    if (q.phase) refuse("an unresolved spelling");
    drive[keep] += outside-q.budget;
}

/* The share of the text cells the evidence has paid for goes back
 * from the durations to the flow itself, each live exit keeping its
 * cell: (1-a) of the duration's share and a of the flow's. */
static void release_text(const Simplex *s, size_t *drive) {
    typedef unsigned __int128 Wide;
    size_t budget = 0, total = 0;
    for (size_t p = 0; p < s->n_ports; p++)
        if (s->port_sym[p]-s->band_first >= s->banded && drive[p])
            budget += drive[p]-1, total += s->flow[p]-1;
    if (!budget || !total) return;
    if (s->accept > s->wave) refuse("an overdrawn share");
    Wide denominator = (Wide)total*s->wave, phase = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        if (s->port_sym[p]-s->band_first < s->banded || !drive[p]) continue;
        Wide share = phase + (Wide)total*(s->wave-s->accept)*(drive[p]-1) + (Wide)s->accept*budget*(s->flow[p]-1);
        drive[p] = 1+(size_t)(share/denominator), phase = share%denominator;
    }
    if (phase) refuse("an unfinished release");
}

/* The class evidence multiplies the odds of every pair of text
 * exits: q'_i = q_i r_i / sum_j q_j r_j on the cells above the one
 * each live port keeps, the sensory shares apart. One division,
 * its remainder carried. With W the wave a rate is at most W and
 * the weights sum to at most W^2, so a dividend is below 2 W^3. */
static void condition_text(const Simplex *s, size_t *drive) {
    typedef unsigned __int128 Wide;
    size_t budget = 0;
    Wide total = 0, phase = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        size_t x = s->port_sym[p];
        if (x-s->band_first < s->banded || !drive[p]) continue;
        size_t r = s->region[x];
        budget += drive[p]-1, total += (Wide)(drive[p]-1)*r;
    }
    if (!budget || !total) return;
    for (size_t p = 0; p < s->n_ports; p++) {
        size_t x = s->port_sym[p];
        if (x-s->band_first < s->banded || !drive[p]) continue;
        size_t r = s->region[x];
        Wide share = phase + (Wide)budget*((Wide)(drive[p]-1)*r);
        drive[p] = 1+(size_t)(share/total), phase = share%total;
    }
    if (phase) refuse("an unfinished conditional share");
}

/* The writer's own invitation cannot independently vouch
 * for a new turn. Settle any excess over the forecast after
 * measuring actual durations and protecting live support. */
static void settle_entry(const Simplex *s, size_t *drive) {
    size_t entered = 0, live = 0, rest = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        if (s->port_sym[p]-s->band_first < s->banded)
            entered += drive[p], live += drive[p] != 0;
        else rest += drive[p];
    }
    size_t keep = s->entry_room > live ? s->entry_room : live;
    if (!rest || entered <= keep) return;
    Quota stay = {keep-live,entered-live,0}, release = {entered-keep,rest,0};
    for (size_t p = 0; p < s->n_ports; p++) {
        if (!drive[p]) continue;
        if (s->port_sym[p]-s->band_first < s->banded)
            drive[p] = 1+quota_take(&stay,drive[p]-1);
        else drive[p] += quota_take(&release,drive[p]);
    }
    if (stay.phase || release.phase) refuse("an unfinished entrance");
}

/* While speaking, an unmatched closing delimiter retains its empirical
 * empty-stack share (zero on a nested family mismatch, keeping its one
 * support cell) and returns the surplus to the remaining text exits. */
static void guard_closed(const Simplex *s, size_t *drive) {
    typedef unsigned __int128 Wide;
    size_t half = SPAN_PLACES >> 1 >> 1, one = (size_t)1 << half, dropped = 0, kept = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        size_t x = s->port_sym[p];
        if (!drive[p] || x - s->band_first < s->banded) continue;
        size_t g = x < s->n_forbid ? s->forbid[x] : one;
        if (g < one) {
            size_t next = 1 + (size_t)(((Wide)(drive[p] - 1) * g) >> half);
            dropped += drive[p] - next;
        } else kept += drive[p];
    }
    if (!dropped || !kept) return;
    Quota q = {dropped, kept, 0};
    for (size_t p = 0; p < s->n_ports; p++) {
        size_t x = s->port_sym[p];
        if (!drive[p] || x - s->band_first < s->banded) continue;
        size_t g = x < s->n_forbid ? s->forbid[x] : one;
        if (g < one) drive[p] = 1 + (size_t)(((Wide)(drive[p] - 1) * g) >> half);
        else drive[p] += quota_take(&q, drive[p]);
    }
    if (q.phase) refuse("an unfinished bracket guard");
}

/* Carry the incoming flow through its possible contacts. Reserve a
 * place for every live port. Only the band's aggregate is divided
 * again, in the original proportions. With k >= 2 live ports on a
 * wave W, each duration is at most (k-1)W. Including the phase the
 * dividend is below (W-k+1)(k-1)W², which fits in two spans. */
static void resolve(const Simplex *s, size_t *drive, bool commit) {
    typedef unsigned __int128 Wide;
    size_t live = 0, sum_flow = 0, band_flow = 0, band = 0;
    Wide total = 0, phase = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        size_t f = s->flow[p];
        sum_flow = sum(sum_flow,f,"a choice");
        live += f != 0;
        if (s->port_sym[p]-s->band_first < s->banded) band_flow += f;
    }
    if (sum_flow != s->wave || !live || s->wave > (size_t)1 << (SPAN_PLACES >> 1)) refuse("an unbalanced choice");
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_FLOW, s->flow);
    if (s->unified || live == 1 || (s->accept == s->wave && !s->banded)) {
        for (size_t p = 0; p < s->n_ports; p++) drive[p] = s->flow[p];
        if (s->stage_traced) {
            s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_DURATIONS, drive);
            s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_RELEASE, drive);
        }
    } else {
        durations(s,drive,live);
        for (size_t p = 0; p < s->n_ports; p++) total += (Wide)s->flow[p]*drive[p];
        for (size_t p = 0; p < s->n_ports; p++) {
            size_t f = s->flow[p];
            Wide part = phase + (Wide)(s->wave-live)*f*drive[p];
            drive[p] = (size_t)(part/total), phase = part%total;
            if (s->port_sym[p]-s->band_first < s->banded) band += drive[p];
        }
        Quota q = {band,band_flow,0};
        size_t given = 0;
        for (size_t p = 0; p < s->n_ports; p++) {
            if (band_flow && s->port_sym[p]-s->band_first < s->banded)
                drive[p] = quota_take(&q,s->flow[p]);
            drive[p] += s->flow[p] != 0;
            if ((drive[p]!=0) != (s->flow[p]!=0)) refuse("a changed choice support");
            given = sum(given,drive[p],"the complete choice");
        }
        if (phase || q.phase || given != s->wave) refuse("a choice with a residual phase");
        if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_DURATIONS, drive);
        /* Back off from the suffix through the local transitions to
         * the original choice. No stage buys a second outside budget. */
        if (s->accept) release_text(s,drive);
        if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_RELEASE, drive);
    }
    if (s->region) condition_text(s,drive);
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_REGION, drive);
    if (s->local) corroborated(s,drive,s->local);
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_LOCAL, drive);
    if (s->future) corroborated(s,drive,s->future);
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_FUTURE, drive);
    if (s->spell_time) spelling(s,drive);
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_SPELLING, drive);
    if (s->bridge) s->bridge(s->bridge_self,s,drive);
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_BRIDGE_OUT, drive);
    if (s->waiting) depart(s,drive);
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_DEPART, drive);
    if (s->entry_limit) settle_entry(s,drive);
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_ENTRY, drive);
    if (s->forbid) guard_closed(s,drive);
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_GUARD, drive);
    /* BoundaryDuality (BoundaryDuality.lean): by default, clamp and free say emit the exact
     * bit-identical calibrated beta=1 posterior P* (born_readout == false). Opt-in diagnostic
     * Born beta=2 squaring fires only when s->born_readout is explicitly enabled, and is always
     * tapped at SIMPLEX_STAGE_BORN so Carto sees and prices every bit of distortion. */
    if (commit && s->born_readout && live > 1) {
        size_t np = s->n_ports, band_d = 0, band_c = 0;
        Wide tot = 0, ph = 0;
        for (size_t p = 0; p < np; p++) {
            if (s->port_sym[p] - s->band_first < s->banded) band_d += drive[p];
            tot += (Wide)drive[p] * (Wide)drive[p];
        }
        if (tot) {
            size_t *orig = nought(np, sizeof *orig);
            memcpy(orig, drive, np * sizeof *orig);
            for (size_t p = 0; p < np; p++) {
                Wide part = ph + (Wide)(s->wave - live) * (Wide)orig[p] * (Wide)orig[p];
                drive[p] = (size_t)(part / tot), ph = part % tot;
                if (s->port_sym[p] - s->band_first < s->banded) band_c += drive[p];
            }
            Quota q = {band_c, band_d, 0};
            for (size_t p = 0; p < np; p++) {
                if (band_d && s->port_sym[p] - s->band_first < s->banded)
                    drive[p] = quota_take(&q, orig[p]);
                drive[p] += orig[p] != 0;
            }
            if (ph || q.phase) refuse("an unfinished born readout");
            free(orig);
        }
    }
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, SIMPLEX_STAGE_BORN, drive);
    if (s->drive_traced) s->drive_traced(s->drive_trace_self,s,drive);
}

size_t simplex_probe_drive(Simplex *s, size_t *drive_out, size_t cap) {
    if (!s || !s->n_ports || s->laid.card) return 0;
    simplex_flow(s);
    size_t np = s->n_ports;
    if (!drive_out || cap < np) return np;
    if (s->resolved && !s->plain) resolve(s, drive_out, false);
    else memcpy(drive_out, s->flow, np * sizeof *drive_out);
    return np;
}

static size_t write_port(Simplex *s, const size_t *tilt, size_t from, size_t to, Choice *choice) {
    Writes *w = &s->writes;
    size_t np = s->n_ports, best_p = NONE, best_f = 0;
    bool exact = s->resolved && !s->plain && !tilt;
    bool card = !exact && !choice && w->card && ground_in_order(s) && !s->learns;
    WriteOps o = {0};
    if (card) flow_on_card(s, &o);
    else simplex_flow(s);
    if (!card && s->traced) s->traced(s->trace_self, s);
    size_t room = s->chain_len + s->banded + 1, *cand = nought(room, sizeof *cand), *cf = nought(room, sizeof *cf), nc = 0, nk = 0;
    for (size_t i = 0; i < s->chain_len; i++) { /* what she would have said: of the ports each active context holds most counts for */
        size_t v = s->chain[i];
        if (vf(s, v, V_N)) cand[nc++] = top_port(s, v);
    }
    for (size_t x = s->band_first; x - s->band_first < s->banded; x++) /* and the kinds drawn by bands, gathered with them */
        if (x < s->port_of_len && s->port_of[x] != NONE) cand[nc + nk++] = s->port_of[x];
    if (card && nc + nk) {
        card_room(w->card, &w->gather, &w->gathered, &w->gathers, nc + nk);
        card_put(w->card, w->gather, cand, (nc + nk) * sizeof *cand);
        o.gather = w->gather, o.gathered = w->gathered, o.n_gather = nc + nk, writes_launch(s, "simplex_write_gather", nc + nk, &o);
        card_get(w->card, cf, w->gathered, (nc + nk) * sizeof *cf);
    } else
        for (size_t i = 0; i < nc + nk; i++) cf[i] = s->flow[cand[i]];
    if (s->banded) {
        size_t *kf = nought(s->banded, sizeof *kf);
        for (size_t x = 0, i = nc; x < s->banded; x++)
            if (x + s->band_first < s->port_of_len && s->port_of[x + s->band_first] != NONE) kf[x] = cf[i++];
        (s->plain ? band_closed : band_weigh)(s, kf), free(kf);
    }
    for (size_t i = 0; i < nc; i++)
        if (best_p == NONE || cf[i] > best_f || (cf[i] == best_f && cand[i] < best_p)) best_p = cand[i], best_f = cf[i];
    s->most_flow = best_p != NONE ? best_f : 0;
    free(cand), free(cf);
    size_t shift = 0, z, y;
    if (card) {
        if (tilt && !w->tilted) from = 0, to = np, w->tilted = true;
        if (tilt && to > from) card_put(w->card, w->tilt + from * sizeof *tilt, tilt + from, (to - from) * sizeof *tilt);
        size_t top[] = {0, 0}; /* all the drives, the most tilt */
        o.tilt = tilt ? w->tilt : 0, o.plain = s->plain;
        if (s->weight) { /* the keys not yet there, and every key's weight */
            if (s->n_weigh < np) refuse("a port weighed with no key");
            if (np > w->keyed) card_put(w->card, w->weigh_key + w->keyed * sizeof(size_t), s->weigh_key + w->keyed, (np - w->keyed) * sizeof(size_t));
            w->keyed = np;
            if (s->n_weight > w->weight_cap) {
                if (w->weight_cap) card_free(w->card, w->weight);
                w->weight_cap = room_past(s->n_weight), w->weight = card_alloc(w->card, w->weight_cap * sizeof(size_t));
            }
            card_put(w->card, w->weight, s->weight, s->n_weight * sizeof(size_t));
            o.key = w->weigh_key, o.weight = w->weight;
        }
        if (tilt || s->weight) card_put(w->card, w->red, top, sizeof top);
        writes_launch(s, "simplex_write_drive", np, &o);
        if (tilt || s->weight) {
            card_get(w->card, top, w->red, sizeof top);
            while (ckd_mul(&z, top[0] >> shift, top[1])) shift++;
            o.shift = shift, writes_launch(s, "simplex_write_tilt", np, &o);
        }
        return pick_on_card(s, &o);
    }
    size_t *drive = nought(np, sizeof *drive), all_d = 0, top_r = 0;
    if (exact) resolve(s,drive,!choice);
    else for (size_t p = 0; p < np; p++) {
        size_t f = s->flow[p] >> (SPAN_PLACES >> 1 >> 1);
        if (s->plain) drive[p] = f;
        else if (ckd_mul(&drive[p], f, f)) refuse("a drive");
        if (!tilt && !s->weight) continue;
        all_d = sum(all_d, drive[p], "the drives");
        if (weighed(s, tilt, p) > top_r) top_r = weighed(s, tilt, p);
    }
    if (!exact && (tilt || s->weight)) { /* shifted until all the drives, each tilted at the most, hold in a span: so does their sum */
        while (ckd_mul(&z, all_d >> shift, top_r)) shift++;
        for (size_t p = 0; p < np; p++) drive[p] = (drive[p] >> shift) * weighed(s, tilt, p);
    }
    if (!choice) y = simplex_pick(s, drive);
    else {
        /* Use the same cumulative endpoints as simplex_pick_of.
         * A positive flow can be rounded out before or during the
         * last division. Measure both before admitting a new port. */
        size_t x = choice->symbol, p = x < s->port_of_len ? s->port_of[x] : NONE;
        choice->flow = choice->arc = 0;
        if (p != NONE) {
            size_t total = 0, lower = 0, down = 0;
            for (size_t i = 0; i < np; i++) {
                if (i == p) lower = total;
                total = sum(total,drive[i],"the choices");
            }
            while ((total >> down) > s->wave) down++;
            choice->flow = s->flow[p];
            choice->arc = total ? on_circle(s,lower+drive[p],total,down)-on_circle(s,lower,total,down)
                                : p ? 0 : s->wave;
        }
        y = simplex_ensure_port(s,x);
    }
    free(drive);
    return y;
}

size_t simplex_write(Simplex *s, const size_t *tilt, size_t from, size_t to) {
    return write_port(s,tilt,from,to,NULL);
}

static size_t step_with(Simplex *s, size_t world_sym, Choice *choice) {
    if (s->laid.card) refuse("a step on the cores while the medium is laid on the card");
    if (world_sym != NONE) simplex_restore(s);
    if (world_sym != NONE && s->n_ports && ground_in_order(s)) return hear(s, world_sym, true);
    size_t y = NONE, said = NONE;
    if (world_sym == NONE && s->n_ports) {
        if (s->rollout_probe && choice && (choice->symbol >= s->port_of_len || s->port_of[choice->symbol] == NONE)) {
            choice->flow = choice->arc = 0;
            return NONE;
        }
        y = write_port(s,NULL,0,0,choice);
        said = s->port_sym[y];
        if (!s->rollout_probe) {
            if (s->learns) tubes_return(s, y), counts_return(s, y), divide(s, y);
            else simplex_spend(s, y);
        }
    } else {
        simplex_flow(s);
        size_t best_p = NONE;
        for (size_t i = 0; i < s->chain_len; i++) { /* what she would have said: of the ports each active context holds most counts for */
            size_t v = s->chain[i], p = vf(s, v, V_N) ? top_port(s, v) : NONE;
            if (p != NONE && (best_p == NONE || s->flow[p] > s->flow[best_p] || (s->flow[p] == s->flow[best_p] && p < best_p)))
                best_p = p;
        }
        s->most_flow = best_p != NONE ? s->flow[best_p] : 0;
        if (world_sym == NONE) return NONE;
        size_t old_ports = s->n_ports;
        y = simplex_ensure_port(s, world_sym);
        if (s->n_ports > old_ports) s->flow[y] = 0;
        simplex_take(s, s->flow, y);
        said = best_p != NONE ? s->port_sym[best_p] : NONE;
        heard(s, y, best_p, s->flow[y]);
        s->heard_flow = s->flow[y];
        tubes_return(s, y);
        counts_return(s, y);
        divide(s, y);
    }

    if ((world_sym != NONE || s->learns) && !s->rollout_probe) stretches_push(s, y); /* a stretch holds what she heard, and what she wrote only as she learns it */
    hop(s, y);
    if (!s->rollout_probe) s->steps++, s->moments++;
    return said;
}

size_t simplex_step(Simplex *s, size_t world_sym) { return step_with(s,world_sym,NULL); }

size_t simplex_clamp(Simplex *s, Choice *choice) {
    if (s->learns || !s->n_ports || !choice || choice->symbol == NONE) refuse("a writing price");
    return step_with(s,NONE,choice);
}

/* Where a running sum of the drives falls on the circle of W places: the arcs tile it exactly, the last ending at W. */
static size_t on_circle(const Simplex *s, size_t run, size_t total, size_t shift) {
    size_t a = run >> shift, b = total >> shift;
    return a == b ? s->wave : product(a, s->wave, "a place on the circle") / b;
}

void simplex_take(Simplex *s, const size_t *drive, size_t y) { simplex_take_of(s, drive, s->n_ports, y); }

void simplex_take_of(Simplex *s, const size_t *drive, size_t n, size_t y) {
    size_t total = 0, run = 0;
    for (size_t p = 0; p < n; p++) total = sum(total, drive[p], "the drives");
    for (size_t p = 0; p < y; p++) run += drive[p];
    simplex_take_at(s, run, drive[y], total);
}

void simplex_take_at(Simplex *s, size_t below, size_t at, size_t total) {
    size_t shift = 0;
    if (!total) return;
    while (total >> shift > s->wave) shift++;
    size_t lo = on_circle(s, below, total, shift), arc = on_circle(s, below + at, total, shift) - lo;
    if (arc) push(s, lo, arc);
}

/* What she hears pushed into her carried remainder: a half span below it as its top fills. The places below it are kept as far
 * as the places of what the medium has heard, squared (each place gone was pushed before every one kept, and only writing pops
 * them, a symbol at a time: at 2 GiB level 0 held 49 million of them, 391 MB, and level 1 346 MB, both growing with every
 * hearing). Past twice as many, the oldest let go. */
static void push(Simplex *s, size_t lo, size_t arc) {
    size_t half = SPAN_PLACES >> 1;
    if (s->remainder >> half >= arc) {
        size_t most = product(places_of(s->heard), places_of(s->heard), "the remainder's places");
        if (most && s->n_places >= most + most)
            memmove(s->places, s->places + (s->n_places - most), most * sizeof *s->places), s->n_places = most;
        s->places = room_for(s->places, &s->places_cap, s->n_places + 1, sizeof *s->places);
        s->places[s->n_places++] = (word)(s->remainder & (s->wave - 1));
        s->remainder >>= half;
    }
    s->remainder = sum(product(s->remainder / arc, s->wave, "the remainder widened"), lo + s->remainder % arc, "the remainder");
}

size_t simplex_pick(Simplex *s, const size_t *drive) { return simplex_pick_of(s, drive, s->n_ports); }

size_t simplex_pick_of(Simplex *s, const size_t *drive, size_t n) {
    size_t total = 0, shift = 0, run = 0, lo = 0, hi = 0, y = 0, most = 0, half = SPAN_PLACES >> 1;
    for (size_t p = 0; p < n; p++) {
        total = sum(total, drive[p], "the drives");
        if (drive[p] > drive[most]) most = p;
    }
    if (!total) return 0;
    if (!(s->remainder >> half) && !s->n_places) return most;
    while (total >> shift > s->wave) shift++;
    size_t r = s->remainder & (s->wave - 1);
    for (y = 0; y < n; y++) {
        run += drive[y];
        hi = on_circle(s, run, total, shift);
        if (r < hi) break;
        lo = hi;
    }
    s->remainder = sum(product(hi - lo, s->remainder >> half, "the remainder narrowed"), r - lo, "the remainder");
    while (!(s->remainder >> half) && s->n_places) s->remainder = s->remainder << half | s->places[--s->n_places];
    return y;
}

void simplex_learn(Simplex *s, size_t sym) {
    simplex_restore(s);
    if (s->n_ports && ground_in_order(s)) {
        (void)hear(s, sym, false);
        return;
    }
    simplex_flow(s);
    size_t old = s->n_ports, y = simplex_ensure_port(s, sym);
    if (s->n_ports > old) s->flow[y] = 0;
    s->heard_flow = s->flow[y];
    tubes_return(s, y);
    counts_return(s, y);
    divide(s, y);
    stretches_push(s, y);
    hop(s, y);
    s->steps++, s->moments++;
}

void simplex_follow(Simplex *s, size_t sym) {
    size_t y = sym < s->port_of_len ? s->port_of[sym] : NONE;
    if (y == NONE && s->learns) y = simplex_ensure_port(s, sym);
    hop(s, y);
    s->steps++, s->moments++;
}

size_t simplex_heed(Simplex *s, size_t sym) {
    if (s->laid.card) refuse("a symbol heeded while the medium is laid on the card");
    simplex_restore(s);
    size_t np = s->n_ports, y = simplex_ensure_port(s, sym), at = s->n_changes, said = NONE;
    if (np && ground_in_order(s)) { /* read as she hears, folding the prompt's own ANS remainder while letting learning changes go */
        Heard h = listen(s, y, np, false, true);
        s->n_changes = at, said = h.said, s->heard_flow = h.flow, s->most_flow = h.most;
    } else {
        simplex_flow(s);
        size_t best = NONE;
        for (size_t i = 0; i < s->chain_len; i++) {
            size_t v = s->chain[i], p = vf(s, v, V_N) ? top_port(s, v) : NONE;
            if (p != NONE && (best == NONE || s->flow[p] > s->flow[best] || (s->flow[p] == s->flow[best] && p < best))) best = p;
        }
        said = best != NONE ? s->port_sym[best] : NONE, s->most_flow = best != NONE ? s->flow[best] : 0;
        s->heard_flow = y < np ? s->flow[y] : 0;
        if (y < np && s->flow[y]) simplex_take_of(s, s->flow, np, y);
    }
    stretches_push(s, y), hop(s, y), s->steps++, s->moments++;
    return said;
}

void simplex_prune_unheard(Simplex *s) {
    if (!s || s->laid.card || s->ground_unordered || !s->n_v) return;
    simplex_restore(s);
    size_t g_len = vf(s, s->ground, V_EDGE_LEN);
    if (s->n_ports <= g_len) return;
    simplex_reset_wave(s);
    while (s->n_ports > g_len) {
        size_t p = s->n_ports - 1;
        size_t v = s->port_v[p];
        if (s->port_held[p] || vf(s, v, V_EDGE_LEN) || vf(s, v, V_FACE_LEN) || v + 1 != s->n_v) break;
        size_t sym = s->port_sym[p];
        if (sym < s->port_of_len && s->port_of[sym] == p) s->port_of[sym] = NONE;
        if (s->epochs && (v << 1) + 1 < s->epochs_cap) s->epochs[v << 1] = 0, s->epochs[(v << 1) + 1] = 0;
        s->n_ports--;
        s->n_v--;
        if (s->epochs_n > s->n_v) s->epochs_n = s->n_v;
        if (s->vx.n > s->n_v) s->vx.n = s->n_v;
    }
    s->flow_valid = false, s->card_dirty = true;
}

/* ---- the dissection's readings (programs/holarchy.c `dissect`) -------------------------------------------------------- */

size_t simplex_contexts_give(Simplex *s, size_t p, size_t *ground, size_t *depth) {
    *ground = *depth = 0;
    if (s->laid.card || p >= s->n_ports) return 0;
    size_t *flow = nought(s->n_ports + 1, sizeof *flow), wave = s->wave, all = 0; /* the walk simplex_flow takes, each junction's
                                                                                  * share of p read as it is met */
    memcpy(flow, s->flow, s->n_ports * sizeof *flow);
    make_chain(s);
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        if (!i) lents_meet(s, &wave, NONE, NULL);
        if (i == stretch_place(s)) stretches_meet(s, &wave, NONE, NULL), escapes_meet(s, &wave, NONE, NULL);
        if (!vf(s, v, V_N) || !wave) continue;
        size_t g = junction(s, v, wave, p);
        all = sum(all, g, "a port's gift");
        if (v == s->ground) *ground = sum(*ground, g, "a port's gift");
        else if (g && vf(s, v, V_DEPTH) > *depth) *depth = vf(s, v, V_DEPTH);
        wave -= junction(s, v, wave, NONE);
    }
    memcpy(s->flow, flow, s->n_ports * sizeof *flow); /* the flow she writes from, put back as it was */
    free(flow);
    return all;
}

void simplex_drives(Simplex *s, size_t *drive) {
    if (s->resolved && !s->plain) {
        if (s->n_ports) resolve(s,drive,false);
        return;
    }
    size_t np = s->n_ports, half = SPAN_PLACES >> 1 >> 1;
    if (s->banded) { /* the kinds' weights as the mouth lays them, from the flow as it stands */
        size_t *kf = nought(s->banded + 1, sizeof *kf);
        for (size_t x = 0; x < s->banded; x++)
            if (x + s->band_first < s->port_of_len && s->port_of[x + s->band_first] != NONE) kf[x] = s->flow[s->port_of[x + s->band_first]];
        (s->plain ? band_closed : band_weigh)(s, kf), free(kf);
    }
    for (size_t p = 0; p < np; p++) {
        unsigned __int128 f = s->flow[p] >> half, d = s->plain ? f : f * f;
        drive[p] = (size_t)((d * weighed(s, NULL, p)) >> half);
    }
}

/* Only populated edges can witness an alternative. An unknown
 * successor, a final cue, or a port named while asking supplies
 * no example of a way out of the band. */
bool simplex_mixed_entry(const Simplex *s, size_t x) {
    if (!s->banded || s->laid.card || x>=s->port_of_len) return false;
    size_t p = s->port_of[x];
    if (p==NONE) return false;
    size_t v = s->port_v[p], at = vf(s,v,V_EDGES), n = vf(s,v,V_EDGE_LEN);
    bool inside = false, outside = false;
    for (size_t i = 0; i < n; i++) {
        if (!e_count(s,at+i)) continue;
        size_t next = s->port_sym[e_port(s,at+i)];
        if (next-s->band_first < s->banded) inside = true;
        else outside = true;
        if (inside && outside) return true;
    }
    return false;
}

size_t simplex_followers_counted(const Simplex *s, size_t a, size_t *port, size_t *count) {
    size_t p = a < s->port_of_len ? s->port_of[a] : NONE;
    if (s->laid.card || p == NONE) return 0;
    size_t v = s->port_v[p], off = vf(s, v, V_EDGES), len = vf(s, v, V_EDGE_LEN);
    for (size_t i = 0; i < len; i++) port[i] = e_port(s, off + i), count[i] = e_eff_count(s, v, off + i);
    return len;
}

size_t simplex_flow_after(Simplex *s, const size_t *path, size_t n, size_t wall) {
    if (s->laid.card) refuse("a wall's flow asked while the medium is laid on the card");
    if (wall >= s->port_of_len || s->port_of[wall] == NONE) return 0;
    for (size_t i = 0; i < n; i++)
        if (path[i] >= s->port_of_len || s->port_of[path[i]] == NONE) return 0; /* a path through a symbol never heard */
    size_t act_len = s->act_len, prev_len = s->prev_len, n_told = s->n_told, n_lent = s->n_lent, changes = s->n_changes;
    size_t *act = nought(act_len + 1, sizeof *act), *wave = nought(act_len + 1, sizeof *wave), *prev = nought(prev_len + 1, sizeof *prev);
    size_t *lent = nought((n_lent << 1 << 1) + 1, sizeof *lent); /* each lent junction's length, total, hold and escape: a hop clears them */
    if (act_len) memcpy(act, s->act_list, act_len * sizeof *act);
    if (prev_len) memcpy(prev, s->prev_list, prev_len * sizeof *prev);
    for (size_t i = 0; i < act_len; i++) wave[i] = s->v_wave ? s->v_wave[act[i]] : 0;
    for (size_t j = 0; j < n_lent; j++) {
        size_t *l = lent + (j << 1 << 1);
        l[0] = s->lent[j].len, l[1] = s->lent[j].total, l[1 + 1] = s->lent[j].held, l[1 + 1 + 1] = s->lent[j].escape;
    }
    for (size_t i = 0; i < n; i++) hop(s, s->port_of[path[i]]);
    size_t f;
    simplex_flow_subset(s, &s->port_of[wall], 1, &f);
    for (size_t i = 0; i < s->act_len; i++) { /* the wave as it was */
        bf_unset(&s->act_v, s->act_list[i]);
        if (s->v_wave) s->v_wave[s->act_list[i]] = 0;
    }
    for (size_t i = 0; i < s->prev_len; i++) bf_unset(&s->prev_act_v, s->prev_list[i]);
    s->act_list = room_for(s->act_list, &s->act_cap, act_len + 1, sizeof *s->act_list), s->act_len = act_len;
    s->prev_list = room_for(s->prev_list, &s->prev_cap, prev_len + 1, sizeof *s->prev_list), s->prev_len = prev_len;
    for (size_t i = 0; i < act_len; i++) {
        s->act_list[i] = act[i], bf_set(&s->act_v, act[i]);
        if (s->v_wave) s->v_wave[act[i]] = wave[i];
    }
    for (size_t i = 0; i < prev_len; i++) s->prev_list[i] = prev[i], bf_set(&s->prev_act_v, prev[i]);
    for (size_t j = 0; j < n_lent; j++) {
        const size_t *l = lent + (j << 1 << 1);
        s->lent[j].len = l[0], s->lent[j].total = l[1], s->lent[j].held = l[1 + 1], s->lent[j].escape = l[1 + 1 + 1];
    }
    s->n_told = n_told, s->n_changes = changes;
    free(act), free(wave), free(prev), free(lent);
    return f;
}

size_t simplex_most(Simplex *s) {
    size_t n = s->act_len + 1, most = 0;
    size_t *ports = nought(n, sizeof *ports), *flow = nought(n, sizeof *flow);
    for (size_t i = 0; i < n; i++) {
        size_t v = i ? s->act_list[i - 1] : s->ground;
        ports[i] = vf(s, v, V_N) ? top_port(s, v) : NONE;
    }
    simplex_flow_subset(s, ports, n, flow);
    for (size_t i = 0; i < n; i++) if (flow[i] > most) most = flow[i];
    free(ports), free(flow);
    return most;
}

static void told(Simplex *s, size_t k, const size_t *tilt, size_t n_sym, bool whole, bool floored);

void simplex_tell(Simplex *s, size_t k, const size_t *tilt, size_t n_sym) { told(s, k, tilt, n_sym, false, false); }
void simplex_tell_whole(Simplex *s, size_t k, const size_t *tilt, size_t n_sym) { told(s, k, tilt, n_sym, true, false); }
void simplex_tell_floored(Simplex *s, size_t k, const size_t *tilt, size_t n_sym) { told(s, k, tilt, n_sym, false, true); }

static void told_laid(Simplex *s, size_t k, const size_t *tilt, size_t n_sym, bool floored);

bool simplex_laid_transfer(const Simplex *s, size_t *gc, size_t *n_out, unsigned __int128 *cond_h_out, size_t *edges_out) {
    if (!s || !s->laid.card || !s->n_ports || !s->n_v) return false;
    Card *card = s->laid.card; MomentOps op = s->laid.o;
    size_t np = s->n_ports, n_v = s->n_v, *rn = nought(np + 1, sizeof *rn), *sc = nought(np << 1, sizeof *sc), N = 0;
    card_wait(card);
    op.n_v = n_v, op.np = np, op.ports = np;
    op.stage_at = card_alloc(card, words(np)), op.stage_e = card_alloc(card, words(np + 1)), op.stage_f = card_alloc(card, words(np << 1));
    card_put(card, op.stage_at, gc, words(np)), card_put(card, op.stage_e, rn, words(np + 1));
    size_t need = n_v > np ? n_v : np, res = card_resident(card, "simplex_moment_transfer"), lanes = need < res ? need : res;
    void *args[] = {&op};
    if (lanes) card_run(card, "simplex_moment_transfer", lanes, args);
    card_get(card, gc, op.stage_at, words(np)), card_get(card, rn, op.stage_e, words(np + 1)), card_get(card, sc, op.stage_f, words(np << 1));
    card_free(card, op.stage_at), card_free(card, op.stage_e), card_free(card, op.stage_f);
    unsigned __int128 cond = 0;
    for (size_t p = 0; p < np; p++) if (rn[p]) {
        unsigned __int128 sum_c = ((unsigned __int128)sc[(p << 1) + 1] << SPAN_PLACES) | sc[p << 1];
        size_t top = places_of(rn[p]) - 1, h = SPAN_PLACES >> 1, fr = h >> 1, y = top >= h - 1 ? rn[p] >> (top - (h - 1)) : rn[p] << ((h - 1) - top), lg = top << fr;
        for (size_t i = 0; i < fr; i++) { y = (y * y) >> (h - 1); if (y >> h) y >>= 1, lg |= (size_t)1 << (fr - 1 - i); }
        unsigned __int128 rl = (unsigned __int128)rn[p] * lg; if (rl > sum_c) cond += rl - sum_c; N += rn[p];
    }
    if (n_out) *n_out = N; if (cond_h_out) *cond_h_out = cond; if (edges_out) *edges_out = rn[np];
    free(rn), free(sc); return true;
}

static void told(Simplex *s, size_t k, const size_t *tilt, size_t n_sym, bool whole, bool floored) {
    if (!s->n_ports) return;
    if (s->laid.card) { /* on the card a telling's masses are formed from the place's flow there, as she hears */
        told_laid(s, k, tilt, n_sym, floored);
        return;
    }
    size_t half = SPAN_PLACES >> 1 >> 1, one = (size_t)1 << half, top = one << half, least = top, n = 0;
    for (size_t p = 0; p < s->n_ports; p++) {
        size_t t = s->port_sym[p] < n_sym ? tilt[s->port_sym[p]] : one;
        if (t < least) least = t;
    }
    if (floored) least = 0;
    simplex_flow(s);
    size_t *then = nought(s->n_told ? s->n_told : 1, sizeof *then); /* what each junction told before it holds of this flow */
    for (size_t e = 0; e < s->n_told; e++) then[e] = s->lent[s->told[e]].held;
    size_t *port = nought(s->n_ports << 1, sizeof *port), *mass = port + s->n_ports;
    size_t mask = one - 1;
    for (size_t p = 0; p < s->n_ports; p++) {
        size_t t = s->port_sym[p] < n_sym ? tilt[s->port_sym[p]] : one, over = (t < top ? t : top) - least;
        size_t tf = sum(s->flow[p], 1, "a told flow");
        size_t m = sum(product(tf, over >> half, "a told mass"), product(tf, over & mask, "a told mass") >> half, "a told mass");
        if (m) port[n] = p, mass[n++] = m;
    }
    /* A repeated event is no longer the sole continuation if
     * its observed departures survive deleting a whole place.
     * Withdraw this exclusive proposal before closing the wave.
     * The live lower alternatives still decide where to go. */
    if (s->waiting && whole && !least && n == 1 && s->port_sym[port[0]] == s->repeated &&
        simplex_exit_radius(s->waiting,0,1)) n = 0;
    if (n) {
        simplex_lend(s, SIMPLEX_TOLD + k, port, mass, n);
        Lent *l = &s->lent[SIMPLEX_TOLD + k];
        l->whole = whole, l->least = least;
        l->flowed = room_for(l->flowed, &l->flowed_cap, l->len + 1, sizeof *l->flowed);
        l->then = room_for(l->then, &l->then_cap, s->n_told + 1, sizeof *l->then);
        for (size_t i = 0; i < l->len; i++) l->flowed[i] = s->flow[l->port[i]];
        memcpy(l->then, then, s->n_told * sizeof *then);
        s->told = room_for(s->told, &s->told_cap, s->n_told + 1, sizeof *s->told);
        s->told[s->n_told++] = SIMPLEX_TOLD + k;
        s->flow_valid = false;
    }
    free(port), free(then);
}

