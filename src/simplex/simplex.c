/* simplex.c: the medium (simplex.h). */
#include "simplex/simplex.h"

#include <stdlib.h>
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
    size_t need = (n_bits + SPAN_PLACES - 1) / SPAN_PLACES;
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

static void bf_clear(BitField *b) {
    if (b->words) memset(b->w, 0, b->words * sizeof *b->w);
}

static void bf_set(BitField *b, size_t idx) {
    bf_grow(b, idx + 1);
    b->w[idx / SPAN_PLACES] |= ((span)1 << (idx % SPAN_PLACES));
}

static void bf_unset(BitField *b, size_t idx) {
    if (idx / SPAN_PLACES < b->words) b->w[idx / SPAN_PLACES] &= ~((span)1 << (idx % SPAN_PLACES));
}

static void bf_free(BitField *b) {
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
        size_t old = s->tally_cap;
        s->tally = room_for(s->tally, &s->tally_cap, depth + 1, sizeof *s->tally);
        if (s->tally_cap > old) memset(s->tally + old, 0, (s->tally_cap - old) * sizeof *s->tally);
        s->tally_len = depth + 1;
    }
    return &s->tally[depth];
}

static size_t new_vertex(Simplex *s, size_t kind, size_t depth) {
    size_t idx = s->n_v++;
    if (s->n_v > s->v_cap) {
        size_t old_cap = s->v_cap, new_cap = room_past(s->n_v);
        s->v = resized(s->v, new_cap, sizeof *s->v);
        s->v_wave = resized(s->v_wave, new_cap, sizeof *s->v_wave);
        s->prev_wave = resized(s->prev_wave, new_cap, sizeof *s->prev_wave);
        memset(s->v + old_cap, 0, (new_cap - old_cap) * sizeof *s->v);
        memset(s->v_wave + old_cap, 0, (new_cap - old_cap) * sizeof *s->v_wave);
        memset(s->prev_wave + old_cap, 0, (new_cap - old_cap) * sizeof *s->prev_wave);
        s->v_cap = new_cap;
    }
    s->v[idx] = (Vertex){.kind = kind, .depth = depth, .merged = idx, .u0_head = NONE, .last = kind == V_PORT ? idx : NONE};
    (void)tally_at(s, depth);
    bf_grow(&s->act_v, s->n_v);
    bf_grow(&s->prev_act_v, s->n_v);
    s->card_dirty = true;
    return idx;
}

static size_t edge_pool_alloc(Simplex *s, size_t need) {
    size_t off = s->n_edges;
    s->n_edges = sum(s->n_edges, need, "the medium's edges");
    if (s->n_edges > s->edge_cap) {
        size_t old_cap = s->edge_cap, new_cap = room_past(s->n_edges);
        s->e_dst = resized(s->e_dst, new_cap, sizeof *s->e_dst);
        s->e_c = resized(s->e_c, new_cap, sizeof *s->e_c);
        memset(s->e_dst + old_cap, 0, (new_cap - old_cap) * sizeof *s->e_dst);
        memset(s->e_c + old_cap, 0, (new_cap - old_cap) * sizeof *s->e_c);
        s->edge_cap = new_cap;
    }
    return off;
}

static size_t edge_find(const Simplex *s, size_t v, size_t dst) {
    const Vertex *vv = &s->v[v];
    if (v == s->ground && !s->ground_unordered) return dst < vv->edge_len ? vv->edge_off + dst : NONE;
    for (size_t e = vv->edge_off; e < vv->edge_off + vv->edge_len; e++)
        if (s->e_dst[e] == dst) return e;
    return NONE;
}

/* The ground's counts before its j-th edge, read off its tree of running sums (each node j holds the counts of the lowest set
 * binary place of j's edges ending at j). */
static size_t ground_before(const Simplex *s, size_t j) {
    size_t r = 0;
    for (; j; j &= j - 1) r = sum(r, s->ground_sums[j - 1], "the ground's running sum");
    return r;
}

static void ground_count(Simplex *s, size_t i) { /* one count more on the ground's i-th edge */
    for (size_t j = i + 1, len = s->v[s->ground].edge_len; j <= len; j += j & (~j + 1))
        s->ground_sums[j - 1] = sum(s->ground_sums[j - 1], 1, "the ground's running sum");
}

static void ground_grown(Simplex *s) { /* the ground's newest edge, holding nought, into its running sums */
    size_t j = s->v[s->ground].edge_len;
    s->ground_sums = room_for(s->ground_sums, &s->ground_sums_cap, j, sizeof *s->ground_sums);
    s->ground_sums[j - 1] = ground_before(s, j - 1) - ground_before(s, j - (j & (~j + 1)));
}

static size_t edge_new(Simplex *s, size_t v, size_t dst) { /* an edge v -> dst holding nought */
    Vertex *vv = &s->v[v];
    if (vv->edge_len == vv->edge_cap) {
        size_t ncap = room_past(vv->edge_len + 1), noff = edge_pool_alloc(s, ncap);
        vv = &s->v[v];
        memcpy(s->e_dst + noff, s->e_dst + vv->edge_off, vv->edge_len * sizeof *s->e_dst);
        memcpy(s->e_c + noff, s->e_c + vv->edge_off, vv->edge_len * sizeof *s->e_c);
        vv->edge_off = noff, vv->edge_cap = ncap;
    }
    if (v == s->ground && dst != vv->edge_len) s->ground_unordered = true;
    size_t e = vv->edge_off + vv->edge_len++;
    s->e_dst[e] = dst, s->e_c[e] = 0;
    if (v == s->ground) ground_grown(s);
    return e;
}

static size_t places_of(size_t n) {
    size_t w = 0;
    while (n) n >>= 1, w++;
    return w;
}

/* The tube of v's class, (the places of its counts, its successors). */
static Tube *tube_at(Simplex *s, size_t v) {
    size_t w = places_of(s->v[v].n), t = s->v[v].edge_len;
    if (w >= s->tube_len) {
        size_t old = s->tube_cap;
        s->tube = room_for(s->tube, &s->tube_cap, w + 1, sizeof *s->tube);
        if (s->tube_cap > old) memset(s->tube + old, 0, (s->tube_cap - old) * sizeof *s->tube);
        s->tube_len = w + 1;
    }
    TubeRow *r = &s->tube[w];
    if (t >= r->len) {
        size_t old = r->cap;
        r->at = room_for(r->at, &r->cap, t + 1, sizeof *r->at);
        if (r->cap > old) memset(r->at + old, 0, (r->cap - old) * sizeof *r->at);
        r->len = t + 1;
    }
    return &r->at[t];
}

/* A count of c entering (in) or leaving its depth's frequencies of frequencies. */
static void tally(Tally *t, size_t c, bool in) {
    size_t *k = c == 1 ? &t->once : c == 1 + 1 ? &t->twice : NULL;
    if (k) *k = in ? *k + 1 : *k - 1;
}

/* One more count on edge e of v. */
static void count_up(Simplex *s, size_t v, size_t e) {
    Tally *t = tally_at(s, s->v[v].depth);
    tally(t, s->e_c[e], false);
    s->e_c[e] = sum(s->e_c[e], 1, "an edge's count");
    tally(t, s->e_c[e], true);
    Vertex *vv = &s->v[v];
    vv->n = sum(vv->n, 1, "a vertex's counts");
    size_t i = e - vv->edge_off, c = s->e_c[e], ct = s->e_c[vv->edge_off + vv->top];
    if (c > ct || (c == ct && i < vv->top)) vv->top = i;
    if (v == s->ground) ground_count(s, i);
}

/* A vertex's edges taken out of (or put back into) its depth's tallies. */
static void tally_vertex(Simplex *s, size_t v, bool in) {
    Tally *t = tally_at(s, s->v[v].depth);
    for (size_t e = s->v[v].edge_off; e < s->v[v].edge_off + s->v[v].edge_len; e++) tally(t, s->e_c[e], in);
}

static void active_push(Simplex *s, size_t cv, size_t wave) {
    if (!wave || bf_has(&s->act_v, cv)) return;
    bf_set(&s->act_v, cv);
    s->act_list = room_for(s->act_list, &s->act_cap, s->act_len + 1, sizeof *s->act_list);
    s->act_list[s->act_len++] = cv;
    s->v_wave[cv] = wave;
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
        for (size_t f = 0; f < s->n_faces; f++)
            s->f_u0[f] = simplex_canon(s, s->face[f].u0), s->f_u1[f] = simplex_canon(s, s->face[f].u1);
        card_put(s->card, s->d_f_u0, s->f_u0, s->n_faces * sizeof(size_t));
        card_put(s->card, s->d_f_u1, s->f_u1, s->n_faces * sizeof(size_t));
    }
    s->card_dirty = false;
}

/* ---- lifecycle ----------------------------------------------------------------------------------------------------------- */

void simplex_init(Simplex *s, Card *card) {
    memset(s, 0, sizeof *s);
    s->wave = (size_t)1 << (SPAN_PLACES >> 1);
    s->remainder = s->wave;
    s->card = card;
    if (card) card_load(card, "simplex", simplex_lanes);
    s->ground = new_vertex(s, V_GROUND, 0);
    s->card_dirty = true;
}

void simplex_free(Simplex *s) {
    card_release_bufs(s);
    free(s->port_sym), free(s->port_v);
    free(s->v), free(s->v_wave), free(s->prev_wave);
    free(s->e_dst), free(s->e_c), free(s->fi), free(s->fi_u1), free(s->ground_sums);
    free(s->face), free(s->f_u0), free(s->f_u1), free(s->f_tgt);
    free(s->tally);
    for (size_t w = 0; w < s->tube_len; w++) free(s->tube[w].at);
    free(s->tube);
    bf_free(&s->act_v), bf_free(&s->prev_act_v), bf_free(&s->seen);
    free(s->act_list), free(s->prev_list), free(s->chain), free(s->chain_in), free(s->chain_y), free(s->flow);
    free(s->places);
    memset(s, 0, sizeof *s);
}

void simplex_reset_wave(Simplex *s) {
    bf_clear(&s->act_v), bf_clear(&s->prev_act_v);
    if (s->n_v) memset(s->v_wave, 0, s->n_v * sizeof *s->v_wave), memset(s->prev_wave, 0, s->n_v * sizeof *s->prev_wave);
    s->act_len = s->prev_len = 0;
}

size_t simplex_canon(const Simplex *s, size_t v) {
    while (s->v[v].merged != v) v = s->v[v].merged;
    return v;
}

size_t simplex_ensure_port(Simplex *s, size_t sym) {
    if (sym < s->n_ports && s->port_sym[sym] == sym) return sym; /* symbols named in the order first heard are their own ports */
    for (size_t p = 0; p < s->n_ports; p++)
        if (s->port_sym[p] == sym) return p;
    size_t p = s->n_ports++;
    if (s->n_ports > s->port_cap) {
        size_t new_cap = room_past(s->n_ports);
        s->port_sym = resized(s->port_sym, new_cap, sizeof *s->port_sym);
        s->port_v = resized(s->port_v, new_cap, sizeof *s->port_v);
        s->port_cap = new_cap;
    }
    s->port_sym[p] = sym, s->port_v[p] = new_vertex(s, V_PORT, 1);
    if (s->n_ports > s->scratch_ports) {
        size_t ncap = room_past(s->n_ports), old = s->scratch_ports;
        s->flow = resized(s->flow, ncap, sizeof *s->flow);
        memset(s->flow + old, 0, (ncap - old) * sizeof *s->flow);
        s->scratch_ports = ncap;
    }
    return p;
}

/* Where among v's faces in order the first whose other vertex is at or past u1 lies. */
static size_t face_at(const Simplex *s, size_t v, size_t u1) {
    size_t lo = 0, hi = s->v[v].fi_len;
    const size_t *fu = s->fi_u1 + s->v[v].fi_off;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (fu[mid] < u1) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static void face_index(Simplex *s, size_t v, size_t f) { /* face f into v's faces in order */
    Vertex *vv = &s->v[v];
    if (vv->fi_len == vv->fi_cap) {
        size_t ncap = room_past(vv->fi_len + 1), noff = s->n_fi, cap = s->fi_cap;
        s->n_fi = sum(s->n_fi, ncap, "the faces' order");
        s->fi = room_for(s->fi, &s->fi_cap, s->n_fi, sizeof *s->fi);
        s->fi_u1 = room_for(s->fi_u1, &cap, s->n_fi, sizeof *s->fi_u1);
        vv = &s->v[v];
        if (vv->fi_len) memcpy(s->fi + noff, s->fi + vv->fi_off, vv->fi_len * sizeof *s->fi);
        if (vv->fi_len) memcpy(s->fi_u1 + noff, s->fi_u1 + vv->fi_off, vv->fi_len * sizeof *s->fi_u1);
        vv->fi_off = noff, vv->fi_cap = ncap;
    }
    size_t at = face_at(s, v, s->face[f].u1), *fi = s->fi + vv->fi_off, *fu = s->fi_u1 + vv->fi_off;
    memmove(fi + at + 1, fi + at, (vv->fi_len - at) * sizeof *fi);
    memmove(fu + at + 1, fu + at, (vv->fi_len - at) * sizeof *fu);
    fi[at] = f, fu[at] = s->face[f].u1, vv->fi_len++;
}

static size_t face_find(const Simplex *s, size_t cu0, size_t cu1) {
    if (!s->folded) { /* unfolded, a face's vertices are classes of their own: halve its start's faces in order */
        size_t at = face_at(s, cu0, cu1);
        return at < s->v[cu0].fi_len && s->fi_u1[s->v[cu0].fi_off + at] == cu1 ? s->fi[s->v[cu0].fi_off + at] : NONE;
    }
    for (size_t f = s->v[cu0].u0_head; f != NONE; f = s->face[f].next_u0)
        if (simplex_canon(s, s->face[f].u1) == cu1) return f;
    return NONE;
}

static size_t face_dual(Simplex *s, size_t u0, size_t u1) { /* the vertex of face (u0, u1), born if new */
    size_t cu0 = simplex_canon(s, u0), cu1 = simplex_canon(s, u1);
    size_t f = face_find(s, cu0, cu1);
    if (f != NONE) return simplex_canon(s, s->face[f].target);
    size_t d0 = s->v[cu0].depth, d1 = s->v[cu1].depth;
    size_t vd = new_vertex(s, V_FACE, (d0 > d1 ? d0 : d1) + 1);
    s->v[vd].last = s->v[cu1].last;
    f = s->n_faces++;
    if (s->n_faces > s->face_cap) {
        size_t new_cap = room_past(s->n_faces);
        s->face = resized(s->face, new_cap, sizeof *s->face);
        s->f_u0 = resized(s->f_u0, new_cap, sizeof *s->f_u0);
        s->f_u1 = resized(s->f_u1, new_cap, sizeof *s->f_u1);
        s->f_tgt = resized(s->f_tgt, new_cap, sizeof *s->f_tgt);
        s->face_cap = new_cap;
    }
    s->face[f] = (Face){.u0 = cu0, .u1 = cu1, .target = vd, .next_u0 = s->v[cu0].u0_head};
    s->v[cu0].u0_head = f;
    if (!s->folded) face_index(s, cu0, f);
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
                size_t cd = simplex_canon(s, s->face[f].target);
                if (!bf_has(&s->act_v, cd)) active_push(s, cd, fout[f]), changed = true;
            }
        }
        free(fout);
        return;
    }
    if (!s->folded && s->act_len == 1 && s->v[s->act_list[0]].kind == V_PORT) {
        /* Unfolded, every face joins a past context to the port that followed it, one face a pair: the port that fired meets each
         * past context in at most one face, and what that face lights lights no other. The sweep below, read once. */
        size_t port = s->act_list[0], w1 = s->v_wave[port];
        for (size_t i = 0; i < s->prev_len; i++) {
            size_t u0 = s->prev_list[i], w0 = s->prev_wave[u0], f = w0 ? face_find(s, u0, port) : NONE;
            if (f != NONE && !bf_has(&s->act_v, s->face[f].target)) active_push(s, s->face[f].target, w0 < w1 ? w0 : w1);
        }
        return;
    }
    for (bool changed = true; changed;) {
        changed = false;
        for (size_t i = 0; i < s->prev_len; i++) {
            size_t cu0 = simplex_canon(s, s->prev_list[i]), w0 = s->prev_wave[s->prev_list[i]];
            if (!w0) continue;
            for (size_t f = s->v[cu0].u0_head; f != NONE; f = s->face[f].next_u0) {
                size_t cu1 = simplex_canon(s, s->face[f].u1);
                if (!bf_has(&s->act_v, cu1)) continue;
                size_t cd = simplex_canon(s, s->face[f].target);
                if (bf_has(&s->act_v, cd)) continue;
                size_t w1 = s->v_wave[cu1];
                active_push(s, cd, w0 < w1 ? w0 : w1), changed = true;
            }
        }
    }
}

/* ---- the wave: deepest active vertex to the ground to every port ------------------------------------------------------- */

static bool deeper(const Simplex *s, size_t a, size_t b) {
    if (s->v[a].depth != s->v[b].depth) return s->v[a].depth > s->v[b].depth;
    return a < b;
}

static void sort_deepest(const Simplex *s, size_t *a, size_t *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    sort_deepest(s, a, tmp, mid);
    sort_deepest(s, a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = deeper(s, a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

static void make_chain(Simplex *s) {
    s->chain = room_for(s->chain, &s->chain_cap, s->act_len + 1, sizeof *s->chain);
    size_t *tmp = nought(s->act_len + 1, sizeof *tmp);
    if (s->act_len) memcpy(s->chain, s->act_list, s->act_len * sizeof *s->chain);
    sort_deepest(s, s->chain, tmp, s->act_len);
    free(tmp);
    s->chain[s->act_len] = s->ground;
    s->chain_len = s->act_len + 1;
}

/* What one junction passes to its successors. Its successor w is owed c(w) - D, D = N1 / (N1 + 2 N2) at its depth, of n: by those
 * alone it would hold (n - D T) / n of the wave, as interpolated Kneser-Ney does. That ratio is its tube's first K of evidence; the
 * tube of its class then holds (carried + that) / (carried + missed + K), what the world's returning flow has credited it with
 * (tubes_return). What it holds is dealt as the c(w) - D, each successor given the floor of the running share at its end less the
 * floor at its start, so the shares tile what it holds; the rest goes on (where a product would pass half a span, both sides of the
 * ratio release the same low places). With `only` a port, returns that port's share and passes nothing. */
typedef struct { size_t held, den, disc, total, shift; } Deal; /* what a junction holds, and its successors' discounted counts */

/* Junction v met by a wave: what it holds and how it deals it, or false where it has nothing to deal. */
static bool deal_of(Simplex *s, size_t v, size_t wave, Deal *d) {
    const Tube *tb = tube_at(s, v);
    const Vertex *vv = &s->v[v];
    const Tally *t = &s->tally[vv->depth];
    size_t den = sum(t->once, t->twice << 1, "a depth's tallies"), disc = t->once, total = 0, shift = 0;
    if (!den) den = 1, disc = 0;
    if (!s->folded) /* unfolded, every edge holds a count: the total is its counts' less a discount an edge */
        total = product(vv->n, den, "a junction's total") - product(disc, vv->edge_len, "a junction's total");
    else
        for (size_t e = vv->edge_off; e < vv->edge_off + vv->edge_len; e++)
            if (s->e_c[e]) total = sum(total, product(s->e_c[e], den, "an edge's conductance") - disc, "a junction's total");
    if (!total) return false;
    size_t all = product(vv->n, den, "a junction's counts");
    while ((all >> shift) >> (SPAN_PLACES >> 1)) shift++;
    size_t K = (size_t)1 << (SPAN_PLACES >> 1 >> 1), first = product(K, total >> shift, "a tube's first") / (all >> shift);
    size_t hc = sum(tb->carried, first, "a tube"), ht = sum(sum(tb->carried, tb->missed, "a tube"), K, "a tube"), hs = 0;
    while ((ht >> hs) >> (SPAN_PLACES >> 1)) hs++;
    *d = (Deal){.held = product(wave, hc >> hs, "a tube's hold") / (ht >> hs), .den = den, .disc = disc, .total = total};
    while ((total >> d->shift) >> (SPAN_PLACES >> 1)) d->shift++;
    return true;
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
    if (p >= s->v[s->ground].edge_len) return 0;
    size_t lo = ground_run(s, d, p);
    return dealt(d, lo + owed(d, s->e_c[s->v[s->ground].edge_off + p])) - dealt(d, lo);
}

static bool ground_in_order(const Simplex *s) { return !s->ground_unordered && !s->folded; }

static size_t junction(Simplex *s, size_t v, size_t wave, size_t only) {
    Deal d;
    if (!deal_of(s, v, wave, &d)) return 0;
    if (only != NONE && v == s->ground && ground_in_order(s)) return ground_share(s, &d, only);
    const Vertex *vv = &s->v[v];
    size_t run = 0, done = 0;
    for (size_t e = vv->edge_off; e < vv->edge_off + vv->edge_len; e++) {
        size_t c = s->e_c[e], p = s->e_dst[e];
        if (!c) continue;
        run = sum(run, owed(&d, c), "a junction's run");
        size_t upto = dealt(&d, run);
        if (only == NONE) s->flow[p] = sum(s->flow[p], upto - done, "a port's flow");
        else if (p == only) return upto - done;
        done = upto;
    }
    return only == NONE ? done : 0;
}

void simplex_flow(Simplex *s) {
    size_t np = s->n_ports;
    make_chain(s);
    if (!np) return;
    memset(s->flow, 0, np * sizeof *s->flow);
    size_t wave = s->wave;
    s->chain_in = room_for(s->chain_in, &s->chain_in_cap, s->chain_len, sizeof *s->chain_in);
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        s->chain_in[i] = wave;
        if (s->v[v].n && wave) wave -= junction(s, v, wave, NONE);
    }
    size_t base = wave / np, rest = wave % np;
    for (size_t p = 0; p < np; p++) s->flow[p] = sum(s->flow[p], base + (p < rest ? 1 : 0), "a port's flow");
}

/* ---- the one step ------------------------------------------------------------------------------------------------------- */

static bool shallower(const Simplex *s, size_t a, size_t b) {
    if (s->v[a].depth != s->v[b].depth) return s->v[a].depth < s->v[b].depth;
    return a < b;
}

/* Division: each symbol heard, the shallowest context of two moments ago not yet followed by the last symbol is extended by it, and
 * the new vertex takes the world's symbol: one face a symbol heard. */
static void divide(Simplex *s, size_t y) {
    size_t u1 = NONE;
    for (size_t i = 0; i < s->act_len; i++)
        if (s->v[s->act_list[i]].kind == V_PORT) u1 = s->act_list[i];
    if (u1 == NONE || !s->prev_len) return;
    size_t best = NONE;
    for (size_t i = 0; i < s->prev_len; i++) {
        size_t cu = s->prev_list[i];
        if (face_find(s, cu, u1) != NONE) continue;
        if (best == NONE || shallower(s, cu, best)) best = cu;
    }
    if (best == NONE) return;
    size_t vd = face_dual(s, best, u1);
    count_up(s, vd, edge_new(s, vd, y));
}

/* The tubes' return: the world's symbol's flow goes back along the junctions it came through. Each junction's class is credited with
 * the part of that flow the junction gave, and debited with the part that reached it and was given further on, in parts of K of the
 * whole: a tube widens with what it carried of the world. */
static void tubes_credit(Simplex *s, size_t fy, const size_t *a) { /* a: what each junction gave the world's symbol */
    size_t before = 0, K = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    if (!fy) return;
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        if (!s->v[v].n || !s->chain_in[i]) continue;
        Tube *tb = tube_at(s, v);
        tb->carried = sum(tb->carried, product(a[i], K, "a tube's credit") / fy, "a tube");
        tb->missed = sum(tb->missed, product(fy - before - a[i], K, "a tube's debit") / fy, "a tube");
        before = sum(before, a[i], "the returning flow");
    }
}

static void tubes_return(Simplex *s, size_t y) {
    s->chain_y = room_for(s->chain_y, &s->chain_y_cap, s->chain_len, sizeof *s->chain_y);
    for (size_t i = 0; i < s->chain_len; i++)
        s->chain_y[i] = s->v[s->chain[i]].n && s->chain_in[i] ? junction(s, s->chain[i], s->chain_in[i], y) : 0;
    tubes_credit(s, s->flow[y], s->chain_y);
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
    bf_grow(&s->prev_act_v, s->n_v), bf_grow(&s->act_v, s->n_v);
    for (size_t i = 0; i < s->prev_len; i++) bf_unset(&s->prev_act_v, s->prev_list[i]); /* the field moves by its lists: a moment
                                                                                         * costs what is active, not every vertex */
    s->prev_len = s->act_len;
    s->prev_list = room_for(s->prev_list, &s->prev_cap, s->prev_len + 1, sizeof *s->prev_list);
    if (s->prev_len) memcpy(s->prev_list, s->act_list, s->prev_len * sizeof *s->act_list);
    for (size_t i = 0; i < s->prev_len; i++)
        s->prev_wave[s->prev_list[i]] = s->v_wave[s->prev_list[i]], bf_set(&s->prev_act_v, s->prev_list[i]);
    for (size_t i = 0; i < s->act_len; i++) s->v_wave[s->act_list[i]] = 0, bf_unset(&s->act_v, s->act_list[i]);
    s->act_len = 0;
    active_push(s, simplex_canon(s, s->port_v[y]), s->wave);
    propagate_hop(s);
    for (size_t i = 0; i < s->prev_len; i++) s->prev_wave[s->prev_list[i]] = 0;
}

static void push(Simplex *s, size_t lo, size_t arc); /* the mouth crossed by hearing: the arc [lo, lo + arc) taken in */

static size_t top_port(const Simplex *s, size_t v) { return s->e_dst[s->v[v].edge_off + s->v[v].top]; }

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
static size_t hear(Simplex *s, size_t world_sym) {
    make_chain(s);
    size_t np = s->n_ports, y = simplex_ensure_port(s, world_sym), wave = s->wave, lo = 0, fy = 0, best = NONE, most = 0;
    bool fresh = s->n_ports > np, ground_deals = false;
    Deal g = {0};
    s->chain_in = room_for(s->chain_in, &s->chain_in_cap, s->chain_len, sizeof *s->chain_in);
    s->chain_y = room_for(s->chain_y, &s->chain_y_cap, s->chain_len, sizeof *s->chain_y);
    for (size_t i = 0; i + 1 < s->chain_len; i++) {
        const Vertex *vv = &s->v[s->chain[i]];
        for (size_t e = vv->edge_off; e < vv->edge_off + vv->edge_len; e++) s->flow[s->e_dst[e]] = 0;
    }
    if (s->v[s->ground].n) s->flow[top_port(s, s->ground)] = 0; /* the flow array gathers the active contexts' shares, the ground's
                                                                * commonest among them */
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        Deal d;
        s->chain_in[i] = wave, s->chain_y[i] = 0;
        if (!s->v[v].n || !wave || !deal_of(s, v, wave, &d)) continue;
        wave -= d.held;
        if (v == s->ground) {
            size_t len = s->v[v].edge_len;
            g = d, ground_deals = true;
            lo = sum(lo, dealt(&d, ground_run(s, &d, y < len ? y : len)), "an arc's start");
            s->chain_y[i] = ground_share(s, &d, y);
            continue;
        }
        const Vertex *vv = &s->v[v];
        size_t run = 0, done = 0;
        for (size_t e = vv->edge_off; e < vv->edge_off + vv->edge_len; e++) {
            size_t p = s->e_dst[e], upto = dealt(&d, run = sum(run, owed(&d, s->e_c[e]), "a junction's run"));
            s->flow[p] = sum(s->flow[p], upto - done, "a port's flow");
            if (p < y) lo = sum(lo, upto - done, "an arc's start");
            else if (p == y) s->chain_y[i] = upto - done;
            done = upto;
        }
    }
    size_t base = wave / np, rest = wave % np;
    lo = sum(lo, sum(product(base, y, "an arc's start"), y < rest ? y : rest, "an arc's start"), "an arc's start");
    if (!fresh) {
        fy = base + (y < rest ? 1 : 0);
        for (size_t i = 0; i < s->chain_len; i++) fy = sum(fy, s->chain_y[i], "the world's symbol's flow");
    }
    for (size_t i = 0; i < s->chain_len; i++) {
        size_t v = s->chain[i];
        if (!s->v[v].n) continue;
        size_t p = top_port(s, v), f = sum(base + (p < rest ? 1 : 0), s->flow[p], "a port's flow");
        f = sum(f, ground_deals ? ground_share(s, &g, p) : 0, "a port's flow");
        if (best == NONE || f > most || (f == most && p < best)) best = p, most = f;
    }
    if (fy) push(s, lo, fy);
    heard(s, y, best, fy);
    s->heard_flow = fy, s->most_flow = most;
    tubes_credit(s, fy, s->chain_y);
    counts_return(s, y);
    divide(s, y);
    hop(s, y);
    s->steps++;
    return best != NONE ? s->port_sym[best] : NONE;
}

size_t simplex_step(Simplex *s, size_t world_sym) {
    if (world_sym != NONE && s->n_ports && ground_in_order(s)) return hear(s, world_sym);
    simplex_flow(s);
    size_t best_p = NONE;
    for (size_t i = 0; i < s->chain_len; i++) { /* what she would have said: of the ports each active context holds most counts for */
        size_t v = s->chain[i], p = s->v[v].n ? top_port(s, v) : NONE;
        if (p != NONE && (best_p == NONE || s->flow[p] > s->flow[best_p] || (s->flow[p] == s->flow[best_p] && p < best_p)))
            best_p = p;
    }
    s->most_flow = best_p != NONE ? s->flow[best_p] : 0;

    size_t y = NONE, said = NONE;
    if (world_sym != NONE) {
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
    } else {
        if (!s->n_ports) return NONE;
        size_t *drive = nought(s->n_ports, sizeof *drive);
        for (size_t p = 0; p < s->n_ports; p++) {
            size_t f = s->flow[p] >> (SPAN_PLACES >> 1 >> 1);
            drive[p] = f * f;
        }
        y = simplex_pick(s, drive);
        free(drive);
        said = s->port_sym[y];
    }

    hop(s, y);
    s->steps++;
    return said;
}

/* Where a running sum of the drives falls on the circle of W places: the arcs tile it exactly, the last ending at W. */
static size_t on_circle(const Simplex *s, size_t run, size_t total, size_t shift) {
    size_t a = run >> shift, b = total >> shift;
    return a == b ? s->wave : product(a, s->wave, "a place on the circle") / b;
}

void simplex_take(Simplex *s, const size_t *drive, size_t y) {
    size_t total = 0, shift = 0, run = 0;
    for (size_t p = 0; p < s->n_ports; p++) total = sum(total, drive[p], "the drives");
    if (!total) return;
    while (total >> shift > s->wave) shift++;
    for (size_t p = 0; p < y; p++) run += drive[p];
    size_t lo = on_circle(s, run, total, shift), arc = on_circle(s, run + drive[y], total, shift) - lo;
    if (arc) push(s, lo, arc);
}

static void push(Simplex *s, size_t lo, size_t arc) {
    size_t half = SPAN_PLACES >> 1;
    if (s->remainder >> half >= arc) {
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

void simplex_follow(Simplex *s, size_t sym) {
    hop(s, simplex_ensure_port(s, sym));
    s->steps++;
}

/* ---- fusion ------------------------------------------------------------------------------------------------------------- */

/* Whether one class describes u's and v's futures more cheaply than two: Pearson's statistic of their 2 x d table,
 * X^2 = sum_w (c_u(w) sv - c_v(w) su)^2 / (su sv (c_u(w) + c_v(w))), is at most what the second class's d - 1 free counts would cost,
 * (d - 1) log2(su + sv) (the Schwarz criterion, in binary places). In registers where they hold it, else in counts. */
static bool agree(const Simplex *s, size_t u, size_t v, bool evidenced) {
    size_t su = s->v[u].n, sv = s->v[v].n, d = 0;
    const Vertex *vu = &s->v[u], *vv = &s->v[v];
    Count stat = {0}, x = {0}, y = {0}, z = {0}, q = {0}, r = {0};
    for (size_t pass = 0; pass < 1 + 1; pass++) {
        const Vertex *va = pass ? vv : vu;
        for (size_t e = va->edge_off; e < va->edge_off + va->edge_len; e++) {
            size_t ca = s->e_c[e], eb = edge_find(s, pass ? u : v, s->e_dst[e]), cb = eb != NONE ? s->e_c[eb] : 0;
            if (pass && eb != NONE) continue;
            size_t cu = pass ? cb : ca, cv = pass ? ca : cb, a, b, dd, sq, k = cu + cv;
            d++;
            if (!ckd_mul(&a, cu, sv) && !ckd_mul(&b, cv, su) && (dd = a > b ? a - b : b - a, !ckd_mul(&sq, dd, dd))) {
                count_add_small(&stat, sq / k);
                continue;
            }
            Way w;
            count_of(&x, cu), count_of(&y, sv), count_multiply(&z, &x, &y);
            count_of(&x, cv), count_of(&y, su), count_multiply(&q, &x, &y);
            count_difference(&r, &w, &z, &q), count_multiply(&z, &r, &r);
            count_of(&y, k), count_divide(&q, &r, &z, &y), count_add(&stat, &stat, &q);
        }
    }
    size_t places = 0;
    for (size_t n = sum(su, sv, "two vertices' counts"); n; n >>= 1) places++;
    size_t cost = (d ? d - 1 : 0) * places;
    if (evidenced && (su <= cost || sv <= cost)) { /* a class not yet worth describing is not glued */
        count_free(&stat), count_free(&x), count_free(&y), count_free(&z), count_free(&q), count_free(&r);
        return false;
    }
    count_of(&x, su), count_of(&y, sv), count_multiply(&z, &x, &y);
    count_of(&x, d ? d - 1 : 0), count_multiply(&q, &z, &x);
    count_of(&x, places), count_multiply(&z, &q, &x);
    Way cmp = count_order(&stat, &z);
    count_free(&stat), count_free(&x), count_free(&y), count_free(&z), count_free(&q), count_free(&r);
    return cmp != ABOVE;
}

static void glue(Simplex *s, size_t u, size_t v) { /* v's counts and faces into u */
    tally_vertex(s, u, false), tally_vertex(s, v, false);
    Vertex *vv = &s->v[v];
    for (size_t k = 0; k < vv->edge_len; k++) {
        size_t ev = vv->edge_off + k, p = s->e_dst[ev], c = s->e_c[ev];
        size_t eu = edge_find(s, u, p);
        if (eu == NONE) eu = edge_new(s, u, p);
        vv = &s->v[v];
        s->e_c[eu] = sum(s->e_c[eu], c, "a glued count");
    }
    Vertex *vu = &s->v[u];
    vu->n = sum(vu->n, s->v[v].n, "a glued total");
    for (size_t k = vu->top = 0; k < vu->edge_len; k++)
        if (s->e_c[vu->edge_off + k] > s->e_c[vu->edge_off + vu->top]) vu->top = k;
    s->v[v].n = 0;
    tally_vertex(s, u, true);
    s->v[v].merged = u;
    while (s->v[v].u0_head != NONE) {
        size_t f = s->v[v].u0_head;
        s->v[v].u0_head = s->face[f].next_u0;
        s->face[f].u0 = u, s->face[f].next_u0 = s->v[u].u0_head, s->v[u].u0_head = f;
    }
    s->quotients++;
    s->card_dirty = true;
}

static size_t extension(const Simplex *s, size_t u, size_t z) { /* the class of u followed by port vertex z, or NONE */
    size_t f = face_find(s, u, z);
    return f == NONE ? NONE : simplex_canon(s, s->face[f].target);
}

/* Whether u and v are one state: their futures agree, and so, recursively, do their extensions by each symbol both have. A pair met
 * again on the way (the glued complex has cycles) is taken as agreeing, as a bisimulation is checked. */
static bool compatible(Simplex *s, size_t u, size_t v, bool evidenced, BitField *seen, size_t **marks, size_t *nm, size_t *cap) {
    if (u == v || bf_has(seen, u)) return true;
    if (!agree(s, u, v, evidenced)) return false;
    bf_set(seen, u);
    *marks = room_for(*marks, cap, *nm + 1, sizeof **marks);
    (*marks)[(*nm)++] = u;
    for (size_t f = s->v[u].u0_head; f != NONE; f = s->face[f].next_u0) {
        size_t z = simplex_canon(s, s->face[f].u1), tu = simplex_canon(s, s->face[f].target), tv = extension(s, v, z);
        if (tv != NONE && tu != tv && !compatible(s, tu, tv, false, seen, marks, nm, cap)) return false;
    }
    return true;
}

static bool one_state(Simplex *s, size_t u, size_t v) {
    size_t *marks = NULL, nm = 0, cap = 0;
    bool same = compatible(s, u, v, true, &s->seen, &marks, &nm, &cap);
    for (size_t i = 0; i < nm; i++) s->seen.w[marks[i] / SPAN_PLACES] &= ~((span)1 << (marks[i] % SPAN_PLACES));
    free(marks);
    return same;
}

/* v folded into u: counts summed, v's faces handed to u, and the extensions both have folded in turn. */
static size_t fold(Simplex *s, size_t u, size_t v) {
    u = simplex_canon(s, u), v = simplex_canon(s, v);
    if (u == v) return 0;
    size_t *pairs = NULL, np = 0, cap = 0, folded = 1;
    for (size_t f = s->v[v].u0_head; f != NONE; f = s->face[f].next_u0) {
        size_t z = simplex_canon(s, s->face[f].u1), tu = extension(s, u, z), tv = simplex_canon(s, s->face[f].target);
        if (tu == NONE || tu == tv) continue;
        pairs = room_for(pairs, &cap, np + 1 + 1, sizeof *pairs);
        pairs[np++] = tu, pairs[np++] = tv;
    }
    glue(s, u, v);
    for (size_t i = 0; i < np; i += 1 + 1) folded += fold(s, pairs[i], pairs[i + 1]);
    free(pairs);
    return folded;
}

static size_t dominant(const Simplex *s, size_t v) { /* the port v's most counts go to, the first made where several do */
    size_t best = NONE, bc = 0;
    for (size_t e = s->v[v].edge_off; e < s->v[v].edge_off + s->v[v].edge_len; e++)
        if (s->e_c[e] > bc || (s->e_c[e] == bc && s->e_dst[e] < best)) best = s->e_dst[e], bc = s->e_c[e];
    return best;
}

typedef struct { size_t last, top, n, v; } Candidate; /* a vertex, keyed by its context's last symbol and its dominant successor */

static bool cand_before(const Candidate *a, const Candidate *b) {
    if (a->last != b->last) return a->last < b->last;
    if (a->top != b->top) return a->top < b->top;
    if (a->n != b->n) return a->n > b->n;
    return a->v < b->v;
}

static void sort_cands(Candidate *a, Candidate *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    sort_cands(a, tmp, mid);
    sort_cands(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = cand_before(&a[i], &a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

/* The active lists after a gluing: each vertex its class, each class once. */
static void recanon(Simplex *s, size_t *list, size_t *len, BitField *bf, size_t *wave) {
    size_t k = 0;
    bf_clear(bf);
    for (size_t i = 0; i < *len; i++) {
        size_t v = list[i], c = simplex_canon(s, v), w = wave[v];
        wave[v] = 0;
        if (bf_has(bf, c)) continue;
        bf_set(bf, c), wave[c] = w, list[k++] = c;
    }
    *len = k;
}

/* Fusion. Face vertices with some count above one, keyed by their context's last symbol and their dominant successor; within a key,
 * heaviest first, each joins the first class leader whose futures agree with its own, or leads a class of its own. */
size_t simplex_quotient(Simplex *s) {
    Candidate *c = nought(s->n_v + 1, sizeof *c), *tmp = nought(s->n_v + 1, sizeof *tmp);
    size_t nc = 0, glued = 0, *lead = nought(s->n_v + 1, sizeof *lead);
    for (size_t v = 0; v < s->n_v; v++)
        if (s->v[v].kind == V_FACE && s->v[v].merged == v && s->v[v].n > s->v[v].edge_len)
            c[nc++] = (Candidate){s->v[v].last, dominant(s, v), s->v[v].n, v};
    sort_cands(c, tmp, nc);
    for (size_t i = 0, start = 0, leads = 0; i < nc; i++) {
        if (i == 0 || c[i].last != c[i - 1].last || c[i].top != c[i - 1].top) start = i, leads = 0;
        size_t v = c[i].v, j = 0;
        if (s->v[v].merged != v) continue;
        for (; j < leads; j++)
            if (simplex_canon(s, lead[start + j]) == lead[start + j] && one_state(s, lead[start + j], v)) break;
        if (j < leads) glued += fold(s, lead[start + j], v);
        else lead[start + leads++] = v;
    }
    free(c), free(tmp), free(lead);
    if (glued) {
        s->folded = true;
        recanon(s, s->act_list, &s->act_len, &s->act_v, s->v_wave);
        recanon(s, s->prev_list, &s->prev_len, &s->prev_act_v, s->prev_wave);
    }
    return glued;
}
