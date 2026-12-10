/* holarchy.c: levels of the medium (holarchy.h). */
#include "holarchy/holarchy.h"

#include <stdckdint.h>
#include <stdlib.h>
#include <string.h>

static size_t new_node(Level *L, size_t parent, size_t sym) {
    L->node = room_for(L->node, &L->node_cap, L->n_nodes + 1, sizeof *L->node);
    size_t k = L->n_nodes++;
    L->node[k] = (Spelling){.parent = parent, .sym = sym, .unit = NONE};
    return k;
}

static size_t child(Level *L, size_t at, size_t sym) { /* the node past `at` by sym, made if new */
    size_t lo = 0, hi = L->node[at].kid_len;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1), c = L->kid[L->node[at].kid_off + mid];
        if (L->node[c].sym == sym) return c;
        if (L->node[c].sym < sym) lo = mid + 1;
        else hi = mid;
    }
    if (L->node[at].kid_len == L->node[at].kid_cap) {
        size_t ncap = room_past(L->node[at].kid_len + 1), noff = L->n_kid;
        if (ckd_add(&L->n_kid, L->n_kid, ncap)) refuse("a level's spellings");
        L->kid = room_for(L->kid, &L->kid_cap, L->n_kid, sizeof *L->kid);
        if (L->node[at].kid_len) memcpy(L->kid + noff, L->kid + L->node[at].kid_off, L->node[at].kid_len * sizeof *L->kid);
        L->node[at].kid_off = noff, L->node[at].kid_cap = ncap;
    }
    size_t k = new_node(L, at, sym), *kid = L->kid + L->node[at].kid_off;
    memmove(kid + lo + 1, kid + lo, (L->node[at].kid_len - lo) * sizeof *kid);
    kid[lo] = k, L->node[at].kid_len++;
    return k;
}

static void level_init(Level *L) {
    memset(L, 0, sizeof *L);
    simplex_init(&L->m, NULL);
    (void)new_node(L, NONE, NONE);
    L->at = 0;
}

void holarchy_init(Holarchy *h, size_t levels) {
    memset(h, 0, sizeof *h);
    h->lv = room_for(h->lv, &h->cap, levels ? levels : 1, sizeof *h->lv);
    h->n = levels ? levels : 1;
    for (size_t k = 0; k < h->n; k++) level_init(&h->lv[k]);
    hold_init(&h->hold);
}

void holarchy_free(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) simplex_free(&h->lv[k].m), free(h->lv[k].node), free(h->lv[k].kid), free(h->lv[k].unit_node);
    free(h->lv), free(h->tilt);
    hold_free(&h->hold);
    memset(h, 0, sizeof *h);
}

/* The unit the run at L->at is, named if new. */
static size_t unit_of(Level *L) {
    size_t at = L->at;
    if (L->node[at].unit == NONE) {
        L->unit_node = room_for(L->unit_node, &L->unit_cap, L->n_units + 1, sizeof *L->unit_node);
        L->unit_node[L->n_units] = at;
        L->node[at].unit = L->n_units++;
    }
    return L->node[at].unit;
}

static void level_hear(Holarchy *h, size_t k, size_t sym) {
    if (k == 1) {
        hold_hear(&h->hold, sym);
        for (size_t span = h->stretched ? h->stretched << 1 << 1 : 1 << 1 << 1; span <= h->hold.span; span <<= 1 << 1) /* stretches
                                                       * inside the hold's, each a quarter of the next */
            simplex_stretch(&h->lv[1].m, span), h->stretched = span;
    }
    Level *L = &h->lv[k];
    (void)simplex_step(&L->m, sym);
    size_t mx = L->m.most_flow; /* the flow of what she would have said */
    bool cut = L->at && mx < L->held - (L->held >> 1); /* below half of what the last wave held: a place of certainty lost */
    if (cut) {
        size_t u = unit_of(L);
        L->at = 0, L->cuts++;
        if (k + 1 < h->n) level_hear(h, k + 1, u);
        L = &h->lv[k];
    }
    L->at = child(L, L->at, sym);
    L->held = mx;
}

void holarchy_hear(Holarchy *h, size_t sym) {
    h->writing = false;
    level_hear(h, 0, sym);
}

void holarchy_reset(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) simplex_reset_wave(&h->lv[k].m), h->lv[k].at = 0, h->lv[k].held = 0;
    h->prompt_at = h->hold.n_seq;
}

void holarchy_close(Holarchy *h) {
    for (size_t k = 0; k + 1 < h->n; k++) {
        Level *L = &h->lv[k];
        if (!L->at) continue;
        size_t u = unit_of(L);
        L->at = 0, L->held = 0, L->cuts++;
        level_hear(h, k + 1, u);
    }
}

size_t holarchy_spell(const Holarchy *h, size_t k, size_t unit, size_t *out, size_t cap) {
    const Level *L = &h->lv[k];
    if (unit >= L->n_units) return 0;
    size_t len = 0;
    for (size_t at = L->unit_node[unit]; at; at = L->node[at].parent) len++;
    size_t i = len;
    for (size_t at = L->unit_node[unit]; at; at = L->node[at].parent)
        if (--i < cap) out[i] = L->node[at].sym;
    return !out ? len : len < cap ? len : cap;
}

/* Spells unit u of level k down to the bottom, each level following its parts; returns the bottom symbols written. */
static size_t spell_down(Holarchy *h, size_t k, size_t u, size_t *out, size_t cap) {
    size_t len = holarchy_spell(h, k, u, NULL, 0), *part = nought(len + 1, sizeof *part), w = 0;
    (void)holarchy_spell(h, k, u, part, len);
    for (size_t i = 0; i < len; i++) {
        (h->lv[k].m.learns ? simplex_learn : simplex_follow)(&h->lv[k].m, part[i]);
        if (k == 0) {
            if (w < cap) out[w++] = part[i];
        } else {
            w += spell_down(h, k - 1, part[i], out + w, cap - w);
        }
    }
    free(part);
    return w;
}

/* Level 1's step with a class held: each port's drive, the square of its flow's top half, tilted by the class's share of its symbol
 * over the ground's (to 2^-16), both shifted down together until their product holds in a span. */
static size_t tilted(Holarchy *h) {
    Simplex *m = &h->lv[1].m;
    Hold *t = &h->hold;
    if (!h->writing) {
        size_t from = h->prompt_at < t->n_seq ? h->prompt_at : t->n_seq - t->span;
        h->writing = true, h->held = hold_begin(t, t->seq + from, t->n_seq - from), h->written = 0, h->n_tilt = 0;
    }
    simplex_flow(m);
    if (!m->n_ports) return NONE;
    size_t n = m->n_ports, *drive = nought(n, sizeof *drive), *r = h->tilt, top_d = 0, top_r = 0, shift = 0, z;
    if (h->tilt_of != h->held || h->n_tilt != n) { /* the tilts are worked out once a class, not once a moment */
        r = h->tilt = room_for(h->tilt, &h->tilt_cap, n, sizeof *h->tilt);
        for (size_t p = 0; p < n; p++) {
            size_t num, den;
            hold_ratio(t, h->held, m->port_sym[p], &num, &den);
            if (ckd_mul(&z, num, (size_t)1 << (SPAN_PLACES >> 1 >> 1))) refuse("a tilt");
            r[p] = z / den;
        }
        h->tilt_of = h->held, h->n_tilt = n;
    }
    for (size_t p = 0; p < n; p++) {
        size_t f = m->flow[p] >> (SPAN_PLACES >> 1 >> 1);
        if (m->alone) drive[p] = m->flow[p];
        else if (ckd_mul(&drive[p], f, f)) refuse("a drive");
        if (drive[p] > top_d) top_d = drive[p];
        if (r[p] > top_r) top_r = r[p];
    }
    while (ckd_mul(&z, top_d >> shift, top_r)) shift++;
    for (size_t p = 0; p < n; p++) drive[p] = (drive[p] >> shift) * r[p];
    size_t y = simplex_pick(m, drive), sym = m->port_sym[y];
    free(drive);
    (m->learns ? simplex_learn : simplex_follow)(m, sym);
    if (++h->written == t->span) h->held = hold_next(t, m, h->held), h->written = 0;
    return sym;
}

size_t holarchy_write(Holarchy *h, size_t *out, size_t cap) {
    size_t top = h->n - 1;
    while (top && !h->lv[top].m.n_ports) top--;
    size_t u = top == 1 && h->hold.n_cls ? tilted(h) : simplex_step(&h->lv[top].m, NONE);
    if (u == NONE) return 0;
    if (!top) {
        if (cap) out[0] = u;
        return cap ? 1 : 0;
    }
    return spell_down(h, top - 1, u, out, cap);
}
