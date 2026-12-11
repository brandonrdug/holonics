/* holarchy.c: levels of the medium (holarchy.h). */
#include "holarchy/holarchy.h"

#include <stdckdint.h>
#include <stdlib.h>
#include <string.h>

/* ---- runs ---------------------------------------------------------------------------------------------------------------- */

static size_t new_node(Runs *R, size_t parent, size_t sym, size_t n) {
    R->node = room_for(R->node, &R->node_cap, R->n_nodes + 1, sizeof *R->node);
    size_t k = R->n_nodes++;
    R->node[k] = (Spelling){.parent = parent, .sym = sym, .n = n};
    return k;
}

static void runs_init(Runs *R, size_t n) { memset(R, 0, sizeof *R), (void)new_node(R, NONE, NONE, n); }

static void runs_free(Runs *R) { free(R->node), free(R->kid), memset(R, 0, sizeof *R); }

static size_t runs_halve(const Runs *R, size_t at, size_t sym, size_t *lo) { /* the child of `at` by sym, or NONE and where it goes */
    size_t hi = R->node[at].kid_len;
    *lo = 0;
    while (*lo < hi) {
        size_t mid = *lo + ((hi - *lo) >> 1), c = R->kid[R->node[at].kid_off + mid];
        if (R->node[c].sym == sym) return c;
        if (R->node[c].sym < sym) *lo = mid + 1;
        else hi = mid;
    }
    return NONE;
}

static size_t runs_find(const Runs *R, size_t at, size_t sym) {
    size_t lo;
    return runs_halve(R, at, sym, &lo);
}

static size_t runs_child(Runs *R, size_t at, size_t sym, size_t n) { /* the node past `at` by sym, made (holding n) if new */
    size_t lo, k = runs_halve(R, at, sym, &lo);
    if (k != NONE) return k;
    if (R->node[at].kid_len == R->node[at].kid_cap) {
        size_t ncap = room_past(R->node[at].kid_len + 1), noff = R->n_kid;
        if (ckd_add(&R->n_kid, R->n_kid, ncap)) refuse("a tree's runs");
        R->kid = room_for(R->kid, &R->kid_cap, R->n_kid, sizeof *R->kid);
        if (R->node[at].kid_len) memcpy(R->kid + noff, R->kid + R->node[at].kid_off, R->node[at].kid_len * sizeof *R->kid);
        R->node[at].kid_off = noff, R->node[at].kid_cap = ncap;
    }
    k = new_node(R, at, sym, n);
    size_t *kid = R->kid + R->node[at].kid_off;
    memmove(kid + lo + 1, kid + lo, (R->node[at].kid_len - lo) * sizeof *kid);
    kid[lo] = k, R->node[at].kid_len++;
    return k;
}

static void level_init(Level *L) {
    memset(L, 0, sizeof *L);
    simplex_init(&L->m, NULL);
    runs_init(&L->runs, NONE);
}

void holarchy_init(Holarchy *h, size_t levels) {
    memset(h, 0, sizeof *h);
    h->lv = room_for(h->lv, &h->cap, levels ? levels : 1, sizeof *h->lv);
    h->n = levels ? levels : 1;
    for (size_t k = 0; k < h->n; k++) level_init(&h->lv[k]);
    hold_init(&h->hold);
}

void holarchy_surfaces(Holarchy *h, Crew *crew, Card *card) {
    h->hold.crew = crew, hold_card(&h->hold, card);
    for (size_t k = 0; k < h->n; k++) simplex_write_on(&h->lv[k].m, card);
}

static void lendings_free(Lending *g, size_t n) {
    for (size_t j = 0; j < n; j++) runs_free(&g[j].runs);
    free(g);
}

void holarchy_free(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        simplex_free(&L->m), runs_free(&L->runs), free(L->unit_node), free(L->places), free(L->out), free(L->cut);
    }
    free(h->lv), free(h->tilt), free(h->drawn), free(h->spell);
    lendings_free(h->lending, h->n_lending);
    for (size_t p = 0; p < h->n_places; p++) lendings_free(h->places[p].lending, h->places[p].n_lending);
    free(h->places), free(h->lend_port), free(h->lend_mass);
    hold_free(&h->hold);
    memset(h, 0, sizeof *h);
}

/* The unit the run at L->at is, named if new. */
static size_t unit_of(Level *L) {
    size_t at = L->at;
    if (L->runs.node[at].n == NONE) {
        L->unit_node = room_for(L->unit_node, &L->unit_cap, L->n_units + 1, sizeof *L->unit_node);
        L->unit_node[L->n_units] = at;
        L->runs.node[at].n = L->n_units++;
    }
    return L->runs.node[at].n;
}

/* ---- what level 1 lends down: the units it last heard, as the next symbols of the run level 0 is hearing ---------------------- */

static void lay(Holarchy *h, Lending *g, size_t u, bool on) { /* unit u into the lending or out of it, on each run it begins with */
    Level *L = &h->lv[0];
    size_t len = 0;
    for (size_t at = L->unit_node[u]; at; at = L->runs.node[at].parent) len++;
    h->spell = room_for(h->spell, &h->spell_cap, len + 1, sizeof *h->spell);
    size_t i = len;
    for (size_t at = L->unit_node[u]; at; at = L->runs.node[at].parent) h->spell[--i] = L->runs.node[at].sym;
    for (size_t at = 0, k = 0; k < len; k++) {
        size_t was = g->runs.n_nodes;
        at = on ? runs_child(&g->runs, at, h->spell[k], 0) : runs_find(&g->runs, at, h->spell[k]);
        Spelling *r = &g->runs.node[at];
        if (on && !r->n++ && g->runs.n_nodes == was) g->dead--; /* an old run begun again */
        if (!on && !--r->n) g->dead++;
    }
}

static void lending_clear(Lending *g) { runs_free(&g->runs), runs_init(&g->runs, 0), g->at = 0, g->dead = 0; }

static void lend_heard(Holarchy *h) { /* level 1 has heard a unit: each lending takes it and lets its oldest go */
    const Hold *t = &h->hold;
    size_t n = t->n_seq, since = h->prompt_at < n ? h->prompt_at : n;
    for (size_t j = 0; j < h->n_lending; j++) {
        Lending *g = &h->lending[j];
        lay(h, g, t->seq[n - 1], true);
        if (n - 1 - since >= g->span) lay(h, g, t->seq[n - 1 - g->span], false);
        if (g->dead << 1 > g->runs.n_nodes) { /* most of its runs begin none of its units: laid again */
            lending_clear(g);
            for (size_t i = n - since > g->span ? n - g->span : since; i < n; i++) lay(h, g, t->seq[i], true);
        }
    }
    for (size_t span = h->n_lending ? h->lending[h->n_lending - 1].span << 1 << 1 : 1 << 1 << 1; span << 1 <= n + 1; span <<= 1 << 1) {
        h->lending = room_for(h->lending, &h->lending_cap, h->n_lending + 1, sizeof *h->lending);
        Lending *g = &h->lending[h->n_lending++];
        *g = (Lending){.span = span}, runs_init(&g->runs, 0);
        for (size_t i = n - since > span ? n - span : since; i < n; i++) lay(h, g, t->seq[i], true);
    }
}

static void lend_down(Holarchy *h) { /* each lending's units that begin with the run so far, as the symbols that would come next */
    Level *L = &h->lv[0];
    for (size_t j = 0; j < h->n_lending; j++) {
        const Lending *g = &h->lending[j];
        if (g->at == NONE) continue;
        const Spelling *a = &g->runs.node[g->at];
        size_t c = h->lend_cap, n = 0;
        h->lend_port = room_for(h->lend_port, &c, a->kid_len + 1, sizeof *h->lend_port);
        h->lend_mass = room_for(h->lend_mass, &h->lend_cap, a->kid_len + 1, sizeof *h->lend_mass);
        for (size_t i = 0; i < a->kid_len; i++) {
            const Spelling *r = &g->runs.node[g->runs.kid[a->kid_off + i]];
            if (r->n && r->sym < L->m.port_of_len && L->m.port_of[r->sym] != NONE) h->lend_port[n] = L->m.port_of[r->sym], h->lend_mass[n++] = r->n;
        }
        if (n) simplex_lend(&L->m, j, h->lend_port, h->lend_mass, n);
    }
}

static void lendings_on(Holarchy *h, size_t sym) { /* level 0's run moved on by sym, or (NONE) begun again: each lending's with it */
    for (size_t j = 0; j < h->n_lending; j++) {
        Lending *g = &h->lending[j];
        g->at = sym == NONE ? 0 : g->at != NONE ? runs_find(&g->runs, g->at, sym) : NONE;
    }
}

/* ---- places ------------------------------------------------------------------------------------------------------------- */

static void level_enter(Level *L, size_t here, size_t k) {
    size_t most = (k > here ? k : here) + 1;
    if (L->n_places < most) {
        L->places = room_for(L->places, &L->places_cap, most, sizeof *L->places);
        memset(L->places + L->n_places, 0, (most - L->n_places) * sizeof *L->places);
        L->n_places = most;
    }
    L->places[here] = (Run){L->at, L->held, L->heard};
    L->at = L->places[k].at, L->held = L->places[k].held, L->heard = L->places[k].heard;
    simplex_enter(&L->m, k);
}

void holarchy_enter(Holarchy *h, size_t k) {
    if (k == h->here) return;
    for (size_t i = 0; i < h->n; i++) level_enter(&h->lv[i], h->here, k);
    hold_enter(&h->hold, k);
    size_t most = (k > h->here ? k : h->here) + 1;
    if (h->n_places < most) {
        h->places = room_for(h->places, &h->places_cap, most, sizeof *h->places);
        memset(h->places + h->n_places, 0, (most - h->n_places) * sizeof *h->places);
        h->n_places = most;
    }
    h->places[h->here] = (Lendings){h->lending, h->n_lending, h->lending_cap, h->prompt_at};
    Lendings *p = &h->places[k];
    h->lending = p->lending, h->n_lending = p->n_lending, h->lending_cap = p->lending_cap, h->prompt_at = p->prompt_at;
    *p = (Lendings){0};
    h->here = k;
}

/* A moment of level k: each place's (place[i] hearing sym[i]) level 0 lent what level 1 lends it, or its unit heard into the hold;
 * the level hears them at once; the places whose certainty halved close a unit, and those units are the next moment above. */
static void level_moment(Holarchy *h, size_t k, size_t n, const size_t *place, const size_t *sym) {
    size_t here = h->here;
    Level *L = &h->lv[k];
    for (size_t i = 0; i < n; i++) {
        holarchy_enter(h, place[i]);
        if (k == 1) hold_hear(&h->hold, sym[i]), lend_heard(h);
        if (!k && h->n > 1) lend_down(h);
    }
    if (k)
        for (size_t span = L->stretched ? L->stretched << 1 << 1 : 1 << 1 << 1; span << 1 <= L->most + 1; span <<= 1 << 1)
            simplex_stretch(&L->m, span), L->stretched = span; /* above the bottom, stretches of 4, 16, 64, ... while a place has
                                                                * heard two */
    L->out = room_for(L->out, &L->out_cap, n, sizeof *L->out);
    L->cut = room_for(L->cut, &L->cut_cap, n << 1, sizeof *L->cut);
    simplex_moment(&L->m, n, place, sym, L->out);
    size_t nc = 0, *unit = L->cut + n;
    for (size_t i = 0; i < n; i++) {
        holarchy_enter(h, place[i]);
        if (!L->at || L->out[i].most >= L->held - (L->held >> 1)) continue; /* not below half of what the last wave held */
        L->cut[nc] = place[i], unit[nc++] = unit_of(L), L->at = 0, L->cuts++;
        if (!k) lendings_on(h, NONE);
    }
    if (nc && k + 1 < h->n) level_moment(h, k + 1, nc, L->cut, unit);
    for (size_t i = 0; i < n; i++) {
        holarchy_enter(h, place[i]);
        L->at = runs_child(&L->runs, L->at, sym[i], NONE), L->held = L->out[i].most, L->heard++;
        if (L->heard > L->most) L->most = L->heard;
        if (!k) lendings_on(h, sym[i]);
    }
    holarchy_enter(h, here);
}

void holarchy_moment(Holarchy *h, size_t n, const size_t *place, const size_t *sym) {
    h->writing = false;
    level_moment(h, 0, n, place, sym);
}

void holarchy_hear(Holarchy *h, size_t sym) { holarchy_moment(h, 1, &h->here, &sym); }

void holarchy_lay(Holarchy *h, Card *card) {
    for (size_t k = 0; k < h->n; k++) simplex_lay(&h->lv[k].m, card);
}

void holarchy_reset(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) simplex_reset_wave(&h->lv[k].m), h->lv[k].at = 0, h->lv[k].held = 0;
    h->prompt_at = h->hold.n_seq;
    for (size_t j = 0; j < h->n_lending; j++) lending_clear(&h->lending[j]);
}

void holarchy_close(Holarchy *h) {
    for (size_t k = 0; k + 1 < h->n; k++) {
        Level *L = &h->lv[k];
        if (!L->at) continue;
        size_t u = unit_of(L);
        L->at = 0, L->held = 0, L->cuts++;
        if (!k) lendings_on(h, NONE);
        level_moment(h, k + 1, 1, &h->here, &u);
    }
}

size_t holarchy_spell(const Holarchy *h, size_t k, size_t unit, size_t *out, size_t cap) {
    const Level *L = &h->lv[k];
    if (unit >= L->n_units) return 0;
    size_t len = 0;
    for (size_t at = L->unit_node[unit]; at; at = L->runs.node[at].parent) len++;
    size_t i = len;
    for (size_t at = L->unit_node[unit]; at; at = L->runs.node[at].parent)
        if (--i < cap) out[i] = L->runs.node[at].sym;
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

/* Level 1's step with a class held: each port's drive, the square of its flow's top half, tilted by what the held class still
 * expects of its unit in the stretch being written over the ground's share (hold_bag, to 2^-16), the drives shifted down until
 * their sum times the most tilt holds in a span (simplex_write). Each unit written takes one unit from its own port's tilt, and
 * one count from each context it came through (simplex_spend). */
static size_t tilted(Holarchy *h) {
    Simplex *m = &h->lv[1].m;
    Hold *t = &h->hold;
    if (!h->writing) {
        size_t from = h->prompt_at < t->n_seq ? h->prompt_at : t->n_seq > t->span ? t->n_seq - t->span : 0;
        h->writing = true, h->held = hold_begin(t, t->seq + from, t->n_seq - from), h->written = 0, h->n_tilt = 0;
    }
    if (!m->n_ports) return NONE;
    size_t n = m->n_ports;
    if (!h->written || h->n_tilt != n) { /* a stretch begins: the held class's bag, full */
        h->tilt = room_for(h->tilt, &h->tilt_cap, n, sizeof *h->tilt), h->drawn = room_for(h->drawn, &h->drawn_cap, n, sizeof *h->drawn);
        for (size_t p = 0; p < n; p++) h->tilt[p] = hold_bag(t, h->held, m->port_sym[p], 0), h->drawn[p] = 0;
        h->n_tilt = n, h->tilt_from = 0, h->tilt_to = n;
    }
    size_t y = simplex_write(m, h->tilt, h->tilt_from, h->tilt_to), sym = m->port_sym[y];
    h->tilt[y] = hold_bag(t, h->held, sym, ++h->drawn[y]), h->tilt_from = y, h->tilt_to = y + 1;
    if (!m->learns) simplex_spend(m, y);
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
