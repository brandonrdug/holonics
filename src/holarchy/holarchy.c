/* holarchy.c: levels of the medium (holarchy.h). */
#include "holarchy/holarchy.h"

#include <stdlib.h>
#include <string.h>

static size_t new_node(Level *L, size_t parent, size_t sym) {
    L->node = room_for(L->node, &L->node_cap, L->n_nodes + 1, sizeof *L->node);
    size_t k = L->n_nodes++;
    L->node[k] = (Spelling){.parent = parent, .sym = sym, .first = NONE, .next = NONE, .unit = NONE};
    if (parent != NONE) L->node[k].next = L->node[parent].first, L->node[parent].first = k;
    return k;
}

static size_t child(Level *L, size_t at, size_t sym) { /* the node past `at` by sym, made if new */
    for (size_t c = L->node[at].first; c != NONE; c = L->node[c].next)
        if (L->node[c].sym == sym) return c;
    return new_node(L, at, sym);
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
}

void holarchy_free(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) simplex_free(&h->lv[k].m), free(h->lv[k].node), free(h->lv[k].unit_node);
    free(h->lv);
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

static size_t most(const Simplex *s) {
    size_t mx = 0;
    for (size_t p = 0; p < s->n_ports; p++)
        if (s->flow[p] > mx) mx = s->flow[p];
    return mx;
}

static void level_hear(Holarchy *h, size_t k, size_t sym) {
    Level *L = &h->lv[k];
    (void)simplex_step(&L->m, sym);
    size_t mx = most(&L->m);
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

void holarchy_hear(Holarchy *h, size_t sym) { level_hear(h, 0, sym); }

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
        simplex_follow(&h->lv[k].m, part[i]);
        if (k == 0) {
            if (w < cap) out[w++] = part[i];
        } else {
            w += spell_down(h, k - 1, part[i], out + w, cap - w);
        }
    }
    free(part);
    return w;
}

size_t holarchy_write(Holarchy *h, size_t *out, size_t cap) {
    size_t top = h->n - 1;
    while (top && !h->lv[top].m.n_ports) top--;
    size_t u = simplex_step(&h->lv[top].m, NONE);
    if (u == NONE) return 0;
    if (!top) {
        if (cap) out[0] = u;
        return cap ? 1 : 0;
    }
    return spell_down(h, top - 1, u, out, cap);
}
