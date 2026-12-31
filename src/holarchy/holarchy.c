/* holarchy.c: levels of the medium (holarchy.h). */
#include "holarchy/holarchy.h"

#include <stdckdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define CHECKED true /* the sanitized build checks what the others take on trust */
#endif
#endif
#ifndef CHECKED
#define CHECKED false
#endif

enum : size_t {
    HOLARCHY_PAIR = 1 + 1,
    LEND_HDR = HOLARCHY_PAIR + 1,
    DEFER_MAX = CHAR_BIT,
    MIN_GROW_DEPTH = LEND_HDR,
    BOUND_REST_TAG = LEND_HDR,
    BOUND_SAMPLE_CAP = (size_t)1 << (HOLD_FRACTION - HOLARCHY_PAIR),
    BOUND_CACHE_SZ = (size_t)1 << (CHAR_BIT + HOLARCHY_PAIR),
    H_N = 0, H_HERE, H_PLACES, H_HELD, H_WRITTEN, H_PROMPT_AT, H_COUNTED_CAP,
    H_UNITS, H_LETTERS, H_ASKED_FROM, H_ASKED_NAMES, H_HEAD_WORDS,
    LH_UNITS = 0, LH_AT, LH_HELD, LH_HEARD, LH_MOST, LH_PLACES, LH_CUTS, LH_STRETCHED, LH_WORDS,
    LG_SPAN = 0, LG_AT, LG_DEAD, LG_HELD, LG_WORDS
};

static void level_init(Level *L) {
    memset(L, 0, sizeof *L);
    simplex_init(&L->m, NULL);
    runs_init(&L->runs, NONE);
}

static _Atomic size_t e33_spell_uid;

void holarchy_bump_spell_cache(Holarchy *h) {
    if (h) h->spell_cache_uid = ++e33_spell_uid;
}

void holarchy_init(Holarchy *h, size_t levels) {
    memset(h, 0, sizeof *h);
    h->spell_cache_uid = ++e33_spell_uid;
    h->heard0_hi = true, h->cut0_safe = false, h->cut0_safe_of = 0, h->cut0_safe_tp = 0;
    h->lv = room_for(h->lv, &h->cap, levels ? levels : 1, sizeof *h->lv);
    h->n = levels ? levels : 1;
    for (size_t k = 0; k < h->n; k++) {
        level_init(&h->lv[k]), h->lv[k].m.forgets = k != 0; /* above the bottom, units' numbers are named again */
        h->lv[k].runs.flat_root = true;
    }
    hold_init(&h->hold);
    coset_init(&h->cosets);
    simplex_init(&h->coset_m, NULL);
    simplex_init(&h->scope_m, NULL);
    memset(&h->scope_tab, 0, sizeof h->scope_tab);
    h->scope_tab.last_portal_idx = NONE;
    h->scope_tab.next_scope_id = 1;
    resonance_init(&h->res);
    h->coset_last = h->coset_prev = NONE;
    h->letters = true;
    saying_clear(&h->said, 0);
    h->said_class = NONE, h->last_unit = NONE;
}

void holarchy_surfaces(Holarchy *h, Crew *crew, Card *card) {
    h->hold.crew = crew, hold_card(&h->hold, card);
    for (size_t k = 0; k < h->n; k++) simplex_write_on(&h->lv[k].m, card), h->lv[k].m.crew = crew;
}

static void lendings_free(Lending *g, size_t n) {
    for (size_t j = 0; j < n; j++) runs_free(&g[j].runs);
    free(g);
}


static void level_free_uw(Level *L) {
    for (size_t i = 0; i < L->uw_cap; i++) free(L->uw[i].place), free(L->uw[i].sym);
    free(L->uw), free(L->uw_depth), free(L->uw_slot), free(L->uw_bits), free(L->uw_pl), free(L->uw_sy);
    L->uw = NULL, L->uw_head = L->uw_count = L->uw_cap = 0;
    L->uw_depth = NULL, L->uw_depth_cap = 0, L->uw_slot = NULL, L->uw_slot_cap = 0;
    L->uw_bits = NULL, L->uw_bits_cap = 0, L->uw_pl = L->uw_sy = NULL, L->uw_buf_cap = 0;
}

void holarchy_free(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        level_free_uw(L);
        simplex_free(&L->m), runs_free(&L->runs), free(L->unit_node), free(L->unit_gone), free(L->unit_wait), free(L->places), free(L->out), free(L->cut), free(L->begun);
    }
    free(h->lv), free(h->tilt), free(h->drawn), free(h->first), free(h->lt), free(h->cut0);
    lendings_free(h->lending, h->n_lending);
    for (size_t p = 0; p < h->n_places; p++) lendings_free(h->places[p].lending, h->places[p].n_lending);
    for (size_t c = 0; c < h->n_scratch; c++) free(h->scratch[c].spell), free(h->scratch[c].out);
    free(h->places), free(h->scratch), free(h->knower), free(h->told), free(h->wrote), free(h->wrote_in);
    free(h->beside), free(h->tilts), free(h->said_at), free(h->said_state), free(h->forbid);
    free(h->through), free(h->ended), free(h->said_drawn), free(h->v_ground), free(h->v_held), saying_free(&h->said);
    resonance_free(&h->res), crossing_free(&h->crossing), hold_free(&h->hold);
    coset_free(&h->cosets), simplex_free(&h->coset_m), simplex_free(&h->scope_m);
    holarchy_scope_free(&h->scope_tab);
    free(h->q_lit_unit), free(h->q_lit_id);
    memset(h, 0, sizeof *h);
}

/* The unit the run at `at` is, named if new. */
enum : size_t { UNIT_SEEN_ONCE = ~(size_t)0 - 1 };
static size_t unit_of(const Holarchy *h, Level *L, size_t at) {
    size_t k = (size_t)(L - h->lv);
    const Simplex *above = k + 1 < h->n ? &h->lv[k + 1].m : NULL;
    if (L->runs.node[at].n == NONE || L->runs.node[at].n == UNIT_SEEN_ONCE) {
        if (!h->asking && L->n_unit_gone) { /* a unit let go named again (never in a frozen question) */
            size_t u = L->unit_gone[--L->n_unit_gone];
            if (CHECKED && above && (!h->lv[k + 1].quotient_ports || k >= HOLARCHY_PAIR) && !above->laid.card && simplex_port_holders(above, u)) refuse("a unit's number named again while the level above holds it");
            L->unit_node[u] = at, L->runs.node[at].n = u;
            return u;
        }
        L->unit_node = room_for(L->unit_node, &L->unit_cap, L->n_units + 1, sizeof *L->unit_node);
        L->unit_node[L->n_units] = at;
        L->runs.node[at].n = L->n_units++;
    }
    return L->runs.node[at].n;
}

/* ---- what level 1 lends down: the units it last heard, as the next symbols of the run level 0 is hearing ---------------------- */

/* Unit u into the lending or out of it, w of it, on each run it begins with. */
enum : size_t { SPELL_CACHE_SZ = (size_t)1 << (CHAR_BIT + (1 << 1)), SPELL_CACHE_LEN = (size_t)1 << (1 << (1 << 1)) };
typedef struct {
    size_t unit, gen, len;
    unsigned char sym[SPELL_CACHE_LEN];
} SpellSlot;
typedef struct {
    const Spelling *node_ptr;
    size_t uid, n_nodes, n_gone, n_units, n_unit_gone, epoch, gen;
    SpellSlot slot[SPELL_CACHE_SZ];
} SpellCache;
static _Thread_local SpellCache e33_sc;

static const size_t *unit_spell(const Holarchy *h, Scratch *sc, size_t u, size_t *stk, size_t stk_cap, size_t *out_len) {
    const Level *L = &h->lv[0];
    if (e33_sc.uid != h->spell_cache_uid || e33_sc.node_ptr != L->runs.node ||
        e33_sc.n_nodes != L->runs.n_nodes || e33_sc.n_gone != L->runs.n_gone ||
        e33_sc.n_units != L->n_units || e33_sc.n_unit_gone != L->n_unit_gone || e33_sc.epoch != h->spelling_epoch) {
        e33_sc.uid = h->spell_cache_uid, e33_sc.node_ptr = L->runs.node;
        e33_sc.n_nodes = L->runs.n_nodes, e33_sc.n_gone = L->runs.n_gone;
        e33_sc.n_units = L->n_units, e33_sc.n_unit_gone = L->n_unit_gone, e33_sc.epoch = h->spelling_epoch;
        if (!++e33_sc.gen) memset(e33_sc.slot, 0, sizeof e33_sc.slot), e33_sc.gen = 1;
    }
    SpellSlot *sl = &e33_sc.slot[u & (SPELL_CACHE_SZ - 1)];
    if (sl->gen == e33_sc.gen && sl->unit == u && sl->len <= stk_cap) {
        for (size_t i = 0; i < sl->len; i++) stk[i] = sl->sym[i];
        return *out_len = sl->len, stk;
    }
    size_t n = 0;
    for (size_t at = L->unit_node[u]; at; at = L->runs.node[at].parent) {
        if (n < stk_cap) stk[n++] = L->runs.node[at].sym;
        else { n = 0; break; }
    }
    if (n || !L->unit_node[u]) {
        for (size_t i = 0; i < (n >> 1); i++) { size_t tmp = stk[i]; stk[i] = stk[n - 1 - i]; stk[n - 1 - i] = tmp; }
        if (n <= SPELL_CACHE_LEN) {
            bool byte_ok = true;
            for (size_t i = 0; i < n && byte_ok; i++) byte_ok = stk[i] < ((size_t)1 << CHAR_BIT);
            if (byte_ok) {
                sl->unit = u, sl->gen = e33_sc.gen, sl->len = n;
                for (size_t i = 0; i < n; i++) sl->sym[i] = (unsigned char)stk[i];
            }
        }
        *out_len = n;
        return stk;
    }
    size_t len = 0;
    for (size_t at = L->unit_node[u]; at; at = L->runs.node[at].parent) len++;
    sc->spell = room_for(sc->spell, &sc->spell_cap, len + 1, sizeof *sc->spell);
    size_t i = len;
    for (size_t at = L->unit_node[u]; at; at = L->runs.node[at].parent) sc->spell[--i] = L->runs.node[at].sym;
    *out_len = len;
    return sc->spell;
}

static void laid_spell(Lending *g, const size_t *spell, size_t len, size_t w, bool on) {
    for (size_t at = 0, k = 0; k < len; k++) {
        size_t was = g->runs.n_nodes;
        at = on ? runs_child(&g->runs, at, spell[k], 0) : runs_find(&g->runs, at, spell[k]);
        Spelling *r = &g->runs.node[at];
        if (on && !r->n && g->runs.n_nodes == was) g->dead--; /* an old run begun again */
        r->n = on ? r->n + w : r->n - w;
        if (!on && !r->n) g->dead++;
    }
}

static void laid(const Holarchy *h, Scratch *sc, Lending *g, size_t u, size_t w, bool on) {
    size_t stk[SPAN_PLACES], len = 0;
    const size_t *sp = unit_spell(h, sc, u, stk, SPAN_PLACES, &len);
    laid_spell(g, sp, len, w, on);
}

static void lay(const Holarchy *h, Scratch *sc, Lending *g, size_t u, bool on) { laid(h, sc, g, u, 1, on), g->held = on ? g->held + 1 : g->held - 1; }

static void lending_clear(Lending *g) {
    Runs *R = &g->runs;
    bool use_flat = true;
    if (R->node_cap) {
        if (R->flat_root && R->root_kid && R->root_cap) {
            const Spelling *root = &R->node[0];
            if (root->kid_len < (R->root_cap >> (1 << 1))) {
                for (size_t i = 0; i < root->kid_len; i++) {
                    size_t sym = R->node[R->kid[root->kid_off + i]].sym;
                    if (sym < R->root_cap) R->root_kid[sym] = 0;
                }
            } else {
                memset(R->root_kid, 0, R->root_cap * sizeof *R->root_kid);
            }
        }
        R->n_nodes = 1, R->n_kid = 0, R->n_gone = 0;
        R->node[0] = (Spelling){.parent = NONE, .sym = NONE, .n = 0};
        R->flat_root = use_flat;
    } else {
        runs_free(R), runs_init(R, 0), R->flat_root = use_flat;
    }
    g->at = 0, g->dead = 0, g->held = 0;
}

/* Level 1 has heard a unit at a place, whose units are seq[0..n): each of its lendings takes it and lets its oldest go. */
static void lend_heard(const Holarchy *h, Scratch *sc, Lendings *P, const size_t *seq, size_t n) {
    size_t since = P->prompt_at < n ? P->prompt_at : n;
    size_t new_stk[SPAN_PLACES], new_len = 0;
    const size_t *new_sp = NULL;
    for (size_t j = 0; j < P->n_lending; j++) {
        Lending *g = &P->lending[j];
        /* A full window replacing one unit by the same unit has
         * exactly the same prefix counts, including the dead count. */
        bool full = n - since > g->span;
        if (!full || seq[n - 1] != seq[n - 1 - g->span]) {
            if (!new_sp) new_sp = unit_spell(h, sc, seq[n - 1], new_stk, SPAN_PLACES, &new_len);
            laid_spell(g, new_sp, new_len, 1, true), g->held++;
            if (full) {
                lay(h, sc, g, seq[n - 1 - g->span], false);
                if (new_sp != new_stk) new_sp = NULL; /* sc->spell may have been reallocated */
            }
        }
        if (g->runs.n_nodes > (g->span << 1 << 1) && g->dead > g->runs.n_nodes - (g->runs.n_nodes >> 1 >> 1)) { /* most of its runs begin none of its units: laid again */
            lending_clear(g);
            for (size_t i = n - since > g->span ? n - g->span : since; i < n; i++) lay(h, sc, g, seq[i], true);
        }
    }
    for (size_t span = P->n_lending ? P->lending[P->n_lending - 1].span << 1 << 1 : 1 << 1 << 1; span << 1 <= n + 1 && !h->asking && (!h->lend_most || span <= h->lend_most); span <<= 1 << 1) {
        P->lending = room_for(P->lending, &P->lending_cap, P->n_lending + 1, sizeof *P->lending);
        Lending *g = &P->lending[P->n_lending++];
        *g = (Lending){.span = span}, runs_init(&g->runs, 0), g->runs.flat_root = true;
        for (size_t i = n - since > span ? n - span : since; i < n; i++) lay(h, sc, g, seq[i], true);
    }
}

/* She has said a unit at her place: each of its lendings lets its oldest go as it does when she hears, and takes her own unit
 * only where it holds none that begins so. */
static void lend_said(Holarchy *h, Lendings *P, size_t unit) {
    Scratch *sc = &h->scratch[0];
    const Level *L = &h->lv[0];
    if (!h->n_wrote) { /* the units since the prompt began, as the hold heard them at her place */
        bool hers = h->hold.here == h->here;
        const HoldPlace *t = !hers && h->here < h->hold.n_place ? &h->hold.place[h->here] : NULL;
        const size_t *seq = hers ? h->hold.seq : t ? t->seq : NULL;
        size_t len = hers ? h->hold.n_seq : t ? t->n : 0, since = P->prompt_at < len ? P->prompt_at : len;
        h->wrote = room_for(h->wrote, &h->wrote_cap, len - since + 1, sizeof *h->wrote);
        h->wrote_in = resized(h->wrote_in, h->wrote_cap, sizeof *h->wrote_in);
        for (size_t q = since; q < len; q++) h->wrote_in[h->n_wrote] = 0, h->wrote[h->n_wrote++] = seq[q];
        h->wrote_from = h->n_wrote;
    }
    h->wrote = room_for(h->wrote, &h->wrote_cap, h->n_wrote + 1, sizeof *h->wrote);
    h->wrote_in = resized(h->wrote_in, h->wrote_cap, sizeof *h->wrote_in);
    size_t at = h->n_wrote++, len = 0;
    h->wrote[at] = unit, h->wrote_in[at] = 0;
    for (size_t x = L->unit_node[unit]; x; x = L->runs.node[x].parent) len++;
    sc->spell = room_for(sc->spell, &sc->spell_cap, len + 1, sizeof *sc->spell);
    for (size_t j = 0; j < P->n_lending; j++) {
        Lending *g = &P->lending[j];
        size_t i = len, node = 0;
        for (size_t x = L->unit_node[unit]; x; x = L->runs.node[x].parent) sc->spell[--i] = L->runs.node[x].sym;
        for (i = 0; i < len && node != NONE; i++) node = runs_find(&g->runs, node, sc->spell[i]);
        if (node == NONE || !g->runs.node[node].n) lay(h, sc, g, unit, true), h->wrote_in[at] |= (size_t)1 << j;
        if (at >= g->span && (at - g->span < h->wrote_from || (h->wrote_in[at - g->span] >> j & 1))) lay(h, sc, g, h->wrote[at - g->span], false);
    }
}

/* What one lending lends lane i as junction j: its units that begin with the run so far, as the symbols that would come next,
 * their ports in order; kept in the core's room as i, j, how many, the ports, the masses. */
static void lend_of(const Holarchy *h, Scratch *sc, const Lending *g, size_t i, size_t j) {
    const Simplex *m = &h->lv[0].m;
    if (g->at == NONE || !g->runs.n_nodes) return;
    const Spelling *a = &g->runs.node[g->at];
    sc->out = room_for(sc->out, &sc->out_cap, sc->n_out + (a->kid_len << 1) + LEND_HDR, sizeof *sc->out);
    size_t *r = sc->out + sc->n_out, *port = r + LEND_HDR, n = 0;
    for (size_t k = 0; k < a->kid_len; k++) {
        const Spelling *u = &g->runs.node[g->runs.kid[a->kid_off + k]];
        if (!u->n || u->sym >= m->port_of_len || m->port_of[u->sym] == NONE) continue;
        size_t at = n++, p = m->port_of[u->sym];
        for (; at && port[at - 1] > p; at--) port[at] = port[at - 1], port[a->kid_len + at] = port[a->kid_len + at - 1];
        port[at] = p, port[a->kid_len + at] = u->n;
    }
    if (!n) return;
    memmove(port + n, port + a->kid_len, n * sizeof *port); /* the masses right after the ports */
    r[0] = i, r[1] = j, r[1 + 1] = n, sc->n_out += (n << 1) + LEND_HDR;
}

/* What lane i's place lends: each of its lendings. A lending that
 * holds no more units than the one below it holds the same units, and is not lent: after a new start every stretch holds the
 * prompt's few units, and lent once a stretch they are the same evidence as many times as the place has stretches. */
static void lend_down(const Holarchy *h, Scratch *sc, const Lendings *P, size_t i) {
    for (size_t j = 0; j < P->n_lending; j++)
        if (!j || P->lending[j].held > P->lending[j - 1].held) lend_of(h, sc, &P->lending[j], i, j);
}

static void lendings_on(Lendings *P, size_t sym) { /* level 0's run moved on by sym, or (NONE) begun again: each lending's with it */
    for (size_t j = 0; j < P->n_lending; j++) {
        Lending *g = &P->lending[j];
        g->at = sym == NONE ? 0 : g->at != NONE ? runs_find(&g->runs, g->at, sym) : NONE;
    }
}

/* ---- knowers ------------------------------------------------------------------------------------------------------------ */

void holarchy_know(Holarchy *h, Knower k) {
    h->knower = room_for(h->knower, &h->knower_cap, h->n_knowers + 1, sizeof *h->knower);
    h->knower[h->n_knowers++] = k;
}

static size_t shares(const Holarchy *h, size_t end) {
    size_t n = 0;
    for (size_t i = 0; i < end; i++) n += h->knower[i].beside;
    return n;
}

size_t holarchy_share_slot(const Holarchy *h, size_t i, size_t state) {
    if (i >= h->n_knowers || !h->knower[i].beside) refuse("a missing independent share");
    size_t offset = hold_product(state,shares(h,h->n_knowers),"a sharing state");
    offset = hold_sum(offset,shares(h,i),"a sharing column");
    if (offset >= SIMPLEX_TOLD-1) refuse("too many simultaneous sharing states");
    size_t slot = SIMPLEX_TOLD-1-1-offset;
    if (slot < h->n_lending || (h->here < h->n_places && slot < h->places[h->here].n_lending))
        refuse("an independent share overlaps a lending");
    return slot;
}

size_t holarchy_share_owner(const Holarchy *h, size_t slot) {
    size_t n = shares(h,h->n_knowers);
    if (slot >= SIMPLEX_TOLD-1 || !n) return NONE;
    size_t at = (SIMPLEX_TOLD-1-1-slot)%n;
    for (size_t i = 0; i < h->n_knowers; i++) if (h->knower[i].beside) {
        if (!at) return i;
        at--;
    }
    return NONE;
}

/* ---- level 0's units counted by their runs ------------------------------------------------------------------------------ */

static void counted_room(Holarchy *h) { /* room for every run of level 0 */
    size_t n = h->lv[0].runs.n_nodes;
    if (n <= h->counted_cap) return;
    size_t cap = room_past(n);
    h->through = resized(h->through, cap, sizeof *h->through), h->ended = resized(h->ended, cap, sizeof *h->ended);
    memset(h->through + h->counted_cap, 0, (cap - h->counted_cap) * sizeof *h->through);
    memset(h->ended + h->counted_cap, 0, (cap - h->counted_cap) * sizeof *h->ended);
    h->counted_cap = cap;
}

/* ---- a saying laid on level 0's runs ------------------------------------------------------------------------------------- */

static size_t *said_sums(const Saying *s, size_t node) { return s->sum + node * (SAY_FIELDS << 1); } /* through it, then its own */

static size_t said_node(const Saying *s, const Level *L, size_t at) { /* the saying's run for level 0's run `at`, or NONE */
    size_t len = 0, node = 0;
    for (size_t x = at; x; x = L->runs.node[x].parent) len++;
    size_t *spell = nought(len + 1, sizeof *spell);
    for (size_t x = at, i = len; x; x = L->runs.node[x].parent) spell[--i] = L->runs.node[x].sym;
    for (size_t k = 0; k < len && node != NONE; k++) node = runs_find(&s->runs, node, spell[k]); /* down by each letter of `at` */
    free(spell);
    return node;
}

void saying_clear(Saying *s, size_t rest) {
    runs_free(&s->runs), runs_init(&s->runs, 0);
    s->sum = room_for(s->sum, &s->sum_cap, SAY_FIELDS << 1, sizeof *s->sum);
    memset(s->sum, 0, (SAY_FIELDS << 1) * sizeof *s->sum), memset(s->all, 0, sizeof s->all);
    s->rest = rest;
}

void saying_free(Saying *s) { runs_free(&s->runs), free(s->sum), memset(s, 0, sizeof *s); }

static void saying_set(Saying *s, const Holarchy *h, size_t u, size_t weight, size_t tilt, bool pair) {
    const Level *L = &h->lv[0];
    if (u >= L->n_units) return;
    size_t node = L->unit_node[u], len = 0;
    for (size_t x = node; x; x = L->runs.node[x].parent) len++;
    size_t *path = nought(len + len + 1, sizeof *path), *spell = path + len, at = 0;
    for (size_t x = node, i = len; x; x = L->runs.node[x].parent) spell[--i] = L->runs.node[x].sym;
    for (size_t k = 0; k < len; k++) { /* the unit's runs in the saying's tree, made where new and holding nothing */
        size_t was = s->runs.n_nodes;
        at = path[k] = runs_child(&s->runs, at, spell[k], 0);
        if (s->runs.n_nodes == was) continue;
        s->sum = room_for(s->sum, &s->sum_cap, s->runs.n_nodes * (SAY_FIELDS << 1), sizeof *s->sum);
        memset(said_sums(s, at), 0, (SAY_FIELDS << 1) * sizeof *s->sum);
    }
    size_t g = node < h->counted_cap ? h->ended[node] : 0, w = weight == NONE ? g : weight;
    size_t now[SAY_FIELDS] = {pair ? tilt : hold_product(tilt >> (HOLD_FRACTION >> 1), w, "a unit's mass") >> (HOLD_FRACTION >> 1), w, g};
    size_t *own = said_sums(s, at) + SAY_FIELDS;
    for (size_t f = 0; f < SAY_FIELDS; f++) {
        s->all[f] = hold_sum(s->all[f] - own[f],now[f],"a saying");
        for (size_t k = len; k-- > 0;) {
            size_t *v = said_sums(s,path[k]) + f;
            *v = hold_sum(*v - own[f],now[f],"a spelling");
        }
        own[f] = now[f];
    }
    free(path);
}

void saying_lay(Saying *s, const Holarchy *h, size_t u, size_t weight, size_t tilt) {
    saying_set(s,h,u,weight,tilt,false);
}

void saying_pair(Saying *s, const Holarchy *h, size_t u, size_t prior, size_t revised) {
    saying_set(s,h,u,prior,revised,true);
}

static size_t share_of(size_t a, size_t b) { /* a / b to 2^-16, the two moved down until b holds in half a span */
    size_t down = hold_places(b) > SPAN_PLACES >> 1 ? hold_places(b) - (SPAN_PLACES >> 1) : 0;
    return ((a >> down) << HOLD_FRACTION) / (b >> down ? b >> down : 1);
}

static size_t counted(const Holarchy *h, const size_t *by, size_t node) { return node < h->counted_cap ? by[node] : 0; }

/* Level 0's run `node` under a saying (its run `sn` there, NONE for none): the units' weight through it, the units laid weighed as
 * laid and the rest by their counts; and their mass, the rest's by the rest's tilt. */
static size_t said_weight(const Saying *s, const Holarchy *h, size_t node, size_t sn) {
    const size_t *t = sn != NONE ? said_sums(s, sn) : NULL;
    return counted(h, h->through, node) - (t ? t[SAY_COUNT] : 0) + (t ? t[SAY_WEIGHT] : 0);
}

static size_t said_mass(const Saying *s, const Holarchy *h, size_t node, size_t sn) {
    const size_t *t = sn != NONE ? said_sums(s, sn) : NULL;
    return (t ? t[SAY_MASS] : 0) + (hold_product(s->rest, counted(h, h->through, node) - (t ? t[SAY_COUNT] : 0), "a saying's mass") >> HOLD_FRACTION);
}

bool saying_says(const Saying *s, Holarchy *h, size_t at, size_t *tilt, size_t n_sym) {
    const Level *L = &h->lv[0];
    size_t one = (size_t)1 << HOLD_FRACTION, units = h->units, ground = units - s->all[SAY_COUNT] + s->all[SAY_WEIGHT];
    size_t whole = s->all[SAY_MASS] + (hold_product(s->rest, units - s->all[SAY_COUNT], "a saying's mass") >> HOLD_FRACTION);
    if (!whole || !ground) return false;
    if (n_sym > h->v_cap) {
        h->v_ground = resized(h->v_ground, room_past(n_sym), sizeof *h->v_ground), h->v_held = resized(h->v_held, room_past(n_sym), sizeof *h->v_held);
        h->v_cap = room_past(n_sym);
    }
    memset(h->v_ground, 0, n_sym * sizeof *h->v_ground), memset(h->v_held, 0, n_sym * sizeof *h->v_held);
    size_t sn = at ? said_node(s, L, at) : 0, runs = 0, ends = 0, on = 0;
    if (at) { /* the run so far: its weight, the weight of the unit that is it, and the mass of those that go on from it */
        const size_t *t = sn != NONE ? said_sums(s, sn) : NULL, *own = t ? t + SAY_FIELDS : NULL;
        runs = said_weight(s, h, at, sn);
        ends = counted(h, h->ended, at) - (own ? own[SAY_COUNT] : 0) + (own ? own[SAY_WEIGHT] : 0);
        size_t rest = (counted(h, h->through, at) - counted(h, h->ended, at)) - (t ? t[SAY_COUNT] - own[SAY_COUNT] : 0);
        on = (t ? t[SAY_MASS] - own[SAY_MASS] : 0) + (hold_product(s->rest, rest, "a saying's mass") >> HOLD_FRACTION);
    }
    const Spelling *root = &L->runs.node[0], *a = &L->runs.node[at];
    for (size_t q = 0; q < root->kid_len; q++) { /* a unit begins: where nothing of one is said yet, or as often as the run is a
                                                  * whole unit */
        size_t ch = L->runs.kid[root->kid_off + q], sym = L->runs.node[ch].sym, sc = runs_find(&s->runs, 0, sym), w = said_weight(s, h, ch, sc);
        if (!w || sym >= n_sym) continue;
        size_t g = share_of(w, ground), c = share_of(said_mass(s, h, ch, sc), whole);
        h->v_ground[sym] = at ? ends * g : g, h->v_held[sym] = at ? ends * c : c;
    }
    for (size_t q = 0; at && q < a->kid_len; q++) { /* and as often as it is not, the unit goes on: the ground says how often */
        size_t ch = L->runs.kid[a->kid_off + q], sym = L->runs.node[ch].sym, sc = sn != NONE ? runs_find(&s->runs, sn, sym) : NONE;
        size_t b = said_weight(s, h, ch, sc);
        if (!b || sym >= n_sym) continue;
        h->v_ground[sym] += b << HOLD_FRACTION, h->v_held[sym] += on ? (runs - ends) * share_of(said_mass(s, h, ch, sc), on) : 0;
    }
    bool any = false;
    for (size_t x = 0; x < n_sym; x++) {
        tilt[x] = one;
        if (!h->v_ground[x]) continue;
        size_t t = (h->v_held[x] << HOLD_FRACTION) / h->v_ground[x];
        tilt[x] = t < one << HOLD_FRACTION ? t : one << HOLD_FRACTION, any = true;
    }
    return any;
}

/* Project two complete upper waves through the same spelling tree. A
 * sparse saying lays the exact before/after masses of the visited units.
 * Unvisited units divide the two remainders by their observed counts.
 * The same port order (end, then children) is used in every prefix. */
typedef struct { size_t prior, revised; } Weights;

static const size_t *placed(const Saying *s, size_t sn, bool end) {
    return sn == NONE ? NULL : said_sums(s,sn) + (end ? SAY_FIELDS : 0);
}

static size_t unplaced(const Holarchy *h, size_t node, const size_t *t, bool end) {
    size_t n = counted(h, end ? h->ended : h->through, node);
    if (t && t[SAY_COUNT] > n) refuse("a stale upper count");
    return n - (t ? t[SAY_COUNT] : 0);
}

/* How much unplaced weight precedes this prefix? A complete shorter
 * spelling and every lexicographically preceding subtree are disjoint. */
static size_t preceding(const Saying *s, const Holarchy *h, size_t node) {
    const Level *L = h->lv;
    const Runs *r = &L->runs;
    size_t n = 0;
    for (size_t x = node; x; x = r->node[x].parent) {
        size_t a = r->node[x].parent, sn = a ? said_node(s,L,a) : 0;
        const Spelling *v = &r->node[a];
        if (a) n += unplaced(h,a,placed(s,sn,true),true);
        for (size_t j = 0; j < v->kid_len; j++) {
            size_t ch = r->kid[v->kid_off+j];
            if (ch == x) break;
            size_t k = sn != NONE ? runs_find(&s->runs,sn,r->node[ch].sym) : NONE;
            n += unplaced(h,ch,placed(s,k,false),false);
        }
    }
    return n;
}

static Weights division(Quota *a, Quota *b, size_t n, const size_t *t) {
    Weights x = {t ? t[SAY_WEIGHT] : 0, t ? t[SAY_MASS] : 0};
    if (n) x.prior += quota_take(a,n), x.revised += quota_take(b,n);
    return x;
}

static Weights children(const Saying *s, const Holarchy *h, size_t at, Weights *out, size_t n_sym) {
    const Level *L = h->lv;
    const Spelling *v = &L->runs.node[at];
    size_t sn = at ? said_node(s,L,at) : 0, rest = h->units - s->all[SAY_COUNT];
    Quota a = {s->rest-s->all[SAY_WEIGHT],rest,0}, b = {s->rest-s->all[SAY_MASS],rest,0};
    Weights end = {0};
    if (at) {
        (void)division(&a,&b,preceding(s,h,at),NULL);
        const size_t *own = placed(s,sn,true);
        end = division(&a,&b,unplaced(h,at,own,true),own);
    }
    for (size_t j = 0; j < v->kid_len; j++) {
        size_t ch = L->runs.kid[v->kid_off+j], x = L->runs.node[ch].sym;
        size_t k = sn != NONE ? runs_find(&s->runs,sn,x) : NONE;
        const size_t *t = placed(s,k,false);
        Weights w = division(&a,&b,unplaced(h,ch,t,false),t);
        if (x < n_sym) out[x] = w;
    }
    return end;
}

/* A prefix may itself be a complete unit. Its two possible continuations
 * are disjoint. Add the continuation and the re-entry through the root
 * before forming the ratio. Each wave has at most half a span of places. */
bool saying_change(const Saying *s, const Holarchy *h, size_t at, size_t *tilt, size_t n_sym) {
    size_t wave = s->rest, unit = (size_t)1 << HOLD_FRACTION, cap = unit << HOLD_FRACTION;
    if (!wave || wave > cap || s->all[SAY_WEIGHT] > wave || s->all[SAY_MASS] > wave ||
        s->all[SAY_COUNT] > h->units) refuse("an invalid pair of upper waves");
    if (s->all[SAY_COUNT] == h->units && (s->all[SAY_WEIGHT] < wave || s->all[SAY_MASS] < wave)) return false;
    Weights *start = nought(n_sym,sizeof *start), *on = nought(n_sym,sizeof *on);
    (void)children(s,h,0,start,n_sym);
    Weights end = at ? children(s,h,at,on,n_sym) : (Weights){wave,wave}, total = end;
    for (size_t i = 0; i < n_sym; i++) total.prior += on[i].prior, total.revised += on[i].revised;
    bool any = false;
    for (size_t i = 0; i < n_sym; i++) {
        unsigned __int128 p = (unsigned __int128)on[i].prior*wave + (unsigned __int128)end.prior*start[i].prior;
        unsigned __int128 q = (unsigned __int128)on[i].revised*wave + (unsigned __int128)end.revised*start[i].revised;
        unsigned __int128 scale = p && total.revised ? q*total.prior*unit/(p*total.revised) : unit;
        tilt[i] = scale > cap ? cap : scale ? (size_t)scale : 1;
        any |= tilt[i] != unit;
    }
    free(start), free(on);
    return any;
}

static void voice_hears(void *self, size_t sym) { (void)self, (void)sym; }
static void voice_rests(void *self) { (void)self; }
static bool voice_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    return (void)self, (void)tilt, (void)n_sym, (void)state, false;
}

Knower holarchy_voice(Holarchy *h) {
    return (Knower){h, voice_hears, voice_hears, voice_rests, voice_says, false, true, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL};
}

static void knowers_tell(Holarchy *h, bool saying, bool placed) { /* placed: only those with a place each, at the medium's place */
    Simplex *m = &h->lv[0].m;
    if (!h->n_knowers || !m->n_ports) return;
    size_t n_sym = m->port_of_len;
    h->told = room_for(h->told, &h->told_cap, n_sym + 1, sizeof *h->told);
    for (size_t i = 0; i < h->n_knowers; i++) { /* first what stands beside the contexts: a share of its own, a junction a kind of
                                                 * state (on the cores) */
        size_t state = 0, np = 0;
        if (m->laid.card || (placed && !h->knower[i].enter) || !h->knower[i].beside || !h->knower[i].says(h->knower[i].self, h->told, n_sym, &state)) continue;
        h->beside = room_for(h->beside, &h->beside_cap, (m->n_ports << 1) + 1, sizeof *h->beside);
        size_t *port = h->beside, *mass = h->beside + m->n_ports;
        for (size_t p = 0; p < m->n_ports; p++) { /* the ports in order */
            size_t sym = m->port_sym[p];
            if (sym < n_sym && h->told[sym]) port[np] = p, mass[np++] = h->told[sym];
        }
        if (!np) continue;
        size_t slot = holarchy_share_slot(h,i,state);
        simplex_lend_share(m, slot, port, mass, np);
        if (!h->knower[i].hers && h->knower[i].holds && h->knower[i].holds(h->knower[i].self))
            simplex_hold_share(m,slot);
        if (saying && h->knower[i].hers && (!h->knower[i].holds || h->knower[i].holds(h->knower[i].self))) /* hers now: whole */
            simplex_hold_whole(m, slot);
    }
    for (size_t last = 0; last <= 1; last++) /* the held last: a telling covers those told before it */
        for (size_t i = 0; i < h->n_knowers; i++) { /* then the tilts, each told the flow with those shares in it: a telling holds
                                                     * the flow as it stood, and one told before a share was lent would hold the
                                                     * wave without it. As she says, a state that is hers to fix is told whole */
            size_t state = 0;
            bool held = h->knower[i].holds && h->knower[i].holds(h->knower[i].self);
            if (held != (last == 1) || (placed && !h->knower[i].enter) || h->knower[i].beside || !h->knower[i].says(h->knower[i].self, h->told, n_sym, &state)) continue;
            (held || (saying && h->knower[i].hers) ? simplex_tell_whole : simplex_tell)(m, i + h->n_knowers * state, h->told, n_sym);
        }
}

static void knowers_enter(Holarchy *h, size_t k) { /* place k's state in every knower that has a place each */
    for (size_t i = 0; i < h->n_knowers; i++)
        if (h->knower[i].enter) h->knower[i].enter(h->knower[i].self, k);
}

typedef struct { Holarchy *h; const size_t *place; size_t n_sym, n_placed, n, ways; bool any_said; } Tellers;

static bool registers_says_at(void *self, size_t k, size_t *tilt, size_t n_sym, size_t *state);
static bool tells_placed(const Holarchy *h, size_t j) {
    return h->knower[j].enter && !h->knower[j].beside && h->knower[j].says_at &&
           h->knower[j].says_at != registers_says_at &&
           h->knower[j].says_at(h->knower[j].self, NONE, NULL, 0, NULL);
}

/* The places a way apart, their knowers saying where each stands: the world's places lie in order, so a stretch of it that holds
 * all the saying (a school) is shared over every core and not left to one. */
static void tell_part(void *ctx, size_t core, size_t from, size_t to) {
    Tellers *t = ctx;
    Holarchy *h = t->h;
    const bool *cskip = (h->chord_skip && h->chord_skip_n >= t->n) ? h->chord_skip : NULL;
    bool local_any = false;
    (void)core;
    for (size_t way = from; way < to; way++)
        for (size_t base = way * SPAN_PLACES; base < t->n; base += t->ways * SPAN_PLACES)
            for (size_t i = base; i < base + SPAN_PLACES && i < t->n; i++) {
                if (cskip && cskip[i]) {
                    for (size_t q = 0; q < t->n_placed; q++) h->said_at[i * t->n_placed + q] = false;
                    continue;
                }
                for (size_t j = 0, q = 0; j < h->n_knowers; j++)
                    if (tells_placed(h, j)) {
                        size_t at = i * t->n_placed + q++;
                        bool ok = h->knower[j].says_at(h->knower[j].self, t->place[i], h->tilts + at * t->n_sym, t->n_sym, &h->said_state[at]);
                        h->said_at[at] = ok;
                        local_any = local_any || ok;
                    }
            }
    if (local_any) __atomic_store_n(&t->any_said, true, __ATOMIC_RELAXED);
}

/* Many places at once: each place's knowers tell its wave in order, having said on every core at once where each can (says_at). */
static void knowers_tell_places(Holarchy *h, size_t n, const size_t *place) {
    Simplex *m = &h->lv[0].m;
    size_t placed = 0, any_enter = 0, at_once = 1;
    for (size_t i = 0; i < h->n_knowers; i++) {
        any_enter += h->knower[i].enter != NULL;
        at_once &= !h->knower[i].enter || h->knower[i].says_at != NULL;
    }
    for (size_t j = 0; j < h->n_knowers && any_enter && !m->n_ports; j++) /* nothing to tell yet: the moment begins all the same */
        if (h->knower[j].enter && h->knower[j].telling) h->knower[j].telling(h->knower[j].self, true), h->knower[j].telling(h->knower[j].self, false);
    if (!any_enter || !m->n_ports) return;
    if (!at_once) {
        for (size_t i = 0; i < n; i++) knowers_enter(h, place[i]), simplex_enter(m, place[i]), knowers_tell(h, false, true);
        knowers_enter(h, h->here), simplex_enter(m, h->here);
        return;
    }
    for (size_t j = 0; j < h->n_knowers; j++)
        if (h->knower[j].enter && h->knower[j].telling) h->knower[j].telling(h->knower[j].self, true);
    for (size_t i = 0; i < h->n_knowers; i++) placed += tells_placed(h, i);
    if (placed) {
        Tellers t = {h, place, m->port_of_len, placed, n, crew_size(h->hold.crew), false};
        h->tilts = room_for(h->tilts, &h->tilts_cap, n * placed * t.n_sym + 1, sizeof *h->tilts);
        h->said_at = room_for(h->said_at, &h->said_cap, n * placed + 1, sizeof *h->said_at);
        h->said_state = resized(h->said_state, h->said_cap, sizeof *h->said_state);
        crew_run(h->hold.crew, t.ways, tell_part, &t);
        for (size_t j = 0; j < h->n_knowers; j++)
            if (h->knower[j].enter && h->knower[j].telling) h->knower[j].telling(h->knower[j].self, false);
        if (__atomic_load_n(&t.any_said, __ATOMIC_RELAXED)) {
            for (size_t i = 0; i < n; i++) {
                simplex_enter(m, place[i]);
                for (size_t j = 0, q = 0; j < h->n_knowers; j++)
                    if (tells_placed(h, j) && h->said_at[i * placed + q++])
                        simplex_tell(m, j + h->n_knowers * h->said_state[i * placed + q - 1], h->tilts + (i * placed + q - 1) * t.n_sym, t.n_sym);
            }
            simplex_enter(m, h->here);
        }
    } else {
        for (size_t j = 0; j < h->n_knowers; j++)
            if (h->knower[j].enter && h->knower[j].telling) h->knower[j].telling(h->knower[j].self, false);
    }
}

typedef struct { Holarchy *h; size_t n; const size_t *place, *sym; } Hearers;

static bool apart(const Knower *k) { return k->enter && k->hear_at && k->hear_rest; } /* a place each, its own part heard apart */

static void hear_part(void *ctx, size_t core, size_t from, size_t to) { /* a run of places, each its own part of hearing */
    const Hearers *e = ctx;
    for (size_t j = 0; j < e->h->n_knowers; j++) {
        const Knower *k = &e->h->knower[j];
        if (!apart(k)) continue;
        k->hear_at(k->self, e->n, e->place, e->sym, from, to);
    }
    (void)core;
}

typedef struct { const Hearers *e; const Knower *k; } Rester;

static void rest_in_order(void *ctx) { /* a knower hears each place's symbol in the places' order: the rest of it, or all of it */
    const Rester *r = ctx;
    const Knower *k = r->k;
    if (apart(k) && k->hear_rest_all) k->hear_rest_all(k->self, r->e->n, r->e->place, r->e->sym);
    else for (size_t i = 0; i < r->e->n; i++) k->enter(k->self, r->e->place[i]), (apart(k) ? k->hear_rest : k->hear)(k->self, r->e->sym[i]);
    k->enter(k->self, r->e->h->here);
}

/* And each hears its place's symbol in the places' order, its own part heard apart on every core first where it can (hear_at). A
 * knower's state is its own, so each hears in order on a thread of its own, the last told on this one, where it may run the crew's
 * phases: the steps' rests and the registers' each took the hearing's wall alone (December 15). */
static void registers_snap(Registers *r, size_t n);
static void knowers_hear_places(void *ctx);

typedef struct {
    Hearers e;
    Rester rest[DEFER_MAX];
    Aside *beside[DEFER_MAX];
    size_t n;
    bool inline_all;
} DeferredHear;

static void binder_snap_begin(Holarchy *h) {
    BinderSnap *sn = &h->binder_snap;
    const Registers *r = h->binder;
    sn->live = false;
    if (!r) return;
    size_t cap = (size_t)1 << CHAR_BIT, lim = r->kinds < cap ? r->kinds : cap;
    sn->any = r->any, sn->was_any = r->was_any, sn->kinds = lim, sn->space = r->space, sn->was_space = r->was_space;
    if (r->rest && lim) memcpy(sn->rest, r->rest, lim * sizeof *sn->rest); else memset(sn->rest, 0, lim * sizeof *sn->rest);
    if (r->was_rest && lim) memcpy(sn->was_rest, r->was_rest, lim * sizeof *sn->was_rest); else memset(sn->was_rest, 0, lim * sizeof *sn->was_rest);
    bool any_sep = false;
    for (size_t s = 0; s < h->n_cut0 && s < cap && !any_sep; s++) any_sep = h->cut0[s] == CUT_SEP;
    if (r->sep && lim) {
        memcpy(sn->sep, r->sep, lim * sizeof *sn->sep);
        for (size_t s = 0; s < lim && !any_sep; s++) any_sep = sn->sep[s];
    } else memset(sn->sep, 0, lim * sizeof *sn->sep);
    if (r->bracket && !any_sep) {
        for (size_t s = 0; s < lim; s++) sn->bracket[s] = r->bracket(r->bracket_of, s);
    } else memset(sn->bracket, 0, lim * sizeof *sn->bracket);
    sn->live = true;
}

static void binder_snap_end(Holarchy *h) { h->binder_snap.live = false; }

static void deferred_hear_begin(DeferredHear *d, Holarchy *h, size_t n, const size_t *place, const size_t *sym) {
    d->e = (Hearers){h, n, place, sym};
    d->n = 0;
    binder_snap_begin(h);
    d->inline_all = h->n_knowers >= sizeof d->rest / sizeof *d->rest;
    if (d->inline_all) {
        d->beside[0] = aside_begin(h->hold.crew, knowers_hear_places, &d->e);
        return;
    }
    bool any = false;
    for (size_t j = 0; j < h->n_knowers; j++) {
        any |= apart(&h->knower[j]);
        if (h->knower[j].enter && !apart(&h->knower[j]))
            d->rest[d->n] = (Rester){&d->e, &h->knower[j]}, d->beside[d->n] = aside_begin(h->hold.crew, rest_in_order, &d->rest[d->n]), d->n++;
    }
    if (any && n) {
        size_t hi = place[0];
        for (size_t i = 1; i < n; i++) if (place[i] > hi) hi = place[i];
        for (size_t j = 0; j < h->n_knowers; j++)
            if (apart(&h->knower[j])) h->knower[j].enter(h->knower[j].self, hi);
    }
    if (any && h->binder) registers_snap(h->binder, n);
    if (any) crew_run(h->hold.crew, n, hear_part, &d->e);
    for (size_t j = 0; j < h->n_knowers; j++)
        if (h->knower[j].enter && apart(&h->knower[j]))
            d->rest[d->n] = (Rester){&d->e, &h->knower[j]}, d->beside[d->n] = aside_begin(h->hold.crew, rest_in_order, &d->rest[d->n]), d->n++;
}

static void deferred_hear_end(DeferredHear *d) {
    if (d->inline_all) { aside_end(d->beside[0]), binder_snap_end(d->e.h); return; }
    for (size_t j = 0; j < d->n; j++) aside_end(d->beside[j]);
    binder_snap_end(d->e.h);
}

static void knowers_hear_places(void *ctx) { /* beside the medium's moment (level_moment) */
    Hearers *e = ctx;
    Holarchy *h = e->h;
    bool own_snap = !h->binder_snap.live;
    if (own_snap) binder_snap_begin(h);
    bool any = false;
    for (size_t j = 0; j < h->n_knowers; j++) any |= apart(&h->knower[j]);
    Rester rest[h->n_knowers + 1];
    Aside *beside[h->n_knowers + 1];
    size_t n = 0, whole = 0;
    for (size_t j = 0; j < h->n_knowers; j++) /* a knower with no part apart hears in order at once, beside the parts apart */
        if (h->knower[j].enter && !apart(&h->knower[j])) rest[n] = (Rester){e, &h->knower[j]}, beside[n] = aside_begin(h->hold.crew, rest_in_order, &rest[n]), n++;
    whole = n;
    if (any && e->n) { /* each place's state made, on this core, in the knowers with parts apart */
        size_t hi = e->place[0];
        for (size_t i = 1; i < e->n; i++) if (e->place[i] > hi) hi = e->place[i];
        for (size_t j = 0; j < h->n_knowers; j++)
            if (apart(&h->knower[j])) h->knower[j].enter(h->knower[j].self, hi);
    }
    if (any && h->binder) registers_snap(h->binder, e->n);
    if (any) crew_run(h->hold.crew, e->n, hear_part, e);
    for (size_t j = 0; j < h->n_knowers; j++)
        if (h->knower[j].enter && apart(&h->knower[j])) rest[n++] = (Rester){e, &h->knower[j]};
    for (size_t j = whole; j + 1 < n; j++) beside[j] = aside_begin(h->hold.crew, rest_in_order, &rest[j]);
    if (n > whole) rest_in_order(&rest[n - 1]);
    for (size_t j = 0; j < (n > whole ? n - 1 : n); j++) aside_end(beside[j]);
    if (own_snap) binder_snap_end(h);
}

/* ---- places ------------------------------------------------------------------------------------------------------------- */

static void level_enter(Level *L, size_t here, size_t k) {
    size_t most = (k > here ? k : here) + 1;
    if (L->n_places < most) {
        L->places = room_for(L->places, &L->places_cap, most, sizeof *L->places);
        memset(L->places + L->n_places, 0, (most - L->n_places) * sizeof *L->places);
        L->n_places = most;
    }
    L->places[here] = (Run){L->at, L->held, L->heard, L->prev, L->turned};
    L->at = L->places[k].at, L->held = L->places[k].held, L->heard = L->places[k].heard, L->prev = L->places[k].prev, L->turned = L->places[k].turned;
    simplex_enter(&L->m, k);
}

void holarchy_enter(Holarchy *h, size_t k) {
    holarchy_flush_upper(h);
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

/* ---- a moment of many places: each place's state where the others' are, the lendings worked on every core ----------------------- */

typedef struct {
    Holarchy *h;
    const size_t *place, *sym;
    Level *L;                          /* the level whose places' runs move on */
    size_t core_most[SPAN_PLACES];
    bool fused;
} Moment;

static const size_t *heard_at(const Hold *t, size_t p, size_t *n) { /* the units the hold has heard at place p */
    if (p == t->here) return *n = t->n_seq, t->seq;
    return *n = p < t->n_place ? t->place[p].n : 0, p < t->n_place ? t->place[p].seq : NULL;
}

static void heard_part(void *ctx, size_t core, size_t from, size_t to) {
    Moment *m = ctx;
    const Holarchy *h = m->h;
    Scratch *sc = &h->scratch[core];
    for (size_t i = from, n; i < to; i++) {
        if (i + 1 < to) __builtin_prefetch(&h->places[m->place[i + 1]], 0, 1);
        const size_t *seq = heard_at(&h->hold, m->place[i], &n);
        lend_heard(h, sc, &h->places[m->place[i]], seq, n);
    }
}

static void down_part(void *ctx, size_t core, size_t from, size_t to) {
    Moment *m = ctx;
    for (size_t i = from; i < to; i++) lend_down(m->h, &m->h->scratch[core], &m->h->places[m->place[i]], i);
}

static void runs_part(void *ctx, size_t core, size_t from, size_t to) { /* each place's run past its symbol, where it was heard
                                                                         * before; NONE where it is new */
    Moment *m = ctx;
    (void)core;
    for (size_t i = from; i < to; i++) {
        Run *r = &m->L->places[m->place[i]];
        m->L->cut[i] = runs_find(&m->L->runs, r->at, m->sym[i]);
    }
}

static bool run_ends(const Holarchy *h, size_t k, const Level *L, size_t pl, const Run *r, size_t sym, size_t most);

static void ends_part(void *ctx, size_t core, size_t from, size_t to) { /* whether each place's run ends, found on every core and
                                                                         * held where the places that closed go (cut[i], at or past
                                                                         * every one written before it is read) */
    Moment *m = ctx;
    (void)core;
    size_t k = (size_t)(m->L - m->h->lv);
    for (size_t i = from; i < to; i++) m->L->cut[i] = run_ends(m->h, k, m->L, m->place[i], &m->L->places[m->place[i]], m->sym[i], m->L->out[i].most);
}

static inline bool skip_bulk_lend(const Holarchy *h) {
    return h->bulk_stream && h->res.enabled && h->cut0 && h->n_cut0;
}

static bool turned(const Holarchy *h, size_t sym);

static void ends_counts_part(void *ctx, size_t core, size_t from, size_t to) { /* fused ends_part + counts_part (+ runs_find at L0 when fused) */
    enum : size_t { ROOT_B = (size_t)1 << CHAR_BIT };
    Moment *m = ctx;
    Holarchy *h = m->h;
    bool no_lend = skip_bulk_lend(h), fused = m->fused;
    size_t r_end[ROOT_B] = {0}, r_thr[ROOT_B] = {0}, local_most = 0;
    bool use_root = m->L->runs.flat_root && m->L->runs.root_kid && m->L->runs.root_cap >= ROOT_B;
    for (size_t i = from; i < to; i++) {
        size_t pl = m->place[i], sy = m->sym[i];
        Run *r = &m->L->places[pl];
        bool end = run_ends(h, 0, m->L, pl, r, sy, m->L->out[i].most);
        if (!end) {
            if (fused) {
                size_t f = runs_find(&m->L->runs, r->at, sy);
                if (f != NONE) r->at = f, m->L->cut[i] = 0;
                else m->L->cut[i] = HOLARCHY_PAIR;
                r->turned = turned(h, sy) ? r->turned + 1 : 0;
                size_t hd = ++r->heard;
                if (hd > local_most) local_most = hd;
                if (!no_lend || pl == h->here) lendings_on(&h->places[pl], sy);
            } else m->L->cut[i] = 0;
            continue;
        }
        m->L->cut[i] = 1;
        size_t at = r->at;
        const Spelling *sp = &m->L->runs.node[at];
        if (use_root && !sp->parent && sp->sym < ROOT_B) {
            r_end[sp->sym]++, r_thr[sp->sym]++;
        } else {
            __atomic_fetch_add(&h->ended[at], 1, __ATOMIC_RELAXED);
            for (size_t x = at; x; x = m->L->runs.node[x].parent) {
                const Spelling *sx = &m->L->runs.node[x];
                if (use_root && !sx->parent && sx->sym < ROOT_B) { r_thr[sx->sym]++; break; }
                __atomic_fetch_add(&h->through[x], 1, __ATOMIC_RELAXED);
            }
        }
        if (!no_lend || pl == h->here) lendings_on(&h->places[pl], NONE);
    }
    if (fused && core < SPAN_PLACES) m->core_most[core] = local_most;
    if (use_root) {
        const size_t *rk = m->L->runs.root_kid;
        for (size_t s = 0; s < ROOT_B; s++) {
            if (r_end[s] && rk[s]) __atomic_fetch_add(&h->ended[rk[s]], r_end[s], __ATOMIC_RELAXED);
            if (r_thr[s] && rk[s]) __atomic_fetch_add(&h->through[rk[s]], r_thr[s], __ATOMIC_RELAXED);
        }
    }
}

static void held_part(void *ctx, size_t core, size_t from, size_t to) {
    Moment *m = ctx;
    (void)core;
    for (size_t i = from; i < to; i++) {
        Run *r = &m->L->places[m->place[i]];
        r->prev = r->held, r->held = m->L->out[i].most;
    }
}

static void runs_on_part(void *ctx, size_t core, size_t from, size_t to) { /* fused runs_part + on_part at L0 */
    Moment *m = ctx;
    Holarchy *h = m->h;
    bool no_lend = skip_bulk_lend(h);
    (void)core;
    for (size_t i = from; i < to; i++) {
        size_t pl = m->place[i], sy = m->sym[i];
        Run *r = &m->L->places[pl];
        m->L->cut[i] = runs_find(&m->L->runs, r->at, sy);
        if (!no_lend || pl == h->here) lendings_on(&h->places[pl], sy);
    }
}

static void on_part(void *ctx, size_t core, size_t from, size_t to) {
    Moment *m = ctx;
    Holarchy *h = m->h;
    bool no_lend = skip_bulk_lend(h);
    (void)core;
    for (size_t i = from; i < to; i++) {
        size_t pl = m->place[i];
        if (!no_lend || pl == h->here) lendings_on(&h->places[pl], m->sym[i]);
    }
}

/* The unit the binder's space is, or NONE: no unit of the level above's knower. */
static size_t space_unit(const Holarchy *h) {
    const Level *L = &h->lv[0];
    if (!h->binder || h->binder->space == NONE) return NONE;
    size_t x = runs_find(&L->runs, 0, h->binder->space);
    return x != NONE ? L->runs.node[x].n : NONE;
}

/* Snapshot-safe O(1) lookup for a Level-0 unit's stable functional coset lineage tag (Stage 21.A). */
size_t holarchy_unit_coset(const void *of, size_t unit) {
    const Holarchy *h = of;
    if (!h) return NONE;
    size_t cid = coset_of(&h->cosets, unit);
    return cid != NONE ? coset_tag_of(&h->cosets, cid) : NONE;
}

size_t holarchy_online_coset(const Holarchy *h, const size_t *left_ctx, size_t n_left,
                             const size_t *right_ctx, size_t n_right) {
    return h ? coset_assign_online(&h->cosets, left_ctx, n_left, right_ctx, n_right, NULL, 0) : NONE;
}

size_t holarchy_unit_delim(const Holarchy *h, size_t unit) {
    if (!h || !h->delim_role || unit == NONE || !h->n) return 0;
    const Level *L = &h->lv[0];
    if (unit >= L->n_units || !L->unit_node[unit]) return 0;
    size_t sp[SPAN_PLACES], len = 0, st[CHAR_BIT], nst = 0;
    for (size_t x = L->unit_node[unit]; x && len < SPAN_PLACES; x = L->runs.node[x].parent) sp[len++] = L->runs.node[x].sym;
    for (size_t i = len; i-- > 0; ) {
        size_t r = h->delim_role(h->delim_role_of, sp[i]);
        if (!r) continue;
        if (r & 1) { if (nst < CHAR_BIT) st[nst++] = r >> 1; }
        else { size_t let = (r >> 1) - 1; if (nst && st[nst - 1] == let) nst--; else return r; }
    }
    return nst ? ((st[nst - 1] << 1) | 1) : 0;
}
void holarchy_scope_free(ScopeTable *st) {
    if (!st) return;
    free(st->frames), free(st->portals), memset(st, 0, sizeof *st), st->last_portal_idx = NONE;
}

size_t holarchy_scope_current_id(const Holarchy *h) {
    if (!h || !h->scope_tab.depth) return 0;
    return h->scope_tab.frames[h->scope_tab.depth - 1].scope_id;
}

/* Pure-conduct unit structural header flags CF_* (zero ASCII!). */
size_t holarchy_unit_cf(const void *of, size_t unit) {
    const Holarchy *h = of;
    if (!h || !h->n || unit == NONE) return 0;
    const Level *L = &h->lv[0];
    if (unit >= L->n_units || !L->unit_node[unit]) return 0;
    size_t sp = space_unit(h), cf = 0;
    if (sp != NONE && unit == sp) return CF_SPACE | CF_CUT_SEP;
    size_t syms[SPAN_PLACES], len = 0;
    for (size_t x = L->unit_node[unit]; x && len < SPAN_PLACES; x = L->runs.node[x].parent)
        syms[len++] = L->runs.node[x].sym;
    if (!len) return 0;
    bool all_sep = true, any_rest = false, any_cue = false;
    for (size_t i = 0; i < len; i++) {
        size_t s = syms[i];
        if (!(s < h->n_cut0 && h->cut0[s] == CUT_SEP)) all_sep = false;
        if (h->binder && h->binder->rest && s < h->binder->kinds && h->binder->rest[s]) any_rest = true;
        if (h->shape_cue && h->shape_cue(h->shape_cue_of, s)) any_cue = true;
    }
    if (all_sep) cf |= CF_CUT_SEP;
    if (any_rest && (all_sep || len == 1)) cf |= CF_CUT_REST;
    if (any_cue && (all_sep || len == 1)) cf |= CF_SHAPE_OP;
    size_t dr = holarchy_unit_delim(h, unit);
    if (dr & 1) cf |= CF_BRACKET_OPEN;
    else if (dr) cf |= CF_BRACKET_CLOS;
    return cf;
}

static void q_lit_reset(Holarchy *h) {
    free(h->q_lit_unit), free(h->q_lit_id);
    h->q_lit_unit = h->q_lit_id = NULL;
    h->q_lit_n = h->q_lit_cap = h->q_lit_u_cap = h->q_ctx_len = 0;
}

static void q_ctx_push(Holarchy *h, size_t qsym) {
    if (h->q_ctx_len >= SCOPE_BUF_CAP) {
        memmove(h->q_ctx_buf, h->q_ctx_buf + 1, (SCOPE_BUF_CAP - 1) * sizeof *h->q_ctx_buf);
        h->q_ctx_len = SCOPE_BUF_CAP - 1;
    }
    h->q_ctx_buf[h->q_ctx_len++] = qsym;
}

static bool is_q_literal_unit(const Holarchy *h, size_t u) {
    size_t cf = coset_cf_of(&h->cosets, u);
    return (cf & (CF_CLOSED_MASS | CF_CUT_SEP | CF_CUT_REST | CF_SHAPE_OP)) != 0;
}

size_t holarchy_quot_sym(const Holarchy *h, size_t u, size_t scope_portal_idx) {
    if (!h || u == NONE) return NONE;
    if (scope_portal_idx != NONE) return q_pack(Q_TAG_PORTAL, scope_portal_idx);
    if (u == space_unit(h)) return NONE;
    if (is_q_literal_unit(h, u) && u < h->q_lit_u_cap && h->q_lit_id[u] != NONE)
        return q_pack(Q_TAG_LIT, h->q_lit_id[u]);
    size_t cid = coset_of(&h->cosets, u);
    if (cid != NONE) return q_pack(Q_TAG_FACET, cid);
    if (u < h->q_lit_u_cap && h->q_lit_id[u] != NONE) return q_pack(Q_TAG_LIT, h->q_lit_id[u]);
    return NONE;
}

size_t holarchy_quot_sym_intern(Holarchy *h, size_t u, size_t scope_portal_idx) {
    if (!h || u == NONE) return NONE;
    if (scope_portal_idx != NONE) return q_pack(Q_TAG_PORTAL, scope_portal_idx);
    if (u == space_unit(h)) return NONE;
    if (is_q_literal_unit(h, u)) {
        if (u >= h->q_lit_u_cap) {
            size_t old = h->q_lit_u_cap, ncap = room_past(u + 1);
            h->q_lit_id = resized(h->q_lit_id, ncap, sizeof *h->q_lit_id);
            for (size_t i = old; i < ncap; i++) h->q_lit_id[i] = NONE;
            h->q_lit_u_cap = ncap;
        }
        if (h->q_lit_id[u] == NONE) {
            size_t id = h->q_lit_n++;
            h->q_lit_unit = room_for(h->q_lit_unit, &h->q_lit_cap, h->q_lit_n, sizeof *h->q_lit_unit);
            h->q_lit_unit[id] = u, h->q_lit_id[u] = id;
        }
        return q_pack(Q_TAG_LIT, h->q_lit_id[u]);
    }
    size_t cid = coset_of(&h->cosets, u);
    return cid != NONE ? q_pack(Q_TAG_FACET, cid) : NONE;
}

static void scope_buf_push(ScopeTable *st, size_t sym) {
    if (st->len >= SCOPE_BUF_CAP) {
        memmove(st->buf, st->buf + 1, (SCOPE_BUF_CAP - 1) * sizeof *st->buf);
        st->len = SCOPE_BUF_CAP - 1;
        size_t wk = 0;
        for (size_t j = 0; j < st->depth; j++)
            if (st->frames[j].open_pos > 0) {
                st->frames[wk] = st->frames[j];
                st->frames[wk++].open_pos--;
            } else st->schur_resid_len += st->frames[j].interior_len;
        st->depth = wk;
    }
    st->buf[st->len++] = sym;
}

static size_t scope_portal_intern(ScopeTable *st, size_t nc, size_t let, size_t ret_class,
                                  size_t len_band, size_t export_kind, size_t dom_facet,
                                  bool mutate_obs) {
    size_t max_p = hold_product(hold_places(nc > 1 ? nc : (1 << 1)), CHAR_BIT, "scope portals");
    if (!max_p) max_p = CHAR_BIT;
    bool parent_spec = false;
    for (size_t i = 0; i < st->n_portals; i++) {
        const ScopePortal *p = &st->portals[i];
        if (p->let == let && p->ret_class == ret_class && p->specialized) {
            parent_spec = true;
            if (p->len_band == len_band && p->export_kind == export_kind && p->dom_facet == dom_facet)
                return i;
        }
    }
    size_t coarse_idx = NONE, let_idx = NONE;
    for (size_t i = 0; i < st->n_portals; i++) {
        const ScopePortal *p = &st->portals[i];
        if (p->let == let && p->ret_class == ret_class && p->len_band == NONE &&
            p->export_kind == NONE && p->dom_facet == NONE)
            coarse_idx = i;
        if (p->let == let && let_idx == NONE) let_idx = i;
    }
    if (!parent_spec && coarse_idx != NONE) return coarse_idx;
    if (st->n_portals < max_p) {
        size_t idx = st->n_portals++;
        st->portals = room_for(st->portals, &st->portals_cap, st->n_portals, sizeof *st->portals);
        st->portals[idx] = parent_spec
            ? (ScopePortal){let, ret_class, len_band, export_kind, dom_facet, 0, 0, true}
            : (ScopePortal){let, ret_class, NONE, NONE, NONE, 0, 0, false};
        return idx;
    }
    if (mutate_obs) st->obs_backoffs++;
    if (coarse_idx != NONE) return coarse_idx;
    if (let_idx != NONE) return let_idx;
    return 0;
}

typedef struct { size_t K, target, tot, hit; } ScopeAuditCtx;
static void scope_audit_cb(void *ctx, size_t v, size_t unit, size_t cells) {
    (void)v;
    ScopeAuditCtx *ac = ctx;
    if (unit < ac->K) {
        ac->tot += cells;
        if (unit == ac->target) ac->hit += cells;
    }
}

/* Advance dynamic ScopeTable, emit K + portal_idx on C_l close, promote live RelSlots,
 * and run 1-step-delayed Maximum-Principle & defect audit with self-refining portal splits. */
static bool scope_table_step(Holarchy *h, size_t u, size_t cid, size_t K,
                             size_t *out_sym, size_t *out_portal, bool audit) {
    ScopeTable *st = &h->scope_tab;
    if (out_portal) *out_portal = NONE;
    bool mutate = audit && !h->rollout_probe;
    /* 1-step-delayed Maximum-Principle & memory defect audit from previous portal close. */
    if (st->audit_pending && st->last_portal_idx < st->n_portals && cid < K) {
        st->audit_pending = false;
        if (mutate && h->scope_m.n_ports > 1 && !h->scope_m.laid.card) {
            ScopeAuditCtx ac = {.K = K, .target = cid, .tot = 0, .hit = 0};
            (void)simplex_visit_after(&h->scope_m, K + st->last_portal_idx, false, false, scope_audit_cb, &ac);
            if (ac.tot) {
                size_t def_q16 = ac.hit ? (hold_lg(ac.tot) - hold_lg(ac.hit))
                                        : (hold_lg(ac.tot) + ((size_t)1 << HOLD_FRACTION));
                st->obs_defect_sum_q16 += def_q16;
                ScopePortal *p = &st->portals[st->last_portal_idx];
                p->defect_sum_q16 += def_q16;
                if (!ac.hit || (unsigned __int128)ac.hit * K < (unsigned __int128)ac.tot)
                    st->obs_mp_violations++;
                size_t max_p = hold_product(hold_places(K > 1 ? K : (1 << 1)), CHAR_BIT, "scope portals");
                if (!p->specialized && p->defect_sum_q16 > 0 && p->obs >= CHAR_BIT && st->n_portals < max_p) {
                    p->specialized = true;
                    st->obs_refine_splits++;
                    resonance_record_deposit(h, MILL_L0_SCOPE);
                }
            }
        }
    }
    size_t dr = holarchy_unit_delim(h, u);
    if (dr & 1) {
        size_t let = dr >> 1, parent_id = st->depth ? st->frames[st->depth - 1].scope_id : 0;
        if (!st->next_scope_id) st->next_scope_id = 1;
        st->frames = room_for(st->frames, &st->frames_cap, st->depth + 1, sizeof *st->frames);
        st->frames[st->depth++] = (ScopeFrame){st->next_scope_id++, parent_id, st->len, let, cid, cid, 0, 0};
        scope_buf_push(st, cid), *out_sym = cid;
        return false;
    }
    if (dr) {
        size_t let = (dr >> 1) - 1;
        for (size_t j = st->depth; j-- > 0; ) {
            if (st->frames[j].open_let != let) continue;
            ScopeFrame closed = st->frames[j];
            size_t parent_id = j ? st->frames[j - 1].scope_id : 0;
            size_t retired = 0, exp_kind = closed.export_kind;
            size_t promoted = rel_frame_close_scope(&h->res.frame, closed.scope_id, parent_id, j,
                                                    &retired, &exp_kind);
            if (mutate) st->obs_closes++, st->obs_exports_promoted += promoted, st->obs_slots_retired += retired, st->schur_resid_len += closed.interior_len;
            size_t len_band = closed.interior_len <= (1 << 1) ? 0
                            : closed.interior_len <= CHAR_BIT ? 1 : (1 << 1);
            size_t pidx = scope_portal_intern(st, K, let, cid, len_band, exp_kind, closed.dom_cid, mutate);
            if (mutate && pidx < st->n_portals) st->portals[pidx].obs++;
            st->depth = j, st->len = closed.open_pos;
            if (st->frames_cap > (CHAR_BIT << 1) && (st->depth << 1) < st->frames_cap) {
                size_t keep = st->depth > (CHAR_BIT << 1) ? st->depth : (CHAR_BIT << 1);
                st->frames = resized(st->frames, keep, sizeof *st->frames), st->frames_cap = keep;
            }
            size_t portal_sym = K + pidx;
            scope_buf_push(st, portal_sym);
            st->last_portal_idx = pidx, st->audit_pending = true;
            *out_sym = portal_sym;
            if (out_portal) *out_portal = pidx;
            return true;
        }
    }
    if (st->depth) {
        ScopeFrame *top = &st->frames[st->depth - 1];
        top->interior_len++;
        if (cid < K) top->dom_cid = cid;
    }
    scope_buf_push(st, cid);
    *out_sym = cid;
    return false;
}

static size_t quot_tpow_q16(const Simplex *a, const Simplex *b, size_t a_steps_override) {
    if (!a || !b || !b->steps) return 0;
    size_t s0 = a_steps_override ? a_steps_override : (a->steps ? a->steps : 1), sb = b->steps ? b->steps : 1;
    size_t eps_a = a->n_ports > 1 ? hold_lg(a->n_ports) : ((size_t)1 << HOLD_FRACTION);
    size_t eps_b = b->n_ports > 1 ? hold_lg(b->n_ports) : ((size_t)1 << HOLD_FRACTION);
    size_t ind_a = (size_t)1 << HOLD_FRACTION;
    size_t ind_b = (size_t)(((unsigned __int128)s0 << HOLD_FRACTION) / sb);
    if (!ind_b) ind_b = 1;
    unsigned __int128 za = hold_places(ind_a) + hold_places(eps_b);
    unsigned __int128 zb = hold_places(ind_b) + hold_places(eps_a);
    /* Exact rational T_pow = 4 * sqrt(ind_a/eps_a * ind_b/eps_b) / (sqrt(ind_a/eps_a) + sqrt(ind_b/eps_b))^2
     * = 4 * sqrt(R) / (1 + R)^2 where R = (ind_b * eps_a) / (ind_a * eps_b). */
    (void)za, (void)zb;
    unsigned __int128 num = (unsigned __int128)ind_b * eps_a;
    unsigned __int128 den = (unsigned __int128)ind_a * eps_b;
    if (!num || !den) return 0;
    /* Normalize into Q16 integer R_q = (num << 16) / den, take integer sqrt via Newton. */
    unsigned __int128 rq = (num << HOLD_FRACTION) / den;
    if (!rq) rq = 1;
    unsigned __int128 x = rq << HOLD_FRACTION, res = 0, bit = (unsigned __int128)1 << ((SPAN_PLACES << 1) - (1 << 1));
    while (bit > x) bit >>= (1 << 1);
    while (bit) {
        if (x >= res + bit) x -= res + bit, res = (res >> 1) + bit;
        else res >>= 1;
        bit >>= (1 << 1);
    }
    unsigned __int128 one = (unsigned __int128)1 << HOLD_FRACTION;
    unsigned __int128 sr = res, ssum = one + sr;
    unsigned __int128 tpow = ((((one << (1 << 1)) * sr) << HOLD_FRACTION) / (ssum * ssum));
    return tpow > one ? (size_t)one : (size_t)tpow;
}

static void refresh_quot_stats(Holarchy *h, size_t s1_replay_steps) {
    QuotStats *qs = &h->quot_stats;
    size_t keep_hit = qs->q_l2_ablate_hit;
    memset(qs, 0, sizeof *qs);
    qs->q_l2_ablate_hit = keep_hit;
    if (h->n <= HOLARCHY_PAIR || !h->lv[HOLARCHY_PAIR].quotient_ports) return;
    const Simplex *s1 = &h->lv[1].m, *s2 = &h->lv[HOLARCHY_PAIR].m;
    qs->q_l2_vocab = s2->n_ports;
    qs->q_l2_tokens = s2->steps;
    size_t v1 = s1->n_ports ? s1->n_ports : 1, v2 = s2->n_ports ? s2->n_ports : 1;
    qs->q_l2_comp_ratio_q16 = (size_t)(((unsigned __int128)v1 << HOLD_FRACTION) / v2);
    size_t hapax = 0, dep2 = 0, act_v = 0;
    for (size_t p = 0; p < s2->n_ports; p++) {
        size_t tot = 0, c = simplex_ground_count(s2, p, &tot);
        if (c <= 1) hapax++;
    }
    for (size_t v = 1; v < s2->n_v; v++) {
        if (!field_of(&s2->vx, v, V_N)) continue;
        act_v++;
        if (field_of(&s2->vx, v, V_DEPTH) >= HOLARCHY_PAIR) dep2++;
    }
    /* Compute permille (1000 = 1024 - 24). */
    size_t mil = ((size_t)1 << (CHAR_BIT + (1 << 1))) - (CHAR_BIT + CHAR_BIT + CHAR_BIT);
    if (s2->n_ports) qs->q_l2_hapax_pm = (size_t)(((unsigned __int128)hapax * mil) / s2->n_ports);
    if (act_v) qs->q_l2_depth2_pm = (size_t)(((unsigned __int128)dep2 * mil) / act_v);
    qs->q_l1_l2_tpow_pm = (size_t)(((unsigned __int128)quot_tpow_q16(s1, s2, s1_replay_steps) * mil) >> HOLD_FRACTION);
}

static void lv_quot_prepare(Holarchy *h, size_t k) {
    Level *L = &h->lv[k];
    level_free_uw(L), simplex_free(&L->m), runs_free(&L->runs);
    free(L->unit_node), free(L->unit_gone), free(L->unit_wait), free(L->places), free(L->out), free(L->cut), free(L->begun);
    level_init(L);
    L->runs.flat_root = true, L->m.forgets = true, L->quotient_ports = true;
    L->m.unified = h->lv[0].m.unified, L->m.inflect_bin = h->lv[0].m.inflect_bin;
    L->m.deep_most = h->lv[1].m.deep_most, L->m.crew = h->hold.crew;
    size_t np = h->lv[1].n_places;
    if (np) {
        L->places_cap = room_past(np), L->places = nought(L->places_cap, sizeof *L->places), L->n_places = np;
        simplex_enter(&L->m, np - 1), simplex_enter(&L->m, h->here);
    }
}

static size_t scope_step_m(Holarchy *h, size_t u, size_t cid, size_t nc, size_t dm, bool learn) {
    size_t portal_idx = NONE, ssym = cid;
    if (scope_table_step(h, u, cid, nc, &ssym, &portal_idx, true)) {
        simplex_reset_wave(&h->scope_m);
        size_t st = h->scope_tab.len > dm ? h->scope_tab.len - dm : 0;
        for (size_t q = st; q + 1 < h->scope_tab.len; q++) {
            size_t bs = h->scope_tab.buf[q];
            if (bs < h->scope_m.port_of_len && h->scope_m.port_of[bs] != NONE) (void)simplex_heed(&h->scope_m, bs);
        }
    }
    if (learn) simplex_step(&h->scope_m, ssym);
    else if (ssym < h->scope_m.port_of_len && h->scope_m.port_of[ssym] != NONE) (void)simplex_heed(&h->scope_m, ssym);
    return portal_idx;
}

static void lv3_step_unit(Holarchy *h, size_t u2, bool is_rest, bool learn) {
    if (h->n <= LEND_HDR || !h->lv[LEND_HDR].quotient_ports || h->lv[LEND_HDR].m.laid.card) return;
    Level *L3 = &h->lv[LEND_HDR];
    if (!learn) {
        if (u2 < L3->m.port_of_len && L3->m.port_of[u2] != NONE) (void)simplex_heed(&L3->m, u2);
        return;
    }
    size_t m3 = L3->m.n_ports ? simplex_most(&L3->m) : 0;
    simplex_step(&L3->m, u2);
    if (L3->at && (m3 < L3->held - (L3->held >> 1) || (is_rest && L3->runs.node[L3->at].parent))) {
        size_t prev_u3 = L3->n_units;
        (void)unit_of(h, L3, L3->at);
        if (L3->n_units > prev_u3) resonance_record_deposit(h, MILL_L0_UPPER);
        L3->cuts++, L3->at = 0;
    }
    size_t nxt3 = runs_find(&L3->runs, L3->at, u2);
    L3->at = nxt3 != NONE ? nxt3 : runs_child(&L3->runs, L3->at, u2, NONE);
    L3->held = m3;
}

/* Rebuild the multi-facet CosetAtlas v4, dynamic ScopeTable, and quotient-compound lv[2]/lv[3]. */
size_t holarchy_rebuild_cosets(Holarchy *h, const CosetModalFeed *modal) {
    holarchy_flush_upper(h);
    if (!h || h->n < 1 + 1) return 0;
    size_t sp = space_unit(h), prev_nc = h->cosets.n_cosets, prev_mm = h->cosets.obs.metamer_witnesses;
    CosetConductFeed cf = {.unit_cf = holarchy_unit_cf, .ctx = h};
    size_t nc = coset_build_v4(&h->cosets, &h->hold, h->lv[0].n_units, sp, modal, &cf);
    if (nc > prev_nc || h->cosets.obs.metamer_witnesses > prev_mm) resonance_record_deposit(h, MILL_L0_COSET);
    simplex_free(&h->coset_m), simplex_init(&h->coset_m, NULL);
    simplex_free(&h->scope_m), simplex_init(&h->scope_m, NULL);
    holarchy_scope_free(&h->scope_tab);
    h->scope_tab.last_portal_idx = NONE, h->scope_tab.next_scope_id = 1;
    q_lit_reset(h), h->coset_last = h->coset_prev = NONE, h->coset_escape = false;
    if (nc > 1) {
        size_t dm = hold_places(nc) + HOLARCHY_PAIR;
        h->coset_m.deep_most = h->scope_m.deep_most = dm;
        bool use_q = h->res.enabled, laid2 = false, laid3 = false;
        if (use_q && h->n == HOLARCHY_PAIR && !h->lv[0].m.laid.card) (void)holarchy_grow_level(h);
        Card *card2 = NULL, *card3 = NULL;
        if (h->n > HOLARCHY_PAIR) {
            laid2 = h->lv[HOLARCHY_PAIR].m.laid.card != NULL, card2 = laid2 ? h->lv[HOLARCHY_PAIR].m.laid.parent_card : NULL;
            if (laid2) simplex_lay(&h->lv[HOLARCHY_PAIR].m, NULL);
            if (use_q) lv_quot_prepare(h, HOLARCHY_PAIR);
            else h->lv[HOLARCHY_PAIR].quotient_ports = false;
        }
        if (h->n > LEND_HDR) {
            laid3 = h->lv[LEND_HDR].m.laid.card != NULL, card3 = laid3 ? h->lv[LEND_HDR].m.laid.parent_card : NULL;
            if (laid3) simplex_lay(&h->lv[LEND_HDR].m, NULL);
            if (use_q) lv_quot_prepare(h, LEND_HDR);
            else h->lv[LEND_HDR].quotient_ports = false;
        }
        for (size_t k = LEND_HDR + 1; k < h->n; k++) h->lv[k].quotient_ports = use_q;

        const Hold *t = &h->hold;
        size_t n_pl = t->n_place > t->here ? t->n_place : t->here + 1, raw_tot = 0;
        for (size_t p = 0; p < n_pl; p++) raw_tot += p == t->here ? t->n_seq : t->place[p].n;
        size_t base_cap = (size_t)1 << (HOLD_FRACTION + HOLARCHY_PAIR), max_cap = (size_t)1 << (HOLD_FRACTION + CHAR_BIT);
        size_t step_cap = raw_tot > base_cap ? (raw_tot < max_cap ? raw_tot : max_cap) : base_cap;
        size_t p_stride = raw_tot > step_cap ? (raw_tot + step_cap - 1) / step_cap : 1;
        if (p_stride > n_pl) p_stride = 1;
        size_t steps = 0, raw_replayed = 0;
        bool seed_lv2 = use_q && h->n > HOLARCHY_PAIR && !h->lv[HOLARCHY_PAIR].m.laid.card;
        bool seed_lv3 = seed_lv2 && h->n > LEND_HDR && !h->lv[LEND_HDR].m.laid.card;
        size_t min_pl_len = (t->span >= CHAR_BIT && t->longest >= t->span) ? t->span : 1;
        size_t long_tot = 0;
        for (size_t p = 0; p < n_pl; p++) {
            size_t ln = p == t->here ? t->n_seq : t->place[p].n;
            if (ln >= min_pl_len) long_tot += ln;
        }
        if (long_tot < (raw_tot >> HOLARCHY_PAIR)) min_pl_len = 1;
        for (size_t p = 0; p < n_pl && steps < step_cap; p += p_stride) {
            size_t len = p == t->here ? t->n_seq : t->place[p].n;
            const size_t *seq = p == t->here ? t->seq : t->place[p].seq;
            if (len < min_pl_len) continue;
            simplex_reset_wave(&h->coset_m), simplex_reset_wave(&h->scope_m);
            if (seed_lv2) simplex_reset_wave(&h->lv[HOLARCHY_PAIR].m), h->lv[HOLARCHY_PAIR].at = 0, h->lv[HOLARCHY_PAIR].held = 0;
            if (seed_lv3) simplex_reset_wave(&h->lv[LEND_HDR].m), h->lv[LEND_HDR].at = 0, h->lv[LEND_HDR].held = 0;
            h->scope_tab.len = h->scope_tab.depth = 0, h->scope_tab.audit_pending = false;
            rel_frame_reset_live(&h->res.frame);
            for (size_t i = 0; i < len && steps < step_cap; i++) {
                size_t u = seq[i];
                raw_replayed++;
                if (u == sp) continue;
                size_t cid = coset_of(&h->cosets, u);
                if (cid == NONE) continue;
                simplex_step(&h->coset_m, cid), steps++;
                rel_frame_seed_unit(h, u, cid, true);
                size_t portal_idx = h->delim_role ? scope_step_m(h, u, cid, nc, dm, true) : NONE;
                if (seed_lv2) {
                    size_t qsym = holarchy_quot_sym_intern(h, u, portal_idx);
                    if (qsym != NONE) {
                        Level *L2 = &h->lv[HOLARCHY_PAIR];
                        size_t most = L2->m.n_ports ? simplex_most(&L2->m) : 0;
                        bool is_r = (coset_cf_of(&h->cosets, u) & CF_CUT_REST) != 0;
                        simplex_step(&L2->m, qsym);
                        if (L2->at && (is_r || most < L2->held - (L2->held >> 1))) {
                            size_t prev_u2 = L2->n_units, u2 = unit_of(h, L2, L2->at);
                            if (L2->n_units > prev_u2) resonance_record_deposit(h, MILL_L0_UPPER);
                            L2->cuts++, L2->at = 0;
                            if (seed_lv3) lv3_step_unit(h, u2, is_r, true);
                        }
                        size_t nxt = runs_find(&L2->runs, L2->at, qsym);
                        L2->at = nxt != NONE ? nxt : runs_child(&L2->runs, L2->at, qsym, NONE), L2->held = most;
                    }
                }
            }
        }
        simplex_reset_wave(&h->coset_m), simplex_reset_wave(&h->scope_m);
        if (seed_lv2) simplex_reset_wave(&h->lv[HOLARCHY_PAIR].m), h->lv[HOLARCHY_PAIR].at = 0, h->lv[HOLARCHY_PAIR].held = 0;
        if (seed_lv3) simplex_reset_wave(&h->lv[LEND_HDR].m), h->lv[LEND_HDR].at = 0, h->lv[LEND_HDR].held = 0;
        h->scope_tab.len = h->scope_tab.depth = 0, h->scope_tab.audit_pending = false, h->q_ctx_len = 0;
        if (laid2 && card2) simplex_lay(&h->lv[HOLARCHY_PAIR].m, card2);
        if (laid3 && card3) simplex_lay(&h->lv[LEND_HDR].m, card3);
        rel_frame_reset_live(&h->res.frame);
        h->coset_escape = true;
        refresh_quot_stats(h, raw_replayed);
    }
    return nc;
}

/* Advance the quotient coset Simplex, live ScopeTable, and lv[2]/lv[3] quotient stream. */
static void coset_step_unit(Holarchy *h, size_t u) {
    if (h->cosets.n_cosets <= 1 || h->coset_m.n_ports <= 1) return;
    size_t sp = space_unit(h);
    if (u == sp) return;
    size_t lctx[HOLARCHY_PAIR], nl = 0, seq_len = 0;
    const size_t *seq = (h->res.enabled && h->res.ep_len) ? (seq_len = h->res.ep_len, h->res.ep_units)
                                                           : heard_at(&h->hold, h->here, &seq_len);
    for (size_t i = seq_len; i > 0 && nl < HOLARCHY_PAIR; i--) {
        size_t pu = seq[i - 1];
        if (pu != sp && pu != u) lctx[nl++] = pu;
    }
    if (nl == HOLARCHY_PAIR) { size_t tmp = lctx[0]; lctx[0] = lctx[1], lctx[1] = tmp; }
    size_t cid = coset_assign_phase_online(&h->cosets, u, lctx, nl, NULL, 0, NULL, 0);
    if (cid != NONE && cid < h->coset_m.port_of_len && h->coset_m.port_of[cid] != NONE) {
        (void)simplex_heed(&h->coset_m, cid);
        h->coset_prev = h->coset_last, h->coset_last = cid;
        size_t dm = h->scope_m.deep_most ? h->scope_m.deep_most : CHAR_BIT;
        size_t portal_idx = (h->scope_m.n_ports > 1 && !h->scope_m.laid.card)
                          ? scope_step_m(h, u, cid, h->cosets.n_cosets, dm, false) : NONE;
        if (h->n > HOLARCHY_PAIR && h->lv[HOLARCHY_PAIR].quotient_ports && !h->lv[HOLARCHY_PAIR].m.laid.card) {
            Level *L2 = &h->lv[HOLARCHY_PAIR];
            size_t qsym = holarchy_quot_sym(h, u, portal_idx);
            if (qsym != NONE) {
                q_ctx_push(h, qsym);
                size_t most = L2->m.n_ports ? simplex_most(&L2->m) : 0;
                bool is_r = (coset_cf_of(&h->cosets, u) & CF_CUT_REST) != 0, learn = !h->asking && !h->rollout_probe;
                if (qsym < L2->m.port_of_len && L2->m.port_of[qsym] != NONE) (void)simplex_heed(&L2->m, qsym);
                if (L2->at && (is_r || most < L2->held - (L2->held >> 1))) {
                    size_t u2 = learn ? unit_of(h, L2, L2->at) : L2->runs.node[L2->at].n;
                    if (learn) L2->cuts++;
                    L2->at = 0;
                    if (u2 != NONE && u2 < L2->n_units) lv3_step_unit(h, u2, is_r, learn);
                }
                size_t nxt = runs_find(&L2->runs, L2->at, qsym);
                L2->at = nxt != NONE ? nxt : (learn ? runs_child(&L2->runs, L2->at, qsym, NONE) : 0);
                L2->held = most;
            }
        }
    }
}

/* Dynamic Holarchy depth growth (Stage 21.B): birth Level k+1 when top level exhibits
 * recurring multi-unit phrase structure with positive MDL surplus inside the vertex budget. */
bool holarchy_grow_level(Holarchy *h) {
    holarchy_flush_upper(h);
    if (!h || !h->n) return false;
    Card *card = h->lv[0].m.laid.card;
    size_t idx = h->n;
    h->lv = room_for(h->lv, &h->cap, idx + 1, sizeof *h->lv);
    Level *L = &h->lv[idx];
    level_init(L);
    L->runs.flat_root = true;
    L->quotient_ports = (idx >= HOLARCHY_PAIR && h->cosets.n_cosets > 1 && h->res.enabled);
    L->m.forgets = true;
    L->m.unified = h->lv[0].m.unified;
    L->m.inflect_bin = h->lv[0].m.inflect_bin;
    L->m.deep_most = h->n > HOLARCHY_PAIR ? h->lv[1].m.deep_most : h->lv[0].m.deep_most;
    L->m.crew = h->hold.crew;
    simplex_write_on(&L->m, h->lv[0].m.writes.card);
    if (idx >= 1 + 1 && !h->lv[idx - 1].runs.flat_root) {
        h->lv[idx - 1].runs.flat_root = true;
        runs_rebuild_root(&h->lv[idx - 1].runs);
    }
    size_t np = h->lv[idx - 1].n_places;
    if (np) {
        L->places_cap = room_past(np);
        L->places = nought(L->places_cap, sizeof *L->places);
        L->n_places = np;
        simplex_enter(&L->m, np - 1);
        simplex_enter(&L->m, h->here);
    }
    h->n++;
    if (card) simplex_lay(&h->lv[idx].m, card);
    return true;
}

static bool transfer_price_of(const Simplex *s, size_t *gain_q16, size_t *fee_q16, size_t *edges_out, size_t *active_p_out) {
    if (gain_q16) *gain_q16 = 0;
    if (fee_q16) *fee_q16 = 0;
    if (edges_out) *edges_out = 0;
    if (active_p_out) *active_p_out = 0;
    if (!s || s->n_ports <= 1) return false;
    size_t P = s->n_ports, N = 0, active_P = 0, *gc = nought(P, sizeof *gc);
    unsigned __int128 cond_h = 0, marg_h = 0, sum_g = 0;
    if (s->laid.card) {
        if (!simplex_laid_transfer(s, gc, &N, &cond_h, edges_out)) { free(gc); return false; }
        for (size_t q = 0; q < P; q++) if (gc[q] > 1) active_P++;
        for (size_t q = 0; q < P; q++) if (gc[q] > 1) sum_g += (unsigned __int128)gc[q] * hold_lg(gc[q]);
    } else {
        if (edges_out) *edges_out = s->n_edges;
        size_t *gc_tr = nought(P, sizeof *gc_tr), N_tr = 0;
        for (size_t p = 0; p < P; p++) {
            size_t v = s->port_v[p];
            if (v >= s->n_v) continue;
            size_t off = field_of(&s->vx, v, V_EDGES), el = field_of(&s->vx, v, V_EDGE_LEN);
            if (!field_of(&s->vx, v, V_N) || !el) continue;
            for (size_t i = 0; i < el; i++) {
                size_t ep = field_of(&s->ex.r, off + i, E_PORT), ec = field_of(&s->ex.r, off + i, E_COUNT);
                if (ec && ep < P) gc[ep] += ec, gc_tr[ep] += (ec >> 1);
            }
        }
        /* Per TransferPrice.lean & L46 AdaptiveCarrierClosure: recurring ports (gc[q] >= 2) + prospective out-of-fold split. */
        for (size_t q = 0; q < P; q++) if (gc[q] > 1) active_P++, sum_g += (unsigned __int128)gc[q] * hold_lg(gc[q]), N_tr += gc_tr[q];
        unsigned __int128 val_marg = 0, val_cond = 0;
        if (active_P > 1) {
            size_t lg_nt = hold_lg(N_tr + active_P);
            for (size_t p = 0; p < P; p++) {
                size_t v = s->port_v[p];
                if (v >= s->n_v) continue;
                size_t off = field_of(&s->vx, v, V_EDGES), el = field_of(&s->vx, v, V_EDGE_LEN), row_n = 0, row_tr = 0;
                if (!field_of(&s->vx, v, V_N) || !el) continue;
                unsigned __int128 sum_c = 0;
                for (size_t i = 0; i < el; i++) {
                    size_t ep = field_of(&s->ex.r, off + i, E_PORT), ec = field_of(&s->ex.r, off + i, E_COUNT);
                    if (!ec || ep >= P || gc[ep] < HOLARCHY_PAIR) continue;
                    row_n += ec, row_tr += (ec >> 1), sum_c += (unsigned __int128)ec * hold_lg(ec);
                }
                if (row_n) {
                    unsigned __int128 rl = (unsigned __int128)row_n * hold_lg(row_n);
                    if (rl > sum_c) cond_h += rl - sum_c;
                    N += row_n;
                    size_t lg_rt = hold_lg(row_tr + active_P);
                    for (size_t i = 0; i < el; i++) {
                        size_t ep = field_of(&s->ex.r, off + i, E_PORT), ec = field_of(&s->ex.r, off + i, E_COUNT);
                        if (!ec || ep >= P || gc[ep] < HOLARCHY_PAIR) continue;
                        size_t et = ec >> 1, ev = ec - et;
                        size_t l_c = hold_lg(et + 1), l_m = hold_lg(gc_tr[ep] + 1);
                        if (lg_rt > l_c) val_cond += (unsigned __int128)ev * (lg_rt - l_c);
                        if (lg_nt > l_m) val_marg += (unsigned __int128)ev * (lg_nt - l_m);
                    }
                }
            }
        }
        free(gc_tr);
        if (active_P > 1 && N) {
            unsigned __int128 nl = (unsigned __int128)N * hold_lg(N);
            if (nl > sum_g) marg_h = nl - sum_g;
            unsigned __int128 in_gain = marg_h > cond_h ? marg_h - cond_h : 0;
            unsigned __int128 oof_gain = val_marg > val_cond ? ((val_marg - val_cond) << 1) : 0;
            unsigned __int128 gain = oof_gain < in_gain ? oof_gain : in_gain;
            unsigned __int128 fee = (unsigned __int128)active_P * hold_lg(active_P + 1);
            free(gc);
            if (active_p_out) *active_p_out = active_P;
            if (gain_q16) *gain_q16 = gain > SIZE_MAX ? SIZE_MAX : (size_t)gain;
            if (fee_q16) *fee_q16 = fee > SIZE_MAX ? SIZE_MAX : (size_t)fee;
            return gain > fee;
        }
    }
    free(gc);
    if (active_p_out) *active_p_out = active_P;
    if (active_P <= 1) return false;
    if (N) { unsigned __int128 nl = (unsigned __int128)N * hold_lg(N); if (nl > sum_g) marg_h = nl - sum_g; }
    unsigned __int128 gain = marg_h > cond_h ? marg_h - cond_h : 0, fee = (unsigned __int128)active_P * hold_lg(active_P + 1);
    if (gain_q16) *gain_q16 = gain > SIZE_MAX ? SIZE_MAX : (size_t)gain;
    if (fee_q16) *fee_q16 = fee > SIZE_MAX ? SIZE_MAX : (size_t)fee;
    return gain > fee;
}
bool holarchy_maybe_grow(Holarchy *h, size_t budget) {
    holarchy_flush_upper(h);
    if (!h || h->n < HOLARCHY_PAIR) return false;
    const Level *T = &h->lv[h->n - 1];
    size_t P = T->m.n_ports, V = T->m.n_v, depth = T->m.laid.card ? T->m.laid.deepest : T->m.max_depth;
    size_t tot_v = 0, edges = 0, active_P = 0;
    if (P <= HOLARCHY_PAIR || depth < MIN_GROW_DEPTH) return false;
    for (size_t k = 0; k < h->n; k++) tot_v += h->lv[k].m.n_v;
    size_t heard_t = T->m.steps > T->most ? T->m.steps : T->most;
    if ((budget && tot_v >= (budget << 1)) || h->n >= hold_places(heard_t + 1) || h->n >= ((size_t)1 << HOLARCHY_PAIR)) return false;
    bool earned = transfer_price_of(&T->m, NULL, NULL, &edges, &active_P);
    if (!earned || active_P <= 1 || heard_t <= active_P || V <= P + active_P + active_P || edges <= active_P + active_P) return false;
    return holarchy_grow_level(h);
}

/* Whether the knower of level 1's units knows unit u: not the binder's space, and none whose first letter is not the binder's to
 * bind (a raster's pixels are the rings': with them the units' steps tilted her drawings, the outside judge naming 103 of 160 as
 * asked for 110). */
static bool above_knows(const Holarchy *h, size_t u, size_t space) {
    const Level *L = &h->lv[0];
    if (u == NONE || u == space || u >= L->n_units || !L->unit_node[u]) return false;
    size_t x = L->unit_node[u];
    while (L->runs.node[x].parent) x = L->runs.node[x].parent;
    size_t first = L->runs.node[x].sym;
    return first < h->n_cut0 && h->cut0[first] != CUT_FREE;
}

/* Level 0's cut taken from the binder's as a moment of the bottom begins: the separators its last two cuts agreed on, read in the
 * moments before (a cut read once at a doubling of 16 MB of the rung's world took the vowels as separators; the next let them go). */
static void cut_taken(Holarchy *h) {
    const struct Registers *r = h->binder;
    if (!r || r->reads == h->cut0_of) return;
    size_t prev_n = h->n_cut0;
    h->cut0_of = r->reads, h->n_cut0 = r->any_agreed ? r->kinds : 0;
    h->cut0 = room_for(h->cut0, &h->cut0_cap, h->n_cut0 + 1, sizeof *h->cut0);
    bool cut_changed = h->n_cut0 != prev_n;
    for (size_t b = 0; b < h->n_cut0; b++) {
        size_t nv = b - r->others < r->n_others ? CUT_FREE : r->agreed[b] ? CUT_SEP : CUT_WORD;
        if (b >= prev_n || h->cut0[b] != nv) cut_changed = true;
        h->cut0[b] = nv;
    }
    if (h->bulk_stream && cut_changed && h->n_cut0 > 0 && !h->hold.n_cls)
        hold_clear_precut(&h->hold);
    if (skip_bulk_lend(h))
        for (size_t p = 0; p < h->n_places; p++)
            if (p != h->here && h->places[p].lending)
                lendings_free(h->places[p].lending, h->places[p].n_lending), h->places[p] = (Lendings){0};
}

/* Whether a place's run ends before `sym`: at the bottom, once the binder has read a cut, before and after each separator, so
 * level 1 hears words and the marks between them; else where its certainty halved (the most the wave gives one port below half
 * of what the last wave held). */
static bool turned(const Holarchy *h, size_t sym) { return h->turn_period && sym - h->turn_first < h->turn_kinds; } /* of the band */

static inline bool reg_lane_is_binary(const Registers *r, size_t place) {
    return r && r->ext_lane_binary && place < r->ext_lane_binary_n && r->ext_lane_binary[place];
}

static bool run_ends(const Holarchy *h, size_t k, const Level *L, size_t pl, const Run *r, size_t sym, size_t most) {
    if (!r->at) return false;
    size_t last = L->runs.node[r->at].sym;
    if (!k && (turned(h, sym) || turned(h, last))) /* the turned band: a unit at each carry of the first ring, and where the band
                                                     * begins or ends, known from the place alone */
        return turned(h, sym) != turned(h, last) || r->turned % h->turn_period == 0 || (h->masked && h->many && r->held < r->prev - (r->prev >> 1));
        /* masked too: and inside a ring's turn where the certainty halved a symbol before, known as the moment begins */
    if (!k && !reg_lane_is_binary(h->binder, pl) && sym < h->n_cut0 && last < h->n_cut0 && h->cut0[sym] && h->cut0[last])
        return h->cut0[sym] == CUT_SEP || h->cut0[last] == CUT_SEP;
    if (!k && h->masked && h->many) return r->held < r->prev - (r->prev >> 1); /* masked: the certainty halved a symbol before */
    if (k == 1 && h->n_cut0) {
        size_t sp = space_unit(h);
        if (sp != NONE && sym == sp) return false; /* never split a word from its trailing space before L2 */
        if (most < L->m.wave / SPAN_PLACES) return true; /* high-surprise (>=6b) word boundary: emit reusable L1 phrase */
    }
    return most < r->held - (r->held >> 1);
}

static void collect_top(Level *t) {
    t->out = room_for(t->out, &t->out_cap, t->n_begun, sizeof *t->out);
    simplex_moment_end(&t->m, t->out);
}

static void finish_top_if_begun(Holarchy *h) {
    Level *T = &h->lv[h->n - 1];
    if (!T->n_begun) return;
    size_t m = T->n_begun;
    collect_top(T);
    T->n_begun = 0;
    for (size_t i = 0; i < m; i++) {
        Run *r = &T->places[T->begun[i]];
        r->prev = r->held, r->held = T->out[i].most;
        if (++r->heard > T->most) T->most = r->heard;
    }
}

static void level_moment(Holarchy *h, size_t k, size_t n, const size_t *place, const size_t *sym);

static void upper_wave_push(Holarchy *h, size_t k, size_t n, const size_t *place, const size_t *sym) {
    Level *L = &h->lv[k];
    if (!n) return;
    size_t hi = place[n - 1] + 1;
    if (hi > L->uw_depth_cap) {
        size_t old = L->uw_depth_cap, ncap = room_past(hi);
        L->uw_depth = resized(L->uw_depth, ncap, sizeof *L->uw_depth);
        memset(L->uw_depth + old, 0, (ncap - old) * sizeof *L->uw_depth);
        L->uw_depth_cap = ncap;
    }
    for (size_t i = 0; i < n; i++) {
        size_t pl = place[i], d = L->uw_depth[pl]++;
        if (d >= L->uw_cap) {
            size_t ncap = L->uw_cap ? L->uw_cap << 1 : ((size_t)1 << (HOLARCHY_PAIR << 1));
            while (ncap <= d) ncap <<= 1;
            UpperWave *nw = nought(ncap, sizeof *nw);
            for (size_t q = 0; q < L->uw_count; q++) nw[q] = L->uw[(L->uw_head + q) & (L->uw_cap - 1)];
            free(L->uw);
            L->uw = nw, L->uw_head = 0, L->uw_cap = ncap;
        }
        if (d + 1 > L->uw_count) L->uw_count = d + 1;
        UpperWave *w = &L->uw[(L->uw_head + d) & (L->uw_cap - 1)];
        if (w->len + 1 > w->cap) {
            size_t ncap = room_past(w->len + 1);
            w->place = resized(w->place, ncap, sizeof *w->place);
            w->sym = resized(w->sym, ncap, sizeof *w->sym);
            w->cap = ncap;
        }
        w->place[w->len] = pl, w->sym[w->len++] = sym[i];
    }
}

static void upper_wave_pop(Holarchy *h, size_t k) {
    Level *L = &h->lv[k];
    if (!L->uw_count) return;
    UpperWave *w = &L->uw[L->uw_head];
    size_t len = w->len;
    L->uw_head = (L->uw_head + 1) & (L->uw_cap - 1), L->uw_count--, w->len = 0;
    if (!len) return;
    size_t hi = 0;
    for (size_t i = 0; i < len; i++) if (w->place[i] > hi) hi = w->place[i];
    if (hi + 1 > L->uw_slot_cap) L->uw_slot_cap = room_past(hi + 1), L->uw_slot = resized(L->uw_slot, L->uw_slot_cap, sizeof *L->uw_slot);
    size_t n_words = (hi / SPAN_PLACES) + 1;
    if (n_words > L->uw_bits_cap) {
        size_t old = L->uw_bits_cap, ncap = room_past(n_words);
        L->uw_bits = resized(L->uw_bits, ncap, sizeof *L->uw_bits);
        memset(L->uw_bits + old, 0, (ncap - old) * sizeof *L->uw_bits);
        L->uw_bits_cap = ncap;
    }
    if (len > L->uw_buf_cap) {
        L->uw_buf_cap = room_past(len);
        L->uw_pl = resized(L->uw_pl, L->uw_buf_cap, sizeof *L->uw_pl);
        L->uw_sy = resized(L->uw_sy, L->uw_buf_cap, sizeof *L->uw_sy);
    }
    for (size_t i = 0; i < len; i++) {
        size_t pl = w->place[i];
        L->uw_depth[pl]--;
        L->uw_slot[pl] = w->sym[i];
        L->uw_bits[pl / SPAN_PLACES] |= (span)1 << (pl % SPAN_PLACES);
    }
    size_t out_n = 0;
    for (size_t bw = 0; bw < n_words; bw++) {
        span bits = L->uw_bits[bw];
        if (!bits) continue;
        L->uw_bits[bw] = 0;
        size_t base = bw * SPAN_PLACES;
        while (bits) {
            size_t tz = (size_t)__builtin_ctzll((unsigned long long)bits);
            bits &= bits - 1;
            size_t pl = base + tz;
            L->uw_pl[out_n] = pl, L->uw_sy[out_n++] = L->uw_slot[pl];
        }
    }
    level_moment(h, k, out_n, L->uw_pl, L->uw_sy);
}

static void l1_hold_and_lend(Holarchy *h, Crew *crew, Moment *mo, size_t n, const size_t *place, const size_t *sym, bool asked) {
    if (!asked && n > 1) {
        hold_hear_places(&h->hold, n, place, sym);
        for (size_t i = 0; i < n; i++) if (place[i] == h->here) { h->last_unit = sym[i]; break; }
    } else {
        for (size_t i = 0; i < n; i++) {
            hold_enter(&h->hold, place[i]), (asked ? hold_heed : hold_hear)(&h->hold, sym[i]);
            if (place[i] == h->here) h->last_unit = sym[i];
        }
    }
    for (size_t i = 0; i < n && h->n_wrote; i++) {
        if (place[i] != h->here) continue;
        Lendings *P = &h->places[h->here];
        size_t len, since;
        const size_t *seq = heard_at(&h->hold, h->here, &len);
        since = P->prompt_at < len ? P->prompt_at : len;
        for (size_t j = 0; j < P->n_lending; j++) {
            Lending *g = &P->lending[j];
            lending_clear(g);
            for (size_t q = len - 1 > g->span && len - 1 - g->span > since ? len - 1 - g->span : since; q + 1 < len; q++)
                lay(h, &h->scratch[0], g, seq[q], true);
        }
        h->n_wrote = h->wrote_from = 0;
    }
    if (skip_bulk_lend(h)) {
        for (size_t i = 0; i < n; i++)
            if (place[i] == h->here) {
                size_t len = 0;
                const size_t *seq = heard_at(&h->hold, h->here, &len);
                lend_heard(h, &h->scratch[0], &h->places[h->here], seq, len);
                break;
            }
    } else crew_run(crew, n, heard_part, mo);
}

static void level_moment(Holarchy *h, size_t k, size_t n, const size_t *place, const size_t *sym) {
    Level *L = &h->lv[k];
    Crew *crew = h->hold.crew;
    Moment mo = {.h = h, .place = place, .sym = sym, .L = L};
    bool asked = h->asking && n == 1 && place[0] == h->here;
    bool top = k && k + 1 == h->n;
    bool l1_overlap = k == 1 && !asked && n > 1 && !top && L->m.laid.card != NULL;
    if (!k) cut_taken(h);
    if (k == 1 && !l1_overlap) l1_hold_and_lend(h, crew, &mo, n, place, sym, asked);
    if (!k && h->n > 1 && !(asked && h->turn_read && *h->turn_read)) { /* what each place lends, worked on every core and lent in the places' order */
        if (skip_bulk_lend(h)) {
            for (size_t i = 0; i < n; i++)
                if (place[i] == h->here) {
                    h->scratch[0].n_out = 0;
                    lend_down(h, &h->scratch[0], &h->places[h->here], i);
                    for (size_t at = 0, *r; at < h->scratch[0].n_out; at += (r[1 + 1] << 1) + (1 + 1) + 1) {
                        r = h->scratch[0].out + at;
                        simplex_enter(&L->m, place[r[0]]);
                        simplex_lend(&L->m, r[1], r + (1 + 1) + 1, r + (1 + 1) + 1 + r[1 + 1], r[1 + 1]);
                    }
                    simplex_enter(&L->m, h->here);
                    break;
                }
        } else {
            for (size_t c = 0; c < h->n_scratch; c++) h->scratch[c].n_out = 0;
            crew_run(crew, n, down_part, &mo);
            for (size_t c = 0; c < h->n_scratch; c++)
                for (size_t at = 0, *r; at < h->scratch[c].n_out; at += (r[1 + 1] << 1) + LEND_HDR) {
                    r = h->scratch[c].out + at;
                    simplex_enter(&L->m, place[r[0]]);
                    simplex_lend(&L->m, r[1], r + LEND_HDR, r + LEND_HDR + r[1 + 1], r[1 + 1]);
                }
            simplex_enter(&L->m, h->here);
        }
    }
    bool hers = !k && n == 1 && place[0] == h->here; /* her own place alone: the knowers tell its wave and hear its symbol */
    if (hers) knowers_tell(h, false, false);
    else if (!k) knowers_tell_places(h, n, place);
    if (k && !asked)
        for (size_t span = L->stretched ? L->stretched << 1 << 1 : 1 << 1 << 1; span << 1 <= L->most + 1 && (!h->stretch_most || span <= h->stretch_most); span <<= 1 << 1)
            simplex_stretch(&L->m, span), L->stretched = span; /* above the bottom, stretches of 4, 16, 64, ... while a place has
                                                                * heard two */
    L->out = room_for(L->out, &L->out_cap, n, sizeof *L->out);
    L->cut = room_for(L->cut, &L->cut_cap, n * LEND_HDR, sizeof *L->cut);
    Hearers e = {h, n, place, sym};
    if (k == 1 && h->above_share && n == 1 && place[0] == h->here) h->above_share(h->above_share_of, &L->m); /* lent at her place */
    if (!k && h->below_share && hers && !L->m.laid.card) h->below_share(h->below_share_of, &L->m, L->places[h->here].at);
    bool apart = !asked && !k && n > 1;
    if (!k) {
        if (h->cut0_safe_of != h->cut0_of || h->cut0_safe_tp != h->turn_period) {
            bool ok = !h->heard0_hi && h->n_cut0 > 0;
            for (size_t b = 0; ok && b < ((size_t)1 << CHAR_BIT); b++)
                if (h->heard0_bits[b / SPAN_PLACES] & ((span)1 << (b % SPAN_PLACES)))
                    ok = b < h->n_cut0 && (h->cut0[b] || turned(h, b));
            h->cut0_safe = ok, h->cut0_safe_of = h->cut0_of, h->cut0_safe_tp = h->turn_period;
        }
        bool cur_safe = h->cut0_safe;
        for (size_t i = 0; i < n; i++) {
            size_t s = sym[i];
            if (s < ((size_t)1 << CHAR_BIT)) h->heard0_bits[s / SPAN_PLACES] |= (span)1 << (s % SPAN_PLACES);
            else h->heard0_hi = true;
            if (cur_safe && !(s < h->n_cut0 && (h->cut0[s] || turned(h, s)))) cur_safe = false, h->cut0_safe = false;
        }
        if (apart && !h->masked && (!cur_safe || (h->binder && h->binder->ext_lane_binary))) {
            for (size_t i = 0; i < n && apart; i++) {
                const Run *r = &L->places[place[i]];
                size_t last = r->at ? L->runs.node[r->at].sym : NONE;
                bool bin_l = reg_lane_is_binary(h->binder, place[i]);
                apart = !r->at || (!bin_l && sym[i] < h->n_cut0 && last < h->n_cut0 && h->cut0[sym[i]] && h->cut0[last]) || turned(h, sym[i]) || turned(h, last);
            }
        }
    }
    if (!k && n > 1) h->moments_many++, h->moments_apart += apart;
    if (top && L->n_begun) finish_top_if_begun(h);
    if (top && !asked && n > 1) { /* the top's moment begun, and ended once the bottom's own work is done: its
                                   * runs and lendings need nothing of it */
        L->begun = room_for(L->begun, &L->begun_cap, n << 1, sizeof *L->begun), L->n_begun = n;
        memcpy(L->begun, place, n * sizeof *place), memcpy(L->begun + n, sym, n * sizeof *sym);
        simplex_moment_begin(&L->m, n, L->begun, L->begun + n);
        return;
    }
    /* In the instance the steps own their equations and the binder
     * reads the existing spellings (parent, children and symbol).
     * Closing a unit writes only its number and the counts. Let the
     * upper level hear those units while the ordered readers finish.
     * Join before any new spelling could move the tree's storage. */
    bool deferred = apart && h->read_structure && h->n >= HOLARCHY_PAIR;
    DeferredHear dh = {0};
    Aside *beside = !k && !hers && !deferred ? aside_begin(crew, knowers_hear_places, &e) : NULL;
    if (asked) {
        size_t said = simplex_heed(&L->m, sym[0]);
        L->out[0] = (Heard){said, L->m.heard_flow, L->m.most_flow};
    } else if (apart) simplex_moment_begin(&L->m, n, place, sym);
    else if (l1_overlap) {
        simplex_moment_begin(&L->m, n, place, sym);
        l1_hold_and_lend(h, crew, &mo, n, place, sym, false);
        simplex_moment_end(&L->m, L->out);
    } else simplex_moment(&L->m, n, place, sym, L->out);
    if (deferred) deferred_hear_begin(&dh, h, n, place, sym);
    else aside_end(beside);
    size_t nc = 0, *cut_pl = L->cut + n, *unit = L->cut + (n << 1);
    bool counting = !k && !asked && !top; /* the units' counts and the lendings, on every core */
    mo.fused = counting && apart && !hers && skip_bulk_lend(h) && crew_size(crew) <= SPAN_PLACES;
    if (counting) counted_room(h), crew_run(crew, n, ends_counts_part, &mo);
    else if (!top) crew_run(crew, n, ends_part, &mo);
    for (size_t i = 0; i < n && !top; i++) {
        if (L->cut[i] != 1) continue;
        size_t pl = place[i];
        Run *r = &L->places[pl];
        if (k && !asked && L->m.unified && L->runs.node[r->at].n == NONE) {
            L->runs.node[r->at].n = UNIT_SEEN_ONCE, r->at = 0;
            continue;
        }
        h->units += counting;
        size_t had = L->n_units;
        cut_pl[nc] = pl, unit[nc++] = unit_of(h, L, r->at), L->cuts++;
        if (hers && !k) {
            coset_step_unit(h, unit[nc - 1]);
            if (h->res.enabled) resonance_observe_unit(h, unit[nc - 1], false);
            if (h->on_unit && above_knows(h, unit[nc - 1], space_unit(h)))
                h->on_unit(h->on_unit_ctx, unit[nc - 1], !asked);
        }
        r->at = 0;
        h->asked_names += asked && L->n_units > had;
        if (mo.fused) {
            size_t f0 = runs_find(&L->runs, 0, sym[i]);
            if (f0 != NONE) r->at = f0, L->cut[i] = 0;
            else L->cut[i] = HOLARCHY_PAIR;
            r->turned = turned(h, sym[i]) ? r->turned + 1 : 0;
            if (++r->heard > L->most) L->most = r->heard;
            if (pl == h->here) lendings_on(&h->places[pl], sym[i]);
        } else if (!k && !counting && (!skip_bulk_lend(h) || pl == h->here)) lendings_on(&h->places[pl], NONE);
    }
    bool l0_ended = false;
    if (nc && k + 1 < h->n) {
        if (h->lv[k + 1].quotient_ports) {
            /* Quotient-compound lv[2] is driven via coset_step_unit (single-place) and seeded from Hold. */
        } else if (h->bulk_stream && skip_bulk_lend(h) && !asked) {
            upper_wave_push(h, k + 1, nc, cut_pl, unit);
            if (!h->uw_flushing) {
                Level *U = &h->lv[k + 1];
                size_t np = h->lv[0].n_places;
                size_t thr = k ? (np >> 1) : (np - (np >> HOLARCHY_PAIR));
                if (!thr) thr = 1;
                if (apart && !l0_ended && U->uw_count && (U->uw[U->uw_head].len >= thr || U->uw_count >= ((size_t)1 << CHAR_BIT))) {
                    simplex_moment_end(&L->m, L->out);
                    l0_ended = true;
                }
                while (U->uw_count && (U->uw[U->uw_head].len >= thr || U->uw_count >= ((size_t)1 << CHAR_BIT)))
                    upper_wave_pop(h, k + 1);
            }
        } else {
            level_moment(h, k + 1, nc, cut_pl, unit);
        }
    }
    if (!top && !mo.fused) crew_run(crew, n, !k ? runs_on_part : runs_part, &mo);
    Level *T = &h->lv[h->n - 1];
    if (deferred) {
        if (!l0_ended) {
            if (T->n_begun) {
                T->out = room_for(T->out, &T->out_cap, T->n_begun, sizeof *T->out);
                simplex_moment_pair_end(&L->m, L->out, &T->m, T->out);
            } else simplex_moment_end(&L->m, L->out);
            l0_ended = true;
        } else if (T->n_begun) collect_top(T);
        deferred_hear_end(&dh);
    }
    if (mo.fused) {
        size_t nc_lim = crew_size(crew);
        if (nc_lim > SPAN_PLACES) nc_lim = SPAN_PLACES;
        for (size_t c = 0; c < nc_lim; c++) if (mo.core_most[c] > L->most) L->most = mo.core_most[c];
        for (size_t i = 0; i < n; i++)
            if (L->cut[i] == HOLARCHY_PAIR) {
                Run *r = &L->places[place[i]];
                r->at = runs_child(&L->runs, r->at, sym[i], NONE);
            }
    } else {
        size_t sp1 = (k == 1 && h->n_cut0) ? space_unit(h) : NONE;
        for (size_t i = 0; i < n; i++) {
            Run *r = &L->places[place[i]];
            if (!top) r->at = L->cut[i] != NONE ? L->cut[i] : runs_child(&L->runs, r->at, sym[i], NONE);
            if (!k && hers && h->res.enabled) resonance_observe_sym(h, sym[i]);
            if (!k) r->turned = turned(h, sym[i]) ? r->turned + 1 : 0;
            if (!apart && !(sp1 != NONE && sym[i] == sp1)) r->prev = r->held, r->held = L->out[i].most;
            if (!asked && ++r->heard > L->most) L->most = r->heard;
        }
    }
    if (!k && top) crew_run(crew, n, on_part, &mo);
    if (apart) { /* what each place heard, the card's moment ended */
        if (!l0_ended) simplex_moment_end(&L->m, L->out);
        if (crew_size(crew) > 1 && n >= ((size_t)1 << (CHAR_BIT + HOLARCHY_PAIR + HOLARCHY_PAIR)))
            crew_run(crew, n, held_part, &mo);
        else
            for (size_t i = 0; i < n; i++) L->places[place[i]].prev = L->places[place[i]].held, L->places[place[i]].held = L->out[i].most;
    }
    if (!k && T->n_begun) { /* the top's moment ended, and what each of its places heard */
        size_t m = T->n_begun;
        if (!deferred) collect_top(T);
        T->n_begun = 0;
        for (size_t i = 0; i < m; i++) {
            Run *r = &T->places[T->begun[i]];
            r->prev = r->held, r->held = T->out[i].most;
            if (++r->heard > T->most) T->most = r->heard;
        }
    }
    for (size_t i = 0; hers && i < h->n_knowers; i++)
        (!asked ? h->knower[i].hear : h->knower[i].heed ? h->knower[i].heed : h->knower[i].follow)(h->knower[i].self, sym[0]);
}

/* The place she is at put with the others (or taken back), so that a moment of many places finds every place's state alike. */
static void park(Holarchy *h, bool away) {
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        if (away) L->places[h->here] = (Run){L->at, L->held, L->heard, L->prev, L->turned};
        else L->at = L->places[h->here].at, L->held = L->places[h->here].held, L->heard = L->places[h->here].heard, L->prev = L->places[h->here].prev,
             L->turned = L->places[h->here].turned;
    }
    Lendings *p = &h->places[h->here];
    if (away) *p = (Lendings){h->lending, h->n_lending, h->lending_cap, h->prompt_at}, h->lending = NULL, h->n_lending = h->lending_cap = 0;
    else h->lending = p->lending, h->n_lending = p->n_lending, h->lending_cap = p->lending_cap, h->prompt_at = p->prompt_at, *p = (Lendings){0};
}

static void places_room(Holarchy *h, size_t most) { /* each level's and the lendings' room for `most` places */
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        if (L->n_places >= most) continue;
        L->places = room_for(L->places, &L->places_cap, most, sizeof *L->places);
        memset(L->places + L->n_places, 0, (most - L->n_places) * sizeof *L->places);
        L->n_places = most;
    }
    if (h->n_places < most) {
        h->places = room_for(h->places, &h->places_cap, most, sizeof *h->places);
        memset(h->places + h->n_places, 0, (most - h->n_places) * sizeof *h->places);
        h->n_places = most;
    }
}

static size_t moment_begun(Holarchy *h, size_t most) { /* a core's room each, room for `most` places, and here parked; returns
                                                          * the hold's place */
    size_t cores = crew_size(h->hold.crew);
    if (h->n_scratch < cores) {
        Scratch *sc = nought(cores, sizeof *sc);
        if (h->n_scratch) memcpy(sc, h->scratch, h->n_scratch * sizeof *sc);
        free(h->scratch), h->scratch = sc, h->n_scratch = cores;
    }
    places_room(h, (most > h->here ? most : h->here) + 1);
    park(h, true);
    return h->hold.here;
}

static void moment_ended(Holarchy *h, size_t hold_here) { park(h, false), hold_enter(&h->hold, hold_here); }

void holarchy_registers_read(Holarchy *h);

static void holarchy_flush_places(Holarchy *h, const size_t *places, size_t n) {
    if (!h || h->n <= 1 || h->uw_flushing || !n) return;
    bool any = false;
    for (size_t k = 1; k < h->n && !any; k++) {
        const Level *L = &h->lv[k];
        if (L->n_begun) { any = true; break; }
        if (!L->uw_count) continue;
        for (size_t i = 0; i < n; i++)
            if (places[i] < L->uw_depth_cap && L->uw_depth[places[i]]) { any = true; break; }
    }
    if (!any) return;
    size_t most = h->here;
    for (size_t k = 0; k < h->n; k++) if (h->lv[k].n_places > most + 1) most = h->lv[k].n_places - 1;
    size_t was = moment_begun(h, most);
    h->uw_flushing = true;
    for (size_t k = 1; k < h->n; k++) {
        Level *L = &h->lv[k];
        size_t need = 0;
        for (size_t i = 0; i < n; i++)
            if (places[i] < L->uw_depth_cap && L->uw_depth[places[i]] > need) need = L->uw_depth[places[i]];
        while (need && L->uw_count) upper_wave_pop(h, k), need--;
        finish_top_if_begun(h);
    }
    h->uw_flushing = false;
    moment_ended(h, was);
}

void holarchy_flush_upper(Holarchy *h) {
    if (!h || h->n <= 1 || h->uw_flushing) return;
    bool any = false;
    for (size_t k = 1; k < h->n && !any; k++) any = h->lv[k].uw_count > 0 || h->lv[k].n_begun > 0;
    if (!any) return;
    size_t most = h->here;
    for (size_t k = 0; k < h->n; k++) if (h->lv[k].n_places > most + 1) most = h->lv[k].n_places - 1;
    size_t was = moment_begun(h, most);
    h->uw_flushing = true;
    for (size_t k = 1; k < h->n; k++) {
        while (h->lv[k].uw_count) upper_wave_pop(h, k);
        finish_top_if_begun(h);
    }
    h->uw_flushing = false;
    moment_ended(h, was);
}

void holarchy_moment(Holarchy *h, size_t n, const size_t *place, const size_t *sym) {
    if (!(h->bulk_stream && skip_bulk_lend(h))) holarchy_flush_upper(h);
    if (h->crossing.ready || h->crossing.deficit) crossing_free(&h->crossing);
    h->writing = h->say_began = false, h->many = n > 1;
    if (!n) return;
    if (h->carry && n > 1) h->turn_period = h->carry(h->carry_of, h->heard_all); /* as the rings had it, having heard as much */
    h->heard_all += n;
    size_t was = moment_begun(h, place[n - 1]);
    level_moment(h, 0, n, place, sym);
    moment_ended(h, was);
    holarchy_registers_read(h); /* the binder's cut, where a doubling asked for one beside the card's moment */
}

void holarchy_hear(Holarchy *h, size_t sym) { holarchy_moment(h, 1, &h->here, &sym); }

void holarchy_heard(Holarchy *h) {
    holarchy_flush_upper(h);
    for (size_t p = 0; p < h->n_places; p++)
        if (p != h->here) lendings_free(h->places[p].lending, h->places[p].n_lending), h->places[p] = (Lendings){0};
    room_given_back();
}

void holarchy_lay(Holarchy *h, Card *card) {
    holarchy_flush_upper(h);
    for (size_t k = 0; k < h->n; k++) simplex_lay(&h->lv[k].m, card);
}

static void pin_unit(const Level *L, bool *pin, size_t u) {
    if (u < L->n_units && L->unit_node[u] < L->runs.n_nodes) pin[L->unit_node[u]] = true;
}

/* Level k's runs kept to `keep` where they hold more: a run no place is hearing and none goes on from is let go, at the bottom
 * the runs that ended least first, whole bins of their binary places, the oldest first. A retained run above it still needs
 * every symbol it spells. Otherwise its unit's number waits until no higher context holds it. While it waits it spells nothing.
 * Its counts at the bottom go with it, and its node is taken again before a new one is made. */
static void runs_compact(Holarchy *h, size_t k, size_t keep) {
    Level *L = &h->lv[k];
    Runs *R = &L->runs;
    runs_drop_column(R);
    size_t n = R->n_nodes, live = n - R->n_gone;
    if (live <= keep) return;
    bool *pin = nought(n, sizeof *pin);
    size_t *bin_of = nought(n, sizeof *bin_of), bins[SPAN_PLACES + 1 + 1] = {0};
    pin[0] = true, pin[L->at] = true;
    for (size_t p = 0; p < L->n_places; p++) pin[L->places[p].at] = true;
    if (k+1 < h->n && (!h->lv[k+1].quotient_ports || k >= HOLARCHY_PAIR)) {
        /* An edge in a retained spelling is a reference even without
         * a context holding its port. This includes unfinished runs. */
        const Runs *above = &h->lv[k+1].runs;
        for (size_t i = 1; i < above->n_nodes; i++)
            if (above->node[i].parent != NONE) pin_unit(L,pin,above->node[i].sym);
    } else if (!k && h->n > HOLARCHY_PAIR && h->lv[HOLARCHY_PAIR].quotient_ports) {
        for (size_t i = 0; i < h->q_lit_n; i++) pin_unit(L, pin, h->q_lit_unit[i]);
    }
    if (!k) { /* the units the hold still keeps at any place, which the lendings lay and take out by their letters, are kept */
        const Hold *t = &h->hold;
        for (size_t p = 0; p <= t->n_place; p++) {
            size_t len = p < t->n_place ? t->place[p].n : t->n_seq;
            const size_t *seq = p < t->n_place ? t->place[p].seq : t->seq;
            for (size_t i = 0; i < len; i++) pin_unit(L,pin,seq[i]);
        }
        /* A class lives from one doubling to the next. A sliding
         * sequence may already have lost the last occurrence that
         * founded it. A positive rate and a measured absence both
         * refer to that original spelling until the class expires.
         * The shared table is the union of the absent bit fields. */
        for (size_t j = 0; j < t->n_columns; j++) pin_unit(L,pin,t->column[j].sym);
        for (size_t j = 0; j < t->n_cls; j++) {
            const Class *c = t->cls+j;
            for (size_t i = 0; i < c->n_tilt; i++) pin_unit(L,pin,c->tilt[i].sym);
        }
    }
    for (size_t x = 1; x < n; x++) {
        const Spelling *z = &R->node[x];
        if (pin[x] || z->parent == NONE || z->kid_len) continue;
        size_t ended = !k ? counted(h, h->ended, x) : 0;
        bin_of[x] = hold_places(ended) + 1, bins[bin_of[x] - 1]++;
    }
    size_t need = live - keep, b = 0, had = 0;
    while (b < SPAN_PLACES && had + bins[b] < need) had += bins[b++];
    bool *out = nought(n, sizeof *out); /* let go: the leaves of the bins taken, and every run before one that no unit ends at, no
                                         * place stands at and no other kept run passes through (one leaf a time, a 47-long run of
                                         * the whole rung's hearing took 47 lettings go, and its runs kept 14 million nodes for
                                         * 300 thousand units) */
    size_t *left = nought(n, sizeof *left), *up_of = nought(n + 1, sizeof *up_of), n_up = 0;
    for (size_t x = 0; x < n; x++) left[x] = R->node[x].kid_len;
    for (size_t x = 1; x < n; x++)
        if (bin_of[x] && bin_of[x] - 1 <= b) out[x] = true, left[R->node[x].parent]--, up_of[n_up++] = R->node[x].parent;
    while (n_up) {
        size_t x = up_of[--n_up];
        const Spelling *z = &R->node[x];
        if (!x || pin[x] || out[x] || left[x] || z->parent == NONE || (z->n != NONE && z->n < L->n_units)) continue;
        out[x] = true, left[z->parent]--, up_of[n_up++] = z->parent;
    }
    free(left), free(up_of);
    for (size_t x = 1; x < n; x++) pin[x] = out[x]; /* now: let go */
    free(out);
    /* Withdraw the mass of each retired subtree exactly once. A retained
     * prefix can itself be a complete spelling. Its own end survives.
     * Do this before any link to an ancestor can be recycled. */
    if (!k) for (size_t x = 1; x < n && x < h->counted_cap; x++) {
        if (!pin[x] || !h->through[x]) continue;
        size_t parent = R->node[x].parent;
        if (parent && pin[parent]) continue;
        size_t amount = h->through[x];
        if (h->units < amount) refuse("more retired than heard");
        h->units -= amount;
        for (size_t a = R->node[x].parent; a; a = R->node[a].parent) {
            if (a >= h->counted_cap || h->through[a] < amount) refuse("an underfunded prefix");
            h->through[a] -= amount;
        }
    }
    for (size_t x = 1; x < n; x++) { /* each parent's children kept in one pass (one at a time, level 1's root, a child for each
                                       * unit it begins with, took 18 of the 21 seconds a 64 MB hearing let go) */
        if (!pin[x] || bin_of[R->node[x].parent] == NONE) continue;
        Spelling *up = &R->node[R->node[x].parent];
        size_t *kid = R->kid + up->kid_off, w = 0;
        for (size_t i = 0; i < up->kid_len; i++)
            if (!pin[kid[i]]) kid[w++] = kid[i];
        up->kid_len = w, bin_of[R->node[x].parent] = NONE;
    }
    for (size_t x = 1; x < n; x++) {
        if (!pin[x]) continue;
        Spelling *z = &R->node[x];
        if (z->n != NONE && z->n < L->n_units) { /* its unit spelled by nothing, its number waiting to be named again before a new
                                                  * one (holarchy_compact) */
            L->unit_node[z->n] = 0;
            if (!k && z->n < h->cosets.n_units) h->cosets.unit_coset[z->n] = NONE;
            L->unit_wait = room_for(L->unit_wait, &L->unit_wait_cap, L->n_unit_wait + 1, sizeof *L->unit_wait), L->unit_wait[L->n_unit_wait++] = z->n;
        }
        z->parent = NONE, z->kid_len = 0;
        R->gone = room_for(R->gone, &R->gone_cap, R->n_gone + 1, sizeof *R->gone), R->gone[R->n_gone++] = x;
        if (!k && x < h->counted_cap) h->ended[x] = h->through[x] = 0;
    }
    if (!k && R->n_nodes - R->n_gone != live)
        h->spelling_epoch = hold_sum(h->spelling_epoch, 1, "a spelling epoch");
    free(pin), free(bin_of);
    size_t all = 0, at = 0; /* the pool of children packed anew: a node taken again had its children laid at the pool's end, and
                             * the room of those let go was never taken again */
    for (size_t x = 0; x < n; x++)
        if ((!x || R->node[x].parent != NONE) && R->node[x].kid_len) all += room_past(R->node[x].kid_len);
    size_t *pool = nought(all + 1, sizeof *pool);
    for (size_t x = 0; x < n; x++) {
        Spelling *z = &R->node[x];
        if ((x && z->parent == NONE) || !z->kid_len) {
            z->kid_off = z->kid_cap = 0;
            continue;
        }
        memcpy(pool + at, R->kid + z->kid_off, z->kid_len * sizeof *pool), z->kid_off = at, z->kid_cap = room_past(z->kid_len), at += z->kid_cap;
    }
    free(R->kid), R->kid = pool, R->n_kid = at, R->kid_cap = all + 1;
    if (R->flat_root) runs_rebuild_root(R);
}

void holarchy_compact(Holarchy *h, size_t keep) {
    holarchy_flush_upper(h);
    size_t was = h->lv[0].m.n_v;
    bool any_over = was > keep;
    for (size_t k = 1; k < h->n && !any_over; k++) {
        size_t fk = keep >> (k + 1);
        if (fk < (keep >> (HOLARCHY_PAIR + 1))) fk = keep >> (HOLARCHY_PAIR + 1);
        any_over = h->lv[k].m.n_v > h->lv[k].m.n_ports + 1 + fk;
    }
    /* Settle the upper runs before pinning their parts below. Use the
     * bottom's share, targeting at most one run per retained vertex. */
    for (size_t left = h->n; left && any_over;) {
        size_t k = --left;
        size_t base = was > keep ? was : keep;
        size_t share = (size_t)((unsigned __int128)(h->lv[k].runs.n_nodes - h->lv[k].runs.n_gone) * keep / base);
        runs_compact(h, k, share < keep ? share : keep);
    }
    for (size_t k = 0; k < h->n && any_over; k++) { /* L0 capped to keep; upper levels keep real faces above port shells */
        Simplex *m = &h->lv[k].m;
        size_t to = keep;
        if (k) {
            size_t fk = keep >> (k + 1);
            if (fk < (keep >> (HOLARCHY_PAIR + 1))) fk = keep >> (HOLARCHY_PAIR + 1);
            /* Displaced-service preservation: upper levels with positive prospective transfer surplus retain wider face room. */
            if (!h->bulk_stream && transfer_price_of(m, NULL, NULL, NULL, NULL) && fk < (keep >> k)) fk = keep >> k;
            to = m->n_ports + 1 + fk;
        }
        bool *none = NULL; /* above the bottom, what it holds of the units the level below spells by nothing let go first: their
                            * numbers wait while anything here holds their ports (at 2 GiB, 2,189,253 of level 1's 3,314,702 ports) */
        if (k && h->lv[k - 1].n_unit_wait && m->n_ports) {
            const Level *below = &h->lv[k - 1];
            none = nought(m->n_ports, sizeof *none);
            for (size_t i = 0; i < below->n_unit_wait; i++) {
                size_t u = below->unit_wait[i], p = u < m->port_of_len ? m->port_of[u] : NONE;
                if (p != NONE) none[p] = true;
            }
            if (m->n_v <= to && m->n_v > m->n_ports + 1) to = m->n_v - 1;
        }
        size_t max_pass = h->bulk_stream ? 1 : (HOLARCHY_PAIR << 1);
        for (size_t pass = 0; pass < max_pass; pass++) {
            size_t before_v = m->n_v;
            m->spelled_by_none = none, simplex_compact(m, to);
            if (k || m->n_v <= keep + (keep >> HOLARCHY_PAIR) || before_v <= m->n_v ||
                (before_v - m->n_v) < (before_v >> (HOLARCHY_PAIR + 1))) break;
        }
        m->spelled_by_none = NULL, free(none);
    }
    if (any_over && h->coset_m.n_v > keep) simplex_compact(&h->coset_m, keep);
    if (any_over && h->scope_m.n_v > keep) simplex_compact(&h->scope_m, keep);
    for (size_t k = 0; k + 1 < h->n; k++) { /* a unit let go is named again once nothing of the level above holds its port */
        Level *L = &h->lv[k];
        Simplex *up = &h->lv[k + 1].m;
        if (!L->n_unit_wait) continue;
        const size_t *held = simplex_ports_held(up);
        size_t w = 0;
        for (size_t i = 0; i < L->n_unit_wait; i++) {
            size_t u = L->unit_wait[i], p = u < up->port_of_len ? up->port_of[u] : NONE;
            if (p != NONE && held[p]) L->unit_wait[w++] = u;
            else L->unit_gone = room_for(L->unit_gone, &L->unit_gone_cap, L->n_unit_gone + 1, sizeof *L->unit_gone), L->unit_gone[L->n_unit_gone++] = u;
        }
        L->n_unit_wait = w;
    }
}

size_t holarchy_condense(Holarchy *h, size_t min_keep) {
    holarchy_flush_upper(h);
    if (!h || !h->n) return 0;
    size_t dissolved = 0;
    for (size_t k = 0; k < h->n; k++) {
        size_t floor_k = k ? (min_keep >> (1 + 1)) : min_keep;
        dissolved += simplex_condense(&h->lv[k].m, floor_k);
    }
    if (dissolved) {
        for (size_t left = h->n; left;) {
            size_t k = --left;
            size_t live = h->lv[k].runs.n_nodes - h->lv[k].runs.n_gone;
            size_t cap_r = h->lv[k].m.n_v << 1;
            if (cap_r < min_keep) cap_r = min_keep;
            if (live > cap_r) runs_compact(h, k, cap_r);
        }
    }
    return dissolved;
}

void holarchy_share(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) {
        Simplex *m = &h->lv[k].m;
        if (!m->laid.card && !m->n_spent) simplex_share(m);
    }
}

void holarchy_ask(Holarchy *h, bool on) {
    holarchy_flush_upper(h);
    if (on && !h->asking) {
        h->asked_from = h->hold.n_seq;
        if (h->res.enabled && h->hold.past.start && !h->hold.past.sides.joint)
            hold_interfaces(&h->hold);
        if (h->res.enabled) resonance_ensure(h);
    }
    if (!on && h->asking) {
        if (h->hold.n_seq > h->asked_from)
            h->hold.n_seq = h->asked_from, h->prompt_at = h->prompt_at < h->asked_from ? h->prompt_at : h->asked_from;
        for (size_t k = 0; k < h->n; k++) simplex_prune_unheard(&h->lv[k].m);
        simplex_prune_unheard(&h->coset_m);
        simplex_prune_unheard(&h->scope_m);
    }
    h->asking = on;
}

void holarchy_reset(Holarchy *h) {
    holarchy_flush_upper(h);
    resonance_reset(&h->res);
    crossing_free(&h->crossing);
    for (size_t k = 0; k < h->n; k++) {
        simplex_reset_wave(&h->lv[k].m), h->lv[k].at = h->lv[k].held = h->lv[k].prev = h->lv[k].turned = 0;
        if (h->asking) simplex_prune_unheard(&h->lv[k].m);
    }
    simplex_reset_wave(&h->coset_m), simplex_reset_wave(&h->scope_m);
    h->coset_last = h->coset_prev = NONE;
    h->scope_tab.len = h->scope_tab.depth = 0, h->scope_tab.audit_pending = false, h->q_ctx_len = 0;
    if (h->asking) simplex_prune_unheard(&h->coset_m), simplex_prune_unheard(&h->scope_m);
    if (h->asking && h->hold.here == h->here && h->hold.n_seq > h->asked_from) h->hold.n_seq = h->asked_from; /* the last
                                                                                                              * question let go */
    h->prompt_at = h->hold.n_seq;
    for (size_t j = 0; j < h->n_lending; j++) lending_clear(&h->lending[j]);
    h->n_wrote = h->wrote_from = h->said_units = h->held = h->written = h->n_tilt = 0;
    h->last_unit = NONE, h->say_began = h->writing = false, h->said_class = NONE;
    for (size_t i = 0; i < h->n_knowers; i++) h->knower[i].rest(h->knower[i].self);
}

void holarchy_close(Holarchy *h) {
    holarchy_flush_upper(h);
    size_t was = moment_begun(h, h->here);
    for (size_t k = 0; k + 1 < h->n; k++) {
        Level *L = &h->lv[k];
        Run *r = &L->places[h->here];
        if (!r->at) continue;
        size_t u = unit_of(h, L, r->at);
        r->at = 0, r->held = 0, L->cuts++;
        if (!k) lendings_on(&h->places[h->here], NONE);
        level_moment(h, k + 1, 1, &h->here, &u);
    }
    moment_ended(h, was);
}

static void wave_prep(Holarchy *h, Simplex *m, size_t here) {
    if (h->n > 1 && !(h->turn_read && *h->turn_read)) {
        Scratch *sc = &h->scratch[0];
        sc->n_out = 0, lend_down(h, sc, &h->places[here], 0);
        for (size_t at = 0, *r; at < sc->n_out; at += (r[1 + 1] << 1) + LEND_HDR)
            r = sc->out + at, simplex_lend(m, r[1], r + LEND_HDR, r + LEND_HDR + r[1 + 1], r[1 + 1]);
    }
    m->entry_limit = false, m->entry_room = 0;
    h->saying = true, knowers_tell(h, true, false), h->saying = false, m->future = NULL;
    if (h->forbids) {
        size_t n = m->port_of_len, one = (size_t)1 << HOLD_FRACTION;
        bool any = false;
        h->forbid = room_for(h->forbid, &h->forbid_cap, n + 1, sizeof *h->forbid);
        for (size_t x = 0; x < n; x++) h->forbid[x] = h->forbids(h->forbids_of, x), any |= h->forbid[x] < one;
        m->forbid = any ? h->forbid : NULL, m->n_forbid = any ? n : 0;
    }
    m->region = NULL, m->local = NULL;
    m->bridge = h->res.enabled ? resonance_apply : NULL, m->bridge_self = h->res.enabled ? h : NULL;
}

static void wave_clear(Simplex *m) {
    m->bridge = NULL, m->bridge_self = NULL, m->future = NULL, m->local = NULL;
    m->waiting = NULL, m->region = NULL, m->forbid = NULL;
    m->n_forbid = m->accept = m->spell_port = m->spell_time = 0, m->entry_limit = false;
}

static size_t saying_step(Holarchy *h, Choice *choice) {
    Simplex *m = &h->lv[0].m;
    if (!m->n_ports) return NONE;
    size_t was = moment_begun(h, h->here), here = h->here;
    wave_prep(h, m, here);
    size_t said = choice ? simplex_clamp(m,choice) : simplex_step(m,NONE), most = m->most_flow, sym = said;
    wave_clear(m);
    for (size_t i = 0; i < h->n_knowers; i++) h->knower[i].follow(h->knower[i].self, said);
    cut_taken(h);
    for (size_t k = 0; k < h->n; k++) { /* each level's run moves on; where it ends its unit closes and goes up */
        Level *L = &h->lv[k];
        Run *r = &L->places[here];
        size_t unit = NONE;
        if (k && k + 1 == h->n) { /* the top keeps no runs */
            r->held = most;
            break;
        }
        if (run_ends(h, k, L, here, r, sym, most)) {
            unit = unit_of(h, L, r->at), r->at = 0;
            if (!k) {
                coset_step_unit(h, unit);
                if (h->res.enabled) resonance_observe_unit(h, unit, true);
                if (!h->rollout_probe && h->on_unit && above_knows(h, unit, space_unit(h)))
                    h->on_unit(h->on_unit_ctx, unit, false);
            }
            if (!k) lendings_on(&h->places[here], NONE);
            if (!k && !h->rollout_probe && h->n > 1) lend_said(h, &h->places[here], unit);
        }
        size_t next = runs_find(&L->runs, r->at, sym);
        bool hold_sp = k == 1 && h->n_cut0 && sym == space_unit(h);
        r->at = next != NONE ? next : runs_child(&L->runs, r->at, sym, NONE);
        if (!hold_sp) r->held = most;
        if (!k && h->res.enabled) resonance_observe_sym(h, sym);
        if (!k) r->turned = turned(h, sym) ? r->turned + 1 : 0;
        if (!k) lendings_on(&h->places[here], sym);
        if (unit == NONE || k + 1 == h->n) break;
        Simplex *up = &h->lv[k + 1].m; /* the level above follows the unit, its certainty read before it does */
        most = up->n_ports ? simplex_most(up) : 0, sym = unit;
        (up->learns ? simplex_learn : simplex_follow)(up, unit), h->last_unit = unit;
    }
    moment_ended(h, was);
    return said;
}

/* Exact BoundaryDuality: free generation and clamped scoring share the single calibrated beta=1 wave. */
size_t holarchy_say(Holarchy *h) { return saying_step(h, NULL); }

void holarchy_clamp(Holarchy *h, Choice *choice) {
    if (!h->asking || !choice) refuse("a forced passage");
    /* A laboratory visitor can supply the symbol at the moment
     * it sees the writer's flow. Read that symbol after the visit. */
    size_t said = saying_step(h,choice);
    if (said != choice->symbol) refuse("a forced passage");
}

size_t holarchy_probe_drive(Holarchy *h, size_t *drive_out, size_t cap) {
    if (!h || !h->n) return 0;
    Simplex *m = &h->lv[0].m;
    if (!m->n_ports) return 0;
    if (!drive_out || cap < m->n_ports) return m->n_ports;
    size_t here = h->here;
    bool laid_direct = m->laid.card != NULL && !h->n_knowers && !(here < h->n_places && h->places[here].n_lending);
    if (laid_direct) {
        size_t got = simplex_laid_probe_drive(m, here, drive_out, cap);
        if (got && h->res.enabled) resonance_apply(h, m, drive_out);
        return got;
    }
    Card *card = m->laid.parent_card;
    if (card) holarchy_lay(h, NULL);
    size_t was = moment_begun(h, here);
    wave_prep(h, m, here);
    size_t got = simplex_probe_drive(m, drive_out, cap);
    wave_clear(m);
    for (size_t j = 0; j < m->n_lent; j++)
        m->lent[j].len = 0, m->lent[j].total = 0, m->lent[j].held = 0, m->lent[j].escape = false;
    m->n_told = 0;
    m->flow_valid = false;
    moment_ended(h, was);
    if (card) holarchy_lay(h, card);
    return got;
}

size_t holarchy_walled(Holarchy *h, size_t wall, size_t near, const size_t *first, size_t n_first) {
    Simplex *m = h->n > 1 ? &h->lv[1].m : NULL;
    if (!m || !m->n_ports || wall >= m->port_of_len || m->port_of[wall] == NONE || h->last_unit == NONE) return NONE;
    size_t np = m->n_ports, *cand = nought(np + 1, sizeof *cand), n = simplex_followers(m, h->last_unit, cand), half = SPAN_PLACES >> 1 >> 1;
    size_t one = (size_t)1 << half;
    bool has_wall = false;
    for (size_t i = 0; i < n; i++) has_wall |= cand[i] == m->port_of[wall];
    if (!has_wall) cand[n++] = m->port_of[wall];
    size_t *flow = nought(n + 1, sizeof *flow), *back = nought(n + 1, sizeof *back), *drive = nought(n + 1, sizeof *drive), unit = NONE, any = 0;
    simplex_flow_subset(m, cand, n, flow);
    unsigned __int128 met = 0, all = 0;
    for (size_t i = 0; i < n; i++) { /* the wall's flow back to each candidate: had she said it, or it is the wall */
        size_t u = m->port_sym[cand[i]];
        if (!(flow[i] >> half)) continue; /* exactly zero in both the mean and the drive */
        back[i] = (u == wall ? m->wave : simplex_flow_after(m, &u, 1, wall)) >> half;
        met += (unsigned __int128)(flow[i] >> half) * back[i], all += flow[i] >> half;
    }
    size_t mean = all ? (size_t)(met / all) : 0, far = near < one ? one - near : 0; /* the flow back the candidates' flows give on
                                                                                      * the mean, and the chance the wall is further */
    for (size_t i = 0; i < n; i++) { /* where the wall floats: met as near as it is near, and on the mean as far as it is far; and
                                      * weighed by what the letters' knowers say of the unit's first letter */
        drive[i] = (flow[i] >> half) * ((far * mean + (near < one ? near : one) * back[i]) >> half);
        size_t u = m->port_sym[cand[i]], x = u < h->lv[0].n_units ? h->lv[0].unit_node[u] : 0, at = 0;
        for (; x; x = h->lv[0].runs.node[x].parent) at = x;
        size_t a = at ? h->lv[0].runs.node[at].sym : NONE;
        if (first && a != NONE) drive[i] = a < n_first ? (size_t)(((unsigned __int128)drive[i] * first[a]) >> half) : 0;
        any |= drive[i];
    }
    if (any) unit = m->port_sym[cand[simplex_pick_of(m, drive, n)]];
    free(cand), free(flow), free(back), free(drive);
    return unit;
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

static size_t times(size_t a, size_t b, const char *what) {
    size_t z;
    if (ckd_mul(&z, a, b)) refuse(what);
    return z;
}

static size_t places_of(size_t n) { /* the binary places n takes */
    size_t k = 0;
    for (; n; n >>= 1) k++;
    return k;
}

/* What the letters expect of each of level 1's units, weighing its writing: a unit's key its first letter (a port of level 0, one
 * on; nought where it has none), a letter's weight level 0's flow of it over its share of the ground, to 2^-16. */
static void lettered(Holarchy *h) {
    Simplex *m0 = &h->lv[0].m, *m1 = &h->lv[1].m;
    size_t np = m0->n_ports, n = m1->n_ports, all, spell[1 << 1 << 1 << 1 << 1 << 1];
    simplex_flow(m0);
    h->lt = room_for(h->lt, &h->lt_cap, np + 1, sizeof *h->lt), h->lt[0] = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    for (size_t q = 0; q < np; q++) {
        size_t c = simplex_ground_count(m0, q, &all), sh = places_of(all) > (SPAN_PLACES >> 1) ? places_of(all) - (SPAN_PLACES >> 1) : 0;
        size_t e = times(m0->wave, c >> sh, "a letter's share") / ((all >> sh) ? all >> sh : 1); /* the flow its share expects */
        h->lt[q + 1] = times(m0->flow[q], (size_t)1 << (SPAN_PLACES >> 1 >> 1), "a letter's weight") / (e ? e : 1);
    }
    h->first = room_for(h->first, &h->first_cap, n + 1, sizeof *h->first);
    for (; h->n_first < n; h->n_first++) {
        size_t len = holarchy_spell(h, 0, m1->port_sym[h->n_first], spell, sizeof spell / sizeof *spell);
        h->first[h->n_first] = len && spell[0] < m0->port_of_len && m0->port_of[spell[0]] != NONE ? m0->port_of[spell[0]] + 1 : 0;
    }
    simplex_weigh(m1, h->first, n, h->lt, np + 1);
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
    if (h->letters) lettered(h);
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
    if (top == 1 && h->letters && !h->hold.n_cls) lettered(h);
    size_t u = top == 1 && h->hold.n_cls ? tilted(h) : simplex_step(&h->lv[top].m, NONE);
    if (u == NONE) return 0;
    if (!top) {
        if (cap) out[0] = u;
        return cap ? 1 : 0;
    }
    return spell_down(h, top - 1, u, out, cap);
}

/* ---- BoundaryCutter: compact O(1)/byte separator & rest discovery (< 600 KB serialized) ---- */

static void row_put(Row *w, size_t x) { w->at = room_for(w->at, &w->cap, w->n + 1, sizeof *w->at), w->at[w->n++] = x; }

static Reach *reach_at(Registers *r, size_t k) {
    if (k >= r->n_reach) {
        size_t cap = room_past(k + 1);
        r->reach = resized(r->reach, cap, sizeof *r->reach);
        for (size_t q = r->n_reach; q < cap; q++)
            r->reach[q] = (Reach){.y1 = NONE, .y2 = NONE};
        r->n_reach = cap;
    }
    return &r->reach[k];
}

static void passage_rest(Reach *g) { g->apart = false; }

static void holarchy_clear_here(Holarchy *h) {
    h->prompt_at = h->n_wrote = h->wrote_from = 0, h->last_unit = NONE, h->say_began = h->writing = false, h->said_class = NONE;
    simplex_reset_wave(&h->coset_m), simplex_reset_wave(&h->scope_m), h->coset_last = h->coset_prev = NONE;
    h->scope_tab.len = h->scope_tab.depth = 0, h->scope_tab.audit_pending = false, h->q_ctx_len = 0;
    resonance_reset(&h->res);
    for (size_t i = 0; i < h->n_lending; i++) lending_clear(h->lending + i);
}

static void holarchy_clear_all(Holarchy *h, bool enter0) {
    holarchy_clear_here(h);
    for (size_t k = 0; k < h->n_places; k++) {
        h->places[k].prompt_at = 0;
        for (size_t i = 0; i < h->places[k].n_lending; i++) lending_clear(h->places[k].lending + i);
    }
    for (size_t k = 0; k < h->n; k++) {
        Level *l = h->lv + k;
        simplex_partition(&l->m);
        if (enter0) simplex_enter(&l->m, 0);
        l->at = l->held = l->prev = l->turned = 0;
        for (size_t p = 0; p < l->n_places; p++) l->places[p] = (Run){.heard = l->places[p].heard};
    }
    Registers *r = h->binder;
    if (r) {
        if (enter0) r->here = 0;
        for (size_t p = 0; p < r->n_reach; p++) passage_rest(r->reach + p), r->reach[p].y1 = r->reach[p].y2 = NONE;
    }
}

void holarchy_partition(Holarchy *h, size_t lanes) {
    holarchy_flush_upper(h), crossing_free(&h->crossing), hold_partition(&h->hold, lanes), holarchy_clear_all(h, false);
}

void holarchy_retire_places(Holarchy *h, const size_t *places, size_t n, size_t live_lanes, bool learn) {
    if (!n) return;
    holarchy_flush_places(h, places, n);
    if (h->crossing.ready || h->crossing.deficit) crossing_free(&h->crossing);
    for (size_t k = 0; k < h->n; k++) {
        Level *l = h->lv + k;
        simplex_retire_places(&l->m, places, n);
        for (size_t i = 0; i < n; i++) {
            size_t pl = places[i];
            if (pl == h->here) l->at = l->held = l->prev = l->turned = 0;
            if (pl < l->n_places) l->places[pl] = (Run){0};
        }
    }
    for (size_t i = 0; i < n; i++) {
        size_t pl = places[i];
        if (pl == h->here) holarchy_clear_here(h);
        if (pl < h->n_places) {
            h->places[pl].prompt_at = 0;
            for (size_t j = 0; j < h->places[pl].n_lending; j++) lending_clear(h->places[pl].lending + j);
        }
        if (h->binder && pl < h->binder->n_reach) passage_rest(h->binder->reach + pl), h->binder->reach[pl].y1 = h->binder->reach[pl].y2 = NONE;
    }
    hold_retire_places(&h->hold, places, n, live_lanes);
    (void)learn;
}

void holarchy_adapt_places(Holarchy *h, size_t old_lanes, size_t new_lanes) {
    holarchy_flush_upper(h);
    if (!new_lanes) new_lanes = 1;
    crossing_free(&h->crossing), hold_adapt_places(&h->hold, old_lanes, new_lanes), h->here = 0, holarchy_clear_all(h, true);
}

typedef unsigned __int128 wide;

static bool is_bracket(const Registers *r, size_t sym, size_t which) { return r->said[sym] == which; }
static bool is_rest(const Registers *r, size_t sym) { return r->said[sym] == BOUND_REST_TAG; }

static size_t sample_need(const Registers *r) {
    size_t raw = r->seen * r->seen * hold_places(r->seen);
    return raw < BOUND_SAMPLE_CAP ? raw : BOUND_SAMPLE_CAP;
}

static size_t units_cost(const Registers *r, const bool *seps, size_t places) {
    Runs U;
    runs_init(&U, 0);
    size_t depth_cap = 0, *depth = room_for(NULL, &depth_cap, 1, sizeof *depth), total = 0, cost = 0;
    depth[0] = 0;
    for (size_t p = 0; p < r->n_reach; p++) {
        size_t n = r->reach[p].text.n - r->reach[p].text_from;
        if (!n) continue;
        const size_t *text = r->reach[p].text.at + r->reach[p].text_from;
        for (size_t i = 0, at = 0; i <= n; i++) {
            bool sep = i < n && text[i] < r->kinds && seps[text[i]];
            if ((i == n || sep) && at) U.node[at].n++, total++, at = 0;
            if (i == n) break;
            size_t was = U.n_nodes, k = runs_child(&U, at, text[i], 0);
            if (U.n_nodes > was) depth = room_for(depth, &depth_cap, U.n_nodes, sizeof *depth), depth[k] = depth[at] + 1;
            if (sep) U.node[k].n++, total++;
            else at = k;
        }
    }
    if (total) cost = total * hold_lg(total);
    for (size_t k = 1; k < U.n_nodes; k++)
        if (U.node[k].n) cost -= U.node[k].n * hold_lg(U.node[k].n), cost += (depth[k] + 1) * places;
    free(depth), runs_free(&U);
    return cost;
}

typedef struct { const Registers *r; const size_t *order; size_t places, *cost; } Costs;
static void costs_part(void *ctx, size_t core, size_t from, size_t to) {
    Costs *c = ctx;
    bool *seps = nought(c->r->kinds, sizeof *seps);
    (void)core;
    for (size_t k = from + 1; k <= to; k++) {
        for (size_t i = 0; i < k; i++) seps[c->order[i]] = true;
        c->cost[k] = units_cost(c->r, seps, c->places);
    }
    free(seps);
}

static wide shares_apart(const size_t *c1, const size_t *c2, size_t K, size_t *t2) {
    size_t t1 = 0;
    wide d = 0;
    *t2 = 0;
    for (size_t x = 0; x < K; x++) t1 += c1[x], *t2 += c2[x];
    for (size_t x = 0; x < K; x++) {
        wide a = (wide)c1[x] * *t2, b = (wide)c2[x] * t1;
        d += a > b ? a - b : b - a;
    }
    return d;
}

static void lr_asym(const Registers *r, size_t b, wide *asym_out, wide *tot_out) {
    size_t K = r->kinds;
    wide asym = 0, tot = 0;
    for (size_t x = 0; x < K; x++) {
        size_t l = r->pair[x * K + b], rt = r->pair[b * K + x];
        asym += l > rt ? l - rt : rt - l, tot += (wide)l + rt;
    }
    *asym_out = asym, *tot_out = tot;
}

static bool sym_interior_veto(const Registers *r, size_t b, size_t space) {
    size_t K = r->kinds, visits = r->count[b];
    if (!visits) return true;
    size_t contacts = r->pair[b * K + space] + r->pair[space * K + b];
    wide asym = 0, tot = 0;
    lr_asym(r, b, &asym, &tot);
    return (asym << 1) <= tot && contacts < visits;
}

static bool dir_branch_ok(const Registers *r, size_t b, size_t space, wide asym, wide tot) {
    if (!tot || (asym << 1) <= tot + (tot >> 1)) return false;
    size_t K = r->kinds, bwd_o = 0, fwd_o = 0, need = hold_places(r->seen);
    for (size_t x = 0; x < K; x++) {
        if (x == b || x == space) continue;
        bwd_o += r->pair[x * K + b] != 0, fwd_o += r->pair[b * K + x] != 0;
    }
    size_t hi = bwd_o > fwd_o ? bwd_o : fwd_o, lo = bwd_o < fwd_o ? bwd_o : fwd_o;
    size_t min_hi = need > 1 ? need - 1 : 1;
    return hi >= min_hi && hi >= ((lo + 1) << 1);
}

static bool sep_word_edge_veto(const Registers *r, const bool *sep, size_t b, size_t space) {
    size_t K = r->kinds, bwd_o = 0, fwd_o = 0, bwd_ns = 0, fwd_ns = 0, lone_l = NONE, lone_r = NONE;
    for (size_t x = 0; x < K; x++) {
        if (x == b || x == space) continue;
        if (r->pair[x * K + b]) { bwd_o++; if (!sep[x]) bwd_ns++, lone_l = x; }
        if (r->pair[b * K + x]) { fwd_o++; if (!sep[x]) fwd_ns++, lone_r = x; }
    }
    if (bwd_o <= 1 && fwd_o <= 1 && bwd_ns >= 1 && fwd_ns >= 1) return true;
    if (bwd_o == 1 && !fwd_o && bwd_ns == 1 && lone_l != NONE && !r->pair[space * K + lone_l] && !r->pair[lone_l * K + space]) return true;
    if (fwd_o == 1 && !bwd_o && fwd_ns == 1 && lone_r != NONE && !r->pair[space * K + lone_r] && !r->pair[lone_r * K + space]) return true;
    return false;
}

static inline size_t reg_stat_heard(const Registers *r) { return r->stat_heard ? r->stat_heard : r->heard; }

static bool two_sided_ok(const Registers *r, size_t b, size_t space) {
    size_t K = r->kinds, visits = r->count[b], sh = reg_stat_heard(r);
    if (!visits || sym_interior_veto(r, b, space)) return false;
    size_t contacts = r->pair[b * K + space] + r->pair[space * K + b];
    if ((wide)(contacts + hold_places(visits)) * sh >= ((wide)visits * r->count[space] << 1)) return true;
    wide asym = 0, tot = 0;
    lr_asym(r, b, &asym, &tot);
    if (dir_branch_ok(r, b, space, asym, tot)) return true;
    if ((asym << 1) <= tot) return false;
    size_t bb = r->pair[b * K + b];
    return (wide)bb * sh >= ((wide)visits * visits << 1) &&
           (wide)(contacts + (bb << 1) + hold_places(visits)) * sh >= ((wide)visits * r->count[space] << 1);
}

static bool sep_vetoed_in(const Registers *r, const size_t *tri_sp, const bool *sep, size_t b, size_t space, size_t *in_out, size_t *all_out) {
    size_t K = r->kinds;
    if (!r->two_sided) {
        wide in = 0, all = 0;
        for (size_t x = 0; x < K; x++) {
            if (sep[x]) continue;
            wide c = (wide)r->pair[b * K + x] + tri_sp[b * K + x];
            all += c, in += r->pair[space * K + x] ? c : 0;
        }
        if (in_out) *in_out = (size_t)in;
        if (all_out) *all_out = (size_t)all;
        return all && in << 1 < all;
    }
    size_t sh = reg_stat_heard(r);
    wide base_w = sh ? (((wide)r->count[space] << HOLD_FRACTION) / sh) : 0, in_w = 0, all = 0;
    for (size_t x = 0; x < K; x++) {
        if (sep[x] || !r->count[x]) continue;
        wide c = (wide)r->pair[b * K + x] + tri_sp[b * K + x];
        if (!c) continue;
        all += c, in_w += c * (((wide)r->pair[space * K + x] << HOLD_FRACTION) / r->count[x]);
    }
    if (in_out) *in_out = base_w ? (size_t)(in_w / base_w) : 0;
    if (all_out) *all_out = (size_t)all;
    return all && base_w && in_w < all * base_w;
}

static bool bracket_boundary_ok(const Registers *r, const size_t *tri_sp, const bool *sep, size_t b, size_t space) {
    if (sym_interior_veto(r, b, space) || sep_word_edge_veto(r, sep, b, space)) return false;
    size_t K = r->kinds;
    if (is_bracket(r, b, 1)) {
        size_t in = 0, all = 0;
        if (sep_vetoed_in(r, tri_sp, sep, b, space, &in, &all)) return false;
        return all ? true : r->pair[space * K + b] != 0;
    }
    size_t sh = reg_stat_heard(r);
    wide base_w = sh ? (((wide)r->count[space] << HOLD_FRACTION) / sh) : 0, in_w = 0, all = 0;
    for (size_t x = 0; x < K; x++) {
        if (sep[x] || !r->count[x]) continue;
        wide c = (wide)r->pair[x * K + b] + tri_sp[x * K + b];
        if (!c) continue;
        all += c, in_w += c * (((wide)r->pair[x * K + space] << HOLD_FRACTION) / r->count[x]);
    }
    if (all && base_w && in_w < all * base_w) return false;
    return all ? true : r->pair[b * K + space] != 0;
}

static size_t bilateral_fan(const Registers *r, size_t b) {
    size_t K = r->kinds, bwd = 0, fwd = 0, need = hold_places(r->seen);
    if (!r->count[b] || need <= 1) return 0;
    for (size_t x = 0; x < K; x++) if (x != b) bwd += r->pair[x * K + b] != 0, fwd += r->pair[b * K + x] != 0;
    return bwd >= need && fwd >= need ? bwd * fwd : 0;
}

static void build_tri_sp(const Registers *r, size_t space, size_t *tri_sp) {
    size_t K = r->kinds;
    memset(tri_sp, 0, K * K * sizeof *tri_sp);
    for (size_t p = 0; p < r->n_reach; p++) {
        size_t n = r->reach[p].text.n - r->reach[p].text_from;
        if (n < LEND_HDR) continue;
        const size_t *txt = r->reach[p].text.at + r->reach[p].text_from;
        for (size_t i = 0; i + HOLARCHY_PAIR < n; i++)
            if (txt[i + 1] == space && txt[i] < K && txt[i + HOLARCHY_PAIR] < K)
                tri_sp[txt[i] * K + txt[i + HOLARCHY_PAIR]]++;
    }
}

static void cut_of(Registers *r, bool *sep, bool *rest, size_t *space) {
    size_t K = r->kinds, *s1 = nought(K * K, sizeof *s1), *s2 = nought(K * K, sizeof *s2);
    size_t *den = nought(K, sizeof *den), *order = nought(K, sizeof *order), n_order = 0;
    wide *num = nought(K, sizeof *num);
    simplex_pairs_before(&r->h->lv[0].m, K, s1, s2);
    for (size_t b = 0; b < K; b++)
        for (size_t x = 0; x < K; x++)
            if (r->pair[b * K + x] && s2[b * K + x])
                num[b] += (wide)r->pair[b * K + x] * (((wide)s1[b * K + x] * s1[b * K + x] << HOLD_FRACTION) / s2[b * K + x]),
                den[b] += r->pair[b * K + x];
    for (size_t b = 0; b < K; b++) {
        if (!den[b]) continue;
        size_t i = n_order;
        while (i && num[b] * den[order[i - 1]] > num[order[i - 1]] * den[b]) i--;
        memmove(order + i + 1, order + i, (n_order - i) * sizeof *order), order[i] = b, n_order++;
    }
    size_t places = (size_t)hold_places(r->seen) << HOLD_FRACTION, best = 0, best_k = 0, most = (size_t)hold_places(r->seen) << 1;
    Costs c = {r, order, places, nought(most + 1, sizeof *c.cost)};
    crew_run(r->h->hold.crew, most < n_order ? most : n_order, costs_part, &c);
    for (size_t k = 1; k <= n_order && k <= most && (!best_k || k <= best_k << 1 || k <= hold_places(r->seen)); k++)
        if (!best_k || c.cost[k] < best) best = c.cost[k], best_k = k;
    r->cut_order = resized(r->cut_order, n_order + 1, sizeof *r->cut_order), r->n_cut_order = n_order;
    if (n_order) memcpy(r->cut_order, order, n_order * sizeof *order);
    r->n_cut_cost = (most < n_order ? most : n_order) + 1, r->cut_cost = resized(r->cut_cost, r->n_cut_cost + 1, sizeof *r->cut_cost);
    memcpy(r->cut_cost, c.cost, r->n_cut_cost * sizeof *c.cost), r->cut_k = best_k;
    r->cut_short = best_k && best_k == (most < n_order ? most : n_order) && best_k < n_order;
    free(c.cost);
    bool *seps = nought(K, sizeof *seps);
    for (size_t b = 0; b < K; b++) sep[b] = rest[b] = false;
    for (size_t k = 0; k < best_k; k++) sep[order[k]] = true;
    for (size_t b = 0; b < K; b++) if (r->count[b] && (is_rest(r, b) || (!r->two_sided && (is_bracket(r, b, 1) || is_bracket(r, b, HOLARCHY_PAIR))))) sep[b] = true;
    *space = NONE;
    for (size_t b = 0; b < K; b++)
        if (sep[b] && !is_bracket(r, b, 1) && !is_bracket(r, b, HOLARCHY_PAIR) && !is_rest(r, b) && (*space == NONE || r->count[b] > r->count[*space])) *space = b;
    if (r->two_sided) {
        size_t dom = NONE;
        for (size_t b = 0; b < K; b++) if (r->count[b] && !is_rest(r, b) && (dom == NONE || r->count[b] > r->count[dom])) dom = b;
        size_t dom_fan = dom != NONE && !sep[dom] ? bilateral_fan(r, dom) : 0;
        if (dom_fan) {
            size_t sp_fan = *space != NONE ? bilateral_fan(r, *space) : 0;
            if (!sp_fan || dom_fan > (sp_fan << 1)) sep[dom] = true, *space = dom;
            else if (r->count[dom] > (r->count[*space] << 1)) {
                size_t base_c = units_cost(r, sep, places);
                sep[dom] = true;
                if (units_cost(r, sep, places) < base_c) *space = dom; else sep[dom] = false;
            }
        }
    }
    if (*space == NONE) {
        for (size_t b = 0; b < K; b++) rest[b] = sep[b] && is_rest(r, b);
        free(s1), free(s2), free(den), free(order), free(num), free(seps);
        return;
    }
    size_t *tri_sp = nought(K * K, sizeof *tri_sp);
    build_tri_sp(r, *space, tri_sp);
    r->veto_in = room_for(r->veto_in, &r->veto_cap, K + 1, sizeof *r->veto_in), r->veto_all = resized(r->veto_all, r->veto_cap, sizeof *r->veto_all);
    memset(r->veto_in, 0, K * sizeof *r->veto_in), memset(r->veto_all, 0, K * sizeof *r->veto_all);
    for (size_t b = 0; b < K; b++) {
        if (!sep[b] || b == *space || is_bracket(r, b, 1) || is_bracket(r, b, HOLARCHY_PAIR) || is_rest(r, b)) continue;
        seps[b] = sep_vetoed_in(r, tri_sp, sep, b, *space, &r->veto_in[b], &r->veto_all[b]);
    }
    for (size_t b = 0; b < K; b++) sep[b] = sep[b] && !seps[b];
    bool any = false;
    for (size_t b = 0; b < K; b++) any |= rest[b] = sep[b] && is_rest(r, b);
    if (r->two_sided) {
        for (size_t b = 0; b < K; b++) {
            if (!sep[b] || b == *space) continue;
            if (rest[b]) {
                bool caller_rest = r->rests && r->rests(r->rests_of, b);
                if (sep_word_edge_veto(r, sep, b, *space) || (!caller_rest && sym_interior_veto(r, b, *space))) sep[b] = rest[b] = false;
                continue;
            }
            if (!is_bracket(r, b, 1) && !is_bracket(r, b, HOLARCHY_PAIR) &&
                (!two_sided_ok(r, b, *space) || sep_word_edge_veto(r, sep, b, *space))) sep[b] = false;
        }
        for (size_t b = 0; b < K; b++)
            if (r->count[b] && b != *space && !rest[b] && (is_bracket(r, b, 1) || is_bracket(r, b, HOLARCHY_PAIR)))
                sep[b] = bracket_boundary_ok(r, tri_sp, sep, b, *space);
        any = false;
        for (size_t b = 0; b < K; b++) any |= rest[b];
        size_t *scnt = nought(K, sizeof *scnt), base_cost = units_cost(r, sep, places);
        for (size_t p = 0; p < r->n_reach; p++) {
            size_t tn = r->reach[p].text.n - r->reach[p].text_from;
            const size_t *txt = r->reach[p].text.at + r->reach[p].text_from;
            for (size_t i = 0; i < tn; i++) if (txt[i] < K) scnt[txt[i]]++;
        }
        for (size_t k = 0; k < n_order; k++) {
            size_t b = order[k];
            if (sep[b] || b == *space || !scnt[b] || is_bracket(r, b, 1) || is_bracket(r, b, HOLARCHY_PAIR)) continue;
            if (k >= most) { wide asym = 0, tot = 0; lr_asym(r, b, &asym, &tot); if (!dir_branch_ok(r, b, *space, asym, tot)) continue; }
            if (sep_vetoed_in(r, tri_sp, sep, b, *space, NULL, NULL) || !two_sided_ok(r, b, *space) || sep_word_edge_veto(r, sep, b, *space)) continue;
            sep[b] = true;
            size_t c1 = units_cost(r, sep, places);
            if ((wide)c1 + (wide)scnt[b] * places < (wide)base_cost) base_cost = c1; else sep[b] = false;
        }
        free(scnt);
    }
    if (!any) {
        size_t most_r = NONE, follows = 0;
        for (size_t b = 0; b < K; b++) {
            if (!sep[b] || b == *space || is_bracket(r, b, 1) || is_bracket(r, b, HOLARCHY_PAIR)) continue;
            size_t f = 0;
            for (size_t x = 0; x < K; x++) f += (r->pair[b * K + x] != 0) + (r->two_sided ? (r->pair[x * K + b] != 0) : 0);
            if (most_r == NONE || f > follows) most_r = b, follows = f;
        }
        if (most_r != NONE) rest[most_r] = true;
    }
    size_t *after = nought(K * LEND_HDR, sizeof *after), *ap = after + K, *word = ap + K;
    bool *primary = nought(K, sizeof *primary);
    memcpy(primary, rest, K * sizeof *primary);
    for (size_t x = 0; x < K; x++) word[x] = sep[x] ? 0 : r->pair[*space * K + x];
    for (size_t p = 0; p < K; p++) {
        if (!primary[p]) continue;
        for (size_t x = 0; x < K; x++) ap[x] = sep[x] ? 0 : r->pair[p * K + x] + tri_sp[p * K + x];
        for (size_t b = 0; b < K; b++) {
            if (!sep[b] || b == *space || primary[b] || is_bracket(r, b, 1) || is_bracket(r, b, HOLARCHY_PAIR) || is_rest(r, b)) continue;
            bool right_space_punct = r->pair[b * K + *space] > (r->pair[*space * K + b] << 1);
            if (r->two_sided && sym_interior_veto(r, b, *space) && !right_space_punct) continue;
            size_t tb = 0, tp, ts;
            for (size_t x = 0; x < K; x++) tb += after[x] = sep[x] ? 0 : r->pair[b * K + x] + tri_sp[b * K + x];
            wide a = shares_apart(after, ap, K, &tp), c = shares_apart(after, word, K, &ts);
            if (tb && tp && ts && a * ts < c * tp) rest[b] = true;
            else if (r->two_sided && right_space_punct) {
                size_t tb2 = 0, tp2, ts2;
                for (size_t x = 0; x < K; x++) tb2 += after[x] = sep[x] ? 0 : tri_sp[b * K + x];
                wide a2 = shares_apart(after, ap, K, &tp2), c2 = shares_apart(after, word, K, &ts2);
                if (tb2 && tp2 && ts2 && a2 * ts2 < c2 * tp2) rest[b] = true;
            }
        }
    }
    free(s1), free(s2), free(den), free(order), free(num), free(seps), free(after), free(primary), free(tri_sp);
}

static void cut_read(Registers *r) {
    size_t K = r->kinds, space;
    bool *sep = nought(K + K, sizeof *sep), *rest = sep + K;
    cut_of(r, sep, rest, &space);
    bool same = !r->cut_short && r->was_any && space == r->was_space &&
                !memcmp(sep, r->was_sep, K * sizeof *sep) && !memcmp(rest, r->was_rest, K * sizeof *rest);
    bool moved = false;
    r->any_agreed = false;
    for (size_t b = 0; b < K; b++) {
        bool a = r->was_any && r->was_sep[b] && sep[b];
        moved |= a != r->agreed[b], r->agreed[b] = a, r->any_agreed |= a;
    }
    r->reads += moved;
    bool *rests = nought(K, sizeof *rests), cuts = false;
    for (size_t b = 0; b < K; b++) rests[b] = r->agreed[b] && rest[b] && r->was_any && r->was_rest[b], cuts |= sep[b];
    size_t space_agreed = space != NONE && r->agreed[space] ? space : NONE;
    r->settled = same && cuts, r->was_any = true, r->was_space = space;
    memcpy(r->was_sep, sep, K * sizeof *sep), memcpy(r->was_rest, rest, K * sizeof *rest);
    if (memcmp(r->agreed, r->sep, K * sizeof *sep) || memcmp(rests, r->rest, K * sizeof *rest)) {
        memcpy(r->sep, r->agreed, K * sizeof *sep), memcpy(r->rest, rests, K * sizeof *rest), r->space = space_agreed, r->any = false;
        for (size_t b = 0; b < K; b++) r->any |= r->sep[b];
    }
    free(sep), free(rests);
}

static bool read_boundaries(Registers *r) {
    size_t K = r->kinds, *next = nought(K, sizeof *next);
    for (size_t b = 0; b < K; b++) {
        if (r->rests && r->rests(r->rests_of, b)) next[b] = BOUND_REST_TAG;
        else if (r->bracket) next[b] = r->bracket(r->bracket_of, b);
    }
    bool moved = memcmp(next, r->said, K * sizeof *next) != 0;
    memcpy(r->said, next, K * sizeof *next), free(next);
    return moved;
}

void holarchy_registers_read(Holarchy *h) {
    Registers *r = h->binder;
    if (!r || !r->wants) return;
    r->wants = false;
    bool moved = read_boundaries(r) || !r->settled;
    if (!moved) {
        size_t K = r->kinds, space;
        bool *sep = nought(K + K, sizeof *sep), *rest = sep + K;
        cut_of(r, sep, rest, &space);
        moved = space != r->was_space || memcmp(sep, r->was_sep, K * sizeof *sep) || memcmp(rest, r->was_rest, K * sizeof *rest);
        free(sep);
    }
    if (moved) r->settled = false, cut_read(r);
}

static void text_kept(Registers *r, Reach *g, size_t pl, size_t sym) {
    if (!r->stride) r->stride = 1;
    if (pl % r->stride) return;
    size_t need = sample_need(r);
    if (!need) return;
    row_put(&g->text, sym), r->kept++;
    if (g->text.n - g->text_from > need) g->text_from++, r->kept--;
    if (g->text_from > need)
        memmove(g->text.at, g->text.at + g->text_from, (g->text.n - g->text_from) * sizeof *g->text.at), g->text.n -= g->text_from, g->text_from = 0;
    if (r->kept <= (need << 1) || r->stride >= r->n_reach) return;
    r->stride <<= 1;
    for (size_t p = r->stride >> 1; p < r->n_reach; p += r->stride) {
        Reach *q = &r->reach[p];
        r->kept -= q->text.n - q->text_from, free(q->text.at), q->text = (Row){0}, q->text_from = 0;
    }
}

static inline bool reg_frozen(const Registers *r) {
    size_t lo = (size_t)1 << (CHAR_BIT + CHAR_BIT + HOLARCHY_PAIR);
    return r->h && r->h->bulk_stream && r->any_agreed && r->space != NONE &&
           r->heard >= lo && (r->settled || r->heard >= (lo << HOLARCHY_PAIR));
}

static void reg_check_wants(Registers *r) {
    if (!r->next_check) r->next_check = 1;
    if (r->heard < r->next_check) return;
    while (r->next_check <= r->heard && r->next_check <= (SIZE_MAX >> 1)) r->next_check <<= 1;
    if (r->next_check <= r->heard) r->next_check = NONE;
    if (r->heard >= r->seen * r->seen * hold_places(r->seen)) r->wants = true;
}

static void bound_hear(Registers *r, size_t sym, bool learn) {
    Reach *g = reach_at(r, r->here);
    if (reg_lane_is_binary(r, r->here)) { g->y1 = g->y2 = NONE; g->apart = true; return; }
    if (sym - r->others < r->n_others || sym >= r->kinds) { g->apart = true; return; }
    if (!learn || !r->pair) return;
    size_t K = r->kinds;
    if (g->y1 != NONE) r->pair[g->y1 * K + sym]++;
    if (!r->seen_sym[sym]) r->seen_sym[sym] = true, r->seen++;
    r->count[sym]++, r->heard++, r->stat_heard++, r->laminar_fast++, r->laminar_total++;
    g->y2 = g->y1, g->y1 = sym, g->apart = false;
    text_kept(r, g, r->here, sym);
    reg_check_wants(r);
}

static void registers_snap(Registers *r, size_t n) {
    (void)n;
    if (!r) return;
    r->snap_count = r->pair && r->count && r->seen_sym && r->kinds > 0;
}

static void registers_hear_at(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to) {
    Registers *r = self;
    (void)n;
    if (!r->snap_count || reg_frozen(r)) return;
    size_t K = r->kinds;
    bool batch = (to - from) > 1 && K <= ((size_t)1 << CHAR_BIT);
    size_t lcnt[(size_t)1 << CHAR_BIT] = {0}, lpair_k[BOUND_CACHE_SZ], lpair_v[BOUND_CACHE_SZ] = {0};
    size_t dirty[BOUND_CACHE_SZ], nd = 0;
    for (size_t i = from; i < to; i++) {
        size_t s = sym[i], pl = place[i];
        Reach *g = &r->reach[pl];
        if (reg_lane_is_binary(r, pl)) { g->y1 = g->y2 = NONE; g->apart = true; g->laminar_done = false; continue; }
        if (s - r->others < r->n_others || s >= K) continue;
        if (!__atomic_load_n(&r->seen_sym[s], __ATOMIC_RELAXED) &&
            !__atomic_exchange_n(&r->seen_sym[s], true, __ATOMIC_RELAXED))
            __atomic_fetch_add(&r->seen, 1, __ATOMIC_RELAXED);
        if (batch) {
            if (g->y1 != NONE) {
                size_t pk = g->y1 * K + s, ps = (pk ^ (pk >> CHAR_BIT)) & (BOUND_CACHE_SZ - 1);
                if (!lpair_v[ps]) dirty[nd++] = ps;
                else if (lpair_k[ps] != pk) __atomic_fetch_add(&r->pair[lpair_k[ps]], lpair_v[ps], __ATOMIC_RELAXED), lpair_v[ps] = 0;
                lpair_k[ps] = pk, lpair_v[ps]++;
            }
            lcnt[s]++;
        } else {
            if (g->y1 != NONE) __atomic_fetch_add(&r->pair[g->y1 * K + s], 1, __ATOMIC_RELAXED);
            __atomic_fetch_add(&r->count[s], 1, __ATOMIC_RELAXED);
        }
        g->y2 = g->y1, g->y1 = s, g->apart = false, g->laminar_done = true;
    }
    if (batch) {
        for (size_t q = 0; q < K; q++) if (lcnt[q]) __atomic_fetch_add(&r->count[q], lcnt[q], __ATOMIC_RELAXED);
        for (size_t q = 0; q < nd; q++) __atomic_fetch_add(&r->pair[lpair_k[dirty[q]]], lpair_v[dirty[q]], __ATOMIC_RELAXED);
    }
}

static void registers_hear(void *self, size_t sym) { bound_hear(self, sym, true); }
static void registers_heed(void *self, size_t sym) { bound_hear(self, sym, false); }
static void registers_follow(void *self, size_t sym) { bound_hear(self, sym, false); }
static void registers_enter(void *self, size_t k) { ((Registers *)self)->here = k, (void)reach_at(self, k); }
static void registers_rest(void *self) { passage_rest(reach_at(self, ((Registers *)self)->here)); }
static bool registers_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    return (void)self, (void)tilt, (void)n_sym, (void)state, false;
}
static bool registers_says_at(void *self, size_t k, size_t *tilt, size_t n_sym, size_t *state) {
    return (void)self, (void)k, (void)tilt, (void)n_sym, (void)state, false;
}
static bool registers_priced(void *self) { return (void)self, false; }
static void registers_telling(void *self, bool many) { (void)self, (void)many; }

static void registers_hear_rest(void *self, size_t sym) {
    Registers *r = self;
    if (reg_lane_is_binary(r, r->here)) {
        Reach *g = reach_at(r, r->here);
        g->y1 = g->y2 = NONE; g->apart = true; g->laminar_done = false;
        return;
    }
    if (r->here < r->n_reach && r->reach[r->here].laminar_done) {
        Reach *g = &r->reach[r->here];
        g->laminar_done = false, r->heard++, r->stat_heard++, r->laminar_fast++, r->laminar_total++;
        text_kept(r, g, r->here, sym);
        reg_check_wants(r);
        return;
    }
    bound_hear(r, sym, true);
}

static void registers_hear_rest_all(void *self, size_t n, const size_t *place, const size_t *sym) {
    Registers *r = self;
    if (reg_frozen(r)) {
        r->heard += n, r->laminar_fast += n, r->laminar_total += n;
        if (n) r->here = place[n - 1];
        return;
    }
    for (size_t i = 0; i < n; i++) {
        size_t pl = place[i];
        if (reg_lane_is_binary(r, pl)) {
            Reach *g = reach_at(r, pl);
            g->y1 = g->y2 = NONE; g->apart = true; g->laminar_done = false;
            continue;
        }
        if (pl < r->n_reach && r->reach[pl].laminar_done) {
            Reach *g = &r->reach[pl];
            g->laminar_done = false, r->heard++, r->stat_heard++, r->laminar_fast++, r->laminar_total++;
            text_kept(r, g, pl, sym[i]);
            reg_check_wants(r);
            continue;
        }
        r->here = pl, bound_hear(r, sym[i], true);
    }
    if (n) r->here = place[n - 1];
}

void holarchy_registers_init(Registers *r, Holarchy *h) { *r = (Registers){.h = h, .stride = 1, .next_check = 1, .space = NONE, .was_space = NONE}; }
void holarchy_registers_set_lane_binary(Registers *r, const bool *mask, size_t n) {
    if (!r) return;
    r->ext_lane_binary = mask, r->ext_lane_binary_n = mask ? n : 0;
}

static void binder_room(Registers *r) {
    size_t K = r->kinds;
    if (r->pair || !K) return;
    r->pair = nought(K * K, sizeof *r->pair), r->count = nought(K, sizeof *r->count), r->seen_sym = nought(K, sizeof *r->seen_sym);
    r->sep = nought(K << HOLARCHY_PAIR, sizeof *r->sep), r->rest = r->sep + K, r->was_sep = r->rest + K, r->was_rest = r->was_sep + K;
    r->said = nought(K, sizeof *r->said), r->agreed = nought(K, sizeof *r->agreed);
    if (!r->stride) r->stride = 1;
}

void holarchy_registers_free(Registers *r) {
    for (size_t k = 0; k < r->n_reach; k++) free(r->reach[k].text.at);
    if (r->h && r->h->binder == r) r->h->binder = NULL;
    free(r->reach), free(r->pair), free(r->count), free(r->seen_sym), free(r->sep), free(r->said), free(r->agreed);
    free(r->cut_order), free(r->cut_cost), free(r->veto_in), free(r->veto_all);
    memset(r, 0, sizeof *r);
}

size_t holarchy_registers_units(const Registers *r) {
    return (r && r->h) ? r->h->res.frame.units_seen : 0;
}
size_t holarchy_registers_edges(const Registers *r, size_t *hits, size_t *tries) {
    if (!r || !r->h) { if (hits) *hits = 0; if (tries) *tries = 0; return 0; }
    const RelFrame *rf = &r->h->res.frame;
    if (hits) *hits = rf->obs_role_hits;
    if (tries) *tries = rf->obs_role_queries;
    return rf->obs_edges_born;
}

Knower holarchy_registers(Registers *r) {
    binder_room(r), (void)reach_at(r, 0), r->h->binder = r;
    return (Knower){r, registers_hear, registers_follow, registers_rest, registers_says, false, false, registers_heed, registers_enter,
                    registers_priced, registers_telling, registers_says_at, registers_hear_at, registers_hear_rest, registers_hear_rest_all};
}

/* ---- the holarchy saved and loaded, between moments: every level's medium (brought back from the card for it), runs and places,
 * the places' lendings, the hold and the counts by run; its knowers are the caller's to save ---------------------------------- */

static void put(FILE *f, const void *p, size_t bytes) {
    if (bytes && fwrite(p, 1, bytes, f) != bytes) refuse("a holarchy saved");
}
static void get(FILE *f, void *p, size_t bytes) {
    if (bytes && fread(p, 1, bytes, f) != bytes) refuse("a holarchy loaded");
}
static void put_n(FILE *f, size_t n) { put(f, &n, sizeof n); }
static size_t get_n(FILE *f) {
    size_t n;
    get(f, &n, sizeof n);
    return n;
}
static void put_run(FILE *f, const void *p, size_t n, size_t each) { put_n(f, n), put(f, p, hold_product(n, each, "a run saved")); }
static void *get_run(FILE *f, size_t *n, size_t each) {
    *n = get_n(f);
    void *p = nought(*n + 1, each);
    get(f, p, hold_product(*n, each, "a run loaded"));
    return p;
}

enum : word { PACK_NONE = UINT_MAX, PACK_SEEN = UINT_MAX - 1 };
static inline bool fits_pack(size_t v) { return v < PACK_SEEN || v == NONE || v == UNIT_SEEN_ONCE; }
static inline word to_pack(size_t v) { return v == NONE ? PACK_NONE : v == UNIT_SEEN_ONCE ? PACK_SEEN : (word)v; }
static inline size_t from_pack(word v) { return v == PACK_NONE ? NONE : v == PACK_SEEN ? UNIT_SEEN_ONCE : (size_t)v; }

static void put_sz_packed(FILE *f, const size_t *a, size_t n) {
    put_n(f, n);
    if (!n) return;
    bool ok = true;
    for (size_t i = 0; i < n && ok; i++) ok = fits_pack(a[i]);
    unsigned char w = (unsigned char)(ok ? sizeof(word) : sizeof(size_t));
    put(f, &w, 1);
    if (ok) {
        word *b = nought(n, sizeof *b);
        for (size_t i = 0; i < n; i++) b[i] = to_pack(a[i]);
        put(f, b, hold_product(n, sizeof *b, "packed run saved"));
        free(b);
    } else put(f, a, hold_product(n, sizeof *a, "a run saved"));
}
static size_t *get_sz_packed(FILE *f, size_t *n) {
    *n = get_n(f);
    size_t *a = nought(*n + 1, sizeof *a);
    if (!*n) return a;
    unsigned char w = 0;
    get(f, &w, 1);
    if (w == sizeof(word)) {
        word *b = nought(*n, sizeof *b);
        get(f, b, hold_product(*n, sizeof *b, "packed run loaded"));
        for (size_t i = 0; i < *n; i++) a[i] = from_pack(b[i]);
        free(b);
    } else if (w == sizeof(size_t)) get(f, a, hold_product(*n, sizeof *a, "a run loaded"));
    else refuse("an unknown packed width");
    return a;
}
static void put_sparse_units(FILE *f, const size_t *a, size_t n) {
    size_t live = 0, q = 0;
    bool ok = n < PACK_SEEN;
    for (size_t i = 0; i < n; i++) if (a[i]) { live++; if (!fits_pack(a[i])) ok = false; }
    put_n(f, live);
    if (!live) return;
    unsigned char w = (unsigned char)(ok ? sizeof(word) : sizeof(size_t));
    put(f, &w, 1);
    if (ok) {
        word *b = nought(live << 1, sizeof *b);
        for (size_t i = 0; i < n; i++) if (a[i]) b[q++] = (word)i, b[q++] = to_pack(a[i]);
        put(f, b, hold_product(live << 1, sizeof *b, "unit nodes saved")), free(b);
    } else {
        size_t *b = nought(live << 1, sizeof *b);
        for (size_t i = 0; i < n; i++) if (a[i]) b[q++] = i, b[q++] = a[i];
        put(f, b, hold_product(live << 1, sizeof *b, "unit nodes saved")), free(b);
    }
}
static void get_sparse_units(FILE *f, size_t *a, size_t n) {
    memset(a, 0, hold_product(n, sizeof *a, "unit nodes"));
    size_t live = get_n(f);
    if (!live) return;
    unsigned char w = 0;
    get(f, &w, 1);
    if (w != sizeof(word) && w != sizeof(size_t)) refuse("an unknown unit width");
    void *raw = nought(live << 1, w);
    get(f, raw, hold_product(live << 1, w, "unit nodes loaded"));
    for (size_t i = 0; i < live; i++) {
        size_t u = w == sizeof(word) ? ((word *)raw)[i << 1] : ((size_t *)raw)[i << 1];
        size_t v = w == sizeof(word) ? from_pack(((word *)raw)[(i << 1) + 1]) : ((size_t *)raw)[(i << 1) + 1];
        if (u >= n) refuse("a unit past its level");
        a[u] = v;
    }
    free(raw);
}
static void put_delta_gone(FILE *f, const size_t *a, size_t n) {
    enum : size_t { VB = CHAR_BIT - 1, VH = (size_t)1 << VB, VL = VH - 1 };
    put_n(f, n);
    if (!n) return;
    unsigned char *buf = nought(hold_product(n, sizeof(size_t) + (1 << 1), "gone buf"), 1);
    size_t len = 0, prev = 0;
    for (size_t i = 0; i < n; i++) {
        size_t cur = a[i], d = cur >= prev ? ((cur - prev) << 1) : (((prev - cur) << 1) | 1);
        prev = cur;
        do {
            size_t lo = d & VL;
            d >>= VB;
            buf[len++] = (unsigned char)(lo | (d ? VH : 0));
        } while (d);
    }
    put_run(f, buf, len, 1);
    free(buf);
}
static size_t *get_delta_gone(FILE *f, size_t *n) {
    enum : size_t { VB = CHAR_BIT - 1, VH = (size_t)1 << VB, VL = VH - 1 };
    *n = get_n(f);
    size_t *a = nought(*n + 1, sizeof *a);
    if (!*n) return a;
    size_t blen = 0;
    unsigned char *buf = get_run(f, &blen, 1);
    size_t at = 0, prev = 0;
    for (size_t i = 0; i < *n; i++) {
        size_t d = 0, sh = 0;
        for (;;) {
            if (at >= blen || sh >= SPAN_PLACES) refuse("a gone delta past its bound");
            unsigned char b = buf[at++];
            d |= (size_t)(b & VL) << sh;
            if (!(b & VH)) break;
            sh += VB;
        }
        prev = (d & 1) ? (prev - (d >> 1)) : (prev + (d >> 1));
        a[i] = prev;
    }
    free(buf);
    return a;
}

static void runs_saved(FILE *f, const Runs *R) {
    enum : size_t { SP_F = (1 << (1 << 1)) + (1 << 1) };
    put_n(f, R->n_nodes);
    if (R->n_nodes) {
        bool ok = true;
        for (size_t i = 0; i < R->n_nodes && ok; i++) {
            const Spelling *s = &R->node[i];
            ok = fits_pack(s->parent) && fits_pack(s->sym) && fits_pack(s->kid_off) &&
                 fits_pack(s->kid_len) && fits_pack(s->kid_cap) && fits_pack(s->n);
        }
        unsigned char w = (unsigned char)(ok ? sizeof(word) : sizeof(size_t));
        put(f, &w, 1);
        if (ok) {
            word *b = nought(hold_product(R->n_nodes, SP_F, "runs saved"), sizeof *b);
            for (size_t i = 0; i < R->n_nodes; i++) {
                const Spelling *s = &R->node[i];
                size_t o = i * SP_F;
                b[o] = to_pack(s->parent), b[o + 1] = to_pack(s->sym);
                b[o + (1 << 1)] = to_pack(s->kid_off), b[o + (1 << 1) + 1] = to_pack(s->kid_len);
                b[o + (1 << (1 << 1))] = to_pack(s->kid_cap), b[o + (1 << (1 << 1)) + 1] = to_pack(s->n);
            }
            put(f, b, hold_product(hold_product(R->n_nodes, SP_F, "runs saved"), sizeof *b, "runs saved"));
            free(b);
        } else put(f, R->node, hold_product(R->n_nodes, sizeof *R->node, "runs saved"));
    }
    put_sz_packed(f, R->kid, R->n_kid), put_sz_packed(f, R->gone, R->n_gone);
}
static void runs_loaded(FILE *f, Runs *R) {
    enum : size_t { SP_F = (1 << (1 << 1)) + (1 << 1) };
    runs_free(R);
    R->n_nodes = get_n(f), R->node_cap = R->n_nodes + 1;
    R->node = nought(R->node_cap, sizeof *R->node);
    if (R->n_nodes) {
        unsigned char w = 0;
        get(f, &w, 1);
        if (w == sizeof(word)) {
            word *b = nought(hold_product(R->n_nodes, SP_F, "runs loaded"), sizeof *b);
            get(f, b, hold_product(hold_product(R->n_nodes, SP_F, "runs loaded"), sizeof *b, "runs loaded"));
            for (size_t i = 0; i < R->n_nodes; i++) {
                size_t o = i * SP_F;
                R->node[i] = (Spelling){from_pack(b[o]), from_pack(b[o + 1]),
                                        from_pack(b[o + (1 << 1)]), from_pack(b[o + (1 << 1) + 1]),
                                        from_pack(b[o + (1 << (1 << 1))]), from_pack(b[o + (1 << (1 << 1)) + 1])};
            }
            free(b);
        } else if (w == sizeof(size_t)) get(f, R->node, hold_product(R->n_nodes, sizeof *R->node, "runs loaded"));
        else refuse("an unknown spelling width");
    }
    R->kid = get_sz_packed(f, &R->n_kid), R->kid_cap = R->n_kid + 1;
    R->gone = get_sz_packed(f, &R->n_gone), R->gone_cap = R->n_gone + 1;
}
static void lendings_saved(FILE *f, const Lending *g, size_t n) { /* field by field: a state is written the same each time it is the same */
    put_n(f, n);
    for (size_t j = 0; j < n; j++) {
        size_t lh[] = {g[j].span, g[j].at, g[j].dead, g[j].held};
        put(f, lh, sizeof lh), runs_saved(f, &g[j].runs);
    }
}
static Lending *lendings_loaded(FILE *f, size_t *n, size_t *cap) {
    *n = get_n(f), *cap = *n ? *n + 1 : 0;
    Lending *g = *n ? nought(*cap, sizeof *g) : NULL; /* none: a place parked takes her own (park), and so its room is not lost */
    for (size_t j = 0; j < *n; j++) {
        size_t lh[LG_WORDS];
        get(f, lh, sizeof lh), g[j] = (Lending){.span = lh[LG_SPAN], .at = lh[LG_AT], .dead = lh[LG_DEAD], .held = lh[LG_HELD]}, runs_loaded(f, &g[j].runs);
        g[j].runs.flat_root = true, runs_rebuild_root(&g[j].runs);
    }
    return g;
}

/* What the head and the levels leave out: the binder's cut as level 0 last took it, the last unit level 1 heard at her place, each
 * of level 1's ports' first letter, the units the lendings took while she said, and where her writing stood. */
static void holarchy_more(Io *io, Holarchy *h) {
    io_size(io, &h->cut0_of), io_run(io, &h->cut0, &h->n_cut0, &h->cut0_cap, sizeof *h->cut0);
    io_size(io, &h->last_unit), io_run(io, &h->first, &h->n_first, &h->first_cap, sizeof *h->first);
    io_size(io, &h->wrote_from), io_run(io, &h->wrote, &h->n_wrote, &h->wrote_cap, sizeof *h->wrote);
    if (!io->out) free(h->wrote_in), h->wrote_in = NULL;
    io_fixed(io, &h->wrote_in, h->n_wrote, sizeof *h->wrote_in);
    if (!io->out) h->wrote_in = resized(h->wrote_in, h->wrote_cap, sizeof *h->wrote_in); /* its room the units' (holarchy_say) */
    io_size(io, &h->said_class), io_size(io, &h->said_units), io_bool(io, &h->writing), io_bool(io, &h->say_began);
}

static bool runs_trim_for_save(Runs *R) {
    if (!R || !R->n_nodes || R->symbols) return false;
    bool trimmed = false;
    size_t hi = 1;
    for (size_t x = 1; x < R->n_nodes; x++)
        if (R->node[x].parent != NONE) hi = x + 1;
    if (hi < R->n_nodes) {
        R->n_nodes = hi;
        size_t w = 0;
        for (size_t i = 0; i < R->n_gone; i++)
            if (R->gone[i] < hi) R->gone[w++] = R->gone[i];
        R->n_gone = w;
        trimmed = true;
    }
    size_t live_kids = 0;
    for (size_t x = 0; x < R->n_nodes; x++)
        if (!x || R->node[x].parent != NONE) live_kids += R->node[x].kid_len;
    if (R->n_kid > live_kids + (live_kids >> 1) && R->n_kid > ((size_t)1 << CHAR_BIT)) {
        size_t *nk = nought(live_kids ? live_kids : 1, sizeof *nk), at = 0;
        for (size_t x = 0; x < R->n_nodes; x++) {
            Spelling *sp = &R->node[x];
            if (x && sp->parent == NONE) { sp->kid_off = 0, sp->kid_len = 0, sp->kid_cap = 0; continue; }
            if (sp->kid_len) memcpy(nk + at, R->kid + sp->kid_off, sp->kid_len * sizeof *nk);
            sp->kid_off = at, sp->kid_cap = sp->kid_len, at += sp->kid_len;
        }
        free(R->kid);
        R->kid = nk, R->n_kid = at, R->kid_cap = live_kids ? live_kids : 1;
        trimmed = true;
    }
    return trimmed;
}

static bool runs_repack_tombstones(Holarchy *h, size_t k) {
    Level *L = &h->lv[k];
    Runs *R = &L->runs;
    if (!R->n_nodes || R->symbols || R->n_gone <= (R->n_nodes >> (1 + 1))) return false;
    runs_drop_column(R);
    size_t n = R->n_nodes, live = 1;
    size_t *map = nought(n, sizeof *map);
    map[0] = 0;
    for (size_t x = 1; x < n; x++) map[x] = R->node[x].parent != NONE ? live++ : NONE;
    if (live == n) { free(map); return false; }
    Spelling *nn = nought(live + 1, sizeof *nn);
    for (size_t x = 0; x < n; x++) {
        if (map[x] == NONE) continue;
        Spelling sp = R->node[x];
        if (x) sp.parent = map[sp.parent];
        for (size_t i = 0; i < sp.kid_len; i++) R->kid[sp.kid_off + i] = map[R->kid[sp.kid_off + i]];
        nn[map[x]] = sp;
    }
    free(R->node);
    R->node = nn, R->n_nodes = live, R->node_cap = live + 1, R->n_gone = 0;
    for (size_t u = 0; u < L->n_units; u++)
        if (L->unit_node[u]) L->unit_node[u] = map[L->unit_node[u]];
    if (L->at < n && map[L->at] != NONE) L->at = map[L->at];
    for (size_t p = 0; p < L->n_places; p++)
        if (L->places[p].at < n && map[L->places[p].at] != NONE) L->places[p].at = map[L->places[p].at];
    if (!k && h->counted_cap) {
        size_t *nt = nought(live + 1, sizeof *nt), *ne = nought(live + 1, sizeof *ne);
        for (size_t x = 0; x < n && x < h->counted_cap; x++)
            if (map[x] != NONE) nt[map[x]] = h->through[x], ne[map[x]] = h->ended[x];
        free(h->through), free(h->ended);
        h->through = nt, h->ended = ne, h->counted_cap = live;
    }
    free(map);
    if (R->flat_root) runs_rebuild_root(R);
    return true;
}

bool holarchy_reap_dead_ports(Holarchy *h) {
    bool trimmed = false;
    for (size_t k = 1; k < h->n; k++) {
        const Level *below = &h->lv[k - 1];
        if ((h->lv[k].quotient_ports && k == HOLARCHY_PAIR) || !below->n_units || !h->lv[k].m.n_ports || h->lv[k].m.laid.card) continue;
        bool *dead = nought(below->n_units, sizeof *dead);
        bool any_dead = false;
        for (size_t u = 0; u < below->n_units; u++) if (!below->unit_node[u]) dead[u] = true, any_dead = true;
        if (any_dead && simplex_reap_dead_ports(&h->lv[k].m, dead, below->n_units)) trimmed = true;
        free(dead);
    }
    return trimmed;
}

void holarchy_save(Holarchy *h, void *file) {
    holarchy_flush_upper(h);
    FILE *f = file;
    Card *card = h->lv[0].m.laid.parent_card;
    if (card) holarchy_lay(h, NULL);
    bool trimmed = false;
    for (size_t k = 0; k < h->n; k++) {
        if (runs_repack_tombstones(h, k)) trimmed = true;
        if (runs_trim_for_save(&h->lv[k].runs)) trimmed = true;
    }
    if (holarchy_reap_dead_ports(h)) trimmed = true;
    if (trimmed) holarchy_bump_spell_cache(h);
    size_t save_p = h->n_places;
    for (size_t k = 0; k < h->n; k++) if (h->lv[k].n_places > save_p) save_p = h->lv[k].n_places;
    while (save_p > h->here + 1) {
        size_t p = save_p - 1;
        bool emp = p >= h->n_places || (!h->places[p].n_lending && !h->places[p].prompt_at);
        for (size_t k = 0; k < h->n && emp; k++) {
            if (p >= h->lv[k].n_places) continue;
            const Run *r = &h->lv[k].places[p];
            emp = !r->at && !r->held && !r->heard && !r->prev && !r->turned;
        }
        if (!emp) break;
        save_p--;
    }
    size_t hp_save = save_p < h->n_places ? save_p : h->n_places;
    size_t head[] = {h->n, h->here, hp_save, h->held, h->written, h->prompt_at, h->counted_cap, h->units, h->letters, h->asked_from, h->asked_names};
    put_run(f, head, sizeof head / sizeof *head, sizeof *head);
    for (size_t k = 0; k < h->n; k++) {
        const Level *L = &h->lv[k];
        size_t lp_save = save_p < L->n_places ? save_p : L->n_places;
        size_t lh[] = {L->n_units, L->at, L->held, L->heard, L->most, lp_save, L->cuts, L->stretched};
        put_run(f, lh, sizeof lh / sizeof *lh, sizeof *lh), simplex_save(&L->m, f);
        if (h->passed) h->passed(f);
        runs_saved(f, &L->runs);
        if (h->passed) h->passed(f);
        put_sparse_units(f, L->unit_node, L->n_units), put(f, L->places, lp_save * sizeof *L->places);
        put_delta_gone(f, L->unit_gone, L->n_unit_gone), put_sz_packed(f, L->unit_wait, L->n_unit_wait);
    }
    lendings_saved(f, h->lending, h->n_lending);
    for (size_t p = 0; p < hp_save; p++) lendings_saved(f, h->places[p].lending, h->places[p].n_lending), put_n(f, h->places[p].prompt_at);
    put_sz_packed(f, h->through, h->counted_cap), put_sz_packed(f, h->ended, h->counted_cap);
    if (h->passed) h->passed(f);
    hold_save(&h->hold, f);
    holarchy_more(&(Io){f, true}, h);
    if (card) holarchy_lay(h, card);
}

void holarchy_load(Holarchy *h, void *file) {
    resonance_invalidate(&h->res);
    crossing_free(&h->crossing);
    FILE *f = file; /* into a holarchy made as the saved one was (holarchy_init, holarchy_surfaces), laid
                                             * on the card again where it is laid */
    Card *card = h->lv[0].m.laid.parent_card;
    if (card) holarchy_lay(h, NULL);
    h->spell_cache_uid = ++e33_spell_uid;
    h->heard0_hi = true, h->cut0_safe = false, h->cut0_safe_of = 0, h->cut0_safe_tp = 0;
    size_t n_head, *head = get_run(f, &n_head, sizeof(size_t));
    if (n_head != H_HEAD_WORDS || !head[H_N]) refuse("a holarchy saved otherwise");
    size_t saved_levels = head[0];
    while (h->n < saved_levels) holarchy_grow_level(h);
    while (h->n > saved_levels) {
        Level *L = &h->lv[--h->n];
        level_free_uw(L);
        simplex_free(&L->m), runs_free(&L->runs), free(L->unit_node), free(L->unit_gone), free(L->unit_wait), free(L->places), free(L->out), free(L->cut), free(L->begun);
    }
    h->here = head[H_HERE], h->held = head[H_HELD], h->written = head[H_WRITTEN], h->prompt_at = head[H_PROMPT_AT];
    h->counted_cap = head[H_COUNTED_CAP], h->units = head[H_UNITS], h->letters = head[H_LETTERS];
    h->asked_from = head[H_ASKED_FROM], h->asked_names = head[H_ASKED_NAMES];
    size_t n_places = head[H_PLACES];
    free(head);
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        size_t n_lh, *lh = get_run(f, &n_lh, sizeof(size_t));
        L->n_units = lh[LH_UNITS], L->at = lh[LH_AT], L->held = lh[LH_HELD], L->heard = lh[LH_HEARD], L->most = lh[LH_MOST];
        L->n_places = lh[LH_PLACES], L->cuts = lh[LH_CUTS], L->stretched = lh[LH_STRETCHED];
        free(lh), simplex_load(&L->m, f);
        if (h->passed) h->passed(f);
        runs_loaded(f, &L->runs);
        L->runs.flat_root = true; runs_rebuild_root(&L->runs);
        if (h->passed) h->passed(f);
        L->unit_cap = L->n_units + 1, L->unit_node = resized(L->unit_node, L->unit_cap, sizeof *L->unit_node), get_sparse_units(f, L->unit_node, L->n_units);
        L->places_cap = L->n_places + 1, L->places = resized(L->places, L->places_cap, sizeof *L->places), get(f, L->places, L->n_places * sizeof *L->places);
        free(L->unit_gone), L->unit_gone = get_delta_gone(f, &L->n_unit_gone), L->unit_gone_cap = L->n_unit_gone + 1;
        free(L->unit_wait), L->unit_wait = get_sz_packed(f, &L->n_unit_wait), L->unit_wait_cap = L->n_unit_wait + 1;
    }
    lendings_free(h->lending, h->n_lending), h->lending = lendings_loaded(f, &h->n_lending, &h->lending_cap);
    for (size_t p = 0; p < h->n_places; p++) lendings_free(h->places[p].lending, h->places[p].n_lending);
    free(h->places), h->n_places = n_places, h->places_cap = n_places + 1, h->places = nought(h->places_cap, sizeof *h->places);
    for (size_t p = 0; p < n_places; p++) h->places[p].lending = lendings_loaded(f, &h->places[p].n_lending, &h->places[p].lending_cap), h->places[p].prompt_at = get_n(f);
    size_t n_th = 0, n_en = 0;
    free(h->through), h->through = get_sz_packed(f, &n_th);
    free(h->ended), h->ended = get_sz_packed(f, &n_en);
    if (n_th != h->counted_cap || n_en != h->counted_cap) refuse("counted runs of the wrong length");
    if (h->passed) h->passed(f);
    hold_load(&h->hold, f), holarchy_more(&(Io){f, false}, h);
    if (card) holarchy_lay(h, card);
}

/* ---- BoundaryCutter serialized (< 600 KB for K = 256) ---- */

static void io_sample(Io *io, Reach *g, size_t K) {
    size_t len = io->out ? (g->text.n - g->text_from) : 0;
    io_size(io, &len);
    if (!io->out) free(g->text.at), g->text = (Row){0}, g->text_from = 0;
    if (!len) return;
    if (K <= ((size_t)1 << CHAR_BIT)) {
        unsigned char *buf = nought(len, sizeof *buf);
        if (io->out) {
            for (size_t i = 0; i < len; i++) buf[i] = (unsigned char)g->text.at[g->text_from + i];
            io_bytes(io, buf, len);
        } else {
            io_bytes(io, buf, len);
            g->text.at = nought(len, sizeof *g->text.at), g->text.n = g->text.cap = len;
            for (size_t i = 0; i < len; i++) g->text.at[i] = buf[i];
        }
        free(buf);
    } else {
        if (!io->out) g->text.at = nought(len, sizeof *g->text.at), g->text.n = g->text.cap = len;
        size_t *p = io->out ? g->text.at + g->text_from : g->text.at;
        io_fixed(io, &p, len, sizeof *p);
        if (!io->out) g->text.at = p;
    }
}

void holarchy_scope_io(Io *io, Holarchy *h) {
    ScopeTable *st = &h->scope_tab;
    char tag[] = "scope1";
    io_bytes(io, tag, sizeof tag);
    if (memcmp(tag, "scope1", sizeof tag)) refuse("an unknown scope table");
    if (!io->out) holarchy_scope_free(st);
    size_t *w[] = {&st->n_portals, &st->next_scope_id, &st->obs_closes, &st->obs_exports_promoted,
                   &st->obs_slots_retired, &st->obs_mp_violations, &st->obs_defect_sum_q16,
                   &st->obs_refine_splits, &st->obs_backoffs, &st->schur_resid_len};
    for (size_t i = 0; i < sizeof w / sizeof *w; i++) io_size(io, w[i]);
    if (st->n_portals) {
        if (!io->out) st->portals = nought(st->n_portals, sizeof *st->portals), st->portals_cap = st->n_portals;
        io_fixed(io, &st->portals, st->n_portals, sizeof *st->portals);
    }
    if (!io->out) st->len = st->depth = 0, st->last_portal_idx = NONE, st->audit_pending = false;
}

void holarchy_quot_io(Io *io, Holarchy *h) {
    char tag[] = "quot1";
    io_bytes(io, tag, sizeof tag);
    if (memcmp(tag, "quot1", sizeof tag)) refuse("an unknown quotient table");
    size_t n_lv = h->n;
    io_size(io, &n_lv);
    for (size_t k = 0; k < n_lv; k++) {
        bool qp = k < h->n ? h->lv[k].quotient_ports : false;
        io_bool(io, &qp);
        if (!io->out && k < h->n) h->lv[k].quotient_ports = qp;
    }
    size_t *qw[] = {&h->quot_stats.q_l2_vocab, &h->quot_stats.q_l2_tokens, &h->quot_stats.q_l2_comp_ratio_q16,
                    &h->quot_stats.q_l2_hapax_pm, &h->quot_stats.q_l2_depth2_pm, &h->quot_stats.q_l1_l2_tpow_pm,
                    &h->quot_stats.q_fiber_kl_q16, &h->quot_stats.q_l2_ablate_hit, &h->q_lit_n};
    for (size_t i = 0; i < sizeof qw / sizeof *qw; i++) io_size(io, qw[i]);
    if (!io->out) {
        free(h->q_lit_unit), free(h->q_lit_id);
        h->q_lit_unit = h->q_lit_id = NULL, h->q_lit_cap = h->q_lit_u_cap = h->q_ctx_len = 0;
    }
    if (h->q_lit_n) {
        io_fixed(io, &h->q_lit_unit, h->q_lit_n, sizeof *h->q_lit_unit);
        if (!io->out) {
            h->q_lit_cap = h->q_lit_n;
            size_t max_u = 0;
            for (size_t i = 0; i < h->q_lit_n; i++) if (h->q_lit_unit[i] >= max_u) max_u = h->q_lit_unit[i] + 1;
            if (max_u) {
                h->q_lit_id = nought(max_u, sizeof *h->q_lit_id), h->q_lit_u_cap = max_u;
                for (size_t u = 0; u < max_u; u++) h->q_lit_id[u] = NONE;
                for (size_t i = 0; i < h->q_lit_n; i++) h->q_lit_id[h->q_lit_unit[i]] = i;
            }
        }
    }
}

void holarchy_registers_io(Io *io, Registers *r) {
    io_word(io, "boundary");
    size_t K = r->kinds;
    io_size(io, &K);
    if (K != r->kinds) refuse("a binder of other kinds");
    bool room = r->pair != NULL;
    io_bool(io, &room);
    if (room && !io->out) binder_room(r);
    if (room) {
        io_sparse_sizes(io, &r->pair, K * K);
        io_fixed(io, &r->count, K, sizeof *r->count), io_bytes(io, r->seen_sym, K * sizeof *r->seen_sym);
        io_bytes(io, r->sep, (K << HOLARCHY_PAIR) * sizeof *r->sep);
        io_fixed(io, &r->said, K, sizeof *r->said), io_bytes(io, r->agreed, K * sizeof *r->agreed);
    }
    if (!io->out) { r->stat_heard = 0; if (room) for (size_t b = 0; b < K; b++) r->stat_heard += r->count[b]; }
    size_t *word[] = {&r->heard, &r->seen, &r->next_check, &r->stride, &r->kept, &r->space, &r->was_space, &r->reads, &r->here, &r->cut_k};
    for (size_t i = 0; i < sizeof word / sizeof *word; i++) io_size(io, word[i]);
    bool *truth[] = {&r->settled, &r->wants, &r->any, &r->was_any, &r->any_agreed, &r->cut_short};
    for (size_t i = 0; i < sizeof truth / sizeof *truth; i++) io_bool(io, truth[i]);
    size_t reaches = r->n_reach, live = 0;
    if (io->out) for (size_t k = 0; k < reaches; k++)
        live += (r->reach[k].text.n > r->reach[k].text_from || r->reach[k].y1 != NONE || r->reach[k].y2 != NONE || r->reach[k].apart);
    io_size(io, &reaches), io_size(io, &live);
    if (live > reaches) refuse("binder reaches past its bound");
    if (!io->out) {
        for (size_t k = 0; k < r->n_reach; k++) free(r->reach[k].text.at);
        free(r->reach), r->reach = nought(reaches + 1, sizeof *r->reach), r->n_reach = reaches;
        for (size_t k = 0; k < reaches; k++) r->reach[k] = (Reach){.y1 = NONE, .y2 = NONE};
        if (!r->stride) r->stride = 1;
    }
    for (size_t i = 0, k = 0; i < live; i++) {
        if (io->out) while (k < reaches && r->reach[k].text.n == r->reach[k].text_from &&
                            r->reach[k].y1 == NONE && r->reach[k].y2 == NONE && !r->reach[k].apart) k++;
        size_t idx = k++;
        io_size(io, &idx);
        if (idx >= reaches) refuse("a binder reach past its bound");
        Reach *g = &r->reach[idx];
        io_sample(io, g, K), io_size(io, &g->y1), io_size(io, &g->y2), io_bool(io, &g->apart);
    }
    io_run(io, &r->cut_order, &r->n_cut_order, NULL, sizeof *r->cut_order);
    io_run(io, &r->cut_cost, &r->n_cut_cost, NULL, sizeof *r->cut_cost);
    bool vetoes = r->veto_in != NULL;
    io_bool(io, &vetoes);
    if (vetoes) io_fixed(io, &r->veto_in, K, sizeof *r->veto_in), io_fixed(io, &r->veto_all, K, sizeof *r->veto_all);
    if (vetoes && !io->out) r->veto_cap = K + 1;
}
