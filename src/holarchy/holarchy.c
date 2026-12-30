/* holarchy.c: levels of the medium (holarchy.h). */
#include "holarchy/holarchy.h"
#include "holarchy/recurrence.h"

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

typedef struct {
    Agreement vote;
    size_t site, weight;
} PassageEdge;

typedef struct LocalSpelling {
    Runs runs;
    PassageEdge *edge;
    size_t cap;
    size_t *path, room;
    Agreement *vote;
    size_t ports;
} LocalSpelling;

static void forget_crossing(Holarchy *h) {
    crossing_free(&h->crossing);
    LocalSpelling *b = h->local;
    if (!b) return;
    runs_free(&b->runs);
    free(b->edge), free(b->path), free(b->vote), free(b);
    h->local = NULL;
}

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
    h->lv = room_for(h->lv, &h->cap, levels ? levels : 1, sizeof *h->lv);
    h->n = levels ? levels : 1;
    for (size_t k = 0; k < h->n; k++) {
        level_init(&h->lv[k]), h->lv[k].m.forgets = k != 0; /* above the bottom, units' numbers are named again */
        h->lv[k].runs.flat_root = true;
    }
    hold_init(&h->hold);
    coset_init(&h->cosets);
    simplex_init(&h->coset_m, NULL);
    resonance_init(&h->res);
    h->coset_last = NONE;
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


void holarchy_free(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        simplex_free(&L->m), runs_free(&L->runs), free(L->unit_node), free(L->unit_gone), free(L->unit_wait), free(L->places), free(L->out), free(L->cut), free(L->begun);
    }
    free(h->lv), free(h->tilt), free(h->drawn), free(h->first), free(h->lt), free(h->cut0);
    lendings_free(h->lending, h->n_lending);
    for (size_t p = 0; p < h->n_places; p++) lendings_free(h->places[p].lending, h->places[p].n_lending);
    for (size_t c = 0; c < h->n_scratch; c++) free(h->scratch[c].spell), free(h->scratch[c].out);
    free(h->places), free(h->scratch), free(h->knower), free(h->above), free(h->told), free(h->wrote), free(h->wrote_in);
    free(h->beside), free(h->tilts), free(h->said_at), free(h->said_state), free(h->forbid);
    free(h->through), free(h->ended), free(h->said_drawn), free(h->v_ground), free(h->v_held), saying_free(&h->said);
    resonance_free(&h->res), forget_crossing(h), hold_free(&h->hold);
    coset_free(&h->cosets), simplex_free(&h->coset_m);
    memset(h, 0, sizeof *h);
}

/* The unit the run at `at` is, named if new. */
static size_t unit_of(const Holarchy *h, Level *L, size_t at) {
    size_t k = (size_t)(L - h->lv);
    const Simplex *above = k + 1 < h->n ? &h->lv[k + 1].m : NULL;
    if (L->runs.node[at].n == NONE) {
        if (!h->asking && L->n_unit_gone) { /* a unit let go named again (never in a frozen question) */
            size_t u = L->unit_gone[--L->n_unit_gone];
            if (CHECKED && above && !above->laid.card && simplex_port_holders(above, u)) refuse("a unit's number named again while the level above holds it");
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
    sc->out = room_for(sc->out, &sc->out_cap, sc->n_out + (a->kid_len << 1) + 1 + 1 + 1, sizeof *sc->out);
    size_t *r = sc->out + sc->n_out, *port = r + 1 + 1 + 1, n = 0;
    for (size_t k = 0; k < a->kid_len; k++) {
        const Spelling *u = &g->runs.node[g->runs.kid[a->kid_off + k]];
        if (!u->n || u->sym >= m->port_of_len || m->port_of[u->sym] == NONE) continue;
        size_t at = n++, p = m->port_of[u->sym];
        for (; at && port[at - 1] > p; at--) port[at] = port[at - 1], port[a->kid_len + at] = port[a->kid_len + at - 1];
        port[at] = p, port[a->kid_len + at] = u->n;
    }
    if (!n) return;
    memmove(port + n, port + a->kid_len, n * sizeof *port); /* the masses right after the ports */
    r[0] = i, r[1] = j, r[1 + 1] = n, sc->n_out += (n << 1) + 1 + 1 + 1;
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

void holarchy_know_above(Holarchy *h, Knower k) {
    h->above = room_for(h->above, &h->above_cap, h->n_above + 1, sizeof *h->above);
    h->above[h->n_above++] = k, h->knows_above = true;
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

/* ---- the class held, told to the letters as she says ---------------------------------------------------------------------- */

/* Class c is held as she says (NONE: none): its paying units laid on level 0's runs with their bags, weighed by their counts. */
static void hold_class(Holarchy *h, size_t c) {
    h->said_class = c;
    if (h->said_drawn_cap) memset(h->said_drawn, 0, h->said_drawn_cap * sizeof *h->said_drawn);
    saying_clear(&h->said, c == NONE ? 0 : hold_bag(&h->hold, c, NONE, 0));
    if (c == NONE) return;
    ClassCursor cursor = {0};
    Tilt t;
    while (hold_member(&h->hold,c,&cursor,&t))
        saying_lay(&h->said,h,t.sym,NONE,hold_full_bag(&h->hold,t));
}

static size_t separator_unit(const Holarchy *h, size_t node) {
    if (!node) return NONE;
    const Spelling *a = h->lv->runs.node+node;
    return !a->parent && a->sym < h->n_cut0 && h->cut0[a->sym] == CUT_SEP ? a->n : NONE;
}

/* Read the next lower port on the offered path. If the current unit
 * is already complete, continue into the following unit at that same
 * place. A terminal with no observed successor makes no proposal. */
static size_t next_letter(const Level *l, size_t at, size_t u) {
    size_t x = u < l->n_units ? l->unit_node[u] : 0;
    while (x && l->runs.node[x].parent != at) x = l->runs.node[x].parent;
    return x ? l->runs.node[x].sym : NONE;
}

/* A question nominates earlier units, once each. A historical
 * return is a single occurrence in a class bag of one span.
 * Restore the ordinary class on its first completion. The saying
 * and the drawn counts already cross a save together. */
static void preserve_class(Holarchy *h) {
    if (!h->binder || !h->binder->witnessed || h->said_class == NONE) return;
    Hold *t = &h->hold;
    Level *l = h->lv;
    size_t from = h->prompt_at, last = separator_unit(h,l->places[h->here].at);
    if (last == NONE || from >= t->n_seq || !t->span) return;
    if (!t->past.start) hold_index(t,h->asking ? h->asked_from : from);
    size_t n = t->n_seq-from;
    Preserved *o = nought(n < t->span ? n : t->span,sizeof *o);
    size_t m = hold_returns(t,t->seq+from,n,last,h->units,o);
    Saying *s = &h->said;
    for (size_t i = 0; i < m; i++) {
        size_t u = o[i].unit;
        if (u >= l->n_units) continue;
        size_t node = l->unit_node[u];
        if (!node || separator_unit(h,node) != NONE) continue;
        size_t x = next_letter(l,0,u);
        if (x == NONE || x-l->m.band_first < l->m.banded) continue;
        size_t g = counted(h,h->ended,node);
        if (!g) continue;
        size_t sn = said_node(s,l,node);
        const size_t *own = placed(s,sn,true);
        size_t prior = own && own[SAY_COUNT] ? own[SAY_MASS] :
            hold_product(s->rest,g,"a unit of the held class") >> HOLD_FRACTION;
        saying_pair(s,h,u,g,hold_sum(prior,o[i].mass,"a preserved unit"));
    }
    free(o);
}

/* An absent unit normally shares the rest of the class. If it
 * had a separate allocation, put the entire count back there. */
static void return_absent(Holarchy *h, size_t u) {
    Level *l = h->lv;
    if (u >= l->n_units || !l->unit_node[u]) return;
    Saying *s = &h->said;
    size_t sn = said_node(s,l,l->unit_node[u]);
    if (sn == NONE) return;
    size_t *own = said_sums(s,sn)+SAY_FIELDS;
    if (!own[SAY_COUNT]) return;
    for (size_t i = 0; i < SAY_FIELDS; i++) {
        s->all[i] -= own[i];
        for (size_t k = sn; k; k = s->runs.node[k].parent) said_sums(s,k)[i] -= own[i];
        own[i] = 0;
    }
}

/* A single passage may contain the same move many times. Update
 * its contribution to the diagonal before visiting another site.
 * Even a thousand such moves supply just one of the two witnesses. */
static size_t move_at(LocalSpelling *b, size_t at, size_t x, size_t site, size_t w) {
    size_t j = runs_child(&b->runs,at,x,0);
    b->edge = nought_for(b->edge,&b->cap,b->runs.n_nodes,sizeof *b->edge);
    PassageEdge *e = b->edge+j;
    if (e->site != site) e->weight = 0;
    e->vote.diagonal += w*(w+e->weight+e->weight);
    e->vote.mass += w;
    e->site = site, e->weight += w;
    return j;
}

static size_t read_run(LocalSpelling *b, const Level *l, size_t node) {
    size_t n = 0;
    for (size_t x = node; x; x = l->runs.node[x].parent) n++;
    b->path = room_for(b->path,&b->room,n+1,sizeof *b->path);
    for (size_t x = node, i = n; x; x = l->runs.node[x].parent) b->path[--i] = l->runs.node[x].sym;
    return n;
}

/* One transition reads a spelling and the first letter after it.
 * At a given prefix it can therefore contribute at most once. */
static void transition(LocalSpelling *b, const Level *l, size_t site, size_t w, size_t u, size_t z) {
    size_t x = next_letter(l,0,z);
    if (!w || u >= l->n_units || x == NONE || x-l->m.band_first < l->m.banded) return;
    size_t n = read_run(b,l,l->unit_node[u]), at = 0;
    if (!n || b->path[0]-l->m.band_first < l->m.banded) return;
    for (size_t j = 0; j < n; j++) at = move_at(b,at,b->path[j],site,w);
    (void)move_at(b,at,x,site,w);
}

static LocalSpelling *local_spelling(const Holarchy *h) {
    const Crossing *c = &h->crossing;
    LocalSpelling *b = nought(1,sizeof *b);
    runs_init(&b->runs,0);
    const size_t *v;
    size_t total = 0, room = SIZE_MAX >> (SPAN_PLACES >> 1);
    for (size_t j = 0; j < c->n; j++) {
        size_t count = hold_window(&h->hold,c->site+j,&v);
        size_t mass = hold_product(count,c->site[j].weight,"a passage's transitions");
        total = hold_sum(total,mass,"the local transitions");
    }
    /* The sum of weights at any one prefix fits in half a span, so
     * their squares and each partial diagonal fit in a span. */
    Quota q = {total < room ? total : room,total,0};
    for (size_t j = 0; j < c->n; j++) {
        size_t n = hold_window(&h->hold,c->site+j,&v);
        for (size_t i = 0; i < n; i++)
            transition(b,h->lv,j+1,quota_take(&q,c->site[j].weight),v[i],v[i+1]);
    }
    if (q.phase) refuse("a partial transition");
    return b;
}

static const Agreement *local_moves(Holarchy *h, size_t node) {
    LocalSpelling *b = h->local;
    if (!b) b = h->local = local_spelling(h);
    size_t n = read_run(b,h->lv,node), at = 0;
    for (size_t k = 0; k < n; k++) {
        at = runs_find(&b->runs,at,b->path[k]);
        if (at == NONE) return NULL;
    }
    const Spelling *a = b->runs.node+at;
    if (!a->kid_len) return NULL;
    size_t ports = h->lv->m.port_of_len;
    b->vote = room_for(b->vote,&b->ports,ports,sizeof *b->vote);
    memset(b->vote,0,ports*sizeof *b->vote);
    for (size_t k = 0; k < a->kid_len; k++) {
        size_t j = b->runs.kid[a->kid_off+k], x = b->runs.node[j].sym;
        if (x < ports) b->vote[x] = b->edge[j].vote;
    }
    return b->vote;
}

/* edge follows n units. Take the shortest square suffix with
 * room for an observation before its start. A two-unit cycle
 * must not also buy observations of a four-unit cycle. */
static size_t first_lap(const size_t *v, size_t n, size_t edge, size_t most) {
    for (size_t p = 1; p <= (n >> 1) && p <= most; p++) {
        if (v[n-p] != edge) continue;
        size_t j = 1;
        while (j < p && v[n-j] == v[n-j-p]) j++;
        if (j == p) return p;
    }
    return 0;
}

/* Compare a unit with the one p positions back. An uninterrupted
 * run of matches is a clock. Its origin was observed only if a
 * mismatch preceded it. Read a departure at a complete boundary,
 * after a full return, using the letter that would be repeated. */
static void read_laps(const Holarchy *h, size_t p, Durations *d) {
    const Level *l = h->lv;
    const Hold *t = &h->hold;
    const Crossings *a = &t->past;
    d->read = true;
    for (size_t site = 0; site < a->places; site++) {
        const size_t *v = site == t->here ? t->seq : t->place[site].seq;
        size_t age = 0;
        bool known = false;
        for (size_t i = p; i+1 < a->length[site]; i++) {
            if (v[i] != v[i-p]) { age = 0, known = true; continue; }
            if (!known || ++age < p || first_lap(v,i,v[i],p-1)) continue;
            if (v[i] >= l->n_units || separator_unit(h,l->unit_node[v[i]]) == NONE) continue;
            size_t x = next_letter(l,0,v[i+1-p]), y = next_letter(l,0,v[i+1]);
            if (x == NONE || y == NONE || x-l->m.band_first < l->m.banded ||
                y-l->m.band_first < l->m.banded) continue;
            hold_exposure(d,age,site,x != y);
        }
    }
}

/* Only a complete unit can be known to have repeated. Its age
 * starts at a witnessed entry from a different unit. A question
 * alone has yet to receive a return from the writer. */
static void waiting(Holarchy *h) {
    Level *l = h->lv;
    Simplex *s = &l->m;
    if (!s->resolved || !h->voiced || !h->n_wrote || h->n_wrote <= h->wrote_from) return;
    size_t at = l->places[h->here].at, edge = separator_unit(h,at);
    if (edge == NONE) return;
    Hold *t = &h->hold;
    size_t n = h->n_wrote, p = first_lap(h->wrote,n,edge,t->span);
    if (!p) return;
    size_t age = p;
    while (age+p <= n && h->wrote[n-age] == h->wrote[n-age-p]) age++;
    if (age+p > n) return;
    if (!t->past.start) hold_index(t,h->asking ? h->asked_from : h->prompt_at);
    if (p == 1) {
        s->repeated = l->runs.node[at].sym;
        s->waiting = hold_duration(t,edge,age);
    } else {
        size_t x = next_letter(l,0,h->wrote[n+1-p]);
        if (x == NONE || x-s->band_first < s->banded) return;
        Crossings *a = &t->past;
        a->lap = nought_for(a->lap,&a->lap_cap,p+1,sizeof *a->lap);
        Durations *d = a->lap+p;
        if (!d->read) read_laps(h,p,d);
        if (age < d->cap) s->waiting = &d->at[age].record, s->repeated = x;
    }
}

static const Agreement *future(Holarchy *h) {
    Hold *t = &h->hold;
    Crossing *c = &h->crossing;
    const Level *l = h->lv;
    const Registers *r = h->binder;
    if (!h->voiced || !r || !r->witnessed || !l->m.resolved || (h->turn_read && *h->turn_read)) return NULL;
    if (r->here < r->n_reach) {
        /* A historical slot can witness a return. Its old spelling
         * cannot displace the corresponding address in this passage. */
        const Reach *g = r->reach+r->here;
        bool address = g->told != NONE && !bf_has(&g->own,g->told);
        /* A completed address owns the decision at its far boundary
         * too. A past spelling with this prefix has no observation
         * that the present address should be extended. */
        bool ended = g->hub == NONE && g->hub_at && g->composed;
        if (g->apart || address || ended || g->branches || (g->hub != NONE && g->remaining)) return NULL;
    }
    size_t at = l->places[h->here].at, from = h->prompt_at;
    if (from >= t->n_seq || !h->units || !t->span) return NULL;
    size_t edge = separator_unit(h,at);
    if (!c->ready) {
        size_t cut = edge;
        if (h->n_wrote > h->wrote_from) {
            size_t u = h->wrote[h->wrote_from];
            cut = u < l->n_units ? separator_unit(h,l->unit_node[u]) : NONE;
        }
        if (!t->past.start) hold_index(t,h->asking ? h->asked_from : from);
        hold_cross(t,c,t->seq+from,t->n_seq-from,cut);
        c->completion = hold_complete(t,t->seq+from,t->n_seq-from,cut);
    }
    /* Only the first unit can complete this frame. The evidence
     * is for that unit as a whole. When a different set of cells
     * certifies its ending, the ending has its own allowance. */
    const Completion *solved = &c->completion;
    if (solved->tests && (!h->n_wrote || h->n_wrote-h->wrote_from == 1)) {
        size_t tests = solved->tests, x = next_letter(l,edge == NONE ? at : 0,solved->unit);
        size_t ending = solved->boundary < l->n_units &&
                        separator_unit(h,l->unit_node[solved->boundary]) == solved->boundary ?
                        next_letter(l,0,solved->boundary) : NONE;
        bool arrived = edge == NONE && at && l->runs.node[at].n == solved->unit && ending != NONE;
        /* Endings count a subset of the very cells that confirmed
         * the name. Equality means every one of them confirmed this
         * same separator. In that case the last step of the spelling
         * is its boundary and there is still just one open case. */
        bool together = ending < l->m.port_of_len && l->m.port_of[ending] != NONE &&
                        ending-l->m.band_first >= l->m.banded && solved->endings == tests;
        if (arrived) x = ending, tests = solved->endings;
        if ((!arrived || together) && tests > 1 && x < l->m.port_of_len && x-l->m.band_first >= l->m.banded) {
            size_t n = holarchy_spell(h,0,solved->unit,NULL,0), j = 0;
            if (together) n = hold_sum(n,1,"a jointly witnessed ending");
            for (size_t i = edge == NONE ? at : 0; i; i = l->runs.node[i].parent) j++;
            if (n > 1 && j < n) {
                unsigned __int128 ticks = (unsigned __int128)tests*n-j;
                h->lv->m.spell_port = l->m.port_of[x];
                h->lv->m.spell_time = ticks > l->m.wave ? l->m.wave : (size_t)ticks;
                return NULL;
            }
        }
        if (tests > 1 && tests <= SIZE_MAX/tests && x < l->m.port_of_len && x-l->m.band_first >= l->m.banded) {
            c->votes = room_for(c->votes,&c->vote_cap,l->m.port_of_len,sizeof *c->votes);
            memset(c->votes,0,l->m.port_of_len*sizeof *c->votes);
            c->votes[x] = (Agreement){.mass=tests,.diagonal=tests};
            return c->votes;
        }
    }
    /* The class evidence turns the odds from the reply's first letter. It releases the durations smoothly from 0 at age 0
     * (keeping full duration sharpness on single-word answers) to full earned share once reply units match the prompt up to a span
     * (Phase14ScalingProofs.lean: smoothAccept_boundaries, smoothAccept_mono_and_le). */
    size_t heard = t->n_seq - from, age = h->n_wrote > h->wrote_from ? h->n_wrote-h->wrote_from-1 : 0;
    size_t gate = heard < t->span ? heard : t->span;
    if (!h->res.enabled) h->lv->m.region = locale_offer(h,edge);
    if (gate && age < gate) h->lv->m.accept = (size_t)((unsigned __int128)h->lv->m.accept * age / gate);
    if (c->n <= 1) return NULL;
    h->lv->m.local = local_moves(h,at);
    size_t n = h->n_wrote > h->wrote_from ? h->n_wrote-h->wrote_from-1 : 0;
    if (edge != NONE) at = 0;
    if (!h->n_wrote) edge = NONE;
    hold_follow(t,c,n ? h->wrote+h->n_wrote-n : NULL,n,edge);
    if (!c->total) return NULL;
    /* Coarsen the observed paths to letters before testing agreement.
     * The sum of all weights fits in half a span. Every subset and
     * the sum of its individual squares therefore fit in a span. */
    size_t ends = at ? l->runs.node[at].n : NONE;
    Agreement *votes = c->votes = room_for(c->votes,&c->vote_cap,l->m.port_of_len,sizeof *votes);
    memset(votes,0,l->m.port_of_len*sizeof *votes);
    for (size_t j = 0; j < c->active; j++) {
        const Following *y = c->arrivals+j;
        if (!y->seen || y->unit == ends) continue;
        size_t x = next_letter(l,at,y->unit);
        if (x < l->m.port_of_len) votes[x].mass += y->vote.mass, votes[x].diagonal += y->vote.diagonal;
    }
    if (ends != NONE && ends < t->n_sym && c->which[ends]) {
        for (size_t j = 0; j < c->n; j++) {
            const Witness *w = c->site+j;
            if (w->depth < c->depth || w->unit != ends) continue;
            size_t x = next_letter(l,0,hold_beyond(t,w));
            if (x < l->m.port_of_len) votes[x].mass += w->weight, votes[x].diagonal += w->weight*w->weight;
        }
    }
    return votes;
}

static void voice_hears(void *self, size_t sym) { (void)self, (void)sym; }
static void voice_rests(void *self) { (void)self; }

/* What the class held says of the next letter at her place, as she says: a tilt, to 2^-16. Nothing while she hears. */
static bool voice_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    Holarchy *h = self;
    if (!h->saying || h->said_class == NONE || !h->units) return false;
    *state = 0;
    return saying_says(&h->said, h, h->lv[0].places[h->here].at, tilt, n_sym);
}

Knower holarchy_voice(Holarchy *h) { return (Knower){h, voice_hears, voice_hears, voice_rests, voice_says, false, true, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL}; }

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
    return h->knower[j].enter && !h->knower[j].beside && h->knower[j].says_at != registers_says_at;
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
        any_enter += h->knower[i].enter != NULL, placed += tells_placed(h, i);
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
    Rester rest[1 + 1 + 1 + 1 + 1 + 1 + 1 + 1];
    Aside *beside[1 + 1 + 1 + 1 + 1 + 1 + 1 + 1];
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
        for (size_t s = 0; s < lim; s++) sn->bracket[s] = r->bracket(r->bracket_of, s) != 0;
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

static bool run_ends(const Holarchy *h, size_t k, const Level *L, const Run *r, size_t sym, size_t most);

static void ends_part(void *ctx, size_t core, size_t from, size_t to) { /* whether each place's run ends, found on every core and
                                                                         * held where the places that closed go (cut[i], at or past
                                                                         * every one written before it is read) */
    Moment *m = ctx;
    (void)core;
    size_t k = (size_t)(m->L - m->h->lv);
    for (size_t i = from; i < to; i++) m->L->cut[i] = run_ends(m->h, k, m->L, &m->L->places[m->place[i]], m->sym[i], m->L->out[i].most);
}

static inline bool skip_bulk_lend(const Holarchy *h) {
    return h->bulk_stream && h->res.enabled && h->cut0 && h->n_cut0;
}

static void ends_counts_part(void *ctx, size_t core, size_t from, size_t to) { /* fused ends_part + counts_part at L0 */
    Moment *m = ctx;
    Holarchy *h = m->h;
    bool no_lend = skip_bulk_lend(h);
    (void)core;
    for (size_t i = from; i < to; i++) {
        size_t pl = m->place[i];
        bool end = run_ends(h, 0, m->L, &m->L->places[pl], m->sym[i], m->L->out[i].most);
        m->L->cut[i] = end;
        if (!end) continue;
        size_t at = m->L->places[pl].at;
        __atomic_fetch_add(&h->ended[at], 1, __ATOMIC_RELAXED);
        for (size_t x = at; x; x = m->L->runs.node[x].parent) __atomic_fetch_add(&h->through[x], 1, __ATOMIC_RELAXED);
        if (!no_lend || pl == h->here) lendings_on(&h->places[pl], NONE);
    }
}

static void runs_on_part(void *ctx, size_t core, size_t from, size_t to) { /* fused runs_part + on_part at L0 */
    Moment *m = ctx;
    Holarchy *h = m->h;
    bool no_lend = skip_bulk_lend(h);
    (void)core;
    for (size_t i = from; i < to; i++) {
        size_t pl = m->place[i];
        Run *r = &m->L->places[pl];
        m->L->cut[i] = runs_find(&m->L->runs, r->at, m->sym[i]);
        if (!no_lend || pl == h->here) lendings_on(&h->places[pl], m->sym[i]);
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

/* Rebuild the transverse CosetAtlas and quotient coset Simplex from committed Hold history. */
size_t holarchy_rebuild_cosets(Holarchy *h, const CosetModalFeed *modal) {
    if (!h || h->n < 1 + 1) return 0;
    size_t sp = space_unit(h);
    size_t nc = coset_build(&h->cosets, &h->hold, h->lv[0].n_units, sp, modal);
    simplex_free(&h->coset_m);
    simplex_init(&h->coset_m, NULL);
    h->coset_last = NONE;
    h->coset_escape = false;
    if (nc > 1) {
        h->coset_m.deep_most = hold_places(h->cosets.total_obs);
        size_t step_cap = (size_t)1 << (HOLD_FRACTION + 1 + 1);
        size_t steps = 0;
        const Hold *t = &h->hold;
        for (size_t p = 0; p <= t->n_place && steps < step_cap; p++) {
            size_t len = p < t->n_place ? t->place[p].n : t->n_seq;
            const size_t *seq = p < t->n_place ? t->place[p].seq : t->seq;
            if (!len) continue;
            simplex_reset_wave(&h->coset_m);
            for (size_t i = 0; i < len && steps < step_cap; i++) {
                size_t u = seq[i];
                if (u == sp) continue;
                size_t cid = coset_of(&h->cosets, u);
                if (cid != NONE) simplex_step(&h->coset_m, cid), steps++;
            }
        }
        simplex_reset_wave(&h->coset_m);
        h->coset_escape = true;
    }
    return nc;
}

/* Advance the quotient coset Simplex on a completed non-space Level-0 unit at her place,
 * with deterministic zero-shot online flank assignment when the unit itself is unseen. */
static void coset_step_unit(Holarchy *h, size_t u) {
    if (h->cosets.n_cosets <= 1 || h->coset_m.n_ports <= 1) return;
    size_t sp = space_unit(h);
    if (u == sp) return;
    size_t cid = coset_of(&h->cosets, u);
    if (cid == NONE) {
        size_t lctx[1 + 1], nl = 0, seq_len = 0;
        const size_t *seq = heard_at(&h->hold, h->here, &seq_len);
        for (size_t i = seq_len; i > 0 && nl < (1 + 1); i--) {
            size_t pu = seq[i - 1];
            if (pu != sp && pu != u) lctx[nl++] = pu;
        }
        if (nl == 1 + 1) {
            size_t tmp = lctx[0];
            lctx[0] = lctx[1], lctx[1] = tmp;
        }
        cid = coset_assign_online(&h->cosets, lctx, nl, NULL, 0, NULL, 0);
    }
    if (cid != NONE && cid < h->coset_m.port_of_len && h->coset_m.port_of[cid] != NONE) {
        (void)simplex_heed(&h->coset_m, cid);
        h->coset_last = cid;
    }
}

/* Project quotient coset_m predictions onto Level-0 next-letter ports strictly on escape
 * (after all exact vertical contexts, before stretches/ground — zero interference). */
static void coset_lend_escape(Holarchy *h) {
    Simplex *m = &h->lv[0].m;
    if (!h->coset_escape || h->cosets.n_cosets <= 1 || h->coset_m.n_ports <= 1 ||
        h->coset_last == NONE || !m->n_ports || (h->turn_read && *h->turn_read))
        return;
    const Level *L = &h->lv[0];
    size_t at = L->places[h->here].at;
    bool at_start = !at || (!L->runs.node[at].parent && L->runs.node[at].sym < h->n_cut0 && h->cut0[L->runs.node[at].sym] == CUT_SEP);
    if (!at_start) return;
    simplex_flow(&h->coset_m);
    size_t np = m->n_ports;
    size_t *acc = nought(np, sizeof *acc);
    size_t shift = SPAN_PLACES >> 1;
    bool any = false;
    for (size_t p = 0; p < h->coset_m.n_ports; p++) {
        size_t fl = h->coset_m.flow[p];
        if (!fl) continue;
        size_t w_c = fl >> shift;
        if (!w_c) w_c = 1;
        size_t cid = h->coset_m.port_sym[p];
        if (cid >= h->cosets.n_cosets) continue;
        size_t e0 = h->cosets.emit_off[cid], e1 = h->cosets.emit_off[cid + 1];
        size_t tot = 0;
        for (size_t e = e0; e < e1; e++) tot += h->cosets.emit_cnt[e];
        if (!tot) continue;
        for (size_t e = e0; e < e1; e++) {
            size_t u = h->cosets.emit_unit[e];
            if (u >= L->n_units || !L->unit_node[u]) continue;
            size_t x = L->unit_node[u];
            while (L->runs.node[x].parent) x = L->runs.node[x].parent;
            size_t sym = L->runs.node[x].sym;
            if (sym >= m->port_of_len || m->port_of[sym] == NONE) continue;
            size_t lp = m->port_of[sym];
            size_t add = (size_t)((unsigned __int128)w_c * h->cosets.emit_cnt[e] / tot);
            if (!add) add = 1;
            acc[lp] += add;
            any = true;
        }
    }
    if (any) {
        size_t sum_a = 0, most_c = 0;
        for (size_t p = 0; p < h->coset_m.n_ports; p++)
            if (h->coset_m.flow[p] > most_c) most_c = h->coset_m.flow[p];
        size_t cap_m = most_c >> (HOLD_FRACTION + 1);
        size_t k_max = (size_t)1 << (HOLD_FRACTION - 1);
        if (cap_m > k_max) cap_m = k_max;
        for (size_t p = 0; p < np; p++) sum_a += acc[p];
        h->beside = room_for(h->beside, &h->beside_cap, (np << 1) + 1, sizeof *h->beside);
        size_t *ports = h->beside, *masses = h->beside + np, cnt = 0;
        for (size_t p = 0; p < np && cap_m && sum_a; p++) {
            if (!acc[p]) continue;
            size_t val = (size_t)((unsigned __int128)acc[p] * cap_m / sum_a);
            if (!val) continue;
            ports[cnt] = p, masses[cnt++] = val;
        }
        if (cnt) simplex_lend_escape(m, SIMPLEX_TOLD - 1, ports, masses, cnt);
    }
    free(acc);
}

/* Dynamic Holarchy depth growth (Stage 21.B): birth Level k+1 when top level exhibits
 * recurring multi-unit phrase structure with positive MDL surplus inside the vertex budget. */
bool holarchy_grow_level(Holarchy *h) {
    if (!h || !h->n) return false;
    Card *card = h->lv[0].m.laid.card;
    size_t idx = h->n;
    h->lv = room_for(h->lv, &h->cap, idx + 1, sizeof *h->lv);
    Level *L = &h->lv[idx];
    level_init(L);
    L->runs.flat_root = true;
    L->m.forgets = true;
    L->m.unified = h->lv[0].m.unified;
    L->m.deep_most = h->lv[0].m.deep_most;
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

static bool transfer_price_of(const Simplex *s, size_t *gain_q16, size_t *fee_q16, size_t *edges_out) {
    if (gain_q16) *gain_q16 = 0; if (fee_q16) *fee_q16 = 0; if (edges_out) *edges_out = 0;
    if (!s || s->n_ports <= 1) return false;
    size_t P = s->n_ports, N = 0, *gc = nought(P, sizeof *gc);
    unsigned __int128 cond_h = 0, marg_h = 0, sum_g = 0;
    if (s->laid.card) {
        if (!simplex_laid_transfer(s, gc, &N, &cond_h, edges_out)) { free(gc); return false; }
    } else {
        if (edges_out) *edges_out = s->n_edges;
        for (size_t p = 0; p < P; p++) {
            size_t v = s->port_v[p];
            if (v >= s->n_v) continue;
            size_t vn = field_of(&s->vx, v, V_N), off = field_of(&s->vx, v, V_EDGES), el = field_of(&s->vx, v, V_EDGE_LEN), row_n = 0;
            if (!vn || !el) continue;
            unsigned __int128 sum_c = 0;
            for (size_t i = 0; i < el; i++) {
                size_t ep = field_of(&s->ex.r, off + i, E_PORT), ec = field_of(&s->ex.r, off + i, E_COUNT);
                if (!ec || ep >= P) continue;
                gc[ep] += ec, row_n += ec, sum_c += (unsigned __int128)ec * hold_lg(ec);
            }
            if (row_n) { unsigned __int128 rl = (unsigned __int128)row_n * hold_lg(row_n); if (rl > sum_c) cond_h += rl - sum_c; N += row_n; }
        }
    }
    for (size_t q = 0; q < P; q++) if (gc[q]) sum_g += (unsigned __int128)gc[q] * hold_lg(gc[q]);
    free(gc);
    if (N) { unsigned __int128 nl = (unsigned __int128)N * hold_lg(N); if (nl > sum_g) marg_h = nl - sum_g; }
    unsigned __int128 gain = marg_h > cond_h ? marg_h - cond_h : 0, fee = (unsigned __int128)P * hold_lg(P + 1);
    if (gain_q16) *gain_q16 = gain > SIZE_MAX ? SIZE_MAX : (size_t)gain; if (fee_q16) *fee_q16 = fee > SIZE_MAX ? SIZE_MAX : (size_t)fee;
    return gain > fee;
}
/* L25 TransferPrice.earned_iff: exact integer empirical mutual information N*JSD(w,p) vs establishment fee P*lg(P+1). */
bool holarchy_transfer_price_earned(const Simplex *s, size_t *gain_q16, size_t *fee_q16) { return transfer_price_of(s, gain_q16, fee_q16, NULL); }
bool holarchy_maybe_grow(Holarchy *h, size_t budget) {
    if (!h || h->n < 1 + 1) return false;
    const Level *T = &h->lv[h->n - 1];
    size_t P = T->m.n_ports, V = T->m.n_v, depth = T->m.laid.card ? T->m.laid.deepest : T->m.max_depth, tot_v = 0, edges = 0;
    enum : size_t { MIN_GROW_DEPTH = 3 }; if (P <= 1 + 1 || V <= P + P || depth < MIN_GROW_DEPTH || (!T->m.laid.card && T->m.n_edges <= P + P)) return false;
    for (size_t k = 0; k < h->n; k++) tot_v += h->lv[k].m.n_v;
    size_t heard_t = T->m.steps > T->most ? T->m.steps : T->most, half_lg = hold_places(P) >> 1;
    if ((budget && tot_v >= (budget << 1)) || h->n >= hold_places(heard_t + 1) || heard_t <= hold_product(P, half_lg ? half_lg : 1, "depth surplus")) return false;
    if (T->m.laid.card) {
        if (!transfer_price_of(&T->m, NULL, NULL, &edges) || edges <= P + P) return false;
    } else if (!holarchy_transfer_price_earned(&T->m, NULL, NULL)) return false;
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

/* Level 1 has heard units at places: the knower of its units hears each it knows (heeds a question's), at its own place. */
static void above_heard(Holarchy *h, size_t n, const size_t *place, const size_t *unit, bool asked) {
    size_t space = space_unit(h);
    for (size_t i = 0; i < n; i++) {
        if (!above_knows(h, unit[i], space)) continue;
        for (size_t j = 0; j < h->n_above; j++) {
            Knower *a = &h->above[j];
            if (a->enter) a->enter(a->self, place[i]);
            (!asked ? a->hear : a->heed ? a->heed : a->follow)(a->self, unit[i]);
        }
    }
}

/* Level 0's cut taken from the binder's as a moment of the bottom begins: the separators its last two cuts agreed on, read in the
 * moments before (a cut read once at a doubling of 16 MB of the rung's world took the vowels as separators; the next let them go). */
static void cut_taken(Holarchy *h) {
    const struct Registers *r = h->binder;
    if (!r || r->reads == h->cut0_of) return;
    h->cut0_of = r->reads, h->n_cut0 = r->any_agreed ? r->kinds : 0;
    h->cut0 = room_for(h->cut0, &h->cut0_cap, h->n_cut0 + 1, sizeof *h->cut0);
    for (size_t b = 0; b < h->n_cut0; b++)
        h->cut0[b] = b - r->others < r->n_others ? CUT_FREE : r->agreed[b] ? CUT_SEP :
            CUT_WORD;
    if (skip_bulk_lend(h))
        for (size_t p = 0; p < h->n_places; p++)
            if (p != h->here && h->places[p].lending)
                lendings_free(h->places[p].lending, h->places[p].n_lending), h->places[p] = (Lendings){0};
}

/* Whether a place's run ends before `sym`: at the bottom, once the binder has read a cut, before and after each separator, so
 * level 1 hears words and the marks between them; else where its certainty halved (the most the wave gives one port below half
 * of what the last wave held). */
static bool turned(const Holarchy *h, size_t sym) { return h->turn_period && sym - h->turn_first < h->turn_kinds; } /* of the band */

static bool run_ends(const Holarchy *h, size_t k, const Level *L, const Run *r, size_t sym, size_t most) {
    if (!r->at) return false;
    size_t last = L->runs.node[r->at].sym;
    if (!k && (turned(h, sym) || turned(h, last))) /* the turned band: a unit at each carry of the first ring, and where the band
                                                     * begins or ends, known from the place alone */
        return turned(h, sym) != turned(h, last) || r->turned % h->turn_period == 0 || (h->masked && h->many && r->held < r->prev - (r->prev >> 1));
        /* masked too: and inside a ring's turn where the certainty halved a symbol before, known as the moment begins */
    if (!k && sym < h->n_cut0 && last < h->n_cut0 && h->cut0[sym] && h->cut0[last])
        return h->cut0[sym] == CUT_SEP || h->cut0[last] == CUT_SEP;
    if (!k && h->masked && h->many) return r->held < r->prev - (r->prev >> 1); /* masked: the certainty halved a symbol before */
    return most < r->held - (r->held >> 1);
}

static void collect_top(Level *t) {
    t->out = room_for(t->out, &t->out_cap, t->n_begun, sizeof *t->out);
    simplex_moment_end(&t->m, t->out);
}

/* A moment of level k: each place's (place[i] hearing sym[i]) level 0 lent what level 1 lends it, or its unit heard into the hold;
 * the level hears them at once; the places whose certainty halved close a unit, and those units are the next moment above. */
static void level_moment(Holarchy *h, size_t k, size_t n, const size_t *place, const size_t *sym) {
    Level *L = &h->lv[k];
    Crew *crew = h->hold.crew;
    Moment mo = {h, place, sym, L};
    bool asked = h->asking && n == 1 && place[0] == h->here; /* a question at her place: heeded, nothing counted */
    if (!k) cut_taken(h);
    if (k == 1) {
        for (size_t i = 0; i < n; i++) {
            hold_enter(&h->hold, place[i]), (asked ? hold_heed : hold_hear)(&h->hold, sym[i]);
            if (place[i] == h->here) h->last_unit = sym[i];
        }
        for (size_t i = 0; i < n && h->n_wrote; i++) { /* she hears again after saying: her lendings hold what she heard */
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
        } else {
            crew_run(crew, n, heard_part, &mo);
        }
    }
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
                for (size_t at = 0, *r; at < h->scratch[c].n_out; at += (r[1 + 1] << 1) + 1 + 1 + 1) {
                    r = h->scratch[c].out + at;
                    simplex_enter(&L->m, place[r[0]]);
                    simplex_lend(&L->m, r[1], r + 1 + 1 + 1, r + 1 + 1 + 1 + r[1 + 1], r[1 + 1]);
                }
            simplex_enter(&L->m, h->here);
        }
    }
    bool hers = !k && n == 1 && place[0] == h->here; /* her own place alone: the knowers tell its wave and hear its symbol */
    if (hers) coset_lend_escape(h);
    if (hers) knowers_tell(h, false, false);
    else if (!k) knowers_tell_places(h, n, place);
    if (k && !asked)
        for (size_t span = L->stretched ? L->stretched << 1 << 1 : 1 << 1 << 1; span << 1 <= L->most + 1 && (!h->stretch_most || span <= h->stretch_most); span <<= 1 << 1)
            simplex_stretch(&L->m, span), L->stretched = span; /* above the bottom, stretches of 4, 16, 64, ... while a place has
                                                                * heard two */
    L->out = room_for(L->out, &L->out_cap, n, sizeof *L->out);
    L->cut = room_for(L->cut, &L->cut_cap, n << 1, sizeof *L->cut);
    Hearers e = {h, n, place, sym};
    if (k == 1 && h->above_share && n == 1 && place[0] == h->here) h->above_share(h->above_share_of, &L->m); /* lent at her place */
    if (!k && h->below_share && hers && !L->m.laid.card) h->below_share(h->below_share_of, &L->m, L->places[h->here].at);
    bool apart = !asked && !k && n > 1; /* the moment's cuts need nothing it hears back: each place's run ends by separator, or none
                                         * runs; then the host's own work goes on while the card works it (Fable's plan, work 5) */
    for (size_t i = 0; i < n && apart && !h->masked; i++) {
        const Run *r = &L->places[place[i]];
        size_t last = r->at ? L->runs.node[r->at].sym : NONE;
        apart = !r->at || (sym[i] < h->n_cut0 && last < h->n_cut0 && h->cut0[sym[i]] && h->cut0[last]) || turned(h, sym[i]) || turned(h, last);
    }
    if (!k && n > 1) h->moments_many++, h->moments_apart += apart;
    bool top = k && k + 1 == h->n; /* the top above the bottom: no level hears its units, so it keeps no runs (level 1's held a
                                    * node for nearly every unit it heard, and on 64 MB of 16,384 places took 4.5 of 62 seconds) */
    bool independent = k == 1 && h->n_above == 1 && h->above_moment;
    if (top && !asked && n > 1 && (!h->knows_above || independent)) { /* the top's moment begun, and ended once the bottom's own work is done: its
                                                      * runs and lendings need nothing of it */
        L->begun = room_for(L->begun, &L->begun_cap, n << 1, sizeof *L->begun), L->n_begun = n;
        memcpy(L->begun, place, n * sizeof *place), memcpy(L->begun + n, sym, n * sizeof *sym);
        simplex_moment_begin(&L->m, n, L->begun, L->begun + n);
        if (independent) {
            /* The top cuts no units. Use its scratch for this knower's
             * subsequence, before lower-level spellings can change. */
            size_t count = 0, space = space_unit(h);
            for (size_t i = 0; i < n; i++) if (above_knows(h,sym[i],space)) {
                L->cut[count] = place[i], L->cut[n+count] = sym[i], count++;
            }
            if (count) h->above_moment(h->above->self,count,L->cut,L->cut+n);
        }
        return;
    }
    /* In the instance the steps own their equations and the binder
     * reads the existing spellings (parent, children and symbol).
     * Closing a unit writes only its number and the counts. Let the
     * upper level hear those units while the ordered readers finish.
     * Join before any new spelling could move the tree's storage. */
    bool class_active = h->binder && h->binder->class_of &&
        h->binder->class_of != holarchy_unit_coset;
    bool deferred = apart && h->read_structure && h->n >= 1+1 &&
        !h->n_above && !class_active;
    DeferredHear dh = {0};
    Aside *beside = !k && !hers && !deferred ? aside_begin(crew, knowers_hear_places, &e) : NULL;
    if (asked) {
        size_t said = simplex_heed(&L->m, sym[0]);
        L->out[0] = (Heard){said, L->m.heard_flow, L->m.most_flow};
    } else if (apart) simplex_moment_begin(&L->m, n, place, sym);
    else simplex_moment(&L->m, n, place, sym, L->out);
    if (deferred) deferred_hear_begin(&dh, h, n, place, sym);
    else aside_end(beside);
    size_t nc = 0, *unit = L->cut + n;
    bool counting = !k && !asked && !top; /* the units' counts and the lendings, on every core */
    if (counting) counted_room(h), crew_run(crew, n, ends_counts_part, &mo);
    else if (!top) crew_run(crew, n, ends_part, &mo);
    for (size_t i = 0; i < n && !top; i++) {
        Run *r = &L->places[place[i]];
        if (!L->cut[i]) continue;
        h->units += counting;
        size_t had = L->n_units;
        L->cut[nc] = place[i], unit[nc++] = unit_of(h, L, r->at), L->cuts++;
        if (hers && !k) {
            coset_step_unit(h, unit[nc - 1]);
            if (h->res.enabled) resonance_observe_unit(h, unit[nc - 1], false);
            if (h->on_unit && above_knows(h, unit[nc - 1], space_unit(h)))
                h->on_unit(h->on_unit_ctx, unit[nc - 1], !asked);
        }
        r->at = 0;
        h->asked_names += asked && L->n_units > had;
        if (!k && !counting && (!skip_bulk_lend(h) || place[i] == h->here)) lendings_on(&h->places[place[i]], NONE);
    }
    if (nc && k + 1 < h->n) level_moment(h, k + 1, nc, L->cut, unit);
    if (k == 1 && h->knows_above) above_heard(h, n, place, sym, asked);
    if (!top) crew_run(crew, n, !k ? runs_on_part : runs_part, &mo); /* fused runs + lendings_on at L0 */
    Level *T = &h->lv[h->n - 1];
    if (deferred) {
        if (T->n_begun) {
            T->out = room_for(T->out, &T->out_cap, T->n_begun, sizeof *T->out);
            simplex_moment_pair_end(&L->m, L->out, &T->m, T->out);
        } else simplex_moment_end(&L->m, L->out);
        deferred_hear_end(&dh);
    }
    for (size_t i = 0; i < n; i++) {
        Run *r = &L->places[place[i]];
        if (!top) r->at = L->cut[i] != NONE ? L->cut[i] : runs_child(&L->runs, r->at, sym[i], NONE);
        if (!k && hers && h->res.enabled) resonance_observe_sym(h, sym[i]);
        if (!k) r->turned = turned(h, sym[i]) ? r->turned + 1 : 0;
        if (!apart) r->prev = r->held, r->held = L->out[i].most;
        if (!asked && ++r->heard > L->most) L->most = r->heard;
    }
    if (!k && top) crew_run(crew, n, on_part, &mo);
    if (apart) { /* what each place heard, the card's moment ended */
        if (!deferred) simplex_moment_end(&L->m, L->out);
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

void holarchy_moment(Holarchy *h, size_t n, const size_t *place, const size_t *sym) {
    if (h->crossing.ready || h->crossing.deficit) forget_crossing(h);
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
    for (size_t p = 0; p < h->n_places; p++)
        if (p != h->here) lendings_free(h->places[p].lending, h->places[p].n_lending), h->places[p] = (Lendings){0};
    room_given_back();
}

void holarchy_lay(Holarchy *h, Card *card) {
    for (size_t k = 0; k < h->n; k++) simplex_lay(&h->lv[k].m, card);
}

static void addresses_retired(Registers *r, const bool *gone, size_t n_gone);
static void binder_bound(Registers *r);
static void renew_spellings(Registers *r);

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
    if (live <= keep) {
        if (!k) binder_bound(h->binder);
        return;
    }
    bool *pin = nought(n, sizeof *pin);
    size_t *bin_of = nought(n, sizeof *bin_of), bins[SPAN_PLACES + 1 + 1] = {0};
    pin[0] = true, pin[L->at] = true;
    for (size_t p = 0; p < L->n_places; p++) pin[L->places[p].at] = true;
    if (k+1 < h->n) {
        /* An edge in a retained spelling is a reference even without
         * a context holding its port. This includes unfinished runs. */
        const Runs *above = &h->lv[k+1].runs;
        for (size_t i = 1; i < above->n_nodes; i++)
            if (above->node[i].parent != NONE) pin_unit(L,pin,above->node[i].sym);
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
        if (!k && h->binder && x < h->binder->unit_cap) h->binder->unit_n[x] = 0, h->binder->unit_seen[x] = false; /* the binder's
                                                                                                              * count of it, gone */
        R->gone = room_for(R->gone, &R->gone_cap, R->n_gone + 1, sizeof *R->gone), R->gone[R->n_gone++] = x;
        if (!k && x < h->counted_cap) h->ended[x] = h->through[x] = 0;
    }
    if (!k && R->n_nodes-R->n_gone != live) {
        h->spelling_epoch = hold_sum(h->spelling_epoch,1,"a spelling epoch");
        if (h->binder) pin[0] = false, addresses_retired(h->binder, pin, n); /* the empty run is let go of never */
    } else if (!k) binder_bound(h->binder);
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
    size_t was = h->lv[0].m.n_v;
    /* Settle the upper runs before pinning their parts below. Use the
     * bottom's share, targeting at most one run per retained vertex. */
    for (size_t left = h->n; left && was > keep;) {
        size_t k = --left;
        size_t share = (size_t)((unsigned __int128)(h->lv[k].runs.n_nodes - h->lv[k].runs.n_gone) * keep / was);
        runs_compact(h, k, share < keep ? share : keep);
    }
    for (size_t k = 0; k < h->n && was > keep; k++) { /* each level by the bottom's share: the bottom to keep, the levels above alike */
        Simplex *m = &h->lv[k].m;
        size_t n = m->n_v, to = k ? (size_t)((unsigned __int128)n * keep / was) : keep;
        bool *none = NULL; /* above the bottom, what it holds of the units the level below spells by nothing let go first: their
                            * numbers wait while anything here holds their ports (at 2 GiB, 2,189,253 of level 1's 3,314,702 ports) */
        if (k && h->lv[k - 1].n_unit_wait && m->n_ports) {
            const Level *below = &h->lv[k - 1];
            none = nought(m->n_ports, sizeof *none);
            for (size_t i = 0; i < below->n_unit_wait; i++) {
                size_t u = below->unit_wait[i], p = u < m->port_of_len ? m->port_of[u] : NONE;
                if (p != NONE) none[p] = true;
            }
        }
        m->spelled_by_none = none, simplex_compact(m, to), m->spelled_by_none = NULL, free(none); /* where it is laid, on the card */
    }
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

void holarchy_share(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) {
        Simplex *m = &h->lv[k].m;
        if (!m->laid.card && !m->n_spent) simplex_share(m);
    }
}

void holarchy_ask(Holarchy *h, bool on) {
    if (on && !h->asking) {
        h->asked_from = h->hold.n_seq;
        if (h->voiced && h->binder && h->binder->witnessed &&
            (!h->hold.past.start || h->hold.here >= h->hold.past.places ||
             h->hold.past.length[h->hold.here] != h->asked_from))
            hold_index(&h->hold,h->asked_from);
        if (h->res.enabled && h->hold.past.start && !h->hold.past.sides.joint)
            hold_interfaces(&h->hold);
        if (h->voiced && h->binder && h->binder->witnessed) locale_index(h);
        if (h->res.enabled) resonance_ensure(h);
        renew_spellings(h->binder);
        recurrence_prepare(h->binder);
    }
    if (!on && h->asking) {
        if (h->hold.n_seq > h->asked_from)
            h->hold.n_seq = h->asked_from, h->prompt_at = h->prompt_at < h->asked_from ? h->prompt_at : h->asked_from;
        for (size_t k = 0; k < h->n; k++) simplex_prune_unheard(&h->lv[k].m);
        simplex_prune_unheard(&h->coset_m);
    }
    h->asking = on;
}

void holarchy_reset(Holarchy *h) {
    resonance_reset(&h->res);
    forget_crossing(h);
    if (!h->asking) renew_spellings(h->binder);
    for (size_t k = 0; k < h->n; k++) {
        simplex_reset_wave(&h->lv[k].m), h->lv[k].at = h->lv[k].held = h->lv[k].prev = h->lv[k].turned = 0;
        if (h->asking) simplex_prune_unheard(&h->lv[k].m);
    }
    simplex_reset_wave(&h->coset_m), h->coset_last = NONE;
    if (h->asking) simplex_prune_unheard(&h->coset_m);
    if (h->asking && h->hold.here == h->here && h->hold.n_seq > h->asked_from) h->hold.n_seq = h->asked_from; /* the last
                                                                                                              * question let go */
    h->prompt_at = h->hold.n_seq;
    for (size_t j = 0; j < h->n_lending; j++) lending_clear(&h->lending[j]);
    h->n_wrote = h->wrote_from = h->said_units = h->held = h->written = h->n_tilt = 0;
    h->last_unit = NONE, h->say_began = h->writing = false, hold_class(h, NONE);
    for (size_t i = 0; i < h->n_knowers; i++) h->knower[i].rest(h->knower[i].self);
    for (size_t j = 0; j < h->n_above; j++) h->above[j].rest(h->above[j].self);
}

void holarchy_close(Holarchy *h) {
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

static size_t saying_step(Holarchy *h, Choice *choice) {
    Simplex *m = &h->lv[0].m;
    if (!m->n_ports) return NONE;
    if (!h->asking && !h->say_began) recurrence_prepare(h->binder);
    size_t was = moment_begun(h, h->here), here = h->here;
    /* A run inside a completed turn can predict its own continuation,
     * but has no measurement at the turn boundary. The whole turn
     * has observed both transitions, including a further turn. */
    if (h->n > 1 && !(h->turn_read && *h->turn_read)) { /* what level 1 lends her place, as when she hears */
        Scratch *sc = &h->scratch[0];
        sc->n_out = 0, lend_down(h, sc, &h->places[here], 0);
        for (size_t at = 0, *r; at < sc->n_out; at += (r[1 + 1] << 1) + 1 + 1 + 1)
            r = sc->out + at, simplex_lend(m, r[1], r + 1 + 1 + 1, r + 1 + 1 + 1 + r[1 + 1], r[1 + 1]);
    }
    if (h->voiced && !h->res.enabled && !h->say_began && h->n > 1 && h->hold.n_cls > 1 && h->hold.span) { /* she begins to say: the class her
                                                                                          * prompt's units score best is held */
        const Hold *t = &h->hold;
        size_t from = h->prompt_at < t->n_seq ? h->prompt_at : t->n_seq > t->span ? t->n_seq - t->span : 0;
        h->say_began = true, h->said_units = 0;
        hold_class(h, hold_begin(t, t->seq ? t->seq + from : NULL, t->n_seq - from));
        preserve_class(h);
    }
    waiting(h);
    coset_lend_escape(h);
    m->entry_limit = false, m->entry_room = 0;
    h->saying = true, knowers_tell(h, true, false), h->saying = false;
    m->future = h->res.enabled ? NULL : future(h);
    if (h->forbids) {
        size_t n = m->port_of_len, one = (size_t)1 << HOLD_FRACTION;
        bool any = false;
        h->forbid = room_for(h->forbid, &h->forbid_cap, n + 1, sizeof *h->forbid);
        for (size_t x = 0; x < n; x++) h->forbid[x] = h->forbids(h->forbids_of, x), any |= h->forbid[x] < one;
        m->forbid = any ? h->forbid : NULL, m->n_forbid = any ? n : 0;
    }
    if (h->res.enabled) m->region = NULL, m->local = NULL, m->bridge = resonance_apply, m->bridge_self = h;
    else m->bridge = NULL, m->bridge_self = NULL;
    size_t said = choice ? simplex_clamp(m,choice) : simplex_step(m,NONE), most = m->most_flow, sym = said;
    m->bridge = NULL, m->bridge_self = NULL;
    m->future = m->local = NULL, m->waiting = NULL;
    m->region = NULL, m->accept = 0;
    m->forbid = NULL, m->n_forbid = 0;
    m->entry_limit = false;
    m->spell_port = m->spell_time = 0;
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
        if (run_ends(h, k, L, r, sym, most)) {
            unit = unit_of(h, L, r->at), r->at = 0;
            if (!k) {
                coset_step_unit(h, unit);
                if (h->res.enabled) resonance_observe_unit(h, unit, true);
                if (!h->rollout_probe && h->on_unit && above_knows(h, unit, space_unit(h)))
                    h->on_unit(h->on_unit_ctx, unit, false);
            }
            if (!k) lendings_on(&h->places[here], NONE);
            if (!k && !h->rollout_probe && h->n > 1) lend_said(h, &h->places[here], unit);
            if (!k && !h->rollout_probe && h->knows_above && above_knows(h, unit, space_unit(h))) { /* the knower of level 1's units follows hers */
                for (size_t j = 0; j < h->n_above; j++) {
                    if (h->above[j].enter) h->above[j].enter(h->above[j].self, here);
                    h->above[j].follow(h->above[j].self, unit);
                }
            }
            if (!k && !h->rollout_probe && !h->res.enabled && h->said_class != NONE) { /* the unit she said is drawn from the class's bag, and at a stretch's end the
                                                * next class is dealt */
                if (unit >= h->said_drawn_cap) {
                    size_t cap = room_past(unit + 1);
                    h->said_drawn = resized(h->said_drawn, cap, sizeof *h->said_drawn);
                    memset(h->said_drawn + h->said_drawn_cap, 0, (cap - h->said_drawn_cap) * sizeof *h->said_drawn), h->said_drawn_cap = cap;
                }
                h->said_drawn[unit]++;
                if (hold_pays(&h->hold, h->said_class, unit)) saying_lay(&h->said, h, unit, NONE, hold_bag(&h->hold, h->said_class, unit, h->said_drawn[unit]));
                else if (h->said_drawn[unit] == 1) return_absent(h,unit);
                if (++h->said_units == h->hold.span)
                    h->said_units = 0, hold_class(h, h->binder && h->binder->witnessed ? h->said_class : hold_next(&h->hold, &h->lv[1].m, h->said_class));
            }
        }
        size_t next = runs_find(&L->runs, r->at, sym);
        r->at = next != NONE ? next : runs_child(&L->runs, r->at, sym, NONE), r->held = most;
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

size_t holarchy_say(Holarchy *h) { return saying_step(h,NULL); }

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
    Card *card = m->laid.parent_card;
    if (card) holarchy_lay(h, NULL);
    size_t was = moment_begun(h, h->here), here = h->here;
    if (h->n > 1 && !(h->turn_read && *h->turn_read)) {
        Scratch *sc = &h->scratch[0];
        sc->n_out = 0, lend_down(h, sc, &h->places[here], 0);
        for (size_t at = 0, *r; at < sc->n_out; at += (r[1 + 1] << 1) + 1 + 1 + 1)
            r = sc->out + at, simplex_lend(m, r[1], r + 1 + 1 + 1, r + 1 + 1 + 1 + r[1 + 1], r[1 + 1]);
    }
    waiting(h);
    coset_lend_escape(h);
    m->entry_limit = false, m->entry_room = 0;
    h->saying = true, knowers_tell(h, true, false), h->saying = false;
    m->future = h->res.enabled ? NULL : future(h);
    if (h->forbids) {
        size_t n = m->port_of_len, one = (size_t)1 << HOLD_FRACTION;
        bool any = false;
        h->forbid = room_for(h->forbid, &h->forbid_cap, n + 1, sizeof *h->forbid);
        for (size_t x = 0; x < n; x++) h->forbid[x] = h->forbids(h->forbids_of, x), any |= h->forbid[x] < one;
        m->forbid = any ? h->forbid : NULL, m->n_forbid = any ? n : 0;
    }
    if (h->res.enabled) m->region = NULL, m->local = NULL, m->bridge = resonance_apply, m->bridge_self = h;
    else m->bridge = NULL, m->bridge_self = NULL;
    size_t got = simplex_probe_drive(m, drive_out, cap);
    m->bridge = NULL, m->bridge_self = NULL;
    m->future = m->local = NULL, m->waiting = NULL;
    m->region = NULL, m->accept = 0;
    m->forbid = NULL, m->n_forbid = 0;
    m->entry_limit = false;
    m->spell_port = m->spell_time = 0;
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

/* ---- binding on units (holarchy.h) ------------------------------------------------------------------------------------- */

static void row_put(Row *w, size_t x) { w->at = room_for(w->at, &w->cap, w->n + 1, sizeof *w->at), w->at[w->n++] = x; }

enum { START = NONE - 1, WEFT = NONE - 1 - 1 }; /* the hub before a stretch's first register; before one after a register */

static Reach *reach_at(Registers *r, size_t k) { /* place k's passage, made empty where it has none */
    if (k >= r->n_reach) {
        size_t cap = room_past(k + 1);
        r->reach = resized(r->reach, cap, sizeof *r->reach);
        for (size_t q = r->n_reach; q < cap; q++) r->reach[q] = (Reach){.from = NONE, .last = START, .pending = NONE, .second = NONE, .second_before = NONE, .hub = NONE, .told = NONE, .y1 = NONE, .y2 = NONE};
        r->n_reach = cap;
    }
    return &r->reach[k];
}

static void passage_rest(Reach *g) { /* a prompt's start, or a rest the caller says: the passage let go */
    g->composed = false, bf_clear(&g->own);
    g->hist.n = g->regs.n = 0, g->stretch.n = 0, row_put(&g->stretch, 0);
    g->from = NONE, g->last = START, g->open = 0, g->pending = NONE, g->told = NONE, g->at = 0, g->hub = NONE;
    g->units = 0, g->second = g->second_before = NONE;
    g->remaining = g->hits = g->tries = g->hub_at = g->branches = 0;
    g->order = (Review){0};
}

/* No partial spelling, outstanding reference or local suffix crosses
 * from a lane in one partition to the same lane in the next. The
 * counters and the sensory turns follow the original tape in order
 * and do not take this cut. */
void holarchy_partition(Holarchy *h, size_t lanes) {
    forget_crossing(h);
    hold_partition(&h->hold,lanes);
    h->prompt_at = h->n_wrote = h->wrote_from = 0;
    h->last_unit = NONE, h->say_began = h->writing = false;
    simplex_reset_wave(&h->coset_m), h->coset_last = NONE;
    resonance_reset(&h->res);
    hold_class(h,NONE);
    for (size_t i = 0; i < h->n_lending; i++) lending_clear(h->lending+i);
    for (size_t k = 0; k < h->n_places; k++) {
        Lendings *p = h->places+k;
        p->prompt_at = 0;
        for (size_t i = 0; i < p->n_lending; i++) lending_clear(p->lending+i);
    }
    for (size_t k = 0; k < h->n; k++) {
        Level *l = h->lv+k;
        simplex_partition(&l->m);
        l->at = l->held = l->prev = l->turned = 0;
        for (size_t p = 0; p < l->n_places; p++) l->places[p] = (Run){.heard=l->places[p].heard};
    }
    Registers *r = h->binder;
    if (r) {
        r->published = 0;
        for (size_t p = 0; p < r->n_reach; p++) {
            Reach *g = r->reach+p;
            passage_rest(g), g->apart = false, g->y1 = g->y2 = NONE;
        }
    }
}

void holarchy_retire_places(Holarchy *h, const size_t *places, size_t n, size_t live_lanes, bool learn) {
    if (!n) return;
    if (h->crossing.ready || h->crossing.deficit) forget_crossing(h);
    for (size_t k = 0; k < h->n; k++) {
        Level *l = h->lv + k;
        simplex_retire_places(&l->m, places, n);
        for (size_t i = 0; i < n; i++) {
            size_t pl = places[i];
            if (pl == h->here) l->at = l->held = l->prev = l->turned = 0;
            if (pl < l->n_places) l->places[pl] = (Run){.heard = l->places[pl].heard};
        }
    }
    for (size_t i = 0; i < n; i++) {
        size_t pl = places[i];
        if (pl == h->here) {
            h->prompt_at = h->n_wrote = h->wrote_from = 0;
            h->last_unit = NONE, h->say_began = h->writing = false;
            simplex_reset_wave(&h->coset_m), h->coset_last = NONE;
            resonance_reset(&h->res);
            hold_class(h, NONE);
            for (size_t j = 0; j < h->n_lending; j++) lending_clear(h->lending + j);
        }
        if (pl < h->n_places) {
            Lendings *p = h->places + pl;
            p->prompt_at = 0;
            for (size_t j = 0; j < p->n_lending; j++) lending_clear(p->lending + j);
        }
        hold_retire_place(&h->hold, pl, live_lanes);
        if (h->binder && pl < h->binder->n_reach) {
            Reach *g = h->binder->reach + pl;
            passage_rest(g), g->apart = false, g->y1 = g->y2 = NONE;
        }
    }
    (void)learn;
}

void holarchy_adapt_places(Holarchy *h, size_t old_lanes, size_t new_lanes) {
    if (!new_lanes) new_lanes = 1;
    forget_crossing(h);
    hold_adapt_places(&h->hold, old_lanes, new_lanes);
    h->here = 0, h->prompt_at = h->n_wrote = h->wrote_from = 0;
    h->last_unit = NONE, h->say_began = h->writing = false;
    simplex_reset_wave(&h->coset_m), h->coset_last = NONE;
    resonance_reset(&h->res);
    hold_class(h, NONE);
    for (size_t i = 0; i < h->n_lending; i++) lending_clear(h->lending + i);
    for (size_t k = 0; k < h->n_places; k++) {
        Lendings *p = h->places + k;
        p->prompt_at = 0;
        for (size_t i = 0; i < p->n_lending; i++) lending_clear(p->lending + i);
    }
    for (size_t k = 0; k < h->n; k++) {
        Level *l = h->lv + k;
        simplex_partition(&l->m);
        simplex_enter(&l->m, 0);
        l->at = l->held = l->prev = l->turned = 0;
        for (size_t p = 0; p < l->n_places; p++) l->places[p] = (Run){.heard = l->places[p].heard};
    }
    Registers *r = h->binder;
    if (r) {
        r->published = 0, r->here = 0;
        for (size_t p = 0; p < r->n_reach; p++) {
            Reach *g = r->reach + p;
            passage_rest(g), g->apart = false, g->y1 = g->y2 = NONE;
        }
    }
}

/* An observation quoted without any spelling detail is still meaningful.
 * The specialised addresses can be assigned to different spellings. */
static void keep_root(Exposure *s) {
    if (!s->address.n_nodes) return;
    Distinction root = s->by[0];
    runs_free(&s->address), runs_init(&s->address,0);
    free(s->by);
    s->by = nought(1,sizeof *s->by), s->room = 1, s->by[0] = root;
}

static void forget_conditions(Registers *r) {
    prerequisites_free(&r->prior);
    for (size_t i = 0; i < r->n_reach; i++) recent_free(&r->reach[i].recent);
    r->pending_n = 0;
}

/* A node number is local to one lifetime of a spelling tree. In bounded
 * hearings restart the dictionaries that use these numbers as keys or
 * destinations before a retired address can be handed out again. Keep
 * the cut, counts on surviving words, and address-independent clocks. */
/* A tree the binder keys by units, kept but for the paths through a unit let go (gone, by node of level 0's runs; a unit is the
 * key kinds + its node): made anew in its order, each node's count carried, and where it keys edges (tally: by edge its hits and
 * tries) each leaf's edge numbered anew as it is made. What the binder learned of the units she keeps stays (on the whole rung's
 * world bound at 33.5 million vertices, clearing every edge and second at the one letting go near its end took the far binding
 * rows from 30 to 14). */
static size_t units_count_kept(const Registers *r, const Runs *old, size_t at, const Row *was,
                               const bool *gone, size_t n_gone, size_t cutoff) {
    const Spelling *v = &old->node[at];
    size_t kept = 0;
    for (size_t j = 0; j < v->kid_len; j++) {
        size_t c = old->kid[v->kid_off + j], x = old->node[c].sym;
        if (x >= r->kinds && x < WEFT && x - r->kinds < n_gone && gone[x - r->kinds]) continue;
        const Spelling *ch = &old->node[c];
        if (!ch->kid_len) {
            if (cutoff) {
                size_t score = was ? (ch->n != NONE ? was->at[ch->n << 1] : 0) : (ch->n != NONE ? ch->n : 0);
                if (score <= cutoff) continue;
            }
            kept++;
        } else {
            size_t sub = units_count_kept(r, old, c, was, gone, n_gone, cutoff);
            if (sub || !cutoff) kept += sub + 1;
        }
    }
    return kept;
}

static bool kept_under(const Registers *r, const Runs *old, size_t at, Runs *now, size_t to, const Row *was, Row *tally,
                       const bool *gone, size_t n_gone, size_t cutoff) {
    const Spelling *v = &old->node[at];
    bool any = false;
    for (size_t j = 0; j < v->kid_len; j++) {
        size_t c = old->kid[v->kid_off + j], x = old->node[c].sym;
        if (x >= r->kinds && x < WEFT && x - r->kinds < n_gone && gone[x - r->kinds]) continue;
        const Spelling *ch = &old->node[c];
        if (cutoff && !ch->kid_len) {
            size_t score = was ? (ch->n != NONE ? was->at[ch->n << 1] : 0) : (ch->n != NONE ? ch->n : 0);
            if (score <= cutoff) continue;
        }
        if (cutoff && ch->kid_len && !units_count_kept(r, old, c, was, gone, n_gone, cutoff)) continue;
        size_t d = runs_child(now, to, x, NONE), e = ch->n;
        if (tally && e != NONE) now->node[d].n = tally->n >> 1, row_put(tally, was->at[e << 1]), row_put(tally, was->at[(e << 1) + 1]);
        else now->node[d].n = e;
        kept_under(r, old, c, now, d, was, tally, gone, n_gone, cutoff);
        any = true;
    }
    return any;
}

static void units_kept(const Registers *r, Runs *R, Row *tally, const bool *gone, size_t n_gone) {
    size_t cutoff = 0, lim = r->max_contacts;
    if (lim && R->n_nodes >= lim) {
        size_t target = lim - (lim >> 1 >> 1);
        cutoff = 1;
        while (cutoff < (NONE >> 1) && units_count_kept(r, R, 0, tally, gone, n_gone, cutoff) > target) cutoff <<= 1;
    }
    Runs now;
    Row fresh = {0};
    runs_init(&now, NONE), (void)kept_under(r, R, 0, &now, 0, tally, tally ? &fresh : NULL, gone, n_gone, cutoff);
    runs_free(R), *R = now;
    if (tally) free(tally->at), *tally = fresh;
}

/* The numeric part of a quotation (depth, elapsed time, evidence,
 * bracket state) outlives a spelling. Only its final lexical fields
 * refer to spelling numbers. Walk those fields explicitly so that a
 * price class with the same number as a retired word is not lost. */
typedef struct {
    const Registers *r;
    const bool *gone;
    size_t n_gone, first, cutoff;
    const Runs *old;
    Runs next;
    size_t cap;
    Tube *rates;
    Exposure *price;
    Distinction *by;
    bool prune;
} Retention;

static size_t retain_count(const Retention *t, size_t was, size_t level, size_t cutoff) {
    const Spelling *v = t->old->node + was;
    size_t kept = 0;
    for (size_t i = 0; i < v->kid_len; i++) {
        size_t c = t->old->kid[v->kid_off + i], x = t->old->node[c].sym;
        if (level >= t->first && x >= t->r->kinds && x < WEFT && x - t->r->kinds < t->n_gone && t->gone[x - t->r->kinds]) continue;
        if (level >= t->first && !t->old->node[c].kid_len) {
            size_t n = t->price ? t->price->by[c].n : t->r->rates[c].carried + t->r->rates[c].missed;
            if (n <= cutoff) continue;
        }
        kept += 1 + retain_count(t, c, level + 1, cutoff);
    }
    return kept;
}

/* Resetting the recent frequency clock can hide an address whose
 * own returns are still decisive. Give that spelling permission to
 * reach its account for the next interval. This bit confers neither
 * hub status nor a prediction. Rebuild it only from surviving
 * contacts, so a recycled address inherits no such permission. */
static void renew_spellings(Registers *r) {
    if (!r || !r->witnessed || r->remember) return;
    bf_clear(&r->previous);
    for (size_t at = 1; at < r->cross.n_nodes; at++) {
        const Tube t = r->rates[at];
        if (t.carried <= t.missed || t.carried-t.missed <= hold_places(t.carried+t.missed)) continue;
        size_t a = at;
        for (size_t i = 0; a && i < CONTACT_NEIGHBOUR; i++) a = r->cross.node[a].parent;
        if (!a) continue;
        size_t x = r->cross.node[at].sym;
        if (x >= r->kinds && x < WEFT && x-r->kinds < r->unit_cap) bf_set(&r->previous,x-r->kinds);
    }
}

static void retain_under(Retention *t, size_t was, size_t to, size_t level) {
    if (t->price) {
        t->by = nought_for(t->by,&t->cap,to+1,sizeof *t->by);
        t->by[to] = t->price->by[was];
    } else if (was) {
        t->rates = nought_for(t->rates,&t->cap,to+1,sizeof *t->rates);
        t->rates[to] = t->r->rates[was];
    }
    const Spelling *v = t->old->node+was;
    for (size_t i = 0; i < v->kid_len; i++) {
        size_t c = t->old->kid[v->kid_off+i], x = t->old->node[c].sym;
        if (level >= t->first && x >= t->r->kinds && x < WEFT && x-t->r->kinds < t->n_gone && t->gone[x-t->r->kinds]) continue;
        if (t->prune && level >= t->first && !t->old->node[c].kid_len) {
            size_t n = t->price ? t->price->by[c].n : t->r->rates[c].carried+t->r->rates[c].missed;
            if (n <= t->cutoff) continue;
        }
        size_t k = runs_child(&t->next,to,x,0);
        retain_under(t,c,k,level+1);
    }
}

static void retain_prices(Registers *r, Exposure *price, size_t lexical, const bool *gone, size_t n_gone) {
    Runs *tree = price ? &price->address : &r->cross;
    if (!tree->n_nodes) return;
    size_t limit = price ? price->limit : r->max_contacts;
    Retention t = {.r=r,.gone=gone,.n_gone=n_gone,.first=lexical,.cutoff=1 + 1,.old=tree,.price=price,
                   .prune=limit && tree->n_nodes >= limit};
    if (t.prune) {
        size_t target = limit - (limit >> 1 >> 1);
        while (t.cutoff < (NONE >> 1) && retain_count(&t, 0, 0, t.cutoff) > target) t.cutoff <<= 1;
    }
    runs_init(&t.next,0);
    retain_under(&t,0,0,0);
    runs_free(tree), *tree = t.next;
    if (price) free(price->by), price->by = t.by, price->room = t.cap;
    else free(r->rates), r->rates = t.rates, r->rates_cap = t.cap;
}

static void binder_bound(Registers *r) {
    if (!r || !r->max_contacts) return;
    bool over_e = r->edges.n_nodes >= r->max_contacts, over_s = r->seconds.n_nodes >= r->max_contacts;
    bool over_c = r->cross.n_nodes >= r->max_contacts, over_r = r->role.limit && r->role.address.n_nodes >= r->role.limit;
    bool over_q = r->condition.limit && r->condition.address.n_nodes >= r->condition.limit;
    if (!over_e && !over_s && !over_c && !over_r && !over_q) return;
    if (over_e) units_kept(r, &r->edges, &r->tally, NULL, 0);
    if (over_s) units_kept(r, &r->seconds, NULL, NULL, 0);
    if (over_c) retain_prices(r, NULL, CONTACT_NEIGHBOUR, NULL, 0);
    if (over_r) retain_prices(r, &r->role, ROLE_NEIGHBOUR, NULL, 0);
    if (over_q) retain_prices(r, &r->condition, OFFER_CUE, NULL, 0);
    if (over_c || over_r || over_q) renew_spellings(r);
}

static void addresses_retired(Registers *r, const bool *gone, size_t n_gone) {
    bf_clear(&r->honoured), bf_clear(&r->previous), bf_clear(&r->connectors);
    forget_conditions(r);
    const Runs *spelling = &r->h->lv[0].runs;
    r->n_units = 0;
    if (r->unit_cap) memset(r->unit_seen,0,r->unit_cap*sizeof *r->unit_seen);
    for (size_t i = 1; i < r->unit_cap && i < spelling->n_nodes; i++) if (r->unit_n[i]) {
        r->n_units = hold_sum(r->n_units,r->unit_n[i],"the remaining units");
        for (size_t j = i; j && !r->unit_seen[j]; j = spelling->node[j].parent)
            r->unit_seen[j] = true;
    }
    units_kept(r, &r->edges, &r->tally, gone, n_gone), units_kept(r, &r->seconds, NULL, gone, n_gone);
    runs_free(&r->cedges), runs_init(&r->cedges,NONE), r->ctally.n = 0;
    if (r->max_contacts) {
        /* Last two fields of a contact and a role, last field of a
         * letter offer. See neighbourhood, crossing and return_rate. */
        retain_prices(r,NULL,CONTACT_NEIGHBOUR,gone,n_gone);
        retain_prices(r,&r->role,ROLE_NEIGHBOUR,gone,n_gone);
        retain_prices(r,&r->condition,OFFER_CUE,gone,n_gone);
        renew_spellings(r);
    } else {
        runs_free(&r->cross), runs_init(&r->cross,0);
        free(r->rates), r->rates = NULL, r->rates_cap = 0;
        keep_root(&r->condition), keep_root(&r->role);
    }
    runs_free(&r->encounters), runs_init(&r->encounters,NONE);
    free(r->exchange), r->exchange = NULL, r->n_exchange = r->room_exchange = 0;
    runs_free(&r->links), runs_init(&r->links,0);
    free(r->visits), r->visits = NULL, r->visits_cap = 0;
    partition_free(&r->stationary);
    for (size_t i = 0; i < r->n_reach; i++) passage_rest(r->reach+i);
}

/* The caller's brackets and rests as the last cut read them: the counters and the steps learn beside the binder, on threads of
 * their own, so it asks them only as it cuts. */
static bool is_bracket(const Registers *r, size_t sym, size_t which) { return r->said[sym] == which; }
static bool is_rest(const Registers *r, size_t sym) { return r->said[sym] == 1 + 1 + 1; }

/* The units of what each place heard with seps the separators, each separator a unit of its own: their stream and lexicon in
 * 2^-16 binary places (places: the places of a symbol). */
static size_t units_cost(const Registers *r, const bool *seps, size_t places) {
    Runs U;
    runs_init(&U, 0);
    size_t *depth = NULL, depth_cap = 0, total = 0, cost = 0;
    depth = room_for(depth, &depth_cap, 1, sizeof *depth), depth[0] = 0;
    for (size_t p = 0; p < r->n_reach; p++) {
        size_t n = r->reach[p].text.n - r->reach[p].text_from;
        if (!n) continue;
        const size_t *text = r->reach[p].text.at + r->reach[p].text_from;
        for (size_t i = 0, at = 0; i <= n; i++) {
            bool sep = i < n && seps[text[i]];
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

static void costs_part(void *ctx, size_t core, size_t from, size_t to) { /* the units' cost with the first k separators, k past from */
    Costs *c = ctx;
    bool *seps = nought(c->r->kinds, sizeof *seps);
    (void)core;
    for (size_t k = from + 1; k <= to; k++) {
        for (size_t i = 0; i < k; i++) seps[c->order[i]] = true;
        c->cost[k] = units_cost(c->r, seps, c->places);
    }
    free(seps);
}

typedef unsigned __int128 wide; /* a product of two counts and a spread, compared whole */

static wide shares_apart(const size_t *c1, const size_t *c2, size_t K, size_t *t2) { /* how far two counts' shares lie (times both totals) */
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

/* Left-right transition symmetry (reversal-invariant): interior operand/alphabet symbols
 * (e.g. hex digits in disassembly, permutation digits in Cayley tables) have nearly symmetric
 * left and right neighbour distributions and touch the primary space less than half as often
 * as their visits, unlike asymmetric boundaries or space-flanked standalone delimiters. */
static void lr_asym(const Registers *r, size_t b, wide *asym_out, wide *tot_out) {
    size_t K = r->kinds;
    wide asym = 0, tot = 0;
    for (size_t x = 0; x < K; x++) {
        size_t l = r->pair[x * K + b], rt = r->pair[b * K + x];
        asym += l > rt ? l - rt : rt - l;
        tot += (wide)l + rt;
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
        bwd_o += r->pair[x * K + b] != 0;
        fwd_o += r->pair[b * K + x] != 0;
    }
    size_t hi = bwd_o > fwd_o ? bwd_o : fwd_o;
    size_t lo = bwd_o < fwd_o ? bwd_o : fwd_o;
    size_t min_hi = need > 1 ? need - 1 : 1;
    return hi >= min_hi && hi >= ((lo + 1) << 1);
}

/* Word-edge letter veto (reversal-invariant): a symbol glued to at most one non-space
 * neighbour on each side (not an arrow/multi-char delimiter made of separators or a
 * space-touching partner) is a letter of a fixed word stem (e.g. opcode letters), not
 * a codec boundary. */
static bool sep_word_edge_veto(const Registers *r, const bool *sep, size_t b, size_t space) {
    size_t K = r->kinds, bwd_o = 0, fwd_o = 0, bwd_ns = 0, fwd_ns = 0;
    size_t lone_l = NONE, lone_r = NONE;
    for (size_t x = 0; x < K; x++) {
        if (x == b || x == space) continue;
        bool l = r->pair[x * K + b] != 0, rt = r->pair[b * K + x] != 0;
        if (l) {
            bwd_o++;
            if (!sep[x]) bwd_ns++, lone_l = x;
        }
        if (rt) {
            fwd_o++;
            if (!sep[x]) fwd_ns++, lone_r = x;
        }
    }
    if (bwd_o <= 1 && fwd_o <= 1 && bwd_ns >= 1 && fwd_ns >= 1) return true;
    if (bwd_o == 1 && !fwd_o && bwd_ns == 1 && lone_l != NONE &&
        !r->pair[space * K + lone_l] && !r->pair[lone_l * K + space]) return true;
    if (fwd_o == 1 && !bwd_o && fwd_ns == 1 && lone_r != NONE &&
        !r->pair[space * K + lone_r] && !r->pair[lone_r * K + space]) return true;
    return false;
}

/* Two-sided boundary test (holarchy.h): a non-primary separator meets the
 * primary space at least as often as under independence, shows strongly asymmetric
 * directional fan-out (e.g. ':', ',', '\t', '\n' in structured listings), or is a
 * strongly asymmetric self-repeating boundary whose space + self contacts meet
 * independence. Reversal-invariant. */
static bool two_sided_ok(const Registers *r, size_t b, size_t space) {
    size_t K = r->kinds, visits = r->count[b];
    if (!visits || sym_interior_veto(r, b, space)) return false;
    size_t contacts = r->pair[b * K + space] + r->pair[space * K + b];
    if ((wide)(contacts + hold_places(visits)) * r->heard >= ((wide)visits * r->count[space] << 1)) return true;
    wide asym = 0, tot = 0;
    lr_asym(r, b, &asym, &tot);
    if (dir_branch_ok(r, b, space, asym, tot)) return true;
    if ((asym << 1) <= tot) return false;
    size_t bb = r->pair[b * K + b];
    return (wide)bb * r->heard >= ((wide)visits * visits << 1) &&
           (wide)(contacts + (bb << 1) + hold_places(visits)) * r->heard >= ((wide)visits * r->count[space] << 1);
}

static bool sep_vetoed_in(const Registers *r, const bool *sep, size_t b, size_t space, size_t *in_out, size_t *all_out) {
    size_t K = r->kinds;
    wide in = 0, all = 0;
    for (size_t x = 0; x < K; x++) {
        if (sep[x]) continue;
        wide c = (wide)r->pair[b * K + x] + r->tri[(b * K + space) * K + x];
        all += c, in += r->pair[space * K + x] ? c : 0;
    }
    if (in_out) *in_out = (size_t)in;
    if (all_out) *all_out = (size_t)all;
    return all && in << 1 < all;
}

static bool sep_vetoed_pre(const Registers *r, const bool *sep, size_t b, size_t space) {
    size_t K = r->kinds;
    wide in = 0, all = 0;
    for (size_t x = 0; x < K; x++) {
        if (sep[x]) continue;
        wide c = (wide)r->pair[x * K + b] + r->tri[(x * K + space) * K + b];
        all += c, in += r->pair[x * K + space] ? c : 0;
    }
    return all && in << 1 < all;
}

static bool bracket_boundary_ok(const Registers *r, const bool *sep, size_t b, size_t space) {
    if (sym_interior_veto(r, b, space) || sep_word_edge_veto(r, sep, b, space)) return false;
    wide asym = 0, tot = 0;
    lr_asym(r, b, &asym, &tot);
    if (dir_branch_ok(r, b, space, asym, tot)) return true;
    size_t K = r->kinds;
    size_t br = is_bracket(r, b, 1) ? 1 : 1 + 1;
    if (br == 1) {
        size_t in = 0, all = 0;
        if (sep_vetoed_in(r, sep, b, space, &in, &all)) return false;
        return all ? true : r->pair[space * K + b] != 0;
    }
    wide all = 0;
    for (size_t x = 0; x < K; x++)
        if (!sep[x]) all += (wide)r->pair[x * K + b] + r->tri[(x * K + space) * K + b];
    if (sep_vetoed_pre(r, sep, b, space)) return false;
    return all ? true : r->pair[b * K + space] != 0;
}

static bool bilateral_space_ok(const Registers *r, size_t b) {
    size_t K = r->kinds, bwd = 0, fwd = 0, need = hold_places(r->seen);
    if (!r->count[b] || need <= 1) return false;
    for (size_t x = 0; x < K; x++) {
        if (x == b) continue;
        bwd += r->pair[x * K + b] != 0;
        fwd += r->pair[b * K + x] != 0;
    }
    return bwd >= need && fwd >= need;
}

/* The cut, read off her medium's counts and the binder's own (holarchy.h), into sep, rest and space. */
static void cut_of(Registers *r, bool *sep, bool *rest, size_t *space) {
    size_t K = r->kinds, *s1 = nought(K * K, sizeof *s1), *s2 = nought(K * K, sizeof *s2), *den = nought(K, sizeof *den), *order = nought(K, sizeof *order), n_order = 0;
    wide *num = nought(K, sizeof *num);
    simplex_pairs_before(&r->h->lv[0].m, K, s1, s2);
    for (size_t b = 0; b < K; b++)
        for (size_t x = 0; x < K; x++)
            if (r->pair[b * K + x] && s2[b * K + x]) num[b] += (wide)r->pair[b * K + x] * (((wide)s1[b * K + x] * s1[b * K + x] << HOLD_FRACTION) / s2[b * K + x]), den[b] += r->pair[b * K + x];
    for (size_t b = 0; b < K; b++) { /* the most scattering first, compared by cross-multiplying */
        if (!den[b]) continue;
        size_t i = n_order;
        while (i && num[b] * den[order[i - 1]] > num[order[i - 1]] * den[b]) i--;
        memmove(order + i + 1, order + i, (n_order - i) * sizeof *order), order[i] = b, n_order++;
    }
    size_t places = (size_t)hold_places(r->seen) << HOLD_FRACTION, best = 0, best_k = 0, most = (size_t)hold_places(r->seen) << 1;
    Costs c = {r, order, places, nought(most + 1, sizeof *c.cost)};
    crew_run(r->h->hold.crew, most < n_order ? most : n_order, costs_part, &c); /* each k's units on a core of its own */
    for (size_t k = 1; k <= n_order && k <= most && (!best_k || k <= best_k << 1 || k <= hold_places(r->seen)); k++) /* the first
                                                    * k where the units cost least, looked for past twice the best and the places
                                                    * of the kinds, and no further than twice those */
        if (best_k == 0 || c.cost[k] < best) best = c.cost[k], best_k = k;
    r->cut_order = resized(r->cut_order, n_order + 1, sizeof *r->cut_order), r->n_cut_order = n_order; /* the margins kept */
    if (n_order) memcpy(r->cut_order, order, n_order * sizeof *order);
    r->n_cut_cost = (most < n_order ? most : n_order) + 1, r->cut_cost = resized(r->cut_cost, r->n_cut_cost + 1, sizeof *r->cut_cost);
    memcpy(r->cut_cost, c.cost, r->n_cut_cost * sizeof *c.cost), r->cut_k = best_k;
    r->cut_short = best_k && best_k == (most < n_order ? most : n_order) && best_k < n_order; /* the least at the edge of the search */
    free(c.cost);
    bool *seps = nought(K, sizeof *seps);
    for (size_t b = 0; b < K; b++) sep[b] = rest[b] = false;
    for (size_t k = 0; k < best_k; k++) sep[order[k]] = true;
    for (size_t b = 0; b < K; b++)
        if (r->count[b] && (is_bracket(r, b, 1) || is_bracket(r, b, 1 + 1) || is_rest(r, b))) sep[b] = true;
    *space = NONE;
    for (size_t b = 0; b < K; b++) /* the space: the commonest separator that is no bracket and no rest of the caller's */
        if (sep[b] && !is_bracket(r, b, 1) && !is_bracket(r, b, 1 + 1) && !is_rest(r, b) && (*space == NONE || r->count[b] > r->count[*space])) *space = b;
    if (r->two_sided) {
        size_t dom = NONE;
        for (size_t b = 0; b < K; b++)
            if (r->count[b] && !is_rest(r, b) && (dom == NONE || r->count[b] > r->count[dom])) dom = b;
        if (dom != NONE && !sep[dom] && bilateral_space_ok(r, dom)) {
            if (*space == NONE || !bilateral_space_ok(r, *space)) {
                sep[dom] = true, *space = dom;
            } else if (r->count[dom] > (r->count[*space] << 1)) {
                size_t base_c = units_cost(r, sep, places);
                sep[dom] = true;
                if (units_cost(r, sep, places) < base_c) *space = dom;
                else sep[dom] = false;
            }
        }
    }
    if (*space == NONE) {
        for (size_t b = 0; b < K; b++) rest[b] = sep[b] && is_rest(r, b);
        free(s1), free(s2), free(den), free(order), free(num), free(seps);
        return;
    }
    r->veto_in = room_for(r->veto_in, &r->veto_cap, K + 1, sizeof *r->veto_in), r->veto_all = resized(r->veto_all, r->veto_cap, sizeof *r->veto_all);
    memset(r->veto_in, 0, K * sizeof *r->veto_in), memset(r->veto_all, 0, K * sizeof *r->veto_all);
    for (size_t b = 0; b < K; b++) { /* a separator inside units let go: half or more of what follows it, past one space, begins
                                      * no unit as what follows the space does (a lead octet of UTF-8 is followed by its
                                      * continuations alone: on the whole rung one stood among the separators at every read) */
        if (!sep[b] || b == *space || is_bracket(r, b, 1) || is_bracket(r, b, 1 + 1) || is_rest(r, b)) continue;
        seps[b] = sep_vetoed_in(r, sep, b, *space, &r->veto_in[b], &r->veto_all[b]);
    }
    for (size_t b = 0; b < K; b++) sep[b] = sep[b] && !seps[b];
    bool any = false;
    for (size_t b = 0; b < K; b++) any |= rest[b] = sep[b] && is_rest(r, b);
    /* Filter false-bracket and interior operand symbols before selecting any fallback rest,
     * then rescue any boundary symbol blocked behind a vetoed interior letter in order[]
     * whenever admitting it saves more than one symbol-width per occurrence. */
    if (r->two_sided) {
        for (size_t b = 0; b < K; b++) {
            if (!sep[b] || b == *space) continue;
            if (rest[b]) {
                bool caller_rest = r->rests && r->rests(r->rests_of, b);
                if (sep_word_edge_veto(r, sep, b, *space) || (!caller_rest && sym_interior_veto(r, b, *space)))
                    sep[b] = false, rest[b] = false;
                continue;
            }
            if (is_bracket(r, b, 1) || is_bracket(r, b, 1 + 1)) {
                if (!bracket_boundary_ok(r, sep, b, *space)) sep[b] = false;
            } else if (!two_sided_ok(r, b, *space) || sep_word_edge_veto(r, sep, b, *space)) {
                sep[b] = false;
            }
        }
        any = false;
        for (size_t b = 0; b < K; b++) any |= rest[b];
        size_t *scnt = nought(K, sizeof *scnt);
        for (size_t p = 0; p < r->n_reach; p++) {
            size_t tn = r->reach[p].text.n - r->reach[p].text_from;
            if (!tn) continue;
            const size_t *txt = r->reach[p].text.at + r->reach[p].text_from;
            for (size_t i = 0; i < tn; i++) if (txt[i] < K) scnt[txt[i]]++;
        }
        size_t base_cost = units_cost(r, sep, places);
        for (size_t k = 0; k < n_order; k++) {
            size_t b = order[k];
            if (sep[b] || b == *space || !scnt[b] || is_bracket(r, b, 1) || is_bracket(r, b, 1 + 1)) continue;
            if (k >= most) {
                wide asym = 0, tot = 0;
                lr_asym(r, b, &asym, &tot);
                if (!dir_branch_ok(r, b, *space, asym, tot)) continue;
            }
            if (sep_vetoed_in(r, sep, b, *space, NULL, NULL) || !two_sided_ok(r, b, *space) ||
                sep_word_edge_veto(r, sep, b, *space)) continue;
            sep[b] = true;
            size_t c1 = units_cost(r, sep, places);
            if ((wide)c1 + (wide)scnt[b] * places < (wide)base_cost) base_cost = c1;
            else sep[b] = false;
        }
        free(scnt);
    }
    if (!any) { /* none of the caller's: the separator with the widest distinct neighbours (reversal-invariant) */
        size_t most_r = NONE, follows = 0;
        for (size_t b = 0; b < K; b++) {
            if (!sep[b] || b == *space || is_bracket(r, b, 1) || is_bracket(r, b, 1 + 1)) continue;
            size_t f = 0;
            for (size_t x = 0; x < K; x++) {
                f += r->pair[b * K + x] != 0;
                if (r->two_sided) f += r->pair[x * K + b] != 0;
            }
            if (most_r == NONE || f > follows) most_r = b, follows = f;
        }
        if (most_r != NONE) rest[most_r] = true;
    }
    size_t *after = nought(K * (1 + 1 + 1), sizeof *after), *ap = after + K, *word = ap + K;
    for (size_t x = 0; x < K; x++) word[x] = sep[x] ? 0 : r->pair[*space * K + x];
    bool *primary = nought(K, sizeof *primary);
    memcpy(primary, rest, K * sizeof *primary);
    for (size_t p = 0; p < K; p++) { /* each separator after which the next word lies nearer a rest's than the space's */
        if (!primary[p]) continue;
        for (size_t x = 0; x < K; x++) ap[x] = sep[x] ? 0 : r->pair[p * K + x] + r->tri[(p * K + *space) * K + x];
        for (size_t b = 0; b < K; b++) {
            if (!sep[b] || b == *space || primary[b] || is_bracket(r, b, 1) || is_bracket(r, b, 1 + 1) || is_rest(r, b)) continue;
            bool right_space_punct = r->pair[b * K + *space] > (r->pair[*space * K + b] << 1);
            if (r->two_sided && sym_interior_veto(r, b, *space) && !right_space_punct) continue;
            size_t tb = 0, tp, ts;
            for (size_t x = 0; x < K; x++) tb += after[x] = sep[x] ? 0 : r->pair[b * K + x] + r->tri[(b * K + *space) * K + x];
            wide a = shares_apart(after, ap, K, &tp), c = shares_apart(after, word, K, &ts);
            if (tb && tp && ts && a * ts < c * tp) {
                rest[b] = true;
            } else if (r->two_sided && right_space_punct) {
                /* Dual-role punctuation (e.g. '.' in code+prose corpora): check space-followed trigram
                 * followers so interior member-access uses (self.x) do not drown out sentence closures (". The"). */
                size_t tb2 = 0, tp2, ts2;
                for (size_t x = 0; x < K; x++) tb2 += after[x] = sep[x] ? 0 : r->tri[(b * K + *space) * K + x];
                wide a2 = shares_apart(after, ap, K, &tp2), c2 = shares_apart(after, word, K, &ts2);
                if (tb2 && tp2 && ts2 && a2 * ts2 < c2 * tp2) rest[b] = true;
            }
        }
    }
    free(s1), free(s2), free(den), free(order), free(num), free(seps), free(after), free(primary);
}

static void units_let_go(Registers *r) { /* the units heard whole let go: none counted, none named */
    if (r->unit_cap) memset(r->unit_n, 0, r->unit_cap * sizeof *r->unit_n), memset(r->unit_seen, 0, r->unit_cap * sizeof *r->unit_seen);
    r->n_units = 0;
}

static void cut_read(Registers *r) { /* a cut read: two that agree settle it; one that moves lets go what was bound */
    size_t K = r->kinds, space;
    bool *sep = nought(K + K, sizeof *sep), *rest = sep + K;
    cut_of(r, sep, rest, &space);
    bool same = !r->cut_short && r->was_any && space == r->was_space && !memcmp(sep, r->was_sep, K * sizeof *sep) && !memcmp(rest, r->was_rest, K * sizeof *rest), moved = false;
    r->any_agreed = false;
    for (size_t b = 0; b < K; b++) { /* level 0's separators: those this cut and the last agree on */
        bool a = r->was_any && r->was_sep[b] && sep[b];
        moved |= a != r->agreed[b], r->agreed[b] = a, r->any_agreed |= a;
    }
    r->reads += moved;
    bool *rests = nought(K, sizeof *rests); /* the binder's own: the separators and rests this cut and the last agree on (one cut
                                             * alone moved with a few lines more: 712 lines of sums in words in the whole rung's
                                             * 85 MB took the vowels, and every binding row fell to nought) */
    for (size_t b = 0; b < K; b++) rests[b] = r->agreed[b] && rest[b] && r->was_any && r->was_rest[b];
    size_t space_agreed = space != NONE && r->agreed[space] ? space : NONE;
    if (r->tell_cuts) { /* the dissection's history: this cut, its count and margins, and what it agreed with the last */
        size_t k = r->cut_k, c1 = k < r->n_cut_cost ? r->cut_cost[k] : 0, c0 = k && k - 1 < r->n_cut_cost ? r->cut_cost[k - 1] : 0;
        fprintf(stderr, "DISSECT cut read heard=%zu: %zu of %zu, one fewer %zu bits dearer of %zu; separators", r->heard, k, r->n_cut_order,
                c0 > c1 ? (c0 - c1) >> HOLD_FRACTION : 0, c1 >> HOLD_FRACTION);
        for (size_t b = 0; b < K; b++)
            if (sep[b]) fprintf(stderr, " \\%zu%s", b, r->was_any && r->was_sep[b] ? "" : "(new)");
        fprintf(stderr, "; let go");
        for (size_t b = 0; b < K; b++)
            if (r->was_any && r->was_sep[b] && !sep[b]) fprintf(stderr, " \\%zu", b);
        fputc('\n', stderr);
    }
    bool cuts = false; /* a cut of no separator settles nothing: taught a school first, an empty cut settled on it and was never
                        * read again, level 0 cut 1.7 million units where the mixed world gives 592 thousand and the binder bound none */
    for (size_t b = 0; b < K && !cuts; b++) cuts = sep[b];
    r->settled = same && cuts, r->was_any = true, r->was_space = space;
    memcpy(r->was_sep, sep, K * sizeof *sep), memcpy(r->was_rest, rest, K * sizeof *rest);
    if (memcmp(r->agreed, r->sep, K * sizeof *sep) || memcmp(rests, r->rest, K * sizeof *rest)) {
        bf_clear(&r->honoured), bf_clear(&r->previous), bf_clear(&r->connectors);
        forget_conditions(r);
        memcpy(r->sep, r->agreed, K * sizeof *sep), memcpy(r->rest, rests, K * sizeof *rest), r->space = space_agreed, r->any = false;
        for (size_t b = 0; b < K; b++) r->any |= r->sep[b];
        units_let_go(r), runs_free(&r->edges), runs_init(&r->edges, NONE), r->tally.n = 0, runs_free(&r->cedges), runs_init(&r->cedges, NONE), r->ctally.n = 0;
        for (size_t k = 0; k < r->n_reach; k++) passage_rest(&r->reach[k]);
    }
    free(sep), free(rests);
}

/* Read the other clocks once, in the same moment as the
 * current pair and triple counts. Placed codes have priority.
 * No choice of an exterior symbol overrides a bracket. */
static bool read_boundaries(Registers *r) {
    size_t K = r->kinds;
    size_t *next = nought(K,sizeof *next);
    bool fixed = false;
    for (size_t b = 0; b < K; b++) {
        if (r->rests && r->rests(r->rests_of,b)) next[b] = 1+1+1, fixed = true;
        else if (r->bracket) next[b] = r->bracket(r->bracket_of,b);
    }
    if (r->two_sided && !fixed) {
        size_t b = exposure_rest(K,r->pair,r->tri,r->was_any ? r->was_rest : NULL);
        if (b != NONE && !next[b]) next[b] = 1+1+1;
    }
    bool moved = memcmp(next,r->said,K*sizeof *next) != 0;
    memcpy(r->said,next,K*sizeof *next);
    free(next);
    return moved;
}

/* Read the cut off her medium where a doubling asked for one: as the moment ends, the medium brought back from the card. */
void holarchy_registers_read(Holarchy *h) {
    Registers *r = h->binder;
    if (!r || !r->wants) return;
    r->wants = false;
    bool moved = read_boundaries(r) || !r->settled;
    if (!moved) { /* settled: read again where level 0's own cut has moved since, not only the brackets and rests (settled on the
                   * written digits' raster lines, cut at their ends alone, the binder never took the space or the full stop of the
                   * schools heard after them, and bound no name in a line: 383 clauses to none on the December rung) */
        size_t K = r->kinds, space;
        bool *sep = nought(K + K, sizeof *sep), *rest = sep + K;
        cut_of(r, sep, rest, &space);
        moved = space != r->was_space || memcmp(sep, r->was_sep, K * sizeof *sep) || memcmp(rest, r->was_rest, K * sizeof *rest);
        free(sep);
    }
    if (moved) r->settled = false, cut_read(r);
    renew_spellings(r);
}

static void text_kept(Registers *r, Reach *g, size_t sym) { /* the place's symbol kept for the cut, if its place is sampled */
    if (!r->stride) r->stride = 1;
    if (r->here % r->stride) return;
    size_t need = r->seen * r->seen * hold_places(r->seen);
    row_put(&g->text, sym), r->kept++;
    if (g->text.n - g->text_from > need) g->text_from++, r->kept--;
    if (g->text_from > need) /* the window brought to the row's start */
        memmove(g->text.at, g->text.at + g->text_from, (g->text.n - g->text_from) * sizeof *g->text.at), g->text.n -= g->text_from, g->text_from = 0;
    if (r->kept <= need + need || r->stride >= r->n_reach) return;
    r->stride <<= 1; /* the sample halved: the places no longer kept let their text go */
    for (size_t p = r->stride >> 1; p < r->n_reach; p += r->stride) {
        Reach *q = &r->reach[p];
        r->kept -= q->text.n - q->text_from, free(q->text.at), q->text = (Row){0}, q->text_from = 0;
    }
}

static void bound_counted(Registers *r, Reach *g, size_t sym, size_t y1, size_t y2) {
    size_t K = r->kinds;
    if (y1 != NONE) {
        r->pair[y1 * K + sym]++;
        if (y2 != NONE) r->tri[(y2 * K + y1) * K + sym]++;
    }
    r->seen += !r->count[sym]++, r->heard++;
    text_kept(r, g, sym);
    if ((r->heard & (r->heard - 1)) || r->heard < r->seen * r->seen * hold_places(r->seen)) return; /* at each doubling, once each
                                                     * pair of the kinds heard could have been heard as often as a kind takes places */
    if (r->roles) {
        /* Requalify only on this interval's own counts. Previous status
         * cannot renew itself. Keep the role apart from its address. */
        bf_clear(&r->connectors);
        for (size_t u = 1; u < r->unit_cap; u++) {
            size_t c = r->unit_n[u];
            if (c && (wide)c*c >= r->n_units) bf_set(&r->connectors,u);
        }
    }
    if (r->remember) {
        BitField tmp = r->previous;
        r->previous = r->honoured, r->honoured = tmp;
        bf_clear(&r->honoured);
    }
    if (!r->retain_counts) units_let_go(r);
    runs_free(&r->edges), runs_init(&r->edges,NONE), r->tally.n = 0;
    runs_free(&r->cedges), runs_init(&r->cedges,NONE), r->ctally.n = 0;
    for (size_t k = 0; k < r->n_reach; k++) passage_rest(&r->reach[k]);
    r->wants = true; /* asked, and read, as the moment ends: the knowers beside it (the steps, whose rests it asks) at rest by then
                      * (asked as it heard, beside their parts, a busy machine changed her rows) */
}

static size_t node_of_letters(const Registers *r, const size_t *x, size_t n) { /* level 0's run of these letters, or NONE */
    size_t at = 0;
    for (size_t i = 0; i < n && at != NONE; i++) at = runs_find(&r->h->lv[0].runs, at, x[i]);
    return at;
}

static size_t unit_of_letters(const Registers *r, const size_t *x, size_t n) { /* and where a unit heard whole begins so, or NONE */
    size_t at = node_of_letters(r, x, n);
    return at != NONE && at < r->unit_cap && (r->unit_seen[at] || bf_has(&r->previous,at) || bf_has(&r->connectors,at)) ? at : NONE;
}

static size_t unit_count(const Registers *r, size_t u) { return u != NONE && u && u < r->unit_cap ? r->unit_n[u] : 0; }

static bool hub(const Registers *r, size_t u) {
    size_t c = unit_count(r, u);
    return (c && (wide)c*c >= r->n_units) || bf_has(&r->connectors,u);
}

static size_t *reg_at(Reach *g, size_t k) { return g->regs.at + k * REG; }

static bool same_letters(const Reach *g, const size_t *a, const size_t *b) {
    /* Both positions are in one spelling epoch. A fresh occurrence
     * can still have no address, in which case compare the symbols. */
    if (a[REG_UNIT] != NONE && b[REG_UNIT] != NONE) return a[REG_UNIT] == b[REG_UNIT];
    return a[REG_LEN] == b[REG_LEN] && !memcmp(g->hist.at + a[REG_AT], g->hist.at + b[REG_AT], a[REG_LEN] * sizeof *g->hist.at);
}

/* A clock attached to a repeated occurrence. A word can return after
 * any number of introductory units. Where an earlier stretch and the
 * current one share a register, read the contacts crossing that anchor.
 * The complete unit on the right is revealed only after the nomination. */
static _Thread_local size_t e33_lg_tbl[(size_t)1 << CHAR_BIT];
static _Thread_local bool e33_lg_ready;
static inline size_t e33_hold_lg(size_t n) {
    if (n - 1 < ((size_t)1 << CHAR_BIT)) {
        if (!e33_lg_ready) {
            for (size_t i = 1; i <= ((size_t)1 << CHAR_BIT); i++) e33_lg_tbl[i - 1] = hold_lg(i);
            e33_lg_ready = true;
        }
        return e33_lg_tbl[n - 1];
    }
    return hold_lg(n);
}

static Overlap matched_log(const Registers *r, Reach *g, PreUnit **pu, size_t *n_pu, size_t *pu_cap) {
    if (n_pu) *n_pu = 0;
    size_t ns = g->stretch.n, cur = g->stretch.at[ns - 1], end = g->regs.n / REG;
    Overlap best = {.from=NONE};
    size_t b_weight = 0;
    for (size_t j = 0; j + 1 < ns; j++) {
        size_t shared = 0, weight = 0, from = g->stretch.at[j], to = g->stretch.at[j + 1], latest = 0, pivot = NONE, heard = NONE;
        bool free_reg = false;
        for (size_t k = from; k < to; k++) {
            const size_t *a = reg_at(g,k);
            bool in_cur = false;
            for (size_t q = end; q-- > cur;) {
                const size_t *b = reg_at(g,q);
                if (same_letters(g,a,b)) {
                    in_cur = true;
                    if (b[REG_TICK] > latest) latest = b[REG_TICK], pivot = k, heard = q;
                    break;
                }
            }
            free_reg |= !in_cur && !a[REG_BEFORE];
            if (!in_cur) continue;
            bool first = true;
            for (size_t q = from; q < k && first; q++) first = !same_letters(g,a,reg_at(g,q));
            if (!first) continue;
            size_t u, lg;
            if (pu) {
                size_t node = a[REG_UNIT] != NONE ? a[REG_UNIT] : node_of_letters(r,g->hist.at+a[REG_AT],a[REG_LEN]);
                bool seen = a[REG_UNIT] != NONE || (node != NONE && node < r->unit_cap &&
                    (r->unit_seen[node] || bf_has(&r->previous,node) || bf_has(&r->connectors,node)));
                u = seen ? node : NONE;
                lg = e33_hold_lg(unit_count(r,u)+1);
                if (node != NONE) {
                    *pu = room_for(*pu,pu_cap,*n_pu+1,sizeof **pu);
                    (*pu)[(*n_pu)++] = (PreUnit){node,lg,seen};
                }
            } else {
                u = a[REG_UNIT] != NONE ? a[REG_UNIT] : unit_of_letters(r,g->hist.at+a[REG_AT],a[REG_LEN]);
                lg = e33_hold_lg(unit_count(r,u)+1);
            }
            shared++, weight += lg;
        }
        /* Only equal numbers of shared words need the rarity comparison.
         * Their common multiple of log(total+1) cancels exactly. */
        if (free_reg && (best.from == NONE || (r->nearest && shared) ||
                        shared > best.shared || (shared == best.shared && weight <= b_weight))) {
            best = (Overlap){from,to,shared,g->units-latest,pivot,heard};
            b_weight = weight;
        }
    }
    return best;
}

static Overlap matched(Registers *r, Reach *g) { return matched_log(r,g,NULL,NULL,NULL); }

static inline size_t e33_exp_rate(size_t hits, size_t n) {
    size_t unit = (size_t)1 << HOLD_FRACTION, prior = unit >> 1;
    if (hits < ((size_t)1 << (SPAN_PLACES - HOLD_FRACTION - 1)) && n < ((size_t)1 << (SPAN_PLACES - 1))) {
        size_t q = (hits * unit + prior + prior) / (n + 1 + 1);
        return q ? q : 1;
    }
    return exposure_rate(hits, n);
}
static bool matched_valid(const Registers *r, const PreUnit *pu, size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (pu[i].seen) {
            if (e33_hold_lg(unit_count(r,pu[i].u)+1) != pu[i].lg) return false;
        } else if (pu[i].u < r->unit_cap && r->unit_seen[pu[i].u]) return false;
    }
    return true;
}

static bool available(Reach *g, const size_t *a) {
    if (a[REG_BEFORE]) return false;
    for (size_t i = g->stretch.at[g->stretch.n-1]; i < g->regs.n / REG; i++)
        if (same_letters(g,a,reg_at(g,i))) return false;
    return true;
}

/* A unit can carry evidence about a neighbour long before it becomes
 * a hub. Only its address and occurrence count are read here. */
static size_t acquaintance(const Registers *r, size_t x) {
    if (x < r->kinds || x >= WEFT) return x;
    size_t u = x - r->kinds;
    bool known = r->immediate ? unit_count(r,u) > hold_places(r->n_units) ||
        bf_has(&r->previous,u) || bf_has(&r->connectors,u) : hub(r,u);
    return known ? x : WEFT;
}

static size_t contact_after(const Registers *r, const size_t *a) {
    if (!r->immediate || a[REG_RIGHT] != NONE) return a[REG_RIGHT];
    return acquaintance(r,a[REG_NEXT]);
}

typedef struct { size_t fields; Tube observed; } Contact;

/* Marginalise the left and absolute position of a previous register.
 * The same right contact can be recognised under a new opening.
 * Keep the observations at the prefix that actually quoted the rate. */
static size_t cross_path(const Registers *r, const size_t *a, size_t cue, size_t age, size_t *nodes, size_t *n_nodes,
                         size_t *after_out, Contact *paid) {
    size_t after = contact_after(r,a);
    if (after_out) *after_out = after;
    size_t fields[CONTACT_FIELDS] = {age, a[REG_OPEN], after, cue};
    const Runs *R = &r->cross;
    size_t at = 0, chance = 0, len = 0;
    for (size_t i = 0; i < CONTACT_FIELDS; i++) {
        at = runs_find(R,at,fields[i]);
        if (at == NONE) break;
        nodes[len++] = at;
        Tube t = r->rates[at];
        size_t n = t.carried + t.missed;
        if (n > hold_places(n)) {
            chance = e33_exp_rate(t.carried,n);
            if (paid) *paid = (Contact){i+1,t};
        }
    }
    *n_nodes = len;
    return chance;
}

static size_t neighbourhood_along(Registers *r, const size_t *a, size_t cue, size_t age, size_t outcome, Contact *paid,
                                  const size_t *nodes, size_t n_nodes) {
    size_t fields[CONTACT_FIELDS] = {age, a[REG_OPEN], contact_after(r,a), cue};
    Runs *R = &r->cross;
    bool exact_miss = R->n_nodes == r->snap_cross_n;
    size_t at = 0, chance = 0;
    for (size_t i = 0; i < CONTACT_FIELDS; i++) {
        if (nodes && i < n_nodes) at = nodes[i];
        else {
            bool grow = outcome != NONE && (!r->max_contacts || R->n_nodes < r->max_contacts);
            if (!grow && exact_miss && nodes && i == n_nodes) break;
            at = grow ? runs_child(R,at,fields[i],0) : runs_find(R,at,fields[i]);
            if (at == NONE) break;
        }
        if (outcome != NONE) {
            r->rates = nought_for(r->rates,&r->rates_cap,at+1,sizeof *r->rates);
            r->rates[at].carried += outcome, r->rates[at].missed += !outcome;
        } else {
            Tube t = r->rates[at];
            size_t n = t.carried + t.missed;
            if (n > hold_places(n)) {
                chance = e33_exp_rate(t.carried,n);
                if (paid) *paid = (Contact){i+1,t};
            }
        }
    }
    return chance;
}

static bool equals_next(const Reach *g, const size_t *a, size_t from, size_t len) {
    return a[REG_LEN] == len &&
        !memcmp(g->hist.at+a[REG_AT],g->hist.at+from,len*sizeof *g->hist.at);
}

/* When an actual return closes, credit the path of units since the
 * shared occurrence. A different number of words before that occurrence
 * leaves the path unchanged. Opening a path costs a previously successful
 * return. One event can extend it by one unit, never by a whole sentence. */
static size_t passage_link(Registers *r, Reach *g, const size_t *a, Overlap o,
                           size_t end, bool learn, bool hit) {
    size_t key = contact_after(r,a);
    if (key >= WEFT) return NONE;
    Runs *links = &r->links;
    size_t node = hit ? runs_child(links,0,key,0) : runs_find(links,0,key);
    if (node == NONE) return NONE;
    const size_t *b = reg_at(g,o.heard);
    size_t i = b[REG_AT]+b[REG_LEN], start;
    while (i < end) {
        while (i < end && r->sep[g->hist.at[i]]) i++;
        if (i == end) break;
        start = i;
        while (i < end && !r->sep[g->hist.at[i]]) i++;
        size_t u = unit_of_letters(r,g->hist.at+start,i-start);
        if (u == NONE) return NONE;
        size_t next = runs_find(links,node,u);
        if (next == NONE && !hit) return NONE;
        if (next == NONE) {
            next = runs_child(links,node,u,1);
            if (i < end) return NONE;
        } else if (hit) links->node[next].n++;
        node = next;
    }
    if (learn) {
        r->visits = nought_for(r->visits,&r->visits_cap,node+1,sizeof *r->visits);
        r->visits[node]++;
    }
    return node;
}

static void linking(Registers *r, Reach *g, Overlap o, size_t from, size_t length) {
    size_t word = NONE, selected = 0, ph = 0, pt = 0, end = from == NONE ? g->hist.n : from;
    for (size_t i = o.from; i < o.to; i++) {
        const size_t *a = reg_at(g,i);
        if (!available(g,a)) continue;
        bool hit = from != NONE && equals_next(g,a,from,length);
        size_t k = passage_link(r,g,a,o,end,from != NONE,hit);
        if (from != NONE || k == NONE || k >= r->visits_cap) continue;
        size_t n = r->visits[k];
        Spelling *v = r->links.node+k;
        if (r->traced) fprintf(stderr,"LINK %s candidate=%zu visits=%zu next=%zu\n",
                               r->traced,i,n,v->kid_len);
        for (size_t j = 0; j < v->kid_len; j++) {
            Spelling *ch = r->links.node+r->links.kid[v->kid_off+j];
            if (ch->n <= hold_places(n) || ch->n > n) continue;
            if (r->traced) fprintf(stderr,"LINK %s next=%zu support=%zu/%zu\n",r->traced,ch->sym,ch->n,n);
            if (word == NONE || (wide)ch->n*pt > (wide)ph*n)
                word = ch->sym, ph = ch->n, pt = n, selected = k;
        }
    }
    if (word != NONE && word < r->h->lv[0].runs.n_nodes && word) {
        g->hub = r->kinds+word, g->hub_at = 0, g->hits = ph, g->tries = pt;
        g->remaining = exposure_rate(ph,pt);
        if (r->grouped) g->branches = selected;
    }
}

/* The original order of two occurrences is a separate question from
 * which of them recurs first. Preserve the contact on the inside of
 * each endpoint. Let each direction earn the right to be separate. */
enum { PAIR_AGE, PAIR_OPENING, PAIR_CUE, PAIR_IN, PAIR_OUT, PAIR_N };
typedef struct PairAddress {
    size_t key[PAIR_N], slot, first, last;
} PairAddress;

static PairAddress pair_address(Registers *r, Reach *g, size_t a, size_t b, size_t cue, size_t age) {
    const size_t *first = reg_at(g,a < b ? a : b), *last = reg_at(g,a < b ? b : a);
    size_t side = (first[REG_OPEN] << 1)+last[REG_OPEN];
    /* The span between the old endpoints is invariant to material
     * inserted before them or after the newer return has begun. */
    if (r->interval != CONTACTS) age = last[REG_TICK]-first[REG_TICK];
    PairAddress p = {{age,side,cue},a,r->interval == CONTACTS ? PAIR_N : PAIR_IN,PAIR_N};
    if (r->interval == DISTANCE) p.last = PAIR_IN;
    else {
        p.key[r->interval == RIGHT_FIRST ? PAIR_OUT : PAIR_IN] = contact_after(r,first);
        p.key[r->interval == RIGHT_FIRST ? PAIR_IN : PAIR_OUT] = acquaintance(r,last[REG_LEFT]);
    }
    return p;
}

/* Admit an address to the history only after both answers have been
 * seen repeatedly. This decision and the available field are those
 * from before the current return. No question installs a bit. */
static Offer earlier(Registers *r, Reach *g, size_t id, bool reverse, size_t world) {
    Tube previous = r->exchange[id].side[reverse];
    size_t fee = hold_places(previous.carried+previous.missed);
    if (previous.carried <= fee || previous.missed <= fee) return (Offer){0};
    size_t key = (id << 1)+reverse;
    Condition c = prerequisite(&r->prior,&g->recent,key,world);
    if (world != NONE) {
        r->pending = room_for(r->pending,&r->pending_cap,r->pending_n+1,sizeof *r->pending);
        r->pending[r->pending_n++] = (Receipt){key,world};
        r->proposed += c.offer.rate != 0;
        r->jointly += c.second != NONE || c.depth > 1;
    } else if (r->traced) {
        fprintf(stderr,"PRIOR %s target=%zu first=%zu second=%zu gain=%zu rate=%zu fields=%zu depth=%zu recent=",
                r->traced,key,c.first,c.second,c.gain,c.offer.rate,c.fields,c.depth);
        for (size_t j = 0; j < g->recent.n; j++)
            fprintf(stderr,"%zu/%zu ",g->recent.at[j].address,(size_t)bf_has(&g->recent.bits,j));
        fputc('\n',stderr);
    }
    return r->mute_prior ? (Offer){0} : c.offer;
}

static size_t paired_return(Registers *r, Reach *g, PairAddress address, bool reverse, size_t world) {
    Runs *p = &r->encounters;
    size_t at = 0, used = 0, pending = r->pending_n;
    Offer offer = {0};
    for (size_t j = 0; j < address.last; j++) {
        size_t x = address.key[j];
        at = world == 1 ? runs_child(p,at,x,NONE) : runs_find(p,at,x);
        if (at == NONE) break;
        if (j+1 < address.first) continue;
        if (p->node[at].n == NONE) {
            if (world != 1) continue;
            r->exchange = nought_for(r->exchange,&r->room_exchange,r->n_exchange+1,sizeof *r->exchange);
            p->node[at].n = r->n_exchange++;
        }
        size_t id = p->node[at].n;
        Exchange *e = r->exchange + id;
        Offer conditional = r->conditioned && j+1 == address.last ?
            earlier(r,g,id,reverse,world) : (Offer){0};
        if (r->traced && world == NONE)
            fprintf(stderr,"EXCHANGE %s reversed=%zu shared=%zu/%zu local=%zu/%zu separated=%zu depth=%zu refined=%zu\n",
                    r->traced,(size_t)reverse,e->both.carried,e->both.missed,e->side[reverse].carried,
                    e->side[reverse].missed,(size_t)e->test[reverse].revise,j+1,(size_t)e->refine.revise);
        if (!offer.rate || e->refine.revise) used = j+1;
        offer = exchange_offer(e,reverse,r->exchange_rule,world,offer);
        if (conditional.rate) offer = conditional, used = j+1;
    }
    if (r->remember && world == 1 && (offer.ready || pending < r->pending_n)) {
        for (size_t i = PAIR_CUE; i < used; i++) {
            size_t x = address.key[i];
            if (x >= r->kinds && x < WEFT) bf_set(&r->honoured,x-r->kinds);
        }
    }
    return offer.ready ? offer.rate : 0;
}

static size_t reciprocal(Registers *r, Reach *g, Overlap o, size_t from, size_t len,
                         size_t cue, size_t age, size_t *choice) {
    size_t high = 0, count = 0;
    bool tie = false;
    r->candidates = room_for(r->candidates,&r->candidate_cap,o.to-o.from,sizeof *r->candidates);
    for (size_t j = o.from; j < o.to; j++) {
        if (!available(g,reg_at(g,j))) continue;
        PairAddress addr = pair_address(r,g,j,o.pivot,cue,age);
        /* A rule about a pair cannot select between indistinguishable
         * candidates in one stretch. Never price such a vote twice. */
        for (size_t i = 0; i < count; i++) {
            PairAddress *b = r->candidates+i;
            size_t common = 0;
            while (common < addr.last && addr.key[common] == b->key[common]) common++;
            if (addr.first <= common) addr.first = common+1;
            if (b->first <= common) b->first = common+1;
        }
        r->candidates[count++] = addr;
    }
    for (size_t i = 0; i < count; i++) {
        PairAddress addr = r->candidates[i];
        if (addr.first > addr.last) continue;
        size_t j = addr.slot;
        const size_t *a = reg_at(g,j);
        size_t y = from == NONE ? NONE : (size_t)equals_next(g,a,from,len);
        size_t p = paired_return(r,g,addr,j > o.pivot,y);
        if (y == NONE && r->traced)
            fprintf(stderr,"PAIR %s slot=%zu pivot=%zu first=%zu second=%zu cue=%zu strength=%zu\n",
                r->traced,j,o.pivot,addr.key[PAIR_IN],addr.key[PAIR_OUT],cue,p);
        if (p > high) *choice = j, high = p, tie = false;
        else if (p == high && p) tie = true;
    }
    if (r->pending_n) {
        /* A failed opportunity still pays its price. Only an observed
         * choice among recurring alternatives sets a new local phase. */
        size_t returned = 0;
        for (size_t i = 0; i < r->pending_n; i++) returned += r->pending[i].value;
        if (returned && returned < r->pending_n) recent_install(&g->recent,r->pending,r->pending_n);
        r->pending_n = 0;
    }
    return tie ? 0 : high;
}

static void crossing_along(Registers *r, Reach *g, Overlap o, size_t from, size_t length,
                           const PreCross *pc, size_t n_pc, size_t pre_cue, size_t pre_best, size_t pre_sp,
                           size_t pre_after, const size_t *role_nodes, size_t n_role_nodes) {
    if (!o.shared) return;
    bool learn = from != NONE;
    Contact paid = {0};
    size_t best = NONE, strength = 0, free_count = 0, age = hold_places(o.age);
    size_t cue = acquaintance(r,g->last);
    bool use_pc = pc != NULL && cue == pre_cue;
    if (use_pc) {
        size_t ca_stk[SPAN_PLACES], *ca = n_pc <= SPAN_PLACES ? ca_stk : nought(n_pc, sizeof *ca), best_ca = NONE;
        for (size_t idx = 0; idx < n_pc; idx++) {
            size_t k = pc[idx].k;
            const size_t *a = reg_at(g,k);
            Contact here = {0};
            size_t caf = contact_after(r,a);
            ca[idx] = caf;
            const PreCross *p = caf == pc[idx].after ? &pc[idx] : NULL;
            size_t chance = neighbourhood_along(r,a,cue,age,NONE,&here,p ? p->nodes : NULL,p ? p->n_nodes : 0);
            if (!learn && r->traced) {
                fprintf(stderr, "CONTACT %s role=%zu span=%zu+%zu after=%zu before=%zu cue=%zu age=%zu strength=%zu\n",
                        r->traced,k,a[REG_AT],a[REG_LEN],a[REG_LEFT],caf,cue,o.age,chance);
            }
            free_count++;
            if (best == NONE || chance > strength) best = k, strength = chance, paid = here, best_ca = caf;
        }
        if (!learn) {
            if (ca != ca_stk) free(ca);
        } else {
            /* preserve ca for learn loop below via block scope */
            if (best != NONE) {
                const size_t *a = reg_at(g,best);
                size_t after = best_ca, sp = hold_places(strength);
                size_t address[ROLE_FIELDS] = {age, a[REG_OPEN], sp, best < o.pivot,
                                    hold_places(o.shared), hold_places(free_count), after, cue};
                size_t hit = (size_t)equals_next(g,a,from,length), depth;
                bool use_role = role_nodes != NULL && cue == pre_cue && best == pre_best && sp == pre_sp && after == pre_after;
                size_t p = exposure_along(&r->role, address, ROLE_FIELDS, hit, &depth, use_role ? role_nodes : NULL, use_role ? n_role_nodes : 0, r->snap_role_n);
                if (r->review && strength) p = reviewed(&r->check_role,strength,p,hit);
                if (r->exchange_rule != NO_EXCHANGE) { size_t choice = NONE; (void)reciprocal(r,g,o,from,length,cue,age,&choice); }
                if (r->paths) linking(r,g,o,from,length);
                for (size_t idx = 0; idx < n_pc; idx++) {
                    const size_t *b = reg_at(g, pc[idx].k);
                    const PreCross *pr = ca[idx] == pc[idx].after ? &pc[idx] : NULL;
                    (void)neighbourhood_along(r,b,cue,age,equals_next(g,b,from,length),NULL,pr ? pr->nodes : NULL,pr ? pr->n_nodes : 0);
                }
            }
            if (ca != ca_stk) free(ca);
            return;
        }
    } else {
        for (size_t k = o.from; k < o.to; k++) {
            const size_t *a = reg_at(g,k);
            if (!available(g,a)) continue;
            Contact here = {0};
            size_t chance = neighbourhood_along(r,a,cue,age,NONE,&here,NULL,0);
            if (!learn && r->traced) {
                fprintf(stderr, "CONTACT %s role=%zu span=%zu+%zu after=%zu before=%zu cue=%zu age=%zu strength=%zu\n",
                        r->traced,k,a[REG_AT],a[REG_LEN],a[REG_LEFT],contact_after(r,a),cue,o.age,chance);
            }
            free_count++;
            if (best == NONE || chance > strength) best = k, strength = chance, paid = here;
        }
    }
    if (best == NONE) return;
    const size_t *a = reg_at(g,best);
    size_t after = contact_after(r,a), sp = hold_places(strength);
    size_t address[ROLE_FIELDS] = {age, a[REG_OPEN], sp, best < o.pivot,
                        hold_places(o.shared), hold_places(free_count), after, cue};
    size_t hit = learn ? (size_t)equals_next(g,a,from,length) : NONE, depth;
    bool use_role = role_nodes != NULL && cue == pre_cue && best == pre_best && sp == pre_sp && after == pre_after;
    size_t p = exposure_along(&r->role, address, ROLE_FIELDS, hit, &depth, use_role ? role_nodes : NULL, use_role ? n_role_nodes : 0, r->snap_role_n);
    if (r->review && strength) {
        p = reviewed(&r->check_role,strength,p,hit);
        /* A review can replace a forecast when it sees all the
         * distinctions behind it. A shorter view may revise its
         * prior. The extra fields between bracket and neighbour
         * do not give the reviewer the neighbour or its cue. */
        static const size_t match[CONTACT_FIELDS] = {
            [CONTACT_AGE]=ROLE_AGE, [CONTACT_BRACKET]=ROLE_BRACKET,
            [CONTACT_NEIGHBOUR]=ROLE_NEIGHBOUR, [CONTACT_CUE]=ROLE_CUE
        };
        if (!learn && p != strength && paid.fields && depth <= match[paid.fields-1])
            p = exposure_prior(paid.observed,p);
    }
    if (r->exchange_rule != NO_EXCHANGE) {
        size_t choice = NONE;
        size_t relation = reciprocal(r,g,o,from,length,cue,age,&choice);
        if (!learn && relation > p) p = relation, best = choice, strength = relation;
    }
    if (!learn && r->traced) fprintf(stderr, "CONTACT %s best=%zu free=%zu shared=%zu rate=%zu depth=%zu\n",
                                      r->traced,best,free_count,o.shared,p,depth);
    if (learn) {
        if (r->paths) linking(r,g,o,from,length);
        /* All rivals were read before the first count from this unit. */
        size_t idx = 0;
        for (size_t k = o.from; k < o.to; k++) {
            const size_t *b = reg_at(g,k);
            if (!available(g,b)) continue;
            const PreCross *pr = use_pc && idx < n_pc && pc[idx].k == k && contact_after(r,b) == pc[idx].after ? &pc[idx] : NULL;
            idx++;
            (void)neighbourhood_along(r,b,cue,age,equals_next(g,b,from,length),NULL,pr ? pr->nodes : NULL,pr ? pr->n_nodes : 0);
        }
    } else if ((depth || (r->review && strength)) && p > ((size_t)1 << (HOLD_FRACTION-1))) {
        g->told = best, g->at = 0, g->hits = p, g->tries = (size_t)1 << HOLD_FRACTION;
        g->remaining = p;
    } else if (r->paths) linking(r,g,o,NONE,0);
}

static void crossing(Registers *r, Reach *g, Overlap o, size_t from, size_t length) {
    crossing_along(r,g,o,from,length,NULL,0,NONE,NONE,0,NONE,NULL,0);
}

static void unit_ends(Registers *r, Reach *g, bool learn) {
    if (g->from == NONE) return;
    size_t start = g->from, n = g->hist.n - start, u;
    if (learn && r->anchor && g->stretch.n > 1 && g->stretch.at[g->stretch.n-1] < g->regs.n/REG) {
        if (g->pre.active && g->pre.has_end_cross && matched_valid(r,g->pre.end_u,g->pre.n_end_u))
            crossing_along(r,g,g->pre.end_o,start,n,g->pre.end_c,g->pre.n_end_c,g->pre.end_cue,
                           g->pre.end_role_best,g->pre.end_role_sp,g->pre.end_role_after,
                           g->pre.end_role_nodes,g->pre.n_end_role_nodes);
        else crossing(r,g,matched(r,g),start,n);
    }
    g->from = NONE;
    if (learn && (u = g->pre.active && g->pre.has_end_node ? g->pre.end_node : node_of_letters(r, g->hist.at + start, n)) != NONE) { /* heard whole: counted at level 0's run, and its
                                                                               * letters and those that begin it named */
        const Runs *R = &r->h->lv[0].runs;
        /* After a compact a child may have a lower address than its
         * parent. The prefix walk must cover the whole current tree. */
        if (R->n_nodes > r->unit_cap) {
            size_t cap = room_past(R->n_nodes);
            r->unit_n = resized(r->unit_n, cap, sizeof *r->unit_n), r->unit_seen = resized(r->unit_seen, cap, sizeof *r->unit_seen);
            memset(r->unit_n + r->unit_cap, 0, (cap - r->unit_cap) * sizeof *r->unit_n);
            memset(r->unit_seen + r->unit_cap, 0, (cap - r->unit_cap) * sizeof *r->unit_seen), r->unit_cap = cap;
        }
        r->unit_n[u]++, r->n_units++;
        for (size_t x = u; x && !r->unit_seen[x]; x = R->node[x].parent) r->unit_seen[x] = true;
    } else u = unit_of_letters(r, g->hist.at + start, n);
    if (g->pending != NONE) reg_at(g,g->pending)[REG_NEXT] = u == NONE ? WEFT : r->kinds + u;
    if (++g->units == 1 + 1 && u != NONE) g->second = r->kinds + u; /* the stretch's second unit */
    if (hub(r, u)) {
        if (g->pending != NONE) reg_at(g, g->pending)[REG_RIGHT] = r->kinds + u;
        g->pending = NONE, g->last = r->kinds + u;
        return;
    }
    size_t role = g->regs.n / REG - g->stretch.at[g->stretch.n - 1];
    g->pending = g->regs.n / REG;
    if (g->composed) bf_set(&g->own,g->pending);
    size_t reg[REG] = {start, n, role, g->last, u, NONE, g->open > 0, false, g->units, NONE};
    g->regs.at = room_for(g->regs.at, &g->regs.cap, g->regs.n + REG, sizeof *g->regs.at);
    memcpy(g->regs.at + g->regs.n, reg, sizeof reg), g->regs.n += REG;
    g->last = u != NONE ? r->kinds + u : WEFT; /* a register, its own unit as the hub the next one follows (one weft mark for every
                                                * register left the name rows of code 1 of 4 on the 14.2 MB world, 2 with this) */
}

/* An edge's keys: the register before's hub, role and bracket (its left, its right, role nought and bracket open) first, the
 * register's hub last, so a stretch's registers against one before share the walk to all but the last key. */
static size_t edge_in(const Runs *edges, const size_t *key) { /* the edge of these keys, or NONE */
    size_t at = 0;
    for (size_t q = 1; q <= EDGE_KEYS && at != NONE; q++) at = runs_find(edges, at, key[q % EDGE_KEYS]);
    return at == NONE ? NONE : edges->node[at].n;
}

static size_t edge_of(const Registers *r, const size_t *key) { return edge_in(&r->edges, key); }

static size_t edge_made_in(Runs *edges, Row *tally, size_t before, size_t hub) { /* the edge past the walk `before` by this hub,
                                                                                 * made if new */
    size_t at = runs_child(edges, before, hub, NONE);
    if (edges->node[at].n == NONE) edges->node[at].n = tally->n >> 1, row_put(tally, 0), row_put(tally, 0);
    return edges->node[at].n;
}

/* A key with its hub put as the hub's class where the caller gives one (a key apart from every unit's), else as it was. */
static size_t classed(const Registers *r, size_t x) {
    if (!r->class_of || x < r->kinds || x >= WEFT) return x;
    if (r->class_of == holarchy_unit_coset && r->h && r->h->cosets.n_cosets <= 1) return x;
    const Runs *R = &r->h->lv[0].runs;
    size_t node = x - r->kinds, unit = node < R->n_nodes ? R->node[node].n : NONE, c = unit != NONE ? r->class_of(r->class_of_of, unit) : NONE;
    return c != NONE ? WEFT - 1 - c : x;
}

enum { EDGE_BORN_MASK = (1 << (HOLD_FRACTION)) - 1 };

/* A stretch's registers against the one before's, into a tree of edges (its units' or, by_class, their classes'). */
static void edges_learned(Registers *r, Reach *g, Runs *edges, Row *tally, bool by_class, size_t from, size_t end) {
    size_t ns = g->stretch.n;
    for (size_t q = from < end ? g->stretch.at[ns - 1 - 1] : end; q < from; q++) {
        const size_t *b = reg_at(g, q);
        size_t before = 0, key[] = {b[REG_LEFT], b[REG_RIGHT], (b[REG_ROLE] == 0) | (b[REG_OPEN] << 1)};
        if (by_class) key[0] = classed(r, key[0]), key[1] = classed(r, key[1]);
        for (size_t j = 0; j < EDGE_KEYS - 1 && before != NONE; j++) before = runs_find(edges, before, key[j]);
        for (size_t k = from; k < end; k++) {
            const size_t *a = reg_at(g, k);
            bool hit = same_letters(g, a, b);
            size_t last = by_class ? classed(r, a[REG_LEFT]) : a[REG_LEFT], at = before != NONE ? runs_find(edges, before, last) : NONE, e;
            if (at != NONE) e = edges->node[at].n;
            else if (hit) {
                size_t was = edges->n_nodes;
                if (before == NONE)
                    for (size_t j = before = 0; j < EDGE_KEYS - 1; j++) before = runs_child(edges, before, key[j], NONE);
                e = edge_made_in(edges, tally, before, last);
                if (r->snap_apart && edges == &r->edges && edges->n_nodes > was)
                    bf_set(&r->edge_born, (key[0] ^ (last << CHAR_BIT) ^ (last >> CHAR_BIT)) & EDGE_BORN_MASK);
            } else continue;
            size_t h_was = tally->at[e << 1], t_was = tally->at[(e << 1) + 1];
            bool maj_was = h_was && h_was + h_was > t_was;
            size_t h_now = h_was + hit, t_now = t_was + 1;
            tally->at[e << 1] = h_now, tally->at[(e << 1) + 1] = t_now;
            if (r->snap_apart && (maj_was != (h_now && h_now + h_now > t_now) || (r->class_of && !h_was && hit)))
                r->sec_dirty = true, bf_set(&r->sec_flip, (key[0] + key[1] + key[1 + 1]) & EDGE_BORN_MASK);
        }
    }
}

static void stretch_ends(Registers *r, Reach *g, bool learn) { /* an edge is born at its first hit and tried from then on: a miss
                                                             * makes nothing (of the whole rung's 5.83 million edges, 5.74 million had never
                                                             * been hit; 87 thousand are born, and the rows are the same but one name row) */
    size_t ns = g->stretch.n, end = g->regs.n / REG, from = learn && ns > 1 ? g->stretch.at[ns - 1] : end;
    if (learn && g->second_before != NONE && g->second != NONE) { /* this stretch's second unit after the one before's */
        size_t a = runs_child(&r->seconds, 0, g->second_before, NONE), b = runs_child(&r->seconds, a, g->second, NONE);
        r->seconds.node[a].n = r->seconds.node[a].n == NONE ? 1 : r->seconds.node[a].n + 1;
        r->seconds.node[b].n = r->seconds.node[b].n == NONE ? 1 : r->seconds.node[b].n + 1;
    }
    g->second_before = g->second, g->second = NONE, g->units = 0;
    edges_learned(r, g, &r->edges, &r->tally, false, from, end);
    if (r->class_of) edges_learned(r, g, &r->cedges, &r->ctally, true, from, end);
    row_put(&g->stretch, end);
}

/* A unit's letters, from level 0's runs (its key less the kinds is its node): cached per thread to avoid
 * repeated parent-pointer DRAM walks across nomination, bound_heard, and registers_hear_at. */
enum : size_t { HUB_CACHE_SZ = (size_t)1 << CHAR_BIT, HUB_CACHE_LEN = (size_t)1 << (1 << (1 << 1)) };
typedef struct {
    size_t node, gen, len;
    unsigned char sym[HUB_CACHE_LEN];
} HubSlot;
typedef struct {
    const Spelling *node_ptr;
    size_t uid, n_nodes, n_gone, epoch, gen;
    HubSlot slot[HUB_CACHE_SZ];
} HubCache;
static _Thread_local HubCache e34_hc;

static const HubSlot *hub_cached(const Registers *r, size_t hub) {
    const Holarchy *h = r->h;
    const Level *L = &h->lv[0];
    size_t node = hub - r->kinds;
    if (node >= L->runs.n_nodes) return NULL;
    if (e34_hc.uid != h->spell_cache_uid || e34_hc.node_ptr != L->runs.node ||
        e34_hc.n_nodes != L->runs.n_nodes || e34_hc.n_gone != L->runs.n_gone ||
        e34_hc.epoch != h->spelling_epoch) {
        e34_hc.uid = h->spell_cache_uid, e34_hc.node_ptr = L->runs.node;
        e34_hc.n_nodes = L->runs.n_nodes, e34_hc.n_gone = L->runs.n_gone;
        e34_hc.epoch = h->spelling_epoch;
        if (!++e34_hc.gen) memset(e34_hc.slot, 0, sizeof e34_hc.slot), e34_hc.gen = 1;
    }
    HubSlot *sl = &e34_hc.slot[node & (HUB_CACHE_SZ - 1)];
    if (sl->gen == e34_hc.gen && sl->node == node) return sl;
    size_t len = 0;
    size_t stk[HUB_CACHE_LEN];
    bool ok = true;
    for (size_t x = node; x && x < L->runs.n_nodes; x = L->runs.node[x].parent) {
        size_t sy = L->runs.node[x].sym;
        if (len >= HUB_CACHE_LEN || sy >= ((size_t)1 << CHAR_BIT)) { ok = false; break; }
        stk[len++] = sy;
    }
    if (!ok) return NULL;
    sl->node = node, sl->gen = e34_hc.gen, sl->len = len;
    for (size_t i = 0; i < len; i++) sl->sym[i] = (unsigned char)stk[len - 1 - i];
    return sl;
}

static size_t hub_len(const Registers *r, size_t hub) {
    const HubSlot *sl = hub_cached(r, hub);
    if (sl) return sl->len;
    const Runs *R = &r->h->lv[0].runs;
    size_t len = 0;
    for (size_t x = hub - r->kinds; x && x < R->n_nodes; x = R->node[x].parent) len++;
    return len;
}

static size_t hub_letter(const Registers *r, size_t hub, size_t i) {
    const HubSlot *sl = hub_cached(r, hub);
    if (sl && i < sl->len) return sl->sym[i];
    const Runs *R = &r->h->lv[0].runs;
    size_t x = hub - r->kinds;
    for (size_t up = hub_len(r, hub) - 1 - i; up; up--) x = R->node[x].parent;
    return R->node[x].sym;
}

static size_t nomination(Registers *r, Reach *g, size_t *cell);

/* Which prior information matters when a register offers a continuation?
 * The clock is local to this offer, not the posting sequence of letters.
 * All fields are known before the next letter arrives. */
static size_t return_rate(Registers *r, Reach *g, size_t cell, size_t y, size_t world, bool learn) {
    size_t depth = g->hub != NONE ? g->hub_at : g->at, depth_p = hold_places(depth);
    size_t lane = (size_t)(g->hub != NONE) + ((size_t)(g->hits != 0) << 1);
    size_t next = y < r->kinds && r->sep[y];
    size_t cue = acquaintance(r,g->last);
    size_t fields[OFFER_FIELDS] = {lane, depth_p, cell, next, hold_places(g->open), g->y1, cue};
    size_t n = OFFER_FIELDS, outcome = learn ? world : NONE;
    if (!r->portable) {
        bool use = g->pre.active && g->pre.has_cond && lane == g->pre.cond_lane && depth_p == g->pre.cond_depth_p &&
                   cell == g->pre.cond_cell && next == g->pre.cond_next && cue == g->pre.cond_cue;
        return exposure_along(&r->condition,fields,n,outcome,NULL,use ? g->pre.cond_nodes : NULL,
                              use ? g->pre.n_cond_nodes : 0,r->snap_cond_n);
    }
    if (!r->stationary.ports) {
        partition_init(&r->stationary,1+1);
        r->stationary.portable = true;
    }
    size_t p[1+1];
    (void)partition_read(&r->stationary,fields,n,outcome,p);
    if (!r->coupled) return p[1];
    size_t local = exposure(&r->condition,fields,n,outcome,NULL);
    bool recent = g->order.revise;
    if (world != NONE) {
        size_t q = world ? local : ((size_t)1 << HOLD_FRACTION) - local;
        (void)review_step(&g->order,p[world],q);
    }
    return recent ? local : p[1];
}

static bool boundary_due(const Registers *r, Reach *g) {
    return r->boundary && g->told != NONE && g->at == reg_at(g, g->told)[REG_LEN];
}

static void bound_heard(Registers *r, size_t sym, bool learn, bool heed) {
    Reach *g = reach_at(r, r->here);
    /* An external prompt can test a passage-local clock. The next rest
     * clears it. Neither the tables nor the reader's own writes teach it. */
    if ((learn || (heed && r->coupled)) && r->earned && r->any && !g->apart &&
        !(g->pre.active && g->pre.has_begun && g->told == NONE && g->hub == NONE)) {
        size_t cell = 0, y = nomination(r, g, &cell);
        if (y != NONE) {
            bool hit = boundary_due(r,g) ? sym < r->kinds && r->sep[sym] : y == sym;
            if (r->conditional) (void)return_rate(r,g,cell,y,hit,learn);
            else {
                r->offers = nought_for(r->offers, &r->offers_cap, cell + 1, sizeof *r->offers);
                Tube *a = r->offers + cell;
                if (hit) a->carried++;
                else a->missed++;
            }
            if (learn) r->offered++, r->arrived += hit;
        }
    }
    if (g->branches && r->published == r->here+1) {
        Onset a = sym < r->onset_cap ? r->onset[sym] : (Onset){0};
        if (a.posterior) g->hub = a.word, g->hits = a.most, g->remaining = a.posterior;
        else g->hub = NONE;
    }
    g->branches = r->published = 0;
    if (!r->kinds || sym - r->others < r->n_others || sym >= r->kinds) {
        g->apart = true, g->told = NONE, g->pre.active = false;
        if (r->grouped) g->hub = NONE;
        return;
    }
    g->apart = false;
    size_t y1 = g->y1, y2 = g->y2;
    if (!g->stretch.n) row_put(&g->stretch, 0);
    /* After a composed unit closes, its depth survives for the next
     * boundary only. A mismatch gives no such protection. */
    if (g->hub != NONE) {
        const HubSlot *sl = hub_cached(r, g->hub);
        size_t hlen = sl ? sl->len : hub_len(r, g->hub);
        if (g->hub_at < hlen && (sl ? (size_t)sl->sym[g->hub_at] : hub_letter(r, g->hub, g->hub_at)) == sym) {
            if (++g->hub_at == hlen) g->hub = NONE;
        } else g->hub = NONE, g->hub_at = 0;
    } else g->hub_at = 0;
    if (g->told != NONE) { /* the register told, its letters and the symbol after them, while she follows them */
        const size_t *t = reg_at(g, g->told);
        size_t i = t[REG_AT] + g->at;
        if (g->at <= t[REG_LEN] && i < g->hist.n && g->hist.at[i] == sym) {
            if (++g->at > t[REG_LEN]) g->told = NONE;
        } else g->told = NONE;
    }
    if (r->any) {
        if (r->sep[sym]) {
            unit_ends(r, g, learn), g->composed = false, row_put(&g->hist, sym);
            if (r->rest[sym]) {
                g->pending = NONE, stretch_ends(r, g, learn);
                if (is_rest(r, sym) && y1 != NONE && is_rest(r, y1)) /* a rest of the caller's again at once (a blank line) ends the
                                                                       * passage */
                    g->hist.n = g->regs.n = 0, g->stretch.n = 0, row_put(&g->stretch, 0), g->told = NONE, bf_clear(&g->own);
                g->last = START, g->open = 0;
            } else if (sym != r->space) {
                if (g->pending != NONE) reg_at(g, g->pending)[REG_RIGHT] = sym, reg_at(g, g->pending)[REG_BEFORE] = is_bracket(r, sym, 1), g->pending = NONE;
                g->open = is_bracket(r, sym, 1) ? g->open + 1 : is_bracket(r, sym, 1 + 1) && g->open ? g->open - 1 : g->open;
                g->last = sym;
            }
        } else {
            if (g->from == NONE) g->from = g->hist.n, g->begun_n = 0;
            if (r->witnessed && !learn && !heed) g->composed = true;
            row_put(&g->hist, sym);
        }
    }
    if (r->max_passage && g->hist.n >= r->max_passage &&
        (g->from == NONE || g->hist.n-r->max_passage >= r->max_passage))
        passage_rest(g);
    if (learn) {
        if (g->pre.active && g->pre.counted_done) {
            r->heard++;
            text_kept(r, g, sym);
        } else bound_counted(r, g, sym, y1, y2);
    }
    g->y2 = y1, g->y1 = sym, g->pre.active = false;
}

static void choose_begun(Reach *g) {
    size_t ns = g->stretch.n, cur = g->stretch.at[ns - 1], end = g->regs.n / REG;
    /* Those it may end as, found once for the word and narrowed as it is heard: their registers, stretches and the letters
     * they are judged by stand till the word ends. Found at every letter, they took 22 of the 106 seconds of a hearing at
     * 2 GiB, on the binder's one thread (December 21). */
    size_t n = g->hist.n - g->from, best = NONE, key[1 + 1 + 1] = {0}, kept = 0;
    if (!g->begun_n || g->begun_n > n) {
        g->begun.n = 0;
        for (size_t k = 0, st = 0; k < cur; k++) {
            const size_t *a = reg_at(g, k);
            while (st + 1 < ns && g->stretch.at[st + 1] <= k) st++;
            if (a[REG_LEN] <= n || memcmp(g->hist.at + a[REG_AT], g->hist.at + g->from, n * sizeof *g->hist.at)) continue;
            bool said = false;
            for (size_t q = cur; q < end && !said; q++) said = same_letters(g, a, reg_at(g, q));
            size_t c[] = {k, said, ns - 1 - st, a[REG_ROLE]}; /* not said again here, then the latest stretch, then the lesser role */
            for (size_t i = 0; i < 1 + 1 + 1 + 1; i++) row_put(&g->begun, c[i]);
        }
    } else {
        if (!g->begun.n) { g->begun_n = n; return; }
        for (size_t i = 0; i < g->begun.n; i += 1 + 1 + 1 + 1) {
            const size_t *a = reg_at(g, g->begun.at[i]), m = g->begun_n;
            if (a[REG_LEN] <= n || memcmp(g->hist.at + a[REG_AT] + m, g->hist.at + g->from + m, (n - m) * sizeof *g->hist.at)) continue;
            if (kept != i) memmove(g->begun.at + kept, g->begun.at + i, (1 + 1 + 1 + 1) * sizeof *g->begun.at);
            kept += 1 + 1 + 1 + 1;
        }
        g->begun.n = kept;
    }
    g->begun_n = n;
    for (size_t i = 0; i < g->begun.n; i += 1 + 1 + 1 + 1) {
        const size_t *k3 = g->begun.at + i + 1;
        if (best == NONE || k3[0] < key[0] || (k3[0] == key[0] && (k3[1] < key[1] || (k3[1] == key[1] && k3[1 + 1] < key[1 + 1]))))
            best = g->begun.at[i], memcpy(key, k3, sizeof key);
    }
    if (best != NONE) g->told = best, g->at = n, g->hits = 0, g->tries = 0;
}

static void choose(Registers *r, Reach *g) {
    size_t ns = g->stretch.n;
    if (g->from != NONE) { /* a word begun: as the stretches before end the registers it begins */
        if (!(g->pre.active && g->pre.has_begun)) choose_begun(g);
        return;
    }
    if (ns < 1 + 1) return;
    bool use_pre = g->pre.active && g->pre.has_nom_o && matched_valid(r, g->pre.nom_u, g->pre.n_nom_u);
    Overlap o = use_pre ? g->pre.nom_o : matched(r, g);
    if (o.from == NONE) return;
    bool same_o = use_pre || (g->pre.active && g->pre.has_nom_o &&
                              o.from == g->pre.nom_o.from && o.to == g->pre.nom_o.to &&
                              o.shared == g->pre.nom_o.shared && o.age == g->pre.nom_o.age &&
                              o.pivot == g->pre.nom_o.pivot && o.heard == g->pre.nom_o.heard);
    if (r->anchor) {
        if (same_o && g->pre.has_nom_cross)
            crossing_along(r, g, o, NONE, 0, g->pre.nom_c, g->pre.n_nom_c, g->pre.nom_cue,
                           g->pre.nom_role_best, g->pre.nom_role_sp, g->pre.nom_role_after,
                           g->pre.nom_role_nodes, g->pre.n_nom_role_nodes);
        else crossing(r, g, o, NONE, 0);
        if (g->told != NONE || g->hub != NONE) return;
    }
    size_t pick = NONE, ph = 0, pt = 0;
    bool after = g->last < r->kinds ? is_bracket(r, g->last, 1) : g->last != START && g->last != WEFT;
    bool use_e = same_o && g->pre.has_nom_edges;
    bool check_born = r->edges.n_nodes > r->snap_edges_n;
    bool use_class = r->class_of && r->cedges.n_nodes > 1 && !(r->class_of == holarchy_unit_coset && r->h && r->h->cosets.n_cosets <= 1);
    if (use_e) {
        for (size_t idx = 0; idx < g->pre.n_nom_e; idx++) {
            if (idx + 1 < g->pre.n_nom_e && g->pre.nom_e[idx + 1].e != NONE)
                __builtin_prefetch(&r->tally.at[g->pre.nom_e[idx + 1].e << 1], 0, 1);
            size_t k = g->pre.nom_e[idx].k;
            const size_t *a = reg_at(g, k);
            size_t e = g->pre.nom_e[idx].e, h = 0, t = 0;
            if (e == NONE && check_born && bf_has(&r->edge_born, (a[REG_LEFT] ^ (g->last << CHAR_BIT) ^ (g->last >> CHAR_BIT)) & EDGE_BORN_MASK)) {
                size_t key[EDGE_KEYS] = {g->last, a[REG_LEFT], a[REG_RIGHT], (a[REG_ROLE] == 0) | (a[REG_OPEN] << 1)};
                e = edge_of(r, key);
            }
            if (e != NONE) h = r->tally.at[e << 1], t = r->tally.at[(e << 1) + 1];
            if (!h && use_class) {
                size_t ck[EDGE_KEYS] = {classed(r, g->last), classed(r, a[REG_LEFT]), classed(r, a[REG_RIGHT]), (a[REG_ROLE] == 0) | (a[REG_OPEN] << 1)};
                size_t ce = edge_in(&r->cedges, ck);
                if (ce != NONE) h = r->ctally.at[ce << 1], t = r->ctally.at[(ce << 1) + 1];
            }
            if (!h || (h + h <= t && !after)) continue;
            if (pick == NONE || (wide)h * pt > (wide)ph * t || ((wide)h * pt == (wide)ph * t && a[REG_ROLE] < reg_at(g, pick)[REG_ROLE])) pick = k, ph = h, pt = t;
        }
    } else {
        for (size_t k = o.from; k < o.to; k++) {
            const size_t *a = reg_at(g, k);
            if (!available(g,a)) continue;
            size_t key[EDGE_KEYS] = {g->last, a[REG_LEFT], a[REG_RIGHT], (a[REG_ROLE] == 0) | (a[REG_OPEN] << 1)}, e = edge_of(r, key), h = 0, t = 0;
            if (e != NONE) h = r->tally.at[e << 1], t = r->tally.at[(e << 1) + 1];
            if (!h && use_class) { /* never hit by its units: by their classes */
                size_t ck[EDGE_KEYS] = {classed(r, key[0]), classed(r, key[1]), classed(r, key[1 + 1]), key[1 + 1 + 1]}, ce = edge_in(&r->cedges, ck);
                if (ce != NONE) h = r->ctally.at[ce << 1], t = r->ctally.at[(ce << 1) + 1];
            }
            if (!h || (h + h <= t && !after)) continue; /* an edge hit at least once tells, how far her tubes learn by its share
                                                         * (bound_says); one hit less often than not, only after a unit or an opening
                                                         * bracket: at a stretch's start it echoed the line before (blocks closed 1 of 4
                                                         * where 4), and after a comma or a closer it named where a mark was to close */
            if (pick == NONE || (wide)h * pt > (wide)ph * t || ((wide)h * pt == (wide)ph * t && a[REG_ROLE] < reg_at(g, pick)[REG_ROLE])) pick = k, ph = h, pt = t;
        }
    }
    if (pick != NONE) g->told = pick, g->at = 0, g->hits = ph, g->tries = pt;
}

/* None told after the stretch's first unit, a register the stretch before held (a name bound again): its second, the one the stretches before followed theirs with most (the verb of a line
 * from the verb of the line before: after "gave", "thanked" 410 times of 1,631, "greeted" 407, "hugged" and "called" 399 each); the
 * register after it is then told as the edges tell (Brandon, December 16: the name two units on). */
static bool hub_has(const Registers *r, size_t hub) {
    return hub > r->kinds && hub - r->kinds < r->h->lv[0].runs.n_nodes;
}
static size_t edge_before(const Runs *edges, size_t k1, size_t k2, size_t k3) {
    size_t at = runs_find(edges, 0, k1);
    if (at != NONE) at = runs_find(edges, at, k2);
    if (at != NONE) at = runs_find(edges, at, k3);
    return at;
}
static bool second_returns(const Registers *r, Reach *g, size_t first, size_t v) {
    for (size_t k = g->stretch.at[g->stretch.n - 1 - 1]; k < first; k++) {
        const size_t *a = reg_at(g, k);
        if (!available(g, a)) continue;
        size_t key[EDGE_KEYS] = {v, a[REG_LEFT], a[REG_RIGHT], (a[REG_ROLE] == 0) | (a[REG_OPEN] << 1)}, e = edge_of(r, key), h = 0, t = 0;
        if (e != NONE) h = r->tally.at[e << 1], t = r->tally.at[(e << 1) + 1];
        if (!h && r->class_of && r->cedges.n_nodes > 1 && !(r->class_of == holarchy_unit_coset && r->h && r->h->cosets.n_cosets <= 1)) {
            size_t ck[EDGE_KEYS] = {classed(r, key[0]), classed(r, key[1]), classed(r, key[1 + 1]), key[1 + 1 + 1]}, ce = edge_in(&r->cedges, ck);
            if (ce != NONE) h = r->ctally.at[ce << 1], t = r->ctally.at[(ce << 1) + 1];
        }
        if (h && h + h > t) return true;
    }
    return false;
}
static void best_second(const Registers *r, Reach *g, size_t first, const Spelling *s, size_t *bestp, size_t *mostp, size_t *triesp) {
    size_t best = NONE, most = 0, rbest = NONE, rmost = 0, rtotal = 0;
    size_t prev = g->stretch.at[g->stretch.n - 1 - 1];
    size_t be[SPAN_PLACES], bc[SPAN_PLACES], n_bef = 0;
    bool hoisted = (first - prev) <= SPAN_PLACES;
    if (hoisted) {
        for (size_t k = prev; k < first; k++) {
            const size_t *a = reg_at(g, k);
            if (!available(g, a)) continue;
            size_t fl = (a[REG_ROLE] == 0) | (a[REG_OPEN] << 1);
            size_t eb = edge_before(&r->edges, a[REG_LEFT], a[REG_RIGHT], fl);
            size_t cb = r->class_of && r->cedges.n_nodes > 1 && !(r->class_of == holarchy_unit_coset && r->h && r->h->cosets.n_cosets <= 1)
                      ? edge_before(&r->cedges, classed(r, a[REG_LEFT]), classed(r, a[REG_RIGHT]), fl) : NONE;
            if (eb != NONE || cb != NONE) be[n_bef] = eb, bc[n_bef] = cb, n_bef++;
        }
    }
    for (size_t c = 0; c < s->kid_len; c++) {
        const Spelling *e = &r->seconds.node[r->seconds.kid[s->kid_off + c]];
        if (e->n == NONE || e->n <= 1 || !hub_has(r, e->sym)) continue;
        if (e->n > most) best = e->sym, most = e->n;
        bool ret = false;
        if (hoisted) {
            size_t cv = NONE;
            for (size_t j = 0; j < n_bef && !ret; j++) {
                size_t h = 0, t = 0;
                if (be[j] != NONE) {
                    size_t at = runs_find(&r->edges, be[j], e->sym);
                    if (at != NONE && r->edges.node[at].n != NONE) {
                        size_t en = r->edges.node[at].n;
                        h = r->tally.at[en << 1], t = r->tally.at[(en << 1) + 1];
                    }
                }
                if (!h && bc[j] != NONE) {
                    if (cv == NONE) cv = classed(r, e->sym);
                    size_t at = runs_find(&r->cedges, bc[j], cv);
                    if (at != NONE && r->cedges.node[at].n != NONE) {
                        size_t ce = r->cedges.node[at].n;
                        h = r->ctally.at[ce << 1], t = r->ctally.at[(ce << 1) + 1];
                    }
                }
                if (h && h + h > t) ret = true;
            }
        } else {
            ret = second_returns(r, g, first, e->sym);
        }
        if (ret) {
            rtotal += e->n;
            if (e->n > rmost) rbest = e->sym, rmost = e->n;
        }
    }
    *bestp = rbest != NONE ? rbest : best, *mostp = rbest != NONE ? rmost : most;
    *triesp = rbest != NONE && rtotal >= most ? rtotal : s->n;
}
static bool sec_edges_clean(const Registers *r, Reach *g) {
    if (!r->sec_dirty) return true;
    size_t ns = g->stretch.n, first = g->stretch.at[ns - 1];
    for (size_t k = g->stretch.at[ns - 1 - 1]; k < first; k++) {
        const size_t *a = reg_at(g, k);
        size_t fl = (a[REG_ROLE] == 0) | (a[REG_OPEN] << 1);
        if (bf_has(&r->sec_flip, (a[REG_LEFT] + a[REG_RIGHT] + fl) & EDGE_BORN_MASK)) return false;
        if (r->class_of && bf_has(&r->sec_flip, (classed(r, a[REG_LEFT]) + classed(r, a[REG_RIGHT]) + fl) & EDGE_BORN_MASK)) return false;
    }
    return true;
}
static void second_chosen(Registers *r, Reach *g) {
    if (g->pre.active && g->pre.has_sec) {
        if (g->pre.sec_node == NONE && r->seconds.n_nodes == r->snap_sec_n) return;
        if (g->pre.sec_node != NONE && r->seconds.node[g->pre.sec_node].n == g->pre.sec_n && sec_edges_clean(r, g)) {
            if (g->pre.sec_best != NONE) g->hub = g->pre.sec_best, g->hub_at = 0, g->hits = g->pre.sec_most, g->tries = g->pre.sec_tries;
            return;
        }
    }
    if (g->units != 1 || g->second_before == NONE || g->from != NONE) return; /* the line's one unit so far a register */
    size_t ns = g->stretch.n, first = g->stretch.at[ns - 1];
    if (g->regs.n / REG != first + 1 || ns < 1 + 1) return;
    bool again = false; /* and one the line before held: a name bound again, between two names */
    for (size_t k = g->stretch.at[ns - 1 - 1]; k < first && !again; k++) again = same_letters(g, reg_at(g, k), reg_at(g, first));
    if (!again) return;
    size_t a = runs_find(&r->seconds, 0, g->second_before);
    if (a == NONE || r->seconds.node[a].n == NONE) return;
    const Spelling *s = &r->seconds.node[a];
    size_t best = NONE, most = 0, tries = s->n;
    best_second(r, g, first, s, &best, &most, &tries);
    if (best != NONE) g->hub = best, g->hub_at = 0, g->hits = most, g->tries = tries;
}

/* The same question at every place, before the next symbol moves it.
 * A continuation begun purely by resemblance has no supporting edge.
 * Its depth measures how much of a proposed return has actually happened. */
static size_t nomination(Registers *r, Reach *g, size_t *cell) {
    if (!g->stretch.n) row_put(&g->stretch, 0);
    if (g->told == NONE && g->hub == NONE) g->remaining = 0;
    if (g->told == NONE && g->hub == NONE) second_chosen(r, g);
    if (g->told == NONE && g->hub == NONE) choose(r, g);
    size_t y, depth;
    if (g->hub != NONE) {
        const HubSlot *sl = hub_cached(r, g->hub);
        size_t hlen = sl ? sl->len : hub_len(r, g->hub);
        if (g->hub_at >= hlen) return g->hub = NONE;
        y = sl ? (size_t)sl->sym[g->hub_at] : hub_letter(r, g->hub, g->hub_at);
        depth = g->hub_at;
    } else if (g->told != NONE) {
        size_t i = reg_at(g, g->told)[REG_AT] + g->at;
        if (i >= g->hist.n) return g->told = NONE;
        y = g->hist.at[i];
        depth = g->at;
    } else return NONE;
    size_t evidence = !g->hits ? 0 : g->hits > g->tries - g->hits ? 1 + hold_places(g->hits)
        : 1 + SPAN_PLACES + 1 + hold_places(g->tries) - hold_places(g->hits);
    *cell = r->earned ? ((evidence * (SPAN_PLACES + 1) + hold_places(depth)) << 1) + (g->hub != NONE)
                      : depth ? 0 : evidence;
    return y;
}

/* Alternative spellings of a bridge purchase the event together.
 * Partition its share across their initial symbols. On a return only
 * the most supported spelling beginning there can carry on. Condition
 * that path against the other spellings and the context's own rate. */
static bool alternatives(Registers *r, Reach *g, size_t *out, size_t n) {
    Simplex *m = &r->h->lv[0].m;
    const Spelling *v = r->links.node+g->branches;
    size_t trials = r->visits[g->branches], total = 0;
    r->onset = room_for(r->onset,&r->onset_cap,n,sizeof *r->onset);
    memset(r->onset,0,r->onset_cap*sizeof *r->onset);
    for (size_t j = 0; j < v->kid_len; j++) {
        const Spelling *ch = r->links.node+r->links.kid[v->kid_off+j];
        if (ch->n <= hold_places(trials) || ch->n > trials) continue;
        size_t u = r->kinds+ch->sym;
        if (!hub_len(r,u)) continue;
        size_t y = hub_letter(r,u,0);
        if (y >= n || y >= m->port_of_len || m->port_of[y] == NONE) continue;
        Onset *a = r->onset+y;
        if (ch->n > a->most) a->most = ch->n, a->word = u;
        total = hold_sum(total,ch->n,"alternative paths");
        a->weight += ch->n;
    }
    if (!total || total > trials) return false;
    size_t unit = (size_t)1 << HOLD_FRACTION;
    size_t share = exposure_rate(total,trials);
    Quota q = {share,total,0};
    simplex_flow(m);
    memset(out,0,n*sizeof *out);
    for (size_t p = 0; p < m->n_ports; p++) {
        size_t y = m->port_sym[p];
        if (y >= n || !r->onset[y].weight) continue;
        Onset *a = r->onset+y;
        out[y] = quota_take(&q,a->weight);
        if (!out[y]) continue;
        size_t head = out[y]*m->wave, rest = (unit-share)*m->flow[p];
        size_t posterior = (size_t)((wide)head*unit*a->most / ((wide)(head+rest)*a->weight));
        a->posterior = posterior < unit ? posterior : unit-1;
        if (r->traced) fprintf(stderr,"BRANCH %s total=%zu/%zu symbol=%zu share=%zu after=%zu\n",
                               r->traced,total,trials,y,out[y],a->posterior);
    }
    if (q.phase) refuse("an incomplete opening");
    r->published = r->here+1;
    return true;
}

/* At the change from listening to writing, a measured relation may
 * nominate a spelling in the received passage. Do not replace an
 * already decisive path or use an invented occurrence as a witness.
 * Follow the winner through the usual mismatches and end-of-unit
 * budget. The outstanding path already belongs to the saved Reach. */
static bool recurrence_offer(Registers *r, Reach *g) {
    Holarchy *h = r->h;
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!h->saying || h->n_wrote || g->remaining > (one>>1)) return false;
    Repetition p = recurrence_read(r,g);
    if (!p.rate) return false;
    size_t x = node_of_letters(r,g->hist.at+p.at,p.length);
    if (x == NONE) return false;
    size_t slot = NONE;
    for (size_t i = 0; i < g->regs.n/REG; i++) {
        const size_t *a = reg_at(g,i);
        if (a[REG_AT] == p.at && a[REG_LEN] == p.length) { slot = i; break; }
    }
    if (slot != NONE && bf_has(&g->own,slot)) return false;
    g->told = slot, g->at = 0;
    g->hub = slot == NONE ? r->kinds+x : NONE, g->hub_at = 0;
    g->hits = g->remaining = p.rate, g->tries = one;
    return true;
}

static bool bound_says(Registers *r, size_t *tilt, size_t n_sym, size_t *state) {
    Reach *g = reach_at(r, r->here);
    if (g->apart || !r->any) return false;
    size_t cell = 0, y = nomination(r, g, &cell);
    if (r->recurrence && recurrence_offer(r,g)) y = nomination(r,g,&cell);
    if (y == NONE || y >= n_sym) return false;
    /* Following a spelling leaves it in the context. It cannot also
     * become independent evidence for lending that spelling back.
     * A real occurrence, even of the same word, has its own bit. */
    if (g->hub == NONE && g->told != NONE && bf_has(&g->own,g->told)) return false;
    if (g->branches && alternatives(r,g,tilt,n_sym)) {
        *state = 0;
        return true;
    }
    size_t k = (size_t)1 << HOLD_FRACTION, mass = k << HOLD_FRACTION;
    if (r->conditional) mass = return_rate(r,g,cell,y,NONE,false);
    else if (r->earned) {
        if (cell >= r->offers_cap) return false;
        Tube a = r->offers[cell];
        if (!a.carried) return false;
        /* One unspent possibility in each direction. A return is a
         * proposed share. It has no authority to erase other paths. */
        size_t n = hold_sum(a.carried, a.missed, "return trials");
        mass = exposure_rate(a.carried,n);
    }
    memset(tilt, 0, n_sym * sizeof *tilt);
    Simplex *m = &r->h->lv[0].m;
    bool carry = r->continue_path && g->hits;
    bool quoted = carry && g->remaining;
    if (quoted) mass = g->remaining;
    if (boundary_due(r,g)) {
        /* The role predicts an end. Leave which end to the current
         * context, conserving its relative support on the learned cut. */
        simplex_flow(m);
        size_t total = 0;
        for (size_t p = 0; p < m->n_ports; p++) {
            size_t x = m->port_sym[p];
            if (x < r->kinds && x < n_sym && r->sep[x]) total += m->flow[p];
        }
        if (!total) return false;
        if (r->surplus && !quoted) mass = exposure_share(mass,total,m->wave);
        if (!mass) return false;
        Quota q = {mass,total,0};
        for (size_t p = 0; p < m->n_ports; p++) {
            size_t x = m->port_sym[p];
            if (x < r->kinds && x < n_sym && r->sep[x]) tilt[x] = quota_take(&q,m->flow[p]);
        }
    } else {
        if (carry || r->surplus) {
            simplex_flow(m);
            size_t p = m->port_of[y], f = p == NONE ? 0 : m->flow[p];
            /* A rate trained on this single outcome already includes
             * the successes of the context. Only its excess can justify
             * a new share. A prior on a whole path has different units. */
            if (r->surplus && !quoted) mass = exposure_share(mass,f,m->wave);
            if (!mass) return false;
            if (carry) {
                /* Posterior of the path if its proposed letter is heard.
                 * A mismatch cancels the path before another proposal. */
                size_t a = mass * m->wave, b = (k - mass) * f;
                size_t next = (size_t)((wide)a * k / (a + b));
                g->remaining = next < k ? next : k-1;
            }
        }
        tilt[y] = mass;
    }
    if (r->traced) fprintf(stderr,"OFFER %s role=%zu at=%zu support=%zu/%zu cell=%zu quota=%zu symbol=%zu\n",
                           r->traced,g->told,g->at,g->hits,g->tries,cell,mass,y);
    *state = r->earned ? 0 : cell;
    return true;
}

static void registers_snap(Registers *r, size_t n) {
    r->snap_apart = r->any && r->kinds && !r->traced && !r->portable && !r->coupled &&
                    r->exchange_rule == NO_EXCHANGE && !r->paths && !r->grouped && !r->published &&
                    hold_places(r->heard + n) == hold_places(r->heard);
    if (!r->snap_apart) return;
    runs_column(&r->edges), runs_column(&r->cross);
    if (r->class_of) runs_column(&r->cedges);
    runs_column(&r->condition.address), runs_column(&r->role.address);
    r->snap_edges_n = r->edges.n_nodes, r->snap_cross_n = r->cross.n_nodes;
    r->snap_role_n = r->role.address.n_nodes, r->snap_cond_n = r->condition.address.n_nodes;
    r->snap_sec_n = r->seconds.n_nodes, r->sec_dirty = false;
    bf_clear(&r->edge_born), bf_clear(&r->sec_flip);
    if (r->count && !r->seen_sym && r->kinds) r->seen_sym = nought(r->kinds, sizeof *r->seen_sym);
    r->snap_count = r->snap_apart && r->heard > 0 && r->pair && r->tri && r->count && r->seen_sym;
    if (r->snap_count)
        for (size_t b = 0; b < r->kinds; b++) r->seen_sym[b] = r->count[b] != 0;
}

/* Read-only crossing pre-resolution on a single place across cores: resolves r->cross and r->role.address node IDs and returns
 * whether a read-only crossing nominates a register (into out_best/out_p). */
static bool pre_crossing(const Registers *r, Reach *g, Overlap o, PreCross **pc, size_t *n_pc, size_t *pc_cap,
                         size_t *cue_out, size_t *best_out, size_t *sp_out, size_t *after_out,
                         size_t *role_nodes, size_t *n_role_nodes, size_t *out_p) {
    *n_pc = 0, *n_role_nodes = 0, *best_out = NONE, *sp_out = 0, *after_out = NONE;
    if (!o.shared) return false;
    Contact paid = {0};
    size_t best = NONE, strength = 0, free_count = 0, age = hold_places(o.age), cue = acquaintance(r,g->last);
    *cue_out = cue;
    for (size_t k = o.from; k < o.to; k++) {
        const size_t *a = reg_at(g,k);
        if (!available(g,a)) continue;
        *pc = room_for(*pc,pc_cap,free_count+1,sizeof **pc);
        PreCross *slot = &(*pc)[free_count];
        slot->k = k;
        Contact here = {0};
        size_t chance = cross_path(r,a,cue,age,slot->nodes,&slot->n_nodes,&slot->after,&here);
        free_count++;
        if (best == NONE || chance > strength) best = k, strength = chance, paid = here;
    }
    *n_pc = free_count;
    if (best == NONE) return false;
    const size_t *a = reg_at(g,best);
    size_t after = contact_after(r,a), sp = hold_places(strength);
    size_t address[ROLE_FIELDS] = {age, a[REG_OPEN], sp, best < o.pivot,
                                   hold_places(o.shared), hold_places(free_count), after, cue};
    *best_out = best, *sp_out = sp, *after_out = after;
    *n_role_nodes = exposure_path(&r->role,address,ROLE_FIELDS,role_nodes);
    if (!out_p) return false;
    /* Read-only evaluation of role exposure to predict nomination for return_rate path pre-resolution. */
    size_t rate = (size_t)1 << (HOLD_FRACTION - 1), depth = 0;
    for (size_t i = 0; i < *n_role_nodes; i++) {
        size_t k = role_nodes[i];
        if (k >= r->role.room) break;
        const Distinction *d = r->role.by + k;
        bool keep = !i || d->open;
        if (keep) rate = e33_exp_rate(d->hits,d->n), depth = i;
        if (i && !d->clock.tick) break;
    }
    size_t p = rate;
    if (r->review && strength) {
        size_t unit = (size_t)1 << HOLD_FRACTION;
        bool right = strength > unit - strength;
        size_t rd = hold_places(right ? unit - strength : strength);
        p = r->check_role.by[right][rd].revise ? rate : strength;
        static const size_t match[CONTACT_FIELDS] = {
            [CONTACT_AGE]=ROLE_AGE, [CONTACT_BRACKET]=ROLE_BRACKET,
            [CONTACT_NEIGHBOUR]=ROLE_NEIGHBOUR, [CONTACT_CUE]=ROLE_CUE
        };
        if (p != strength && paid.fields && depth <= match[paid.fields-1])
            p = exposure_prior(paid.observed,p);
    }
    if ((depth || (r->review && strength)) && p > ((size_t)1 << (HOLD_FRACTION - 1))) {
        *out_p = p;
        return true;
    }
    return false;
}

static void registers_hear_at(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to) {
    Registers *r = self;
    (void)n;
    if (!r->snap_apart) return;
    enum : size_t { K_GRID = (size_t)1 << CHAR_BIT, C_GRID = (size_t)1 << (CHAR_BIT + (1 << 1)), C_MASK = C_GRID - 1 };
    size_t lcnt[K_GRID] = {0}, lpair_k[C_GRID], lpair_v[C_GRID] = {0}, ltri_k[C_GRID], ltri_v[C_GRID] = {0};
    size_t dirty_p[C_GRID], np_d = 0, dirty_t[C_GRID], nt_d = 0;
    bool batch = r->snap_count && r->kinds <= K_GRID;
    size_t K_cnt = r->kinds;
    const bool *cskip = (r->h && r->h->chord_skip && r->h->chord_skip_n >= n) ? r->h->chord_skip : NULL;
    for (size_t i = from; i < to; i++) {
        size_t pl = place[i];
        Reach *g = &r->reach[pl];
        size_t s = sym[i];
        PreReach *pr = &g->pre;
        pr->active = true;
        pr->has_begun = pr->has_sec = pr->has_nom_o = pr->has_nom_cross = pr->has_nom_edges = false;
        pr->has_cond = pr->has_end_node = pr->has_end_cross = pr->counted_done = pr->laminar_done = false;
        /* Epoch 3.4: warrant-guarded CondensedChord laminar fast-path skips matched_log, pre_crossing,
         * edge_of, and exposure_path completely on locked fluent word interiors (zero serial bound_heard). */
        if (cskip && cskip[i] && !r->no_laminar && r->any &&
            g->told == NONE && g->hub == NONE && !g->apart &&
            !g->branches && !r->published && g->stretch.n &&
            (!r->max_passage || g->hist.n + 1 < r->max_passage) &&
            r->stride > 1 && (pl % r->stride) &&
            s - r->others >= r->n_others && s < r->kinds &&
            r->snap_count && r->seen_sym[s] && !r->sep[s]) {
            if (batch) {
                if (g->y1 != NONE) {
                    size_t pk = g->y1 * K_cnt + s, ps = (pk ^ (pk >> CHAR_BIT)) & C_MASK;
                    if (!lpair_v[ps]) dirty_p[np_d++] = ps;
                    else if (lpair_k[ps] != pk) __atomic_fetch_add(&r->pair[lpair_k[ps]], lpair_v[ps], __ATOMIC_RELAXED), lpair_v[ps] = 0;
                    lpair_k[ps] = pk, lpair_v[ps]++;
                    if (g->y2 != NONE) {
                        size_t tk = (g->y2 * K_cnt + g->y1) * K_cnt + s, ts = (tk ^ (tk >> CHAR_BIT) ^ (tk >> (CHAR_BIT << 1))) & C_MASK;
                        if (!ltri_v[ts]) dirty_t[nt_d++] = ts;
                        else if (ltri_k[ts] != tk) __atomic_fetch_add(&r->tri[ltri_k[ts]], ltri_v[ts], __ATOMIC_RELAXED), ltri_v[ts] = 0;
                        ltri_k[ts] = tk, ltri_v[ts]++;
                    }
                }
                lcnt[s]++;
            } else {
                size_t K = r->kinds;
                if (g->y1 != NONE) {
                    __atomic_fetch_add(&r->pair[g->y1 * K + s], 1, __ATOMIC_RELAXED);
                    if (g->y2 != NONE)
                        __atomic_fetch_add(&r->tri[(g->y2 * K + g->y1) * K + s], 1, __ATOMIC_RELAXED);
                }
                __atomic_fetch_add(&r->count[s], 1, __ATOMIC_RELAXED);
            }
            if (g->from == NONE) {
                if (r->earned) g->remaining = 0;
                g->from = g->hist.n, g->begun_n = 0;
            }
            g->hub_at = 0;
            row_put(&g->hist, s);
            g->y2 = g->y1, g->y1 = s;
            pr->active = false, pr->counted_done = true, pr->laminar_done = true;
            continue;
        }
        if (r->earned && !g->apart) {
            if (!g->stretch.n) row_put(&g->stretch, 0);
            size_t stold = g->told, sat = g->at, shub = g->hub, shub_at = g->hub_at, shits = g->hits, stries = g->tries;
            if (stold == NONE && shub == NONE) {
                if (g->from != NONE) {
                    g->remaining = 0;
                    choose_begun(g);
                    pr->has_begun = true;
                    stold = g->told, sat = g->at, shits = g->hits, stries = g->tries;
                } else {
                    size_t ns = g->stretch.n, first = g->stretch.at[ns - 1];
                    if (g->units == 1 && g->second_before != NONE && g->regs.n / REG == first + 1 && ns >= 1 + 1) {
                        bool again = false;
                        for (size_t k = g->stretch.at[ns - 1 - 1]; k < first && !again; k++)
                            again = same_letters(g, reg_at(g, k), reg_at(g, first));
                        if (again) {
                            size_t a = runs_find(&r->seconds, 0, g->second_before);
                            pr->has_sec = true, pr->sec_node = a, pr->sec_n = NONE, pr->sec_best = NONE, pr->sec_most = 0, pr->sec_tries = 0;
                            if (a != NONE && r->seconds.node[a].n != NONE) {
                                const Spelling *sp = &r->seconds.node[a];
                                pr->sec_n = sp->n, best_second(r, g, first, sp, &pr->sec_best, &pr->sec_most, &pr->sec_tries);
                                if (pr->sec_best != NONE)
                                    shub = pr->sec_best, shub_at = 0, shits = pr->sec_most, stries = pr->sec_tries;
                            }
                        }
                    }
                    if (shub == NONE && ns >= 1 + 1) {
                        pr->nom_o = matched_log(r, g, &pr->nom_u, &pr->n_nom_u, &pr->nom_u_cap);
                        pr->has_nom_o = true;
                        if (pr->nom_o.from != NONE) {
                            bool cross_won = false;
                            if (r->anchor && pr->nom_o.shared) {
                                size_t p = 0;
                                cross_won = pre_crossing(r, g, pr->nom_o, &pr->nom_c, &pr->n_nom_c, &pr->nom_c_cap,
                                                         &pr->nom_cue, &pr->nom_role_best, &pr->nom_role_sp,
                                                         &pr->nom_role_after, pr->nom_role_nodes, &pr->n_nom_role_nodes, &p);
                                pr->has_nom_cross = true;
                                if (cross_won) stold = pr->nom_role_best, sat = 0, shits = p, stries = (size_t)1 << HOLD_FRACTION;
                            }
                            if (!cross_won) {
                                size_t pick = NONE, ph = 0, pt = 0, cnt = 0;
                                bool after = g->last < r->kinds ? is_bracket(r, g->last, 1) : g->last != START && g->last != WEFT;
                                for (size_t k = pr->nom_o.from; k < pr->nom_o.to; k++) {
                                    const size_t *a = reg_at(g, k);
                                    if (!available(g, a)) continue;
                                    size_t key[EDGE_KEYS] = {g->last, a[REG_LEFT], a[REG_RIGHT], (a[REG_ROLE] == 0) | (a[REG_OPEN] << 1)};
                                    size_t e = edge_of(r, key), h = 0, t = 0;
                                    pr->nom_e = room_for(pr->nom_e, &pr->nom_e_cap, cnt + 1, sizeof *pr->nom_e);
                                    pr->nom_e[cnt++] = (PreEdge){k, e};
                                    if (e != NONE) h = r->tally.at[e << 1], t = r->tally.at[(e << 1) + 1];
                                    if (!h && r->class_of && r->cedges.n_nodes > 1 && !(r->class_of == holarchy_unit_coset && r->h && r->h->cosets.n_cosets <= 1)) {
                                        size_t ck[EDGE_KEYS] = {classed(r, key[0]), classed(r, key[1]), classed(r, key[1 + 1]), key[1 + 1 + 1]}, ce = edge_in(&r->cedges, ck);
                                        if (ce != NONE) h = r->ctally.at[ce << 1], t = r->ctally.at[(ce << 1) + 1];
                                    }
                                    if (!h || (h + h <= t && !after)) continue;
                                    if (pick == NONE || (wide)h * pt > (wide)ph * t || ((wide)h * pt == (wide)ph * t && a[REG_ROLE] < reg_at(g, pick)[REG_ROLE]))
                                        pick = k, ph = h, pt = t;
                                }
                                pr->n_nom_e = cnt, pr->has_nom_edges = true;
                                if (pick != NONE) stold = pick, sat = 0, shits = ph, stries = pt;
                            }
                        }
                    }
                }
            }
            if (r->conditional) {
                size_t y = NONE, depth = 0;
                if (shub != NONE) {
                    if (shub_at < hub_len(r, shub)) y = hub_letter(r, shub, shub_at), depth = shub_at;
                } else if (stold != NONE) {
                    size_t idx = reg_at(g, stold)[REG_AT] + sat;
                    if (idx < g->hist.n) y = g->hist.at[idx], depth = sat;
                }
                if (y != NONE) {
                    size_t evidence = !shits ? 0 : shits > stries - shits ? 1 + hold_places(shits)
                        : 1 + SPAN_PLACES + 1 + hold_places(stries) - hold_places(shits);
                    size_t cell = ((evidence * (SPAN_PLACES + 1) + hold_places(depth)) << 1) + (shub != NONE);
                    size_t lane = (size_t)(shub != NONE) + ((size_t)(shits != 0) << 1);
                    size_t depth_p = hold_places(depth), next = y < r->kinds && r->sep[y], cue = acquaintance(r, g->last);
                    size_t fields[OFFER_FIELDS] = {lane, depth_p, cell, next, hold_places(g->open), g->y1, cue};
                    pr->cond_lane = lane, pr->cond_depth_p = depth_p, pr->cond_cell = cell, pr->cond_next = next, pr->cond_cue = cue;
                    pr->n_cond_nodes = exposure_path(&r->condition, fields, OFFER_FIELDS, pr->cond_nodes);
                    pr->has_cond = true;
                }
            }
        }
        if (s - r->others < r->n_others || s >= r->kinds) continue;
        if (r->snap_count && r->seen_sym[s]) {
            if (batch) {
                if (g->y1 != NONE) {
                    size_t pk = g->y1 * K_cnt + s, ps = (pk ^ (pk >> CHAR_BIT)) & C_MASK;
                    if (!lpair_v[ps]) dirty_p[np_d++] = ps;
                    else if (lpair_k[ps] != pk) __atomic_fetch_add(&r->pair[lpair_k[ps]], lpair_v[ps], __ATOMIC_RELAXED), lpair_v[ps] = 0;
                    lpair_k[ps] = pk, lpair_v[ps]++;
                    if (g->y2 != NONE) {
                        size_t tk = (g->y2 * K_cnt + g->y1) * K_cnt + s, ts = (tk ^ (tk >> CHAR_BIT) ^ (tk >> (CHAR_BIT << 1))) & C_MASK;
                        if (!ltri_v[ts]) dirty_t[nt_d++] = ts;
                        else if (ltri_k[ts] != tk) __atomic_fetch_add(&r->tri[ltri_k[ts]], ltri_v[ts], __ATOMIC_RELAXED), ltri_v[ts] = 0;
                        ltri_k[ts] = tk, ltri_v[ts]++;
                    }
                }
                lcnt[s]++;
            } else {
                size_t K = r->kinds;
                if (g->y1 != NONE) {
                    __atomic_fetch_add(&r->pair[g->y1 * K + s], 1, __ATOMIC_RELAXED);
                    if (g->y2 != NONE)
                        __atomic_fetch_add(&r->tri[(g->y2 * K + g->y1) * K + s], 1, __ATOMIC_RELAXED);
                }
                __atomic_fetch_add(&r->count[s], 1, __ATOMIC_RELAXED);
            }
            pr->counted_done = true;
            /* Stage 22.A / Stage 28: Exact bit-identical laminar host fast-path.
             * Handles three zero-global-mutation per-place cases on worker cores so serial commit
             * collapses to r->heard++:
             *   1. Word-interior (!sep, from != NONE) with no nomination/offer;
             *   2. Word-start (!sep, from == NONE) with proven empty nomination (stretch < 2 or nom_u == 0);
             *   3. Repeated non-rest separator (sep, !rest, from == NONE) with proven empty nomination. */
            if (!r->no_laminar && r->any &&
                g->told == NONE && g->hub == NONE &&
                !g->branches && !r->published && g->stretch.n &&
                (!r->max_passage || g->hist.n + 1 < r->max_passage) &&
                r->stride > 1 && (place[i] % r->stride)) {
                if (!r->sep[s] && g->from != NONE && (!r->earned || g->apart || pr->has_begun)) {
                    g->apart = false, g->hub_at = 0;
                    row_put(&g->hist, s);
                    g->y2 = g->y1, g->y1 = s;
                    pr->active = false, pr->laminar_done = true;
                    continue;
                }
                if (g->from == NONE && (!r->sep[s] || !r->rest[s]) &&
                    (!r->earned || g->apart ||
                     (g->stretch.n < (1 + 1) && !pr->has_sec) ||
                     (pr->has_nom_o && pr->nom_o.from == NONE && !pr->has_sec))) {
                    if (r->earned && !g->apart) g->remaining = 0;
                    g->apart = false, g->hub_at = 0;
                    if (r->sep[s]) {
                        g->composed = false;
                        row_put(&g->hist, s);
                        if (s != r->space) {
                            if (g->pending != NONE)
                                reg_at(g, g->pending)[REG_RIGHT] = s,
                                reg_at(g, g->pending)[REG_BEFORE] = is_bracket(r, s, 1),
                                g->pending = NONE;
                            g->open = is_bracket(r, s, 1) ? g->open + 1
                                    : is_bracket(r, s, 1 + 1) && g->open ? g->open - 1 : g->open;
                            g->last = s;
                        }
                    } else {
                        g->from = g->hist.n, g->begun_n = 0;
                        row_put(&g->hist, s);
                    }
                    g->y2 = g->y1, g->y1 = s;
                    pr->active = false, pr->laminar_done = true;
                    continue;
                }
            }
        }
        if (r->sep[s] && g->from != NONE) {
            pr->end_node = node_of_letters(r, g->hist.at + g->from, g->hist.n - g->from);
            pr->has_end_node = true;
            if (r->anchor && g->stretch.n > 1 && g->stretch.at[g->stretch.n - 1] < g->regs.n / REG) {
                pr->end_o = matched_log(r, g, &pr->end_u, &pr->n_end_u, &pr->end_u_cap);
                (void)pre_crossing(r, g, pr->end_o, &pr->end_c, &pr->n_end_c, &pr->end_c_cap,
                                   &pr->end_cue, &pr->end_role_best, &pr->end_role_sp, &pr->end_role_after,
                                   pr->end_role_nodes, &pr->n_end_role_nodes, NULL);
                pr->has_end_cross = true;
            }
        }
    }
    if (batch) {
        for (size_t q = 0; q < K_cnt; q++)
            if (lcnt[q]) __atomic_fetch_add(&r->count[q], lcnt[q], __ATOMIC_RELAXED);
        for (size_t q = 0; q < np_d; q++) {
            size_t ps = dirty_p[q];
            __atomic_fetch_add(&r->pair[lpair_k[ps]], lpair_v[ps], __ATOMIC_RELAXED);
        }
        for (size_t q = 0; q < nt_d; q++) {
            size_t ts = dirty_t[q];
            __atomic_fetch_add(&r->tri[ltri_k[ts]], ltri_v[ts], __ATOMIC_RELAXED);
        }
    }
}

static void registers_hear(void *self, size_t sym) { bound_heard(self, sym, true,false); }
static void registers_heed(void *self, size_t sym) { bound_heard(self, sym, false,true); }
static void registers_follow(void *self, size_t sym) { bound_heard(self, sym, false,false); }
static void registers_enter(void *self, size_t k) { ((Registers *)self)->here = k, (void)reach_at(self, k); }
static void registers_hear_rest(void *self, size_t sym) {
    Registers *r = self;
    if (r->here < r->n_reach && r->reach[r->here].pre.laminar_done) {
        r->reach[r->here].pre.laminar_done = false;
        r->heard++, r->laminar_fast++, r->laminar_total++;
        return;
    }
    r->laminar_total++;
    bound_heard(self, sym, true, false);
}
static void registers_hear_rest_all(void *self, size_t n, const size_t *place, const size_t *sym) {
    Registers *r = self;
    r->laminar_total += n;
    for (size_t i = 0; i < n; i++) {
        if (i + (1 << (1 << 1)) < n && place[i + (1 << (1 << 1))] < r->n_reach)
            __builtin_prefetch(&r->reach[place[i + (1 << (1 << 1))]], 0, 1);
        if (i + 1 < n && place[i + 1] < r->n_reach) {
            const Reach *ng = &r->reach[place[i + 1]];
            __builtin_prefetch(ng, 0, 1);
            if (ng->pre.active && ng->pre.has_end_node && ng->pre.end_node != NONE && ng->pre.end_node < r->unit_cap)
                __builtin_prefetch(&r->unit_n[ng->pre.end_node], 1, 1);
        }
        size_t pl = place[i];
        if (pl < r->n_reach && r->reach[pl].pre.laminar_done) {
            r->reach[pl].pre.laminar_done = false;
            r->heard++, r->laminar_fast++;
            continue;
        }
        r->here = pl, bound_heard(r, sym[i], true, false);
    }
    if (n) r->here = place[n - 1];
}
static void registers_rest(void *self) { Registers *r = self; passage_rest(reach_at(r, r->here)); }
static bool registers_says(void *self, size_t *tilt, size_t n_sym, size_t *state) { return bound_says(self, tilt, n_sym, state); }
static bool registers_priced(void *self) { return ((Registers *)self)->priced; }
static void registers_telling(void *self, bool many) {
    if (!many) return;
    Registers *r = self;
    runs_column(&r->edges), runs_column(&r->cross);
    runs_column(&r->condition.address), runs_column(&r->role.address);
}
static bool registers_says_at(void *self, size_t k, size_t *tilt, size_t n_sym, size_t *state) { /* many places tell nothing */
    return (void)self, (void)k, (void)tilt, (void)n_sym, (void)state, false;
}

void holarchy_registers_init(Registers *r, Holarchy *h) {
    *r = (Registers){.h = h};
    runs_init(&r->cross,0), runs_init(&r->links,0), runs_init(&r->encounters,NONE);
    runs_init(&r->edges,NONE), runs_init(&r->cedges,NONE), runs_init(&r->seconds,NONE);
}

static void binder_room(Registers *r) { /* its counts and cut, once the kinds are given */
    size_t K = r->kinds;
    if (r->pair || !K) return;
    r->pair = nought(K * K, sizeof *r->pair), r->tri = nought(hold_product(K * K, K, "the triples"), sizeof *r->tri), r->count = nought(K, sizeof *r->count);
    r->seen_sym = nought(K, sizeof *r->seen_sym);
    r->sep = nought(K << 1 << 1, sizeof *r->sep), r->rest = r->sep + K, r->was_sep = r->rest + K, r->was_rest = r->was_sep + K;
    r->said = nought(K, sizeof *r->said), r->agreed = nought(K, sizeof *r->agreed);
}

void holarchy_registers_free(Registers *r) {
    recurrence_clear(r);
    forget_conditions(r), free(r->pending);
    bf_free(&r->honoured), bf_free(&r->previous), bf_free(&r->connectors);
    for (size_t k = 0; k < r->n_reach; k++) {
        Reach *g = r->reach+k;
        bf_free(&g->own), free(g->hist.at), free(g->regs.at), free(g->stretch.at), free(g->text.at), free(g->begun.at);
        free(g->pre.nom_u), free(g->pre.end_u), free(g->pre.nom_c), free(g->pre.end_c), free(g->pre.nom_e);
    }
    bf_free(&r->edge_born), bf_free(&r->sec_flip);
    if (r->h && r->h->binder == r) r->h->binder = NULL;
    runs_free(&r->encounters), free(r->exchange), free(r->candidates);
    runs_free(&r->links), free(r->visits), free(r->onset);
    exposure_free(&r->role), runs_free(&r->cross), free(r->rates);
    exposure_free(&r->condition), partition_free(&r->stationary);
    free(r->offers), free(r->reach), free(r->pair), free(r->tri), free(r->count), free(r->seen_sym), free(r->sep), free(r->said), free(r->agreed), free(r->tally.at), runs_free(&r->edges), runs_free(&r->cedges), runs_free(&r->seconds), free(r->ctally.at), free(r->unit_n), free(r->unit_seen);
    free(r->cut_order), free(r->cut_cost), free(r->veto_in), free(r->veto_all);
}

size_t holarchy_registers_units(const Registers *r) {
    size_t n = 0;
    for (size_t k = 1; k < r->unit_cap; k++) n += r->unit_n[k] != 0;
    return n;
}

size_t holarchy_registers_edges(const Registers *r, size_t *hits, size_t *tries) {
    *hits = *tries = 0;
    for (size_t i = 0; i < r->tally.n; i += 1 + 1) *hits += r->tally.at[i], *tries += r->tally.at[i + 1];
    return r->tally.n >> 1;
}

Knower holarchy_registers(Registers *r) {
    binder_room(r), r->h->binder = r;
    return (Knower){r, registers_hear, registers_follow, registers_rest, registers_says, r->earned, false, registers_heed, registers_enter, registers_priced,
                    registers_telling, registers_says_at, registers_hear_at, registers_hear_rest, registers_hear_rest_all};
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

static void runs_saved(FILE *f, const Runs *R) {
    put_run(f, R->node, R->n_nodes, sizeof *R->node), put_run(f, R->kid, R->n_kid, sizeof *R->kid), put_run(f, R->gone, R->n_gone, sizeof *R->gone);
}
static void runs_loaded(FILE *f, Runs *R) {
    runs_free(R);
    R->node = get_run(f, &R->n_nodes, sizeof *R->node), R->node_cap = R->n_nodes + 1;
    R->kid = get_run(f, &R->n_kid, sizeof *R->kid), R->kid_cap = R->n_kid + 1;
    R->gone = get_run(f, &R->n_gone, sizeof *R->gone), R->gone_cap = R->n_gone + 1;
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
        size_t lh[1 << 1 << 1];
        get(f, lh, sizeof lh), g[j] = (Lending){.span = lh[0], .at = lh[1], .dead = lh[1 + 1], .held = lh[1 + 1 + 1]}, runs_loaded(f, &g[j].runs);
        g[j].runs.flat_root = true, runs_rebuild_root(&g[j].runs);
    }
    return g;
}

/* What the head and the levels leave out: the binder's cut as level 0 last took it, the last unit level 1 heard at her place, each
 * of level 1's ports' first letter, the units the lendings took while she said, and where her writing stood. */
static void io_runs(Io *io, Runs *r);

static void holarchy_more(Io *io, Holarchy *h) {
    io_size(io, &h->cut0_of), io_run(io, &h->cut0, &h->n_cut0, &h->cut0_cap, sizeof *h->cut0);
    io_size(io, &h->last_unit), io_run(io, &h->first, &h->n_first, &h->first_cap, sizeof *h->first);
    io_size(io, &h->wrote_from), io_run(io, &h->wrote, &h->n_wrote, &h->wrote_cap, sizeof *h->wrote);
    if (!io->out) free(h->wrote_in), h->wrote_in = NULL;
    io_fixed(io, &h->wrote_in, h->n_wrote, sizeof *h->wrote_in);
    if (!io->out) h->wrote_in = resized(h->wrote_in, h->wrote_cap, sizeof *h->wrote_in); /* its room the units' (holarchy_say) */
    io_size(io, &h->said_class), io_size(io, &h->said_units), io_bool(io, &h->writing), io_bool(io, &h->say_began);
    if (h->voiced) {
        /* Between two symbols the held class has already paid for
         * the completed units. Keep its exact remaining prefix sums. */
        io_word(io,"spoken class");
        Saying *s = &h->said;
        if (!io->out) free(h->said_drawn), h->said_drawn = NULL, free(s->sum), s->sum = NULL;
        io_size(io,&h->said_drawn_cap), io_fixed(io,&h->said_drawn,h->said_drawn_cap,sizeof *h->said_drawn);
        io_size(io,&s->rest), io_bytes(io,s->all,sizeof s->all);
        io_runs(io,&s->runs);
        size_t used = hold_product(s->runs.n_nodes,SAY_FIELDS<<1,"a class's spelling counts");
        io_fixed(io,&s->sum,used,sizeof *s->sum);
        if (!io->out) s->sum_cap = used;
    }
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

void holarchy_save(Holarchy *h, void *file) {
    FILE *f = file;
    Card *card = h->lv[0].m.laid.parent_card;
    if (card) holarchy_lay(h, NULL);
    bool trimmed = false;
    for (size_t k = 0; k < h->n; k++)
        if (runs_trim_for_save(&h->lv[k].runs)) trimmed = true;
    if (trimmed) holarchy_bump_spell_cache(h);
    size_t head[] = {h->n, h->here, h->n_places, h->held, h->written, h->prompt_at, h->counted_cap, h->units, h->letters, h->asked_from, h->asked_names};
    put_run(f, head, sizeof head / sizeof *head, sizeof *head);
    for (size_t k = 0; k < h->n; k++) {
        const Level *L = &h->lv[k];
        size_t lh[] = {L->n_units, L->at, L->held, L->heard, L->most, L->n_places, L->cuts, L->stretched};
        put_run(f, lh, sizeof lh / sizeof *lh, sizeof *lh), simplex_save(&L->m, f);
        if (h->passed) h->passed(f);
        runs_saved(f, &L->runs);
        if (h->passed) h->passed(f);
        put(f, L->unit_node, L->n_units * sizeof *L->unit_node), put(f, L->places, L->n_places * sizeof *L->places);
        put_run(f, L->unit_gone, L->n_unit_gone, sizeof *L->unit_gone), put_run(f, L->unit_wait, L->n_unit_wait, sizeof *L->unit_wait);
    }
    lendings_saved(f, h->lending, h->n_lending);
    for (size_t p = 0; p < h->n_places; p++) lendings_saved(f, h->places[p].lending, h->places[p].n_lending), put_n(f, h->places[p].prompt_at);
    put(f, h->through, h->counted_cap * sizeof *h->through), put(f, h->ended, h->counted_cap * sizeof *h->ended);
    if (h->passed) h->passed(f);
    hold_save(&h->hold, f);
    holarchy_more(&(Io){f, true}, h);
    if (card) holarchy_lay(h, card);
}

void holarchy_load(Holarchy *h, void *file) {
    resonance_invalidate(&h->res);
    forget_crossing(h);
    FILE *f = file; /* into a holarchy made as the saved one was (holarchy_init, holarchy_surfaces), laid
                                             * on the card again where it is laid */
    Card *card = h->lv[0].m.laid.parent_card;
    if (card) holarchy_lay(h, NULL);
    h->spell_cache_uid = ++e33_spell_uid;
    size_t n_head, *head = get_run(f, &n_head, sizeof(size_t));
    if (n_head != (1 << 1 << 1 << 1) + 1 + 1 + 1 || !head[0]) refuse("a holarchy saved otherwise");
    size_t saved_levels = head[0];
    while (h->n < saved_levels) holarchy_grow_level(h);
    while (h->n > saved_levels) {
        Level *L = &h->lv[--h->n];
        simplex_free(&L->m), runs_free(&L->runs), free(L->unit_node), free(L->unit_gone), free(L->unit_wait), free(L->places), free(L->out), free(L->cut), free(L->begun);
    }
    h->here = head[1], h->held = head[1 + 1 + 1], h->written = head[1 << 1 << 1], h->prompt_at = head[(1 << 1 << 1) + 1];
    h->counted_cap = head[(1 << 1 << 1) + 1 + 1], h->units = head[(1 << 1 << 1) + 1 + 1 + 1], h->letters = head[1 << 1 << 1 << 1];
    h->asked_from = head[(1 << 1 << 1 << 1) + 1], h->asked_names = head[(1 << 1 << 1 << 1) + 1 + 1];
    size_t n_places = head[1 + 1];
    free(head);
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        size_t n_lh, *lh = get_run(f, &n_lh, sizeof(size_t));
        L->n_units = lh[0], L->at = lh[1], L->held = lh[1 + 1], L->heard = lh[1 + 1 + 1], L->most = lh[1 << 1 << 1];
        L->n_places = lh[(1 << 1 << 1) + 1], L->cuts = lh[(1 << 1 << 1) + 1 + 1], L->stretched = lh[(1 << 1 << 1) + 1 + 1 + 1];
        free(lh), simplex_load(&L->m, f);
        if (h->passed) h->passed(f);
        runs_loaded(f, &L->runs);
        L->runs.flat_root = true; runs_rebuild_root(&L->runs);
        if (h->passed) h->passed(f);
        L->unit_cap = L->n_units + 1, L->unit_node = resized(L->unit_node, L->unit_cap, sizeof *L->unit_node), get(f, L->unit_node, L->n_units * sizeof *L->unit_node);
        L->places_cap = L->n_places + 1, L->places = resized(L->places, L->places_cap, sizeof *L->places), get(f, L->places, L->n_places * sizeof *L->places);
        free(L->unit_gone), L->unit_gone = get_run(f, &L->n_unit_gone, sizeof *L->unit_gone), L->unit_gone_cap = L->n_unit_gone + 1;
        free(L->unit_wait), L->unit_wait = get_run(f, &L->n_unit_wait, sizeof *L->unit_wait), L->unit_wait_cap = L->n_unit_wait + 1;
    }
    lendings_free(h->lending, h->n_lending), h->lending = lendings_loaded(f, &h->n_lending, &h->lending_cap);
    for (size_t p = 0; p < h->n_places; p++) lendings_free(h->places[p].lending, h->places[p].n_lending);
    free(h->places), h->n_places = n_places, h->places_cap = n_places + 1, h->places = nought(h->places_cap, sizeof *h->places);
    for (size_t p = 0; p < n_places; p++) h->places[p].lending = lendings_loaded(f, &h->places[p].n_lending, &h->places[p].lending_cap), h->places[p].prompt_at = get_n(f);
    h->through = resized(h->through, h->counted_cap + 1, sizeof *h->through), h->ended = resized(h->ended, h->counted_cap + 1, sizeof *h->ended);
    get(f, h->through, h->counted_cap * sizeof *h->through), get(f, h->ended, h->counted_cap * sizeof *h->ended);
    if (h->passed) h->passed(f);
    hold_load(&h->hold, f), holarchy_more(&(Io){f, false}, h);
    if (card) holarchy_lay(h, card);
}

/* ---- the binder written whole and read back (holarchy_registers_io) ------------------------------------------------------ */

static void io_row(Io *io, Row *w) { io_run(io, &w->at, &w->n, &w->cap, sizeof *w->at); }

static void io_runs(Io *io, Runs *R) {
    if (!io->out) runs_drop_column(R);
    io_run(io, &R->node, &R->n_nodes, &R->node_cap, sizeof *R->node); /* a node is words alone */
    io_run(io, &R->kid, &R->n_kid, &R->kid_cap, sizeof *R->kid), io_run(io, &R->gone, &R->n_gone, &R->gone_cap, sizeof *R->gone);
}

static void io_bits(Io *io, BitField *b) { io_run(io, &b->w, &b->words, &b->cap, sizeof *b->w); }

static void io_review(Io *io, Review *v) {
    io_size(io, &v->clock.tick), io_size(io, &v->clock.places), io_size(io, &v->clock.lower), io_bool(io, &v->revise);
}

static void io_reach(Io *io, Reach *g) {
    io_row(io, &g->hist), io_row(io, &g->regs), io_row(io, &g->stretch), io_row(io, &g->text);
    size_t *word[] = {&g->from, &g->last, &g->open, &g->pending, &g->units, &g->second, &g->second_before, &g->hub, &g->hub_at,
                      &g->remaining, &g->branches, &g->told, &g->at, &g->hits, &g->tries, &g->y1, &g->y2, &g->text_from};
    for (size_t i = 0; i < sizeof word / sizeof *word; i++) io_size(io, word[i]);
    io_review(io, &g->order), io_bool(io, &g->apart);
    io_bool(io,&g->composed), io_bits(io,&g->own);
    if (g->recent.n || g->recent.at) refuse("a passage's recent returns written: theirs is not written yet");
}

void holarchy_registers_io(Io *io, Registers *r) {
    if (!io->out) recurrence_clear(r);
    io_word(io, "binder");
    if (r->portable || r->conditioned || r->paths || r->exchange_rule != NO_EXCHANGE || r->n_exchange ||
        r->prior.n || r->pending_n || r->stationary.ports)
        refuse("a laboratory binder in an instance");
    bool *policy[] = {&r->earned,&r->conditional,&r->anchor,&r->immediate,&r->review,&r->boundary,
                      &r->continue_path,&r->priced,&r->roles,&r->remember,&r->retain_counts,&r->surplus,&r->two_sided,&r->witnessed};
    for (size_t i = 0; i < sizeof policy/sizeof *policy; i++) {
        bool expected = *policy[i];
        io_bool(io,&expected);
        if (expected != *policy[i]) refuse("a different policy for returning units");
    }
    io_size(io,&r->max_passage), io_size(io,&r->max_contacts);
    io_size(io,&r->offered), io_size(io,&r->arrived);
    io_size(io,&r->offers_cap), io_fixed(io,&r->offers,r->offers_cap,sizeof *r->offers);
    exposure_io(io,&r->condition), exposure_io(io,&r->role);
    size_t K = r->kinds;
    io_size(io, &K);
    if (K != r->kinds) refuse("a binder of other kinds");
    bool room = r->pair != NULL;
    io_bool(io, &room);
    if (room && !io->out) binder_room(r);
    if (room) { /* its counts of each symbol, pair and triple; the separators and rests of this cut and the last; what it said */
        io_fixed(io, &r->pair, K * K, sizeof *r->pair), io_fixed(io, &r->tri, hold_product(K * K, K, "the triples"), sizeof *r->tri);
        io_fixed(io, &r->count, K, sizeof *r->count), io_bytes(io, r->sep, (K << 1 << 1) * sizeof *r->sep);
        io_fixed(io, &r->said, K, sizeof *r->said), io_bytes(io, r->agreed, K * sizeof *r->agreed);
    }
    size_t *word[] = {&r->heard, &r->seen, &r->stride, &r->kept, &r->space, &r->was_space, &r->reads, &r->n_units, &r->here, &r->cut_k,
                      &r->published};
    for (size_t i = 0; i < sizeof word / sizeof *word; i++) io_size(io, word[i]);
    bool *truth[] = {&r->settled, &r->wants, &r->any, &r->was_any, &r->any_agreed, &r->cut_short};
    for (size_t i = 0; i < sizeof truth / sizeof *truth; i++) io_bool(io, truth[i]);
    io_size(io, &r->unit_cap);
    io_fixed(io, &r->unit_n, r->unit_cap, sizeof *r->unit_n), io_fixed(io, &r->unit_seen, r->unit_cap, sizeof *r->unit_seen);
    io_runs(io, &r->edges), io_row(io, &r->tally), io_runs(io, &r->seconds), io_runs(io, &r->cedges), io_row(io, &r->ctally);
    io_runs(io, &r->cross), io_runs(io, &r->links), io_runs(io, &r->encounters);
    size_t reaches = r->n_reach;
    io_size(io, &reaches);
    if (!io->out) { /* the passages it had let go, and as many made as were written */
        for (size_t k = 0; k < r->n_reach; k++) {
            Reach *g = r->reach+k;
            bf_free(&g->own), free(g->hist.at), free(g->regs.at), free(g->stretch.at), free(g->text.at), free(g->begun.at);
            free(g->pre.nom_u), free(g->pre.end_u), free(g->pre.nom_c), free(g->pre.end_c), free(g->pre.nom_e);
        }
        free(r->reach), r->reach = nought(reaches + 1, sizeof *r->reach), r->n_reach = reaches;
    }
    for (size_t k = 0; k < r->n_reach; k++) io_reach(io, &r->reach[k]);
    io_run(io, &r->cut_order, &r->n_cut_order, NULL, sizeof *r->cut_order), io_run(io, &r->cut_cost, &r->n_cut_cost, NULL, sizeof *r->cut_cost);
    bool vetoes = r->veto_in != NULL;
    io_bool(io, &vetoes);
    if (vetoes) io_fixed(io, &r->veto_in, K, sizeof *r->veto_in), io_fixed(io, &r->veto_all, K, sizeof *r->veto_all);
    if (vetoes && !io->out) r->veto_cap = K + 1;
    io_bits(io, &r->honoured), io_bits(io, &r->previous), io_bits(io, &r->connectors);
    io_run(io, &r->visits, &r->visits_cap, NULL, sizeof *r->visits), io_run(io, &r->rates, &r->rates_cap, NULL, sizeof *r->rates);
    for (size_t a = 0; a < 1 + 1; a++)
        for (size_t b = 0; b <= HOLD_FRACTION; b++) io_review(io, &r->check_role.by[a][b]);
}

