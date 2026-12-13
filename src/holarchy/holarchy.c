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
    h->letters = true;
    runs_init(&h->ahead.runs, 0), kinds_init(&h->kinds), saying_clear(&h->said, 0);
    h->said_class = NONE;
}

void holarchy_surfaces(Holarchy *h, Crew *crew, Card *card) {
    h->hold.crew = crew, hold_card(&h->hold, card);
    for (size_t k = 0; k < h->n; k++) simplex_write_on(&h->lv[k].m, card), h->lv[k].m.crew = crew;
}

static void lendings_free(Lending *g, size_t n) {
    for (size_t j = 0; j < n; j++) runs_free(&g[j].runs);
    free(g);
}

static void passage_free(Kept *P);
static void wires_free(Wires *w);

void holarchy_free(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        simplex_free(&L->m), runs_free(&L->runs), free(L->unit_node), free(L->places), free(L->out), free(L->cut);
    }
    free(h->lv), free(h->tilt), free(h->drawn), free(h->first), free(h->lt);
    lendings_free(h->lending, h->n_lending);
    for (size_t p = 0; p < h->n_places; p++) lendings_free(h->places[p].lending, h->places[p].n_lending);
    for (size_t c = 0; c < h->n_scratch; c++) free(h->scratch[c].spell), free(h->scratch[c].out);
    free(h->places), free(h->scratch), free(h->knower), free(h->told), free(h->wrote), free(h->wrote_in);
    runs_free(&h->ahead.runs), kinds_free(&h->kinds), free(h->kind_lent), free(h->beside);
    free(h->through), free(h->ended), free(h->said_drawn), free(h->v_ground), free(h->v_held), saying_free(&h->said);
    passage_free(&h->kept), wires_free(&h->wires);
    hold_free(&h->hold);
    memset(h, 0, sizeof *h);
}

/* The unit the run at `at` is, named if new. */
static size_t unit_of(Level *L, size_t at) {
    if (L->runs.node[at].n == NONE) {
        L->unit_node = room_for(L->unit_node, &L->unit_cap, L->n_units + 1, sizeof *L->unit_node);
        L->unit_node[L->n_units] = at;
        L->runs.node[at].n = L->n_units++;
    }
    return L->runs.node[at].n;
}

/* ---- what level 1 lends down: the units it last heard, as the next symbols of the run level 0 is hearing ---------------------- */

/* Unit u into the lending or out of it, w of it, on each run it begins with. */
static void laid(const Holarchy *h, Scratch *sc, Lending *g, size_t u, size_t w, bool on) {
    const Level *L = &h->lv[0];
    size_t len = 0;
    for (size_t at = L->unit_node[u]; at; at = L->runs.node[at].parent) len++;
    sc->spell = room_for(sc->spell, &sc->spell_cap, len + 1, sizeof *sc->spell);
    size_t i = len;
    for (size_t at = L->unit_node[u]; at; at = L->runs.node[at].parent) sc->spell[--i] = L->runs.node[at].sym;
    for (size_t at = 0, k = 0; k < len; k++) {
        size_t was = g->runs.n_nodes;
        at = on ? runs_child(&g->runs, at, sc->spell[k], 0) : runs_find(&g->runs, at, sc->spell[k]);
        Spelling *r = &g->runs.node[at];
        if (on && !r->n && g->runs.n_nodes == was) g->dead--; /* an old run begun again */
        r->n = on ? r->n + w : r->n - w;
        if (!on && !r->n) g->dead++;
    }
}

static void lay(const Holarchy *h, Scratch *sc, Lending *g, size_t u, bool on) { laid(h, sc, g, u, 1, on), g->held = on ? g->held + 1 : g->held - 1; }

static void lending_clear(Lending *g) { runs_free(&g->runs), runs_init(&g->runs, 0), g->at = 0, g->dead = 0, g->held = 0; }

/* Level 1 has heard a unit at a place, whose units are seq[0..n): each of its lendings takes it and lets its oldest go. */
static void lend_heard(const Holarchy *h, Scratch *sc, Lendings *P, const size_t *seq, size_t n) {
    size_t since = P->prompt_at < n ? P->prompt_at : n;
    for (size_t j = 0; j < P->n_lending; j++) {
        Lending *g = &P->lending[j];
        lay(h, sc, g, seq[n - 1], true);
        if (n - 1 - since >= g->span) lay(h, sc, g, seq[n - 1 - g->span], false);
        if (g->dead << 1 > g->runs.n_nodes) { /* most of its runs begin none of its units: laid again */
            lending_clear(g);
            for (size_t i = n - since > g->span ? n - g->span : since; i < n; i++) lay(h, sc, g, seq[i], true);
        }
    }
    for (size_t span = P->n_lending ? P->lending[P->n_lending - 1].span << 1 << 1 : 1 << 1 << 1; span << 1 <= n + 1 && !h->asking; span <<= 1 << 1) {
        P->lending = room_for(P->lending, &P->lending_cap, P->n_lending + 1, sizeof *P->lending);
        Lending *g = &P->lending[P->n_lending++];
        *g = (Lending){.span = span}, runs_init(&g->runs, 0);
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

/* What lane i's place lends: each of its lendings, and at her place what level 1 expects, the last lent junction. A lending that
 * holds no more units than the one below it holds the same units, and is not lent: after a new start every stretch holds the
 * prompt's few units, and lent once a stretch they are the same evidence as many times as the place has stretches. */
static void lend_down(const Holarchy *h, Scratch *sc, const Lendings *P, size_t i) {
    for (size_t j = 0; j < P->n_lending; j++)
        if (!j || P->lending[j].held > P->lending[j - 1].held) lend_of(h, sc, &P->lending[j], i, j);
    if (h->expects && !h->many && P == &h->places[h->here]) lend_of(h, sc, &h->ahead, i, SIMPLEX_TOLD - 1);
}

static void lendings_on(Lendings *P, size_t sym) { /* level 0's run moved on by sym, or (NONE) begun again: each lending's with it */
    for (size_t j = 0; j < P->n_lending; j++) {
        Lending *g = &P->lending[j];
        g->at = sym == NONE ? 0 : g->at != NONE ? runs_find(&g->runs, g->at, sym) : NONE;
    }
}

/* ---- ahead: what level 1 expects, lent down ----------------------------------------------------------------------------------- */

static void ahead_on(Holarchy *h, size_t place, size_t sym) { /* level 0's run at her place moved on by sym, or (NONE) begun again */
    Lending *g = &h->ahead;
    if (!h->expects || h->many || place != h->here) return;
    g->at = sym == NONE ? 0 : g->at != NONE ? runs_find(&g->runs, g->at, sym) : NONE;
}

/* Level 1 has moved on at her place: the units its contexts above the ground expect next, laid on a tree of level 0's runs, each
 * with its share of the wave. Level 0's run there has just begun again. */
static void looked(Holarchy *h) {
    Simplex *m = &h->lv[1].m;
    const size_t *port, *share;
    lending_clear(&h->ahead);
    if (m->laid.card) return;
    size_t n = simplex_expected(m, &port, &share);
    for (size_t i = 0; i < n; i++) /* a share under one part in 2^8 of the wave is not lent: a common context expects thousands
                                    * of units, nearly all with shares the letters' own contexts hold already */
        if (share[i] >> ((SPAN_PLACES >> 1) - (SPAN_PLACES >> 1 >> 1 >> 1))) laid(h, &h->scratch[0], &h->ahead, m->port_sym[port[i]], share[i], true);
}

/* ---- knowers ------------------------------------------------------------------------------------------------------------ */

void holarchy_know(Holarchy *h, Knower k) {
    h->knower = room_for(h->knower, &h->knower_cap, h->n_knowers + 1, sizeof *h->knower);
    h->knower[h->n_knowers++] = k;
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

void saying_lay(Saying *s, const Holarchy *h, size_t u, size_t weight, size_t tilt) {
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
    size_t now[SAY_FIELDS] = {hold_product(tilt >> (HOLD_FRACTION >> 1), w, "a unit's mass") >> (HOLD_FRACTION >> 1), w, g};
    size_t *own = said_sums(s, at) + SAY_FIELDS;
    for (size_t f = 0; f < SAY_FIELDS; f++) {
        s->all[f] = s->all[f] + now[f] - own[f];
        for (size_t k = len; k-- > 0;) said_sums(s, path[k])[f] = said_sums(s, path[k])[f] + now[f] - own[f];
        own[f] = now[f];
    }
    free(path);
}

/* Unit u back among the rest: laid with nothing, where it was laid. */
static void saying_lift(Saying *s, const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u >= L->n_units) return;
    size_t node = L->unit_node[u], len = 0, at = 0;
    for (size_t x = node; x; x = L->runs.node[x].parent) len++;
    size_t *path = nought(len + len + 1, sizeof *path), *spell = path + len;
    for (size_t x = node, i = len; x; x = L->runs.node[x].parent) spell[--i] = L->runs.node[x].sym;
    for (size_t k = 0; k < len && at != NONE; k++) at = path[k] = runs_find(&s->runs, at, spell[k]);
    if (at != NONE) {
        size_t *own = said_sums(s, at) + SAY_FIELDS;
        for (size_t f = 0; f < SAY_FIELDS; f++) {
            s->all[f] -= own[f];
            for (size_t k = len; k-- > 0;) said_sums(s, path[k])[f] -= own[f];
            own[f] = 0;
        }
    }
    free(path);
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

/* ---- what a passage keeps ---------------------------------------------------------------------------------------------- */

enum { CLASS_PLACES = SPAN_PLACES + 1, CLASS_SPANS = SPAN_PLACES >> 1 }; /* a class: a stretch's index times CLASS_PLACES, and the
                                                                          * places of a count */
#define RATE_ONE ((size_t)1 << (SPAN_PLACES >> 1)) /* a rate's one: 2^32 */

static size_t span_of(size_t b) { return (size_t)1 << (b << 1); } /* 1, 4, 16, 64, ...: the unit just said, then each four times */

static size_t places_count(size_t n) {
    size_t k = 0;
    for (; n; n >>= 1) k++;
    return k;
}

static size_t moments(const Holarchy *h) { return h->hold.here == h->here ? h->hold.n_seq : 0; } /* units heard at her place */

/* A class's moments brought up to what she has heard: each unit standing in it stood one a unit heard. */
static void stood_now(Kept *P, size_t c, size_t heard) {
    P->stood[c] += P->pop[c] * (heard > P->since[c] ? heard - P->since[c] : 0), P->since[c] = heard;
}

static void passage_room(Kept *P, size_t u) {
    if (!P->pop) {
        size_t n = CLASS_SPANS * CLASS_PLACES;
        P->pop = nought(n, sizeof *P->pop), P->came = nought(n, sizeof *P->came), P->stood = nought(n, sizeof *P->stood);
        P->above = nought(n, sizeof *P->above), P->below = nought(n, sizeof *P->below), P->rate = nought(n, sizeof *P->rate);
        P->since = nought(n, sizeof *P->since);
        saying_clear(&P->stand, 0), saying_clear(&P->summand, 0), saying_clear(&P->factor, 0), P->pi = RATE_ONE;
    }
    if (u < P->unit_cap) return;
    size_t cap = room_past(u + 1);
    P->last = resized(P->last, cap, sizeof *P->last), P->places_at = resized(P->places_at, cap, sizeof *P->places_at);
    P->class_of = resized(P->class_of, cap, sizeof *P->class_of);
    for (size_t i = P->unit_cap; i < cap; i++) P->last[i] = 0, P->places_at[i] = 0, P->class_of[i] = NONE;
    P->unit_cap = cap;
}

/* A class's rate read where it has stood long enough: else the rarer neighbour's, down to the rarest. */
static size_t class_read(Kept *P, size_t c, size_t heard) {
    size_t b = c / CLASS_PLACES, r = c % CLASS_PLACES, enough = places_count(heard) * places_count(heard);
    while (r && (stood_now(P, b * CLASS_PLACES + r, heard), P->stood[b * CLASS_PLACES + r] < enough)) r--;
    return b * CLASS_PLACES + r;
}

static bool summand(Kept *P, size_t c, size_t heard) { /* its returns said in fewer places as a share than as a tilt */
    size_t k = class_read(P, c, heard);
    return P->below[k] > P->above[k];
}

/* Unit u laid where its class says: in the standing units by its rate, and as a summand (its rate) or a factor (its rate over
 * its share of the ground, weighed by its count). */
static void standing_lay(Holarchy *h, size_t u) {
    Kept *P = &h->kept;
    size_t c = P->class_of[u], heard = moments(h);
    if (c == NONE) {
        saying_lift(&P->stand, h, u), saying_lift(&P->summand, h, u), saying_lift(&P->factor, h, u);
        return;
    }
    size_t rate = P->rate[c], node = h->lv[0].unit_node[u], g = node < h->counted_cap ? h->ended[node] : 0;
    if (!rate || !g) {
        saying_lift(&P->stand, h, u), saying_lift(&P->summand, h, u), saying_lift(&P->factor, h, u);
        return;
    }
    saying_lay(&P->stand, h, u, rate, (size_t)1 << HOLD_FRACTION);
    if (summand(P, c, heard)) saying_lay(&P->summand, h, u, rate, (size_t)1 << HOLD_FRACTION), saying_lift(&P->factor, h, u);
    else {
        size_t tilt = hold_product(rate, h->units, "a unit's tilt") / g >> (SPAN_PLACES >> 1 >> 1);
        saying_lay(&P->factor, h, u, NONE, tilt < (size_t)1 << (SPAN_PLACES >> 1) ? tilt : (size_t)1 << (SPAN_PLACES >> 1));
        saying_lift(&P->summand, h, u);
    }
}

static void stands_in(Holarchy *h, size_t u, size_t c) { /* unit u now stands in class c (NONE: in none) */
    Kept *P = &h->kept;
    size_t heard = moments(h), was = P->class_of[u];
    if (was != NONE) stood_now(P, was, heard), P->pop[was]--;
    if (c != NONE) stood_now(P, c, heard), P->pop[c]++;
    P->class_of[u] = c;
    standing_lay(h, u);
}

/* Each class's rate read again, and every standing unit laid again by it. */
static void rates_read(Holarchy *h) {
    Kept *P = &h->kept;
    size_t heard = moments(h);
    for (size_t c = 0; c < CLASS_SPANS * CLASS_PLACES; c++) {
        size_t k = class_read(P, c, heard);
        P->rate[c] = P->stood[k] ? hold_product(P->came[k], RATE_ONE, "a class's rate") / P->stood[k] : 0;
    }
    for (size_t i = 0; i < P->n_seq; i++)
        if (P->class_of[P->seq[i]] != NONE && P->last[P->seq[i]] == i + 1) standing_lay(h, P->seq[i]);
}

/* A unit at her place, heard (learns: counted) or her own: where it stood, it came, and level 1's belief in it against the
 * ground's share of it says which form its class takes; it stands in the first stretch with the places of her count; and the
 * units whose last saying has passed a stretch stand in the next, or in none past the longest. */
static void passage_unit(Holarchy *h, size_t u, bool learns, size_t flow1) {
    Kept *P = &h->kept;
    size_t heard = moments(h);
    passage_room(P, u);
    P->seq = room_for(P->seq, &P->seq_cap, P->n_seq + 1, sizeof *P->seq);
    P->seq[P->n_seq++] = u;
    size_t t = P->n_seq, node = h->lv[0].unit_node[u], g = node < h->counted_cap ? h->ended[node] : 0;
    while (P->spans < CLASS_SPANS - 1 && span_of(P->spans) << 1 <= t + 1) P->spans++;
    if (learns && P->class_of[u] != NONE) {
        size_t c = P->class_of[u], wave = h->lv[1].m.wave, belief = flow1 ? hold_lg(flow1) + hold_lg(h->units) : 0;
        size_t ground = hold_lg(wave) + hold_lg(g > 1 ? g - 1 : 1); /* level 1's flow over the wave, against her count over all */
        stood_now(P, c, heard), P->came[c]++;
        if (belief >= ground) P->above[c] += belief - ground;
        else P->below[c] += ground - belief;
    }
    P->last[u] = t, P->places_at[u] = places_count(g);
    stands_in(h, u, P->spans ? P->places_at[u] : NONE);
    for (size_t b = 0; b < P->spans; b++) { /* a unit last said a stretch ago moves on to the next stretch */
        if (t < span_of(b) + 1) break;
        size_t i = t - span_of(b) - 1, v = P->seq[i];
        if (P->last[v] == i + 1) stands_in(h, v, b + 1 < P->spans ? (b + 1) * CLASS_PLACES + P->places_at[v] : NONE);
    }
    if (learns && heard && !(heard & (heard - 1))) rates_read(h);
}

static void passage_clear(Holarchy *h) { /* a new prompt: no unit stands */
    Kept *P = &h->kept;
    if (!P->pop) return;
    size_t heard = moments(h);
    for (size_t i = 0; i < P->n_seq; i++) {
        size_t u = P->seq[i];
        if (P->class_of[u] != NONE) stood_now(P, P->class_of[u], heard), P->pop[P->class_of[u]]--;
        P->class_of[u] = NONE, P->last[u] = 0;
    }
    P->n_seq = 0, P->spans = 0, P->side = 0, P->pi = RATE_ONE, P->said = false;
    saying_clear(&P->stand, 0), saying_clear(&P->summand, 0), saying_clear(&P->factor, 0);
}

static void passage_free(Kept *P) {
    free(P->last), free(P->places_at), free(P->class_of), free(P->pop), free(P->came), free(P->stood), free(P->since), free(P->above), free(P->below);
    free(P->rate), free(P->seq), free(P->port), free(P->mass), free(P->begins);
    saying_free(&P->stand), saying_free(&P->summand), saying_free(&P->factor);
    memset(P, 0, sizeof *P);
}

/* She hears again after saying: the passage holds what she heard since the prompt, and nothing she said. */
static void passage_again(Holarchy *h) {
    Kept *P = &h->kept;
    if (!P->said) return;
    passage_clear(h);
    const Hold *t = &h->hold;
    for (size_t q = h->prompt_at < t->n_seq ? h->prompt_at : t->n_seq; q < t->n_seq; q++) passage_unit(h, t->seq[q], false, 0);
}

static size_t letter_share(const Simplex *m, size_t flow) { /* a flow over the wave, to 2^-32 */
    size_t sh = hold_places(flow) > SPAN_PLACES >> 1 ? hold_places(flow) - (SPAN_PLACES >> 1) : 0;
    size_t f = (flow >> sh) << (SPAN_PLACES >> 1), w = m->wave >> sh;
    return w ? f / w : 0;
}

/* What the passage tells the letters where her run stands. As she hears, and as she says before a side is dealt: the summand
 * classes' standing units lent as a share, each by its rate, as the chance that the unit being heard is a returning one (the
 * rates through the next letter over the contexts' chance of the run so far times what is left, and the rates), and as often
 * as the run is whole (its ends over the units through it) the chance that a unit begun is one; then the factor classes told
 * as a tilt. As she says with a side dealt, told whole: standing, the letters toward standing units by their rates and where
 * one ends the letters' own chance; fresh, each letter by the chance it goes on to no standing unit. A unit begun with a letter,
 * for the side then dealt: a standing one by the units' rates, or fresh, the letter's chance times what is left. (Told whole by
 * the rates alone, a unit begun glued pieces into words the world says once, "thas" 159 times in 18,249 words.) */
static size_t through_of(const Saying *s, size_t sn) { /* the weight of the units that go on from the saying's run sn */
    size_t through = 0;
    const Spelling *a = sn != NONE ? &s->runs.node[sn] : NULL;
    for (size_t q = 0; a && q < a->kid_len; q++) through += said_sums(s, s->runs.kid[a->kid_off + q])[SAY_WEIGHT];
    return through;
}

static void passage_tell(Holarchy *h, bool saying) {
    Kept *P = &h->kept;
    Simplex *m = &h->lv[0].m;
    const Level *L = &h->lv[0];
    if (!P->pop || !m->n_ports || !P->stand.all[SAY_WEIGHT]) return;
    size_t n_sym = m->port_of_len, at = L->places[h->here].at, one = (size_t)1 << HOLD_FRACTION, Q = SPAN_PLACES >> 1 >> 1;
    size_t R = P->stand.all[SAY_WEIGHT], W = R, cap = RATE_ONE - (RATE_ONE >> 1 >> 1 >> 1 >> 1);
    R = R < cap ? R : cap;
    size_t rest = hold_product((RATE_ONE - R) >> Q, P->pi >> Q, "a run's chance");
    size_t close = at ? share_of(counted(h, h->ended, at), counted(h, h->through, at)) : one; /* how often the run is whole */
    h->told = room_for(h->told, &h->told_cap, n_sym + 1, sizeof *h->told);
    if (saying) { /* a unit begun with each letter: a standing one by its share, or fresh */
        simplex_flow(m);
        P->begins = room_for(P->begins, &P->begins_cap, (n_sym + 1) << 1, sizeof *P->begins);
        memset(P->begins, 0, ((n_sym + 1) << 1) * sizeof *P->begins);
        for (size_t p = 0; p < m->n_ports; p++) {
            size_t x = m->port_sym[p], ch = runs_find(&P->stand.runs, 0, x), w = ch != NONE ? said_sums(&P->stand, ch)[SAY_WEIGHT] : 0;
            if (x >= n_sym) continue;
            P->begins[x << 1] = R == W ? w : (hold_product(w >> Q, R >> Q, "a unit begun") / ((W >> Q) ? W >> Q : 1)) << Q;
            P->begins[(x << 1) + 1] = hold_product((RATE_ONE - R) >> Q, letter_share(m, m->flow[p]) >> Q, "a unit begun");
        }
    }
    if (saying && P->side) {
        size_t sn = at ? said_node(&P->stand, L, at) : 0, through = through_of(&P->stand, sn);
        size_t own = sn != NONE && at ? said_sums(&P->stand, sn)[SAY_FIELDS + SAY_WEIGHT] : 0;
        if (P->side == 1 && !through && !own) P->side = 1 + 1; /* no standing unit goes on from here: it is fresh */
        size_t gone = 0; /* the ports' masses, then told by letter */
        P->port = room_for(P->port, &P->lend_cap, m->n_ports + 1, sizeof *P->port), P->mass = resized(P->mass, P->lend_cap, sizeof *P->mass);
        for (size_t p = 0; p < m->n_ports; p++) {
            size_t x = m->port_sym[p], ch = sn != NONE ? runs_find(&P->stand.runs, sn, x) : NONE, w = ch != NONE ? said_sums(&P->stand, ch)[SAY_WEIGHT] : 0;
            size_t f = letter_share(m, m->flow[p]);
            if (P->side == 1) /* the standing units through the run by their weights, and where one ends, the letters' own */
                P->mass[p] = w + hold_product(own >> Q, f >> Q, "a side");
            else { /* fresh: by the chance it goes on to no standing unit */
                size_t mean = hold_product(rest >> Q, f >> Q, "a letter's chance");
                P->mass[p] = hold_product(f >> Q, w ? share_of(mean, mean + w) : one, "a side");
            }
            gone += P->mass[p];
        }
        for (size_t x = 0; x < n_sym; x++) h->told[x] = one;
        for (size_t p = 0, x, f, t; p < m->n_ports; p++) {
            if ((x = m->port_sym[p]) >= n_sym || !(f = letter_share(m, m->flow[p]))) continue;
            t = ((share_of(P->mass[p], gone) << HOLD_FRACTION) << HOLD_FRACTION) / f;
            h->told[x] = t < one << HOLD_FRACTION ? t : one << HOLD_FRACTION;
        }
        simplex_tell_whole(m, h->n_knowers << 1 << 1, h->told, n_sym);
        return;
    }
    if (P->summand.all[SAY_WEIGHT]) { /* the summands: a share, as the chance the unit is a returning one; where the run is
                                         * whole, the chance a unit begun is one */
        P->port = room_for(P->port, &P->lend_cap, m->n_ports + 1, sizeof *P->port), P->mass = resized(P->mass, P->lend_cap, sizeof *P->mass);
        memset(P->mass, 0, m->n_ports * sizeof *P->mass);
        size_t sn = at ? said_node(&P->summand, L, at) : NONE, through = through_of(&P->summand, sn), np = 0;
        for (size_t side = 0; side < 1 + 1; side++) { /* the run going on, then a unit begun */
            size_t node = side ? 0 : sn, part = side ? close : one - close;
            size_t denom = side ? hold_sum(hold_product((RATE_ONE - R) >> Q, RATE_ONE >> Q, "a share"), P->summand.all[SAY_WEIGHT], "a share")
                                : hold_sum(rest, through, "a share");
            if (!part || node == NONE || (!side && !through)) continue;
            for (size_t p = 0; p < m->n_ports; p++) { /* the ports in order */
                size_t x = m->port_sym[p], ch = runs_find(&P->summand.runs, node, x), w = ch != NONE ? said_sums(&P->summand, ch)[SAY_WEIGHT] : 0;
                if (!w) continue;
                size_t claim = hold_product(w >> Q, one, "a claim") / ((denom >> Q) ? denom >> Q : 1);
                P->mass[p] += hold_product(claim < one ? claim : one, part, "a claim") >> HOLD_FRACTION;
            }
        }
        for (size_t p = 0; p < m->n_ports; p++)
            if (P->mass[p]) P->port[np] = p, P->mass[np++] = P->mass[p] < one ? P->mass[p] : one;
        if (np) simplex_lend_share(m, 0, P->port, P->mass, np);
    }
    if (P->factor.all[SAY_COUNT] && h->units) { /* the factors: a tilt, every other unit's the rest */
        size_t Rf = R - (P->summand.all[SAY_WEIGHT] < R ? P->summand.all[SAY_WEIGHT] : R);
        size_t share = hold_product(P->factor.all[SAY_COUNT], RATE_ONE, "a ground share") / h->units;
        P->factor.rest = share < RATE_ONE && Rf < RATE_ONE ? (((RATE_ONE - Rf) >> Q) << HOLD_FRACTION) / (((RATE_ONE - share) >> Q) ? (RATE_ONE - share) >> Q : 1) : one;
        if (saying_says(&P->factor, h, at, h->told, n_sym)) simplex_tell(m, h->n_knowers << 1 << 1, h->told, n_sym);
    }
}

/* As she says, a unit has closed at her place and the next has begun with `said`: the unit she said stands as said, drawn or her
 * own, her count of it unmoved; the side of the one begun is dealt by its share as it is. */
static void passage_said(Holarchy *h, size_t unit, size_t said) {
    Kept *P = &h->kept;
    Simplex *m = &h->lv[0].m;
    passage_room(P, unit);
    P->said = true;
    P->drawn += P->side == 1 && P->class_of[unit] != NONE;
    passage_unit(h, unit, false, 0); /* her unit stands as said, her count of it unmoved */
    size_t p = said < m->port_of_len ? m->port_of[said] : NONE, f = p != NONE ? letter_share(m, m->flow[p]) : 0;
    P->pi = f ? f : 1;
    bool told = P->begins && said < P->begins_cap >> 1; /* as the letter was told: a unit begun with it standing, and fresh */
    size_t w = told ? P->begins[said << 1] : 0, fresh = told ? P->begins[(said << 1) + 1] : 0;
    size_t drive[1 + 1] = {w, fresh ? fresh : 1};
    P->side = w ? simplex_pick_of(m, drive, 1 + 1) + 1 : 1 + 1;
    P->dealt[P->side - 1]++;
}

/* ---- the class held, told to the letters as she says ---------------------------------------------------------------------- */

/* Class c is held as she says (NONE: none): its paying units laid on level 0's runs with their bags, weighed by their counts. */
static void hold_class(Holarchy *h, size_t c) {
    h->said_class = c;
    if (h->said_drawn_cap) memset(h->said_drawn, 0, h->said_drawn_cap * sizeof *h->said_drawn);
    saying_clear(&h->said, c == NONE ? 0 : hold_bag(&h->hold, c, NONE, 0));
    if (c == NONE) return;
    const Class *k = &h->hold.cls[c];
    for (size_t i = 0; i < k->n_tilt; i++)
        saying_lay(&h->said, h, k->tilt[k->by_sym[i]].sym, NONE, hold_bag(&h->hold, c, k->tilt[k->by_sym[i]].sym, 0));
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

Knower holarchy_voice(Holarchy *h) { return (Knower){h, voice_hears, voice_hears, voice_rests, voice_says, false, true, NULL, NULL, NULL}; }

static void knowers_tell(Holarchy *h, bool saying, bool placed) { /* placed: only those with a place each, at the medium's place */
    Simplex *m = &h->lv[0].m;
    if (!h->n_knowers || !m->n_ports) return;
    size_t n_sym = m->port_of_len;
    h->told = room_for(h->told, &h->told_cap, n_sym + 1, sizeof *h->told);
    for (size_t i = 0; i < h->n_knowers; i++) { /* first what stands beside the contexts: a share of its own, lent below what
                                                 * level 1 lends what it expects by, a junction a kind of state (on the cores) */
        size_t state = 0, np = 0;
        if (m->laid.card || (placed && !h->knower[i].enter) || !h->knower[i].beside || !h->knower[i].says(h->knower[i].self, h->told, n_sym, &state)) continue;
        h->beside = room_for(h->beside, &h->beside_cap, (m->n_ports << 1) + 1, sizeof *h->beside);
        size_t *port = h->beside, *mass = h->beside + m->n_ports;
        for (size_t p = 0; p < m->n_ports; p++) { /* the ports in order */
            size_t sym = m->port_sym[p];
            if (sym < n_sym && h->told[sym]) port[np] = p, mass[np++] = h->told[sym];
        }
        if (!np) continue;
        simplex_lend_share(m, SIMPLEX_TOLD - 1 - 1 - i - h->n_knowers * state, port, mass, np);
        if (saying && h->knower[i].hers && (!h->knower[i].holds || h->knower[i].holds(h->knower[i].self))) /* hers now: whole */
            simplex_hold_whole(m, SIMPLEX_TOLD - 1 - 1 - i - h->n_knowers * state);
    }
    for (size_t i = 0; i < h->n_knowers; i++) { /* then the tilts, each told the flow with those shares in it: a telling holds
                                                 * the flow as it stood, and one told before a share was lent would hold the
                                                 * wave without it. As she says, a state that is hers to fix is told whole */
        size_t state = 0;
        if ((placed && !h->knower[i].enter) || h->knower[i].beside || !h->knower[i].says(h->knower[i].self, h->told, n_sym, &state)) continue;
        (saying && h->knower[i].hers ? simplex_tell_whole : simplex_tell)(m, i + h->n_knowers * state, h->told, n_sym);
    }
}

static void knowers_enter(Holarchy *h, size_t k) { /* place k's state in every knower that has a place each */
    for (size_t i = 0; i < h->n_knowers; i++)
        if (h->knower[i].enter) h->knower[i].enter(h->knower[i].self, k);
}

/* Many places at once: each place's knowers (those with a place each) tell its wave, the places in order. */
static void knowers_tell_places(Holarchy *h, size_t n, const size_t *place) {
    Simplex *m = &h->lv[0].m;
    bool any = false;
    for (size_t i = 0; i < h->n_knowers; i++) any |= h->knower[i].enter != NULL;
    if (!any) return;
    for (size_t i = 0; i < n; i++) knowers_enter(h, place[i]), simplex_enter(m, place[i]), knowers_tell(h, false, true);
    knowers_enter(h, h->here), simplex_enter(m, h->here);
}

/* And each hears its place's symbol, the places in order: what they learn meets in that order. */
static void knowers_hear_places(Holarchy *h, size_t n, const size_t *place, const size_t *sym) {
    for (size_t i = 0; i < n; i++) {
        knowers_enter(h, place[i]);
        for (size_t j = 0; j < h->n_knowers; j++)
            if (h->knower[j].enter) h->knower[j].hear(h->knower[j].self, sym[i]);
    }
    knowers_enter(h, h->here);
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
    for (size_t i = from, n; i < to; i++) {
        const size_t *seq = heard_at(&m->h->hold, m->place[i], &n);
        lend_heard(m->h, &m->h->scratch[core], &m->h->places[m->place[i]], seq, n);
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

static void on_part(void *ctx, size_t core, size_t from, size_t to) {
    Moment *m = ctx;
    (void)core;
    for (size_t i = from; i < to; i++) lendings_on(&m->h->places[m->place[i]], m->sym[i]);
}

/* ---- kinds: a second path for level 1 -------------------------------------------------------------------------------------- */

static void pair_sift(size_t *pair, size_t at, size_t n) { /* (port, share) pairs in a heap by port */
    for (size_t kid; (kid = (at << 1) + 1) < n; at = kid) {
        if (kid + 1 < n && pair[(kid + 1) << 1] > pair[kid << 1]) kid++;
        if (pair[at << 1] >= pair[kid << 1]) return;
        size_t p = pair[at << 1], f = pair[(at << 1) + 1];
        pair[at << 1] = pair[kid << 1], pair[(at << 1) + 1] = pair[(kid << 1) + 1], pair[kid << 1] = p, pair[(kid << 1) + 1] = f;
    }
}

/* Level 1 has moved on by a unit at her place: the kinds hear it (or follow it, where she said it), are chosen again where the
 * units heard have doubled, and what their path and rings expect next is lent to level 1's wave. */
/* ---- wires between places in kinds (holarchy.h, Wires) ---------------------------------------------------------------- */

enum { WIRE = 1 + 1 + 1 + 1 + 1 }; /* a kept wire: its kind, j, i, hits and tries */

static bool wires_holds(Holarchy *h, size_t u, size_t letter) { /* whether unit u holds the letter */
    Wires *w = &h->wires;
    const Level *L = &h->lv[0];
    enum { WORDS = 1 + 1 + 1 + 1 + 1 };
    if (u >= w->holds_cap / WORDS) {
        size_t cap = room_past(u + 1);
        w->holds = resized(w->holds, cap * WORDS, sizeof *w->holds);
        memset(w->holds + w->holds_cap, 0, (cap * WORDS - w->holds_cap) * sizeof *w->holds), w->holds_cap = cap * WORDS;
    }
    size_t *b = w->holds + u * WORDS;
    if (!b[WORDS - 1] && u < L->n_units) {
        for (size_t x = L->unit_node[u]; x; x = L->runs.node[x].parent) {
            size_t c = L->runs.node[x].sym;
            if (c < (size_t)SPAN_PLACES << 1 << 1) b[c / SPAN_PLACES] |= (size_t)1 << (c % SPAN_PLACES);
        }
        b[WORDS - 1] = 1;
    }
    return letter < (size_t)SPAN_PLACES << 1 << 1 && b[letter / SPAN_PLACES] >> (letter % SPAN_PLACES) & 1;
}

static void rest_room(WireRest *w, size_t kinds, size_t places) { /* kinds: with the plain places */
    if (kinds > w->kinds_cap) {
        w->prev_n = resized(w->prev_n, kinds, sizeof *w->prev_n), w->cur_n = resized(w->cur_n, kinds, sizeof *w->cur_n);
        memset(w->prev_n + w->kinds_cap, 0, (kinds - w->kinds_cap) * sizeof *w->prev_n);
        memset(w->cur_n + w->kinds_cap, 0, (kinds - w->kinds_cap) * sizeof *w->cur_n);
        w->kinds_cap = kinds;
    }
    if ((places + 1) << 1 > w->stretch_cap) {
        w->stretch_cap = (places + 1) << 1;
        w->prev = resized(w->prev, w->stretch_cap, sizeof *w->prev), w->cur = resized(w->cur, w->stretch_cap, sizeof *w->cur);
    }
}

static void rest_clear(WireRest *w, size_t plain) { /* no stretch before and none begun */
    for (size_t q = 0; q < w->n_prev; q++) w->prev_n[w->prev[q << 1]] = 0;
    for (size_t q = 0; q < w->cur_held; q++) w->cur_n[w->cur[q << 1]] = 0;
    if (plain < w->kinds_cap) w->prev_n[plain] = w->cur_n[plain] = 0;
    w->n_prev = w->n_cur = w->cur_held = 0;
}

static void wires_clear(Wires *w, size_t plain) {
    for (size_t r = 0; r < w->n_rests; r++) rest_clear(&w->rests[r], plain);
}

/* One unit more at her place in a rest's stretch, and the stretch before where the rest closes it (passed over past the
 * places). */
static void rest_moved(Holarchy *h, WireRest *w, size_t u, size_t places) {
    size_t k = kinds_of(&h->kinds, u), plain = h->kinds.n;
    rest_room(w, plain + 1, places);
    if (w->n_cur < places + 1) w->cur[w->cur_held << 1] = k, w->cur[(w->cur_held << 1) + 1] = u, w->cur_n[k]++, w->cur_n[plain]++, w->cur_held++;
    w->n_cur++;
    if (!wires_holds(h, u, w->rest)) return;
    for (size_t q = 0; q < w->n_prev; q++) w->prev_n[w->prev[q << 1]] = 0;
    w->prev_n[plain] = w->n_prev = 0;
    if (w->n_cur <= places) {
        for (size_t q = 0; q < w->cur_held; q++) w->prev[q << 1] = w->cur[q << 1], w->prev[(q << 1) + 1] = w->cur[(q << 1) + 1], w->prev_n[w->cur[q << 1]]++;
        w->n_prev = w->prev_n[plain] = w->cur_held;
    }
    for (size_t q = 0; q < w->cur_held; q++) w->cur_n[w->cur[q << 1]] = 0;
    w->cur_n[plain] = w->n_cur = w->cur_held = 0;
}

static void wires_moved(Holarchy *h, size_t u, size_t places) {
    for (size_t r = 0; r < h->wires.n_rests; r++) rest_moved(h, &h->wires.rests[r], u, places);
}

static size_t prev_of(const WireRest *w, size_t k, size_t plain, size_t i) { /* the i-th unit of kind k (or plainly) before */
    if (k == plain) return i < w->n_prev ? w->prev[(i << 1) + 1] : NONE;
    for (size_t q = 0; q < w->n_prev; q++)
        if (w->prev[q << 1] == k && !i--) return w->prev[(q << 1) + 1];
    return NONE;
}

static void rest_free(WireRest *w) { free(w->kept), free(w->prev), free(w->cur), free(w->prev_n), free(w->cur_n), memset(w, 0, sizeof *w); }

/* The kinds chosen again: the wires counted over the units heard, every letter her units have held tried as a rest. */
static void wires_count(Holarchy *h) {
    Wires *w = &h->wires;
    const Kinds *K = &h->kinds;
    const size_t *seq = h->hold.seq;
    size_t n = h->hold.n_seq, places = 0, KN = K->n, plain = KN, held[1 + 1 + 1 + 1] = {0}, n_letters = 0;
    for (size_t x = n; x; x >>= 1) places++;
    size_t name = (KN > 1 ? hold_product(hold_lg(KN), 1 + 1 + 1, "a wire's name") : 0) + (n > 1 ? hold_lg(n) : 0);
    size_t *unit_n = nought(h->lv[0].n_units + 1, sizeof *unit_n), *kind_n = nought(KN, sizeof *kind_n);
    for (size_t q = 0; q < n; q++) {
        unit_n[seq[q] < h->lv[0].n_units ? seq[q] : h->lv[0].n_units]++, kind_n[kinds_of(K, seq[q])]++;
        (void)wires_holds(h, seq[q], 0);
        for (size_t c = 0; c < 1 + 1 + 1 + 1; c++) held[c] |= w->holds[seq[q] * (1 + 1 + 1 + 1 + 1) + c];
    }
    for (size_t c = 0; c < (size_t)SPAN_PLACES << 1 << 1; c++) n_letters += held[c / SPAN_PLACES] >> (c % SPAN_PLACES) & 1;
    size_t rest_name = n_letters > 1 ? hold_lg(n_letters) : 0, P = places + 1;
    size_t cells = hold_product(hold_product(KN + 1, P, "the wires"), P, "the wires") * (1 + 1 + 1);
    w->stats = room_for(w->stats, &w->stats_cap, cells, sizeof *w->stats);
    for (size_t r = 0; r < w->n_rests; r++) rest_free(&w->rests[r]);
    w->n_rests = 0, w->saving = 0;
    WireRest *v = &w->work;
    rest_room(v, KN + 1, places);
    for (size_t r = 0; r < (size_t)SPAN_PLACES << 1 << 1; r++) {
        if (!(held[r / SPAN_PLACES] >> (r % SPAN_PLACES) & 1)) continue;
        memset(w->stats, 0, cells * sizeof *w->stats);
        memset(v->prev_n, 0, v->kinds_cap * sizeof *v->prev_n), memset(v->cur_n, 0, v->kinds_cap * sizeof *v->cur_n);
        v->n_prev = v->n_cur = v->cur_held = 0, v->rest = r;
        for (size_t q = 0; q < n; q++) {
            size_t u = seq[q], k = kinds_of(K, u);
            if (v->n_cur < places)
                for (size_t pass = k + 1 != KN ? 0 : 1; pass < 1 + 1; pass++) { /* in its kind, then plainly */
                    size_t kk = pass ? plain : k, among = pass ? n : kind_n[k];
                    for (size_t i = 0, j = v->cur_n[kk]; i < v->prev_n[kk]; i++) {
                        size_t *st = w->stats + ((kk * P + i) * P + j) * (1 + 1 + 1);
                        st[0]++;
                        if (prev_of(v, kk, plain, i) == u) {
                            size_t a = hold_lg(among), b = hold_lg(unit_n[u < h->lv[0].n_units ? u : h->lv[0].n_units]);
                            st[1]++, st[1 + 1] += a > b ? a - b : 0;
                        }
                    }
                }
            rest_moved(h, v, u, places);
        }
        size_t total = 0;
        v->n_kept = 0;
        for (size_t k = 0; k <= KN; k++)
            for (size_t i = 0; i < P; i++)
                for (size_t j = 0; j < P; j++) {
                    const size_t *st = w->stats + ((k * P + i) * P + j) * (1 + 1 + 1);
                    size_t t = st[0], hit = st[1], miss = t - hit;
                    if (!hit) continue;
                    size_t cost = hold_product(hit, hold_lg(t) - hold_lg(hit), "a wire's cost") + (miss ? hold_product(miss, hold_lg(t) - hold_lg(miss), "a wire's cost") : 0);
                    if (st[1 + 1] <= cost || st[1 + 1] - cost <= name) continue;
                    total += st[1 + 1] - cost - name;
                    v->kept = room_for(v->kept, &v->kept_cap, (v->n_kept + 1) * WIRE, sizeof *v->kept);
                    size_t *e = v->kept + v->n_kept++ * WIRE;
                    e[0] = k, e[1] = j, e[1 + 1] = i, e[1 + 1 + 1] = hit, e[1 + 1 + 1 + 1] = t;
                }
        if (total <= rest_name) continue;
        for (size_t a = 1; a < v->n_kept; a++) /* by kind, then j, then i (counted by kind, then i, then j) */
            for (size_t b = a; b > 0; b--) {
                size_t *x = v->kept + (b - 1) * WIRE, *y = v->kept + b * WIRE;
                if (x[0] < y[0] || (x[0] == y[0] && (x[1] < y[1] || (x[1] == y[1] && x[1 + 1] <= y[1 + 1])))) break;
                for (size_t c = 0; c < WIRE; c++) { size_t z = x[c]; x[c] = y[c], y[c] = z; }
            }
        w->rests = room_for(w->rests, &w->rests_cap, w->n_rests + 1, sizeof *w->rests);
        WireRest *kept = &w->rests[w->n_rests++];
        *kept = (WireRest){.rest = r, .n_kept = v->n_kept};
        kept->kept = nought(v->n_kept * WIRE + 1, sizeof *kept->kept), memcpy(kept->kept, v->kept, v->n_kept * WIRE * sizeof *kept->kept);
        w->saving += total - rest_name;
    }
    for (size_t q = 0; q < n; q++) wires_moved(h, seq[q], places);
    free(unit_n), free(kind_n);
}

static size_t part_of(size_t a, size_t s, size_t scale) { /* a·s/scale, s up to a rate's one: a moved down to half a span and back */
    size_t down = hold_places(a) > SPAN_PLACES >> 1 ? hold_places(a) - (SPAN_PLACES >> 1) : 0;
    return hold_product(a >> down, s, "a part") / scale << down;
}

/* The kinds' expectation (n units u with shares f, room for more): the kept wires of every rest whose second place is the next of
 * their kind take their shares of the kind's flow for the units at their first places, its ring members the rest; then the plain
 * ones whose second place is the next of the stretch, their shares of the whole. Returns how many. */
static size_t wires_expect(Holarchy *h, size_t *u, size_t *f, size_t n) {
    Wires *w = &h->wires;
    const Kinds *K = &h->kinds;
    const Simplex *m = &K->path;
    size_t plain = K->n, n_met = 0, all = 0;
    if (!w->n_rests || !n) return n;
    for (size_t r = 0; r < w->n_rests; r++) { /* the wires met now, every rest's, in their order */
        const WireRest *s = &w->rests[r];
        if (s->kinds_cap <= plain) continue;
        for (size_t e = 0; e < s->n_kept; e++) {
            const size_t *x = s->kept + e * WIRE;
            if (x[1] != s->cur_n[x[0]] || x[1 + 1] >= s->prev_n[x[0]]) continue;
            w->met = room_for(w->met, &w->met_cap, (n_met + 1) << 1 << 1, sizeof *w->met);
            size_t *y = w->met + (n_met++ << 1 << 1);
            y[0] = x[0], y[1] = prev_of(s, x[0], plain, x[1 + 1]), y[1 + 1] = x[1 + 1 + 1], y[1 + 1 + 1] = x[1 + 1 + 1 + 1];
        }
    }
    for (size_t p = 0; p < m->n_ports; p++) all += m->flow[p];
    for (size_t pass = 0; pass < 1 + 1; pass++) /* the kinds' wires, a kind at a time; then the plain ones */
        for (size_t port = 0; port < (pass ? 1 : m->n_ports); port++) {
            size_t k = pass ? plain : m->port_sym[port], flow = pass ? all : m->flow[port], whole = 0, any = 0;
            for (size_t e = 0; e < n_met; e++)
                if (w->met[e << 1 << 1] == k) whole += hold_product(w->met[(e << 1 << 1) + 1 + 1], RATE_ONE, "a wire's share") / w->met[(e << 1 << 1) + 1 + 1 + 1], any++;
            if (!any || !flow) continue;
            size_t scale = whole > RATE_ONE ? whole : RATE_ONE;
            for (size_t q = 0; q < n; q++)
                if (pass || kinds_of(K, u[q]) == k) f[q] = part_of(f[q], scale - whole, scale);
            for (size_t e = 0; e < n_met; e++) {
                const size_t *y = w->met + (e << 1 << 1);
                if (y[0] != k) continue;
                size_t add = part_of(flow, hold_product(y[1 + 1], RATE_ONE, "a wire's share") / y[1 + 1 + 1], scale), q = 0;
                while (q < n && u[q] != y[1]) q++;
                if (q == n) u[n] = y[1], f[n++] = 0;
                f[q] += add;
            }
        }
    return n;
}

static void wires_free(Wires *w) {
    for (size_t r = 0; r < w->n_rests; r++) rest_free(&w->rests[r]);
    rest_free(&w->work), free(w->rests), free(w->holds), free(w->stats), free(w->met);
    memset(w, 0, sizeof *w);
}

static void kinded_on(Holarchy *h, size_t unit, bool heard) {
    Simplex *m = &h->lv[1].m;
    Kinds *k = &h->kinds;
    if (m->laid.card) return;
    size_t n_heard, places = 0;
    const size_t *seq = heard_at(&h->hold, h->here, &n_heard);
    for (size_t x = n_heard; x; x >>= 1) places++;
    if (heard) {
        kinds_hear(k, unit);
        if (n_heard > 1 && !(n_heard & (n_heard - 1))) {
            kinds_grow(k, seq, n_heard);
            if (h->wired) wires_count(h);
        } else if (h->wired) wires_moved(h, unit, places);
    } else {
        kinds_follow(k, unit);
        if (h->wired) wires_moved(h, unit, places);
    }
    const size_t *u0, *f0;
    size_t got = kinds_expect(k, &u0, &f0), n = 0, extra = 0;
    for (size_t r = 0; h->wired && r < h->wires.n_rests; r++) extra += h->wires.rests[r].n_kept;
    h->kind_lent = room_for(h->kind_lent, &h->kind_lent_cap, ((got + extra) << 1 << 1) + ((got + extra) << 1) + 1, sizeof *h->kind_lent);
    size_t *pair = h->kind_lent, *port = pair + ((got + extra) << 1), *mass = port + got + extra, *u = mass + got + extra, *f = u + got + extra;
    memcpy(u, u0, got * sizeof *u), memcpy(f, f0, got * sizeof *f);
    if (h->wired) got = wires_expect(h, u, f, got);
    for (size_t i = 0; i < got; i++)
        if (f[i] && u[i] < m->port_of_len && m->port_of[u[i]] != NONE) pair[n << 1] = m->port_of[u[i]], pair[(n << 1) + 1] = f[i], n++;
    for (size_t at = n >> 1; at-- > 0;) pair_sift(pair, at, n);
    for (size_t end = n; end-- > 1;) {
        size_t p = pair[0], s = pair[1];
        pair[0] = pair[end << 1], pair[1] = pair[(end << 1) + 1], pair[end << 1] = p, pair[(end << 1) + 1] = s;
        pair_sift(pair, 0, end);
    }
    for (size_t i = 0; i < n; i++) port[i] = pair[i << 1], mass[i] = pair[(i << 1) + 1];
    if (n) simplex_lend(m, SIMPLEX_TOLD - 1, port, mass, n);
}

static bool stopped(const Holarchy *h, size_t c) { /* whether a letter is one of the trial's stops (`stops`) */
    for (size_t s = 0; s < h->n_stops; s++)
        if (h->stops[s] == c) return true;
    return false;
}

/* A moment of level k: each place's (place[i] hearing sym[i]) level 0 lent what level 1 lends it, or its unit heard into the hold;
 * the level hears them at once; the places whose certainty halved close a unit, and those units are the next moment above. */
static void level_moment(Holarchy *h, size_t k, size_t n, const size_t *place, const size_t *sym) {
    Level *L = &h->lv[k];
    Crew *crew = h->hold.crew;
    Moment mo = {h, place, sym, L};
    bool asked = h->asking && n == 1 && place[0] == h->here; /* a question at her place: heeded, nothing counted */
    if (k == 1) {
        for (size_t i = 0; i < n; i++) hold_enter(&h->hold, place[i]), (asked ? hold_heed : hold_hear)(&h->hold, sym[i]);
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
            h->n_wrote = 0;
        }
        if (!h->passage) crew_run(crew, n, heard_part, &mo);
        else if (n == 1 && place[0] == h->here && !h->many) passage_again(h);
    }
    if (!k && h->n > 1 && !h->passage) { /* what each place lends, worked on every core and lent in the places' order */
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
    bool hers = !k && n == 1 && place[0] == h->here; /* her own place alone: the knowers tell its wave and hear its symbol */
    if (hers && h->passage && h->n > 1) passage_tell(h, false);
    if (hers) knowers_tell(h, false, false);
    else if (!k) knowers_tell_places(h, n, place);
    if (k && !asked)
        for (size_t span = L->stretched ? L->stretched << 1 << 1 : 1 << 1 << 1; span << 1 <= L->most + 1; span <<= 1 << 1)
            simplex_stretch(&L->m, span), L->stretched = span; /* above the bottom, stretches of 4, 16, 64, ... while a place has
                                                                * heard two */
    L->out = room_for(L->out, &L->out_cap, n, sizeof *L->out);
    L->cut = room_for(L->cut, &L->cut_cap, n << 1, sizeof *L->cut);
    if (asked) {
        size_t said = simplex_heed(&L->m, sym[0]);
        L->out[0] = (Heard){said, L->m.heard_flow, L->m.most_flow};
    } else
        simplex_moment(&L->m, n, place, sym, L->out);
    if (k == 1 && h->passage && n == 1 && place[0] == h->here && !h->many) passage_unit(h, sym[0], !asked, L->out[0].flow);
    if (!k && h->passage && hers) { /* the chance of the run so far under the letters' contexts: begun again where a unit closes */
        Run *r = &L->places[h->here];
        size_t f = letter_share(&L->m, L->out[0].flow);
        passage_room(&h->kept, 0);
        h->kept.pi = r->at && L->out[0].most >= r->held - (r->held >> 1) ? hold_product(h->kept.pi >> (SPAN_PLACES >> 1 >> 1), f >> (SPAN_PLACES >> 1 >> 1), "a run's chance") : f;
    }
    size_t nc = 0, *unit = L->cut + n;
    for (size_t i = 0; i < n; i++) {
        Run *r = &L->places[place[i]];
        bool stop = !k && r->at && (stopped(h, sym[i]) || stopped(h, L->runs.node[r->at].sym)); /* a stop closes it (`stops`) */
        if (!r->at || (L->out[i].most >= r->held - (r->held >> 1) && !stop)) continue; /* not below half of what the last wave held */
        if (!k && !asked) { /* the unit's run, and every run it passed through, heard once more */
            counted_room(h);
            h->ended[r->at]++, h->units++;
            for (size_t x = r->at; x; x = L->runs.node[x].parent) h->through[x]++;
        }
        size_t had = L->n_units;
        L->cut[nc] = place[i], unit[nc++] = unit_of(L, r->at), r->at = 0, L->cuts++;
        h->asked_names += asked && L->n_units > had;
        if (!k) lendings_on(&h->places[place[i]], NONE), ahead_on(h, place[i], NONE);
    }
    if (nc && k + 1 < h->n) level_moment(h, k + 1, nc, L->cut, unit);
    crew_run(crew, n, runs_part, &mo); /* the runs found on every core, the new ones made in the places' order */
    for (size_t i = 0; i < n; i++) {
        Run *r = &L->places[place[i]];
        r->at = L->cut[i] != NONE ? L->cut[i] : runs_child(&L->runs, r->at, sym[i], NONE), r->held = L->out[i].most;
        if (!asked && ++r->heard > L->most) L->most = r->heard;
    }
    if (!k) crew_run(crew, n, on_part, &mo);
    if (k == 1 && h->kinded && n == 1 && place[0] == h->here && !h->many) kinded_on(h, sym[0], !asked);
    if (k == 1 && h->expects && n == 1 && place[0] == h->here && !h->many) looked(h); /* what level 1 expects next is lent down */
    for (size_t i = 0; !k && i < n; i++) ahead_on(h, place[i], sym[i]);
    for (size_t i = 0; hers && i < h->n_knowers; i++)
        (!asked ? h->knower[i].hear : h->knower[i].heed ? h->knower[i].heed : h->knower[i].follow)(h->knower[i].self, sym[0]);
    if (!k && !hers) knowers_hear_places(h, n, place, sym);
}

/* The place she is at put with the others (or taken back), so that a moment of many places finds every place's state alike. */
static void park(Holarchy *h, bool away) {
    for (size_t k = 0; k < h->n; k++) {
        Level *L = &h->lv[k];
        if (away) L->places[h->here] = (Run){L->at, L->held, L->heard};
        else L->at = L->places[h->here].at, L->held = L->places[h->here].held, L->heard = L->places[h->here].heard;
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

void holarchy_moment(Holarchy *h, size_t n, const size_t *place, const size_t *sym) {
    h->writing = h->say_began = false, h->many = n > 1;
    if (!n) return;
    size_t was = moment_begun(h, place[n - 1]);
    level_moment(h, 0, n, place, sym);
    moment_ended(h, was);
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

void holarchy_ask(Holarchy *h, bool on) {
    if (on && !h->asking) h->asked_from = h->hold.n_seq;
    if (!on && h->asking && h->hold.n_seq > h->asked_from)
        h->hold.n_seq = h->asked_from, h->prompt_at = h->prompt_at < h->asked_from ? h->prompt_at : h->asked_from;
    h->asking = on;
}

void holarchy_reset(Holarchy *h) {
    for (size_t k = 0; k < h->n; k++) simplex_reset_wave(&h->lv[k].m), h->lv[k].at = 0, h->lv[k].held = 0;
    if (h->asking && h->hold.here == h->here && h->hold.n_seq > h->asked_from) h->hold.n_seq = h->asked_from; /* the last
                                                                                                              * question let go */
    h->prompt_at = h->hold.n_seq;
    for (size_t j = 0; j < h->n_lending; j++) lending_clear(&h->lending[j]);
    h->n_wrote = 0, passage_clear(h);
    h->say_began = false, hold_class(h, NONE);
    lending_clear(&h->ahead), simplex_reset_wave(&h->kinds.path);
    wires_clear(&h->wires, h->kinds.n);
    for (size_t i = 0; i < h->n_knowers; i++) h->knower[i].rest(h->knower[i].self);
}

void holarchy_close(Holarchy *h) {
    size_t was = moment_begun(h, h->here);
    for (size_t k = 0; k + 1 < h->n; k++) {
        Level *L = &h->lv[k];
        Run *r = &L->places[h->here];
        if (!r->at) continue;
        size_t u = unit_of(L, r->at);
        r->at = 0, r->held = 0, L->cuts++;
        if (!k) lendings_on(&h->places[h->here], NONE);
        level_moment(h, k + 1, 1, &h->here, &u);
    }
    moment_ended(h, was);
}

size_t holarchy_say(Holarchy *h) {
    Simplex *m = &h->lv[0].m;
    if (!m->n_ports) return NONE;
    size_t was = moment_begun(h, h->here), here = h->here;
    if (h->n > 1 && h->passage) passage_tell(h, true);
    else if (h->n > 1) { /* what level 1 lends her place, as when she hears */
        Scratch *sc = &h->scratch[0];
        sc->n_out = 0, lend_down(h, sc, &h->places[here], 0);
        for (size_t at = 0, *r; at < sc->n_out; at += (r[1 + 1] << 1) + 1 + 1 + 1)
            r = sc->out + at, simplex_lend(m, r[1], r + 1 + 1 + 1, r + 1 + 1 + 1 + r[1 + 1], r[1 + 1]);
    }
    if (h->voiced && !h->say_began && h->n > 1 && h->hold.n_cls > 1 && h->hold.span) { /* she begins to say: the class her
                                                                                          * prompt's units score best is held */
        const Hold *t = &h->hold;
        size_t from = h->prompt_at < t->n_seq ? h->prompt_at : t->n_seq > t->span ? t->n_seq - t->span : 0;
        h->say_began = true, h->said_units = 0;
        hold_class(h, hold_begin(t, t->seq + from, t->n_seq - from));
    }
    h->saying = true, knowers_tell(h, true, false), h->saying = false;
    size_t said = simplex_step(m, NONE), most = m->most_flow, sym = said;
    for (size_t i = 0; i < h->n_knowers; i++) h->knower[i].follow(h->knower[i].self, said);
    if (h->passage && h->n > 1) { /* the run's chance, the letter she said in it */
        size_t p = said < m->port_of_len ? m->port_of[said] : NONE, f = p != NONE ? letter_share(m, m->flow[p]) : 0;
        passage_room(&h->kept, 0);
        h->kept.pi = hold_product(h->kept.pi >> (SPAN_PLACES >> 1 >> 1), f >> (SPAN_PLACES >> 1 >> 1), "a run's chance");
    }
    for (size_t k = 0; k < h->n; k++) { /* each level's run moves on; where its certainty halved its unit closes and goes up */
        Level *L = &h->lv[k];
        Run *r = &L->places[here];
        size_t unit = NONE;
        if (r->at && (most < r->held - (r->held >> 1) || (!k && (stopped(h, sym) || stopped(h, L->runs.node[r->at].sym))))) {
            unit = unit_of(L, r->at), r->at = 0;
            if (!k) lendings_on(&h->places[here], NONE), ahead_on(h, here, NONE);
            if (!k && h->n > 1 && h->passage) passage_said(h, unit, said);
            else if (!k && h->n > 1) lend_said(h, &h->places[here], unit);
            if (!k && h->said_class != NONE) { /* the unit she said is drawn from the class's bag, and at a stretch's end the
                                                * next class is dealt */
                if (unit >= h->said_drawn_cap) {
                    size_t cap = room_past(unit + 1);
                    h->said_drawn = resized(h->said_drawn, cap, sizeof *h->said_drawn);
                    memset(h->said_drawn + h->said_drawn_cap, 0, (cap - h->said_drawn_cap) * sizeof *h->said_drawn), h->said_drawn_cap = cap;
                }
                h->said_drawn[unit]++;
                if (hold_pays(&h->hold, h->said_class, unit)) saying_lay(&h->said, h, unit, NONE, hold_bag(&h->hold, h->said_class, unit, h->said_drawn[unit]));
                if (++h->said_units == h->hold.span) h->said_units = 0, hold_class(h, hold_next(&h->hold, &h->lv[1].m, h->said_class));
            }
        }
        size_t next = runs_find(&L->runs, r->at, sym);
        r->at = next != NONE ? next : runs_child(&L->runs, r->at, sym, NONE), r->held = most;
        if (!k) lendings_on(&h->places[here], sym), ahead_on(h, here, sym);
        if (unit == NONE || k + 1 == h->n) break;
        Simplex *up = &h->lv[k + 1].m; /* the level above follows the unit, its certainty read before it does */
        most = up->n_ports ? simplex_most(up) : 0, sym = unit;
        (up->learns ? simplex_learn : simplex_follow)(up, unit);
        if (!k && h->kinded) kinded_on(h, unit, false);
        if (!k && h->expects) looked(h), ahead_on(h, here, said); /* the new unit's first symbol is said already */
    }
    moment_ended(h, was);
    return said;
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
