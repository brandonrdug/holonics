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
    saying_clear(&h->said, 0);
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
    free(h->beside), free(h->tilts), free(h->said_at), free(h->said_state);
    free(h->through), free(h->ended), free(h->said_drawn), free(h->v_ground), free(h->v_held), saying_free(&h->said);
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

Knower holarchy_voice(Holarchy *h) { return (Knower){h, voice_hears, voice_hears, voice_rests, voice_says, false, true, NULL, NULL, NULL, NULL, NULL, NULL, NULL}; }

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

typedef struct { Holarchy *h; const size_t *place; size_t n_sym, n_placed, n, ways; } Tellers;

/* The places a way apart, their knowers saying where each stands: the world's places lie in order, so a stretch of it that holds
 * all the saying (a school) is shared over every core and not left to one. */
static void tell_part(void *ctx, size_t core, size_t from, size_t to) {
    const Tellers *t = ctx;
    Holarchy *h = t->h;
    (void)core;
    for (size_t way = from; way < to; way++)
        for (size_t i = way; i < t->n; i += t->ways)
            for (size_t j = 0, q = 0; j < h->n_knowers; j++)
                if (h->knower[j].enter) {
                    size_t at = i * t->n_placed + q++;
                    h->said_at[at] = h->knower[j].says_at(h->knower[j].self, t->place[i], h->tilts + at * t->n_sym, t->n_sym, &h->said_state[at]);
                }
}

/* Many places at once: each place's knowers tell its wave in order, having said on every core at once where each can (says_at). */
static void knowers_tell_places(Holarchy *h, size_t n, const size_t *place) {
    Simplex *m = &h->lv[0].m;
    size_t placed = 0, at_once = 1;
    for (size_t i = 0; i < h->n_knowers; i++) placed += h->knower[i].enter != NULL, at_once &= !h->knower[i].enter || (h->knower[i].says_at && !h->knower[i].beside);
    for (size_t j = 0; j < h->n_knowers && placed && !m->n_ports; j++) /* nothing to tell yet: the moment begins all the same */
        if (h->knower[j].enter && h->knower[j].telling) h->knower[j].telling(h->knower[j].self, true), h->knower[j].telling(h->knower[j].self, false);
    if (!placed || !m->n_ports) return;
    if (!at_once) {
        for (size_t i = 0; i < n; i++) knowers_enter(h, place[i]), simplex_enter(m, place[i]), knowers_tell(h, false, true);
        knowers_enter(h, h->here), simplex_enter(m, h->here);
        return;
    }
    Tellers t = {h, place, m->port_of_len, placed, n, crew_size(h->hold.crew)};
    h->tilts = room_for(h->tilts, &h->tilts_cap, n * placed * t.n_sym + 1, sizeof *h->tilts);
    h->said_at = room_for(h->said_at, &h->said_cap, n * placed + 1, sizeof *h->said_at);
    h->said_state = resized(h->said_state, h->said_cap, sizeof *h->said_state);
    for (size_t j = 0; j < h->n_knowers; j++)
        if (h->knower[j].enter && h->knower[j].telling) h->knower[j].telling(h->knower[j].self, true);
    crew_run(h->hold.crew, t.ways, tell_part, &t);
    for (size_t j = 0; j < h->n_knowers; j++)
        if (h->knower[j].enter && h->knower[j].telling) h->knower[j].telling(h->knower[j].self, false);
    for (size_t i = 0; i < n; i++) {
        simplex_enter(m, place[i]);
        for (size_t j = 0, q = 0; j < h->n_knowers; j++)
            if (h->knower[j].enter && h->said_at[i * placed + q++])
                simplex_tell(m, j + h->n_knowers * h->said_state[i * placed + q - 1], h->tilts + (i * placed + q - 1) * t.n_sym, t.n_sym);
    }
    simplex_enter(m, h->here);
}

typedef struct { Holarchy *h; size_t n; const size_t *place, *sym; } Hearers;

static void hear_part(void *ctx, size_t core, size_t from, size_t to) { /* a run of places, each its own part of hearing */
    const Hearers *e = ctx;
    (void)core;
    for (size_t j = 0; j < e->h->n_knowers; j++)
        if (e->h->knower[j].enter) e->h->knower[j].hear_at(e->h->knower[j].self, e->n, e->place, e->sym, from, to);
}

/* And each hears its place's symbol in the places' order, their own parts heard apart on every core first where each can (hear_at). */
static void knowers_hear_places(void *ctx) { /* beside the medium's moment (level_moment) */
    Hearers *e = ctx;
    Holarchy *h = e->h;
    bool at_once = true, any = false;
    for (size_t j = 0; j < h->n_knowers; j++)
        if (h->knower[j].enter) any = true, at_once &= h->knower[j].hear_at && h->knower[j].hear_rest;
    for (size_t i = 0; i < e->n && any && at_once; i++) knowers_enter(h, e->place[i]); /* each place's state made, on this core */
    if (any && at_once) crew_run(h->hold.crew, e->n, hear_part, e);
    for (size_t i = 0; i < e->n && any; i++) {
        knowers_enter(h, e->place[i]);
        for (size_t j = 0; j < h->n_knowers; j++)
            if (h->knower[j].enter) (at_once ? h->knower[j].hear_rest : h->knower[j].hear)(h->knower[j].self, e->sym[i]);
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
        crew_run(crew, n, heard_part, &mo);
    }
    if (!k && h->n > 1) { /* what each place lends, worked on every core and lent in the places' order */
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
    if (hers) knowers_tell(h, false, false);
    else if (!k) knowers_tell_places(h, n, place);
    if (k && !asked)
        for (size_t span = L->stretched ? L->stretched << 1 << 1 : 1 << 1 << 1; span << 1 <= L->most + 1; span <<= 1 << 1)
            simplex_stretch(&L->m, span), L->stretched = span; /* above the bottom, stretches of 4, 16, 64, ... while a place has
                                                                * heard two */
    L->out = room_for(L->out, &L->out_cap, n, sizeof *L->out);
    L->cut = room_for(L->cut, &L->cut_cap, n << 1, sizeof *L->cut);
    Hearers e = {h, n, place, sym};
    Aside *beside = !k && !hers ? aside_begin(crew, knowers_hear_places, &e) : NULL; /* the knowers hear the places' symbols on
                                                                                      * the crew while the card works the moment */
    if (asked) {
        size_t said = simplex_heed(&L->m, sym[0]);
        L->out[0] = (Heard){said, L->m.heard_flow, L->m.most_flow};
    } else
        simplex_moment(&L->m, n, place, sym, L->out);
    aside_end(beside);
    size_t nc = 0, *unit = L->cut + n;
    for (size_t i = 0; i < n; i++) {
        Run *r = &L->places[place[i]];
        if (!r->at || L->out[i].most >= r->held - (r->held >> 1)) continue; /* not below half of what the last wave held */
        if (!k && !asked) { /* the unit's run, and every run it passed through, heard once more */
            counted_room(h);
            h->ended[r->at]++, h->units++;
            for (size_t x = r->at; x; x = L->runs.node[x].parent) h->through[x]++;
        }
        size_t had = L->n_units;
        L->cut[nc] = place[i], unit[nc++] = unit_of(L, r->at), r->at = 0, L->cuts++;
        h->asked_names += asked && L->n_units > had;
        if (!k) lendings_on(&h->places[place[i]], NONE);
    }
    if (nc && k + 1 < h->n) level_moment(h, k + 1, nc, L->cut, unit);
    crew_run(crew, n, runs_part, &mo); /* the runs found on every core, the new ones made in the places' order */
    for (size_t i = 0; i < n; i++) {
        Run *r = &L->places[place[i]];
        r->at = L->cut[i] != NONE ? L->cut[i] : runs_child(&L->runs, r->at, sym[i], NONE), r->held = L->out[i].most;
        if (!asked && ++r->heard > L->most) L->most = r->heard;
    }
    if (!k) crew_run(crew, n, on_part, &mo);
    for (size_t i = 0; hers && i < h->n_knowers; i++)
        (!asked ? h->knower[i].hear : h->knower[i].heed ? h->knower[i].heed : h->knower[i].follow)(h->knower[i].self, sym[0]);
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
    h->n_wrote = 0;
    h->say_began = false, hold_class(h, NONE);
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
    if (h->n > 1) { /* what level 1 lends her place, as when she hears */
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
    for (size_t k = 0; k < h->n; k++) { /* each level's run moves on; where its certainty halved its unit closes and goes up */
        Level *L = &h->lv[k];
        Run *r = &L->places[here];
        size_t unit = NONE;
        if (r->at && most < r->held - (r->held >> 1)) {
            unit = unit_of(L, r->at), r->at = 0;
            if (!k) lendings_on(&h->places[here], NONE);
            if (!k && h->n > 1) lend_said(h, &h->places[here], unit);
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
        if (!k) lendings_on(&h->places[here], sym);
        if (unit == NONE || k + 1 == h->n) break;
        Simplex *up = &h->lv[k + 1].m; /* the level above follows the unit, its certainty read before it does */
        most = up->n_ports ? simplex_most(up) : 0, sym = unit;
        (up->learns ? simplex_learn : simplex_follow)(up, unit);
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

/* ---- binding: registers and edges (holarchy.h) ----------------------------------------------------------------------------- */

static void row_put(Row *w, size_t x) { w->at = room_for(w->at, &w->cap, w->n + 1, sizeof *w->at), w->at[w->n++] = x; }

static size_t row_find(const Row *w, size_t x, size_t step) { /* where x lies or would lie among a row's every step-th word */
    size_t lo = 0, hi = w->n / step;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (w->at[mid * step] < x) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static void row_into(Row *w, size_t at, size_t step, const size_t *x) { /* step words laid in at the at-th place */
    w->at = room_for(w->at, &w->cap, w->n + step, sizeof *w->at);
    memmove(w->at + (at + 1) * step, w->at + at * step, (w->n - at * step) * sizeof *w->at), w->n += step;
    memcpy(w->at + at * step, x, step * sizeof *x);
}

static void rows_reach(Registers *r, size_t n_v) { /* a row for every vertex the medium holds */
    if (n_v <= r->n_rows) return;
    size_t cap = room_past(n_v), old = r->n_rows;
    r->live = resized(r->live, cap, sizeof *r->live);
    for (size_t v = old; v < cap; v++) r->live[v] = (Row){0};
    r->n_rows = cap;
}

static Reach *reach_at(Registers *r, size_t k) { /* place k's registers, made empty where it has none */
    if (k >= r->n_reach) {
        size_t cap = room_past(k + 1);
        r->reach = resized(r->reach, cap, sizeof *r->reach);
        for (size_t q = r->n_reach; q < cap; q++) r->reach[q] = (Reach){.seg_start = NONE, .told = NONE};
        r->n_reach = cap;
    }
    return &r->reach[k];
}

static size_t latest_of(const Reach *g, size_t p) { return p < g->latest.n ? g->latest.at[p] : NONE; }
static size_t first_of(const Reach *g, size_t p) { return p < g->first.n ? g->first.at[p] : NONE; }

static void latest_set(Reach *g, size_t p, size_t k, size_t letter) { /* port p's register in reach, and its first letter */
    while (g->latest.n <= p) row_put(&g->latest, NONE), row_put(&g->first, NONE);
    g->latest.at[p] = k, g->first.at[p] = letter;
}

static size_t *reg_of(const Reach *g, size_t k) { return g->reg.at + k * (1 + 1 + 1); } /* start, born after, end */

enum { EDGE = 1 + 1 + 1 + 1 }; /* an edge's words: its port, hits, breaks, and whether kept */

static void registers_weigh(Registers *r, size_t b, size_t v, bool hit) { /* an edge hit or broken, and kept or not */
    const Simplex *m = &r->h->lv[0].m;
    Row *w = &r->live[v];
    size_t at = row_find(w, b, EDGE);
    if (at * EDGE == w->n || w->at[at * EDGE] != b) row_into(w, at, EDGE, (size_t[]){b, 0, 0, 0});
    size_t *e = w->at + at * EDGE + 1;
    e[!hit]++;
    e[1 + 1] = e[0] > e[1] && (e[0] - e[1]) * hold_places(m->n_ports) > hold_places(m->n_v) << 1;
    if (e[1] > e[0]) /* broken more than hit: let go, to come back fresh at its next hit */
        memmove(e - 1, e - 1 + EDGE, (w->n - (at + 1) * EDGE) * sizeof *e), w->n -= EDGE;
}

static bool has_edge(const Registers *r, size_t b, size_t v) {
    size_t at = row_find(&r->live[v], b, EDGE);
    return at * EDGE < r->live[v].n && r->live[v].at[at * EDGE] == b;
}

/* The letters no register can be read by again let go, at a place that tells nothing: those of the registers in reach, in reach
 * at the last choice, and open are kept, in order, and every name of one renumbered. */
static void compacted(Reach *g) {
    size_t K = g->reg.n / (1 + 1 + 1), *was = nought(K + 1, sizeof *was), n = 0;
    Row hist = {0}, reg = {0};
    for (size_t p = 0; p < g->latest.n; p++) was[g->latest.at[p] != NONE ? g->latest.at[p] : K] = 1;
    for (size_t i = 0; i < g->seg_reach.n; i += 1 + 1) was[g->seg_reach.at[i + 1]] = 1;
    if (K) was[K - 1] = 1;
    for (size_t k = 0; k < K; k++) {
        if (!was[k]) continue;
        const size_t *e = g->reg.at + k * (1 + 1 + 1), end = e[1 + 1] != NONE ? e[1 + 1] : g->hist.n, start = hist.n;
        for (size_t i = e[0]; i < end; i++) row_put(&hist, g->hist.at[i]);
        row_put(&reg, start), row_put(&reg, e[1]), row_put(&reg, e[1 + 1] != NONE ? hist.n : NONE), was[k] = ++n;
    }
    if (K && g->seg_start != NONE) g->seg_start = reg.at[reg.n - 1 - 1 - 1];
    for (size_t p = 0; p < g->latest.n; p++) g->latest.at[p] = g->latest.at[p] != NONE ? was[g->latest.at[p]] - 1 : NONE;
    for (size_t i = 0; i < g->seg_reach.n; i += 1 + 1) g->seg_reach.at[i + 1] = was[g->seg_reach.at[i + 1]] - 1;
    free(g->hist.at), free(g->reg.at), free(was), g->hist = hist, g->reg = reg, g->kept = hist.n;
}

static void moved_on(Registers *r, Reach *g, size_t sym) { /* the place's letters run on: its port's register out of reach */
    const Simplex *m = &r->h->lv[0].m;
    row_put(&g->hist, sym);
    if (sym < m->port_of_len && m->port_of[sym] != NONE) latest_set(g, m->port_of[sym], NONE, NONE);
    size_t i = g->told == NONE ? 0 : reg_of(g, g->told)[0] + g->at;
    if (g->told != NONE && !(i + 1 < g->hist.n && g->hist.at[i] == sym)) g->told = NONE, g->at = 0;
    else if (g->told != NONE) g->at++;
}

static void context_now(Row *ctx, const Simplex *m, size_t k) { /* the place's context as the medium holds it */
    size_t n;
    const size_t *a = simplex_active_at(m, k, &n);
    ctx->n = 0;
    for (size_t i = 0; i < n; i++) row_put(ctx, a[i]);
}

/* Place g hears sym with `flow` of her wave, its own part: where the flow is under half, the letters since its last choice read
 * against each register in reach then (whether begun again, into shut, with that choice's context into shut_ctx) and a choice
 * begun; its letters run on. What each register in reach was before it, where it changes, is kept for its edges' weighing. */
static void reached(Registers *r, Reach *g, const Row *ctx, size_t sym, size_t flow, bool learn, bool lean) {
    const Simplex *m = &r->h->lv[0].m;
    g->own = sym < m->port_of_len ? m->port_of[sym] : NONE, g->own_was = first_of(g, g->own), g->born = NONE, g->shut.n = 0;
    if ((flow << 1) < m->wave && ctx->n && g->hist.n) { /* a choice, after a symbol */
        size_t k = g->reg.n / (1 + 1 + 1), born = m->port_of[g->hist.at[g->hist.n - 1]], len = g->hist.n - g->seg_start;
        g->born = born, g->born_was = first_of(g, born);
        for (size_t i = 0; learn && g->seg_start != NONE && len && i < g->seg_reach.n; i += 1 + 1) { /* each register in reach then */
            const size_t *seg = g->hist.at + g->seg_start, *e = reg_of(g, g->seg_reach.at[i + 1]), n = e[1 + 1] - e[0] < len ? e[1 + 1] - e[0] : len;
            if (g->hist.at[e[0]] == seg[0]) row_put(&g->shut, g->seg_reach.at[i]), row_put(&g->shut, !memcmp(g->hist.at + e[0], seg, (n - 1) * sizeof *seg));
        }
        Row was = g->shut_ctx;
        g->shut_ctx = g->seg_ctx, g->seg_ctx = was; /* the last choice's context, to weigh by; this one's in its room */
        g->seg_start = g->hist.n, g->seg_ctx.n = g->seg_reach.n = 0;
        for (size_t p = 0; p < g->latest.n; p++) /* the registers in reach, a port's each */
            if (g->latest.at[p] != NONE) row_put(&g->seg_reach, p), row_put(&g->seg_reach, g->latest.at[p]);
        if (k) reg_of(g, k - 1)[1 + 1] = g->hist.n;
        row_put(&g->reg, g->hist.n), row_put(&g->reg, born), row_put(&g->reg, NONE), latest_set(g, born, k, sym);
        for (size_t i = 0; i < ctx->n; i++) row_put(&g->seg_ctx, ctx->at[i]);
    }
    moved_on(r, g, sym);
    if (lean && g->reg.n && g->told == NONE && g->hist.n > g->kept << 1) compacted(g); /* the open register holds the last letter */
}

static size_t first_was(const Reach *g, size_t p) { /* the first letter of the register in reach at port p before the last symbol */
    return p == g->born ? g->born_was : p == g->own ? g->own_was : first_of(g, p);
}

/* What place g's last symbol weighs at vertex v: at its context, each edge whose port bore a register in reach that begins
 * otherwise, broken; at the last choice's context (shut), each register its choice read, hit where it was begun again and else
 * broken where the edge is. An edge touches its vertex's row alone, so vertices are weighed apart. */
static void weighed(Registers *r, const Reach *g, size_t v, size_t sym, bool shut) {
    Row *w = &r->live[v];
    for (size_t i = 0, f, n; !shut && i < w->n; i += n == w->n ? EDGE : 0) /* an edge let go: the next stands in its place */
        if (n = w->n, (f = first_was(g, w->at[i])) != NONE && f != sym) registers_weigh(r, w->at[i], v, false);
    for (size_t i = 0; shut && i < g->shut.n; i += 1 + 1)
        if (g->shut.at[i + 1] || has_edge(r, g->shut.at[i], v)) registers_weigh(r, g->shut.at[i], v, g->shut.at[i + 1]);
}

static void weighs_of(Registers *r, const Reach *g, const Row *ctx, size_t j, size_t core) { /* by class, the core's */
    Row *at = r->weighs + core * r->classes;
    for (size_t c = 0; c < ctx->n; c++) row_put(&at[ctx->at[c] % r->classes], j), row_put(&at[ctx->at[c] % r->classes], ctx->at[c]), row_put(&at[ctx->at[c] % r->classes], false);
    for (size_t c = 0; c < g->shut_ctx.n && g->shut.n; c++)
        row_put(&at[g->shut_ctx.at[c] % r->classes], j), row_put(&at[g->shut_ctx.at[c] % r->classes], g->shut_ctx.at[c]), row_put(&at[g->shut_ctx.at[c] % r->classes], true);
}

static bool others(const Registers *r, size_t sym) { return sym - r->others < r->n_others; } /* not hers to bind */

enum { READY = 1 + 1 + 1 }; /* a place, its symbol and the flow it heard */

static void settle_part(void *ctx, size_t core, size_t from, size_t to) { /* a run of a moment's places, each its own part */
    Registers *r = ctx;
    const size_t *e = r->settling->at, q = r->settling_at & 1;
    (void)core;
    for (size_t j = from; j < to; j++) /* every place but hers lets go what it cannot read again: it tells nothing */
        if (!others(r, e[j * READY + 1])) {
            Reach *g = &r->reach[e[j * READY]];
            reached(r, g, &g->told_at[q], e[j * READY + 1], e[j * READY + 1 + 1], true, e[j * READY] != r->h->here);
            weighs_of(r, g, &g->told_at[q], j, core);
        }
}

static void weigh_part(void *ctx, size_t core, size_t from, size_t to) { /* classes of vertices, each through every place in order */
    Registers *r = ctx;
    const size_t *e = r->settling->at;
    (void)core;
    for (size_t class = from; class < to; class++)
        for (size_t c = 0; c < r->classes; c++) { /* core by core: each core's places in order, the cores' runs in order */
            Row *w = &r->weighs[c * r->classes + class];
            for (size_t i = 0; i < w->n; i += 1 + 1 + 1) weighed(r, &r->reach[e[w->at[i] * READY]], w->at[i + 1], e[w->at[i] * READY + 1], w->at[i + 1 + 1]);
            w->n = 0;
        }
}

static void settle(Registers *r, Row *list, size_t at) { /* a moment's places: their own parts, then their edges */
    if (!list->n) return;
    rows_reach(r, r->h->lv[0].m.n_v);
    for (size_t j = 0; j < list->n; j += READY) (void)reach_at(r, list->at[j]);
    r->classes = crew_size(r->h->hold.crew), r->settling = list, r->settling_at = at;
    if (r->classes * r->classes > r->n_weighs) r->weighs = nought_for(r->weighs, &r->n_weighs, r->classes * r->classes, sizeof *r->weighs);
    crew_run(r->h->hold.crew, list->n / READY, settle_part, r), crew_run(r->h->hold.crew, r->classes, weigh_part, r);
    list->n = 0;
}

static void readied(Registers *r) { /* the moment just heard given the flows it heard, while they stand */
    for (size_t i = 0, j = 0; i < r->waiting.n; i += 1 + 1, j++)
        row_put(&r->ready, r->waiting.at[i]), row_put(&r->ready, r->waiting.at[i + 1]), row_put(&r->ready, r->h->lv[0].out[j].flow);
    r->ready_at = r->moment, r->waiting.n = 0;
}

static void settled(Registers *r) { /* every moment heard read, before she is at one place */
    settle(r, &r->ready, r->ready_at);
    if (r->waiting.n) readied(r), settle(r, &r->ready, r->ready_at);
}

static void registers_follow(void *self, size_t sym) {
    Registers *r = self;
    settled(r);
    Reach *g = reach_at(r, r->here);
    if (!others(r, sym)) g->apart = false, moved_on(r, g, sym), context_now(&g->ctx, &r->h->lv[0].m, r->here);
    else g->apart = true, g->told = NONE; /* a raster: what was told ends */
}

static void registers_heard(Registers *r, size_t sym, bool learn) {
    Reach *g = reach_at(r, r->here);
    settled(r);
    if ((g->apart = others(r, sym))) {
        g->told = NONE;
        return;
    }
    rows_reach(r, r->h->lv[0].m.n_v), reached(r, g, &g->ctx, sym, r->h->lv[0].m.heard_flow, learn, false);
    for (size_t c = 0; learn && c < g->ctx.n; c++) weighed(r, g, g->ctx.at[c], sym, false);
    for (size_t c = 0; learn && c < g->shut_ctx.n && g->shut.n; c++) weighed(r, g, g->shut_ctx.at[c], sym, true);
    context_now(&g->ctx, &r->h->lv[0].m, r->here);
}

static void registers_hear(void *self, size_t sym) { registers_heard(self, sym, true); }
static void registers_heed(void *self, size_t sym) { registers_heard(self, sym, false); }
static void registers_enter(void *self, size_t k) { ((Registers *)self)->here = k, (void)reach_at(self, k); }
static void registers_hear_at(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to) {
    (void)self, (void)n, (void)place, (void)sym, (void)from, (void)to; /* nothing apart: a place's flow comes after the moment */
}

static void registers_hear_rest(void *self, size_t sym) { /* beside the card's moment: the moment before read first */
    Registers *r = self;
    settle(r, &r->ready, r->ready_at), row_put(&r->waiting, r->here), row_put(&r->waiting, sym);
}

static void registers_rest(void *self) {
    Registers *r = self;
    settled(r);
    Reach *g = reach_at(r, r->here);
    g->ctx.n = g->reg.n = g->hist.n = g->seg_ctx.n = g->seg_reach.n = g->latest.n = g->first.n = g->kept = 0, g->seg_start = g->told = NONE, g->at = 0;
}

static bool says_of(const Registers *r, Reach *g, size_t *tilt, size_t n_sym, size_t *state) {
    size_t best[1 + 1 + 1] = {0}, found = NONE;
    for (size_t i = 0; g->told == NONE && i < g->ctx.n; i++) { /* the most hits, then the deepest (a context lies shallow to deep),
                                                                * then the lesser port */
        size_t v = g->ctx.at[i];
        for (size_t j = 0; v < r->n_rows && j < r->live[v].n; j += EDGE) {
            size_t b = r->live[v].at[j], hits = r->live[v].at[j + 1];
            if (!r->live[v].at[j + 1 + 1 + 1] || latest_of(g, b) == NONE) continue;
            size_t key[] = {hits, i, ~b}, q = 0;
            while (q + 1 < sizeof key / sizeof *key && key[q] == best[q]) q++;
            if (found == NONE || key[q] > best[q]) memcpy(best, key, sizeof best), found = latest_of(g, b);
        }
    }
    if (found != NONE) g->told = found, g->at = 0, g->told_hits = best[0];
    if (g->told == NONE) return false;
    size_t said = g->hist.at[reg_of(g, g->told)[0] + g->at];
    for (size_t x = 0; x < n_sym; x++) tilt[x] = x == said ? (size_t)1 << HOLD_FRACTION << HOLD_FRACTION : 0;
    *state = g->at ? 0 : hold_places(g->told_hits);
    return true;
}

static bool registers_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    Registers *r = self;
    settled(r);
    Reach *g = reach_at(r, r->here);
    return !g->apart && says_of(r, g, tilt, n_sym, state);
}

static void registers_telling(void *self, bool many) { /* before many places tell: the moment before given its flows, every place's
                                                          * room made */
    Registers *r = self;
    if (!many) return;
    settle(r, &r->ready, r->ready_at); /* where no moment came between to read it beside */
    if (r->waiting.n) readied(r);
    r->moment++, (void)reach_at(r, r->h->lv[0].m.n_waves > r->h->lv[0].m.laid.places ? r->h->lv[0].m.n_waves : r->h->lv[0].m.laid.places);
}

/* Where many places hear at once she tells nothing: no told junction's tube learns on the card, and a saying held there as if
 * trusted costs her hearing. Each place's context is read as it is told, for the letter it hears next to be weighed by. */
static bool registers_says_at(void *self, size_t k, size_t *tilt, size_t n_sym, size_t *state) {
    Registers *r = self;
    if (k < r->n_reach) context_now(&r->reach[k].told_at[r->moment & 1], &r->h->lv[0].m, k);
    return (void)tilt, (void)n_sym, (void)state, false;
}

void holarchy_registers_init(Registers *r, Holarchy *h) { *r = (Registers){.h = h}, h->lv[0].m.contexts = true; }

void holarchy_registers_free(Registers *r) {
    for (size_t v = 0; v < r->n_rows; v++) free(r->live[v].at);
    for (size_t k = 0; k < r->n_reach; k++) {
        Reach *g = &r->reach[k];
        Row *rows[] = {&g->reg, &g->hist, &g->ctx, &g->seg_ctx, &g->seg_reach, &g->latest, &g->first, &g->shut, &g->shut_ctx, &g->told_at[0], &g->told_at[1]};
        for (size_t i = 0; i < sizeof rows / sizeof *rows; i++) free(rows[i]->at);
    }
    for (size_t i = 0; i < r->n_weighs; i++) free(r->weighs[i].at);
    free(r->live), free(r->reach), free(r->waiting.at), free(r->ready.at), free(r->weighs);
}

Knower holarchy_registers(Registers *r) {
    return (Knower){r, registers_hear, registers_follow, registers_rest, registers_says, false, false, registers_heed, registers_enter, NULL,
                    registers_telling, registers_says_at, registers_hear_at, registers_hear_rest};
}
