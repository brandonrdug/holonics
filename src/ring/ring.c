/* ring.c: state that turns, and a class held across a whole turn (ring.h). */
#include "ring/ring.h"
#include "holarchy/exposure.h"

#include <sched.h>
#include <stdbit.h>
#include <stdlib.h>
#include <string.h>

enum { HALF = SPAN_PLACES >> 1 };

/* ---- what a table costs --------------------------------------------------------------------------------------------------- */

static size_t lg_factorial(Factorials *f, size_t n) { /* lg n!, the sum of hold_lg(i) for i to n */
    while (f->n <= n) {
        size_t k = f->n;
        f->at = room_for(f->at, &f->cap, k + 1, sizeof *f->at);
        f->at[k] = k > 1 ? hold_sum(f->at[k - 1], hold_lg(k), "lg n!") : 0;
        f->n++;
    }
    return f->at[n];
}

/* The places a cell's symbols take said one by one, each by the counts before it and one more for every kind. */
static size_t said(Factorials *f, const size_t *count, size_t kinds) {
    size_t total = 0, parts = lg_factorial(f, kinds - 1);
    for (size_t x = 0; x < kinds; x++) total += count[x], parts = hold_sum(parts, lg_factorial(f, count[x]), "a cell's places");
    size_t whole = lg_factorial(f, total + kinds - 1);
    return whole > parts ? whole - parts : 0;
}

/* ---- the rings ------------------------------------------------------------------------------------------------------------ */

size_t rings_places(const Rings *r) {
    size_t p = 1;
    for (size_t i = 0; i < r->n_ring; i++) p = hold_product(p, r->ring[i].period, "a whole turn");
    return p;
}

size_t rings_place(const Rings *r) {
    size_t p = 0, radix = 1;
    for (size_t i = 0; i < r->n_ring; i++) p += r->ring[i].at * radix, radix *= r->ring[i].period;
    return p;
}

static size_t upper_places(const Rings *r) {
    size_t p = 1;
    for (size_t i = 0; i < r->n_above; i++) p = hold_product(p, r->above[i].period, "the places above");
    return p;
}

static size_t upper_place(const Rings *r) {
    size_t p = 0, radix = 1;
    for (size_t i = 0; i < r->n_above; i++) p += r->above[i].at * radix, radix *= r->above[i].period;
    return p;
}

static size_t digits_of(const Rings *r) { return r->centred && r->n_ring ? 1 + 1 + 1 + 1 : r->n_ring + 1; } /* a context's symbols */

static size_t context(const Rings *r) { /* what each ring holds under its head, and the symbol before, in the radix of the kinds */
    size_t k = 0, radix = 1, K = r->kinds;
    if (r->centred && r->n_ring) { /* the four neighbours already heard: left, above, above-left, above-right */
        const Ring *g = &r->ring[0];
        return r->last + K * (g->line[g->at] + K * ((g->at ? r->upleft : 0) + K * (g->at + 1 < g->period ? g->line[g->at + 1] : 0)));
    }
    for (size_t i = 0; i < r->n_ring; i++) k += r->ring[i].line[r->ring[i].at] * radix, radix *= r->kinds;
    return k + r->last * radix;
}

/* Zones about a centre (zoned). Along ring i of period P a place a and centre c lie a + P - c apart, from 1 to 2P - 1, read in
 * steps of 2^s, s the binary places of P / 8, rounded to the nearest step: the zone's index along the ring. */
static size_t zone_step(size_t period) { return hold_places(period >> 1 >> 1 >> 1); }
static size_t zones_along(size_t period) { size_t s = zone_step(period); return (((period << 1) - 1 + ((size_t)1 << s >> 1)) >> s) + 1; }

static size_t zones_at(size_t period, size_t s) { return (((period << 1) - 1 + ((size_t)1 << s >> 1)) >> s) + 1; }

static size_t zone_at(const Rings *r, size_t p, const size_t *centre, bool fine) { /* fine: a pixel's step; else zone_step's */
    size_t z = 0, radix = 1;
    for (size_t i = 0; i < r->n_ring; i++) {
        size_t P = r->ring[i].period, s = fine ? 0 : zone_step(P), a = p % P;
        z += ((a + P - centre[i] + ((size_t)1 << s >> 1)) >> s) * radix, radix *= zones_at(P, s), p /= P;
    }
    return z;
}

static size_t zone_of(const Rings *r, size_t p, const size_t *centre) { return zone_at(r, p, centre, r->centred); }

static void middle(const Rings *r, size_t *centre) { /* the rings' middle */
    for (size_t i = 0; i < r->n_ring; i++) centre[i] = r->ring[i].period >> 1;
}

static void centre_of(const Rings *r, const Met *turn, size_t n, size_t *centre) { /* the turn's places weighed by their kinds */
    size_t total = 0;
    for (size_t i = 0; i < r->n_ring; i++) centre[i] = 0;
    for (size_t t = 0; t < n; t++) total += turn[t].kind;
    if (!total) return middle(r, centre);
    for (size_t i = 0, radix = 1; i < r->n_ring; radix *= r->ring[i++].period) {
        size_t sum = 0;
        for (size_t t = 0; t < n; t++) sum = hold_sum(sum, hold_product(turn[t].place / radix % r->ring[i].period, turn[t].kind, "a centre"), "a centre");
        centre[i] = sum / total;
    }
}

static void zoned_turn(const Rings *r, Met *turn, size_t n) { /* a whole turn's places become zones about its centre */
    size_t centre[r->n_ring + 1];
    centre_of(r, turn, n, centre);
    for (size_t t = 0; t < n; t++) turn[t].coarse = r->centred ? zone_at(r, turn[t].place, centre, false) : 0, turn[t].place = zone_of(r, turn[t].place, centre);
}

static size_t cell_coarse(const Rings *r, size_t p) { /* and its coarse zone about the middle, centred */
    if (!r->centred) return 0;
    size_t centre[r->n_ring + 1];
    middle(r, centre);
    return zone_at(r, p, centre, false);
}

static size_t cell_place(const Rings *r, size_t p) { /* a place inside a turn as the cells hold it: about the middle where zoned */
    if (!r->zoned) return p;
    size_t centre[r->n_ring + 1];
    middle(r, centre);
    return zone_of(r, p, centre);
}

static bool above(size_t a, size_t a_moves, size_t b, size_t b_moves) { /* whether weight a is more than weight b */
    return a_moves < b_moves || (a_moves == b_moves && a > b);
}

static void heard_turn(const Rings *r, Met *turn, size_t n) { /* a whole turn's places become zones about the middle: as heard */
    for (size_t t = 0; t < n; t++) turn[t].coarse = cell_coarse(r, turn[t].place), turn[t].place = cell_place(r, turn[t].place);
}

/* The weights after a turn (fin) of each figure at the better of the two frames, moved (fin) or as heard (as); the unfounded one's
 * (the last) as heard: a figure is founded as its first turn was heard. Which, in framed (moved: 1). */
static void better_frame(const size_t *as, size_t *fin, size_t *framed, size_t lanes) {
    for (size_t f = 0; f < lanes; f++) {
        framed[f] = f + 1 < lanes && above(fin[f << 1], fin[(f << 1) + 1], as[f << 1], as[(f << 1) + 1]);
        if (!framed[f]) fin[f << 1] = as[f << 1], fin[(f << 1) + 1] = as[(f << 1) + 1];
    }
}

static size_t turn(Rings *r, size_t sym) { /* the rings turn on a symbol; how many carried */
    size_t carried = 0;
    if (r->n_ring) r->upleft = r->ring[0].line[r->ring[0].at]; /* above-left of the place after it */
    for (size_t i = 0; i < r->n_ring; i++) {
        Ring *g = &r->ring[i];
        g->line[g->at] = sym;
        if (++g->at < g->period) break;
        g->at = 0, carried++;
    }
    r->last = sym;
    return carried;
}

static size_t turn_above(Rings *r) { /* a whole turn closed: the rings above turn on it; how many carried */
    size_t carried = 0;
    for (size_t i = 0; i < r->n_above; i++) {
        Ring *g = &r->above[i];
        if (++g->at < g->period) break;
        g->at = 0, carried++;
    }
    return carried;
}

/* What each figure is given before a turn: its share of the turns held at this place of the rings above, and below that its
 * share of all turns, a figure not yet founded counted as one turn. A share is above nought and below one. */
static size_t named_of(const Named *m, size_t sym) { /* how often it holds the symbol */
    for (size_t i = 0; i < m->len; i++)
        if (m->sym[i] == sym) return m->n[i];
    return 0;
}

static void named_more(Named *m, size_t sym) { /* once more */
    size_t i = 0;
    while (i < m->len && m->sym[i] != sym) i++;
    if (i == m->len) {
        m->sym = room_for(m->sym, &m->cap, m->len + 1, sizeof *m->sym), m->n = resized(m->n, m->cap, sizeof *m->n);
        m->sym[m->len] = sym, m->n[m->len++] = 0;
    }
    m->n[i]++;
}

static size_t figure_pop_mask(const Rings *r, size_t other) {
    if (other == NONE) return 0;
    size_t mask = 0, occ = 0, g_figs[SPAN_PLACES] = {0};
    for (size_t c = 0; c < r->n_figure; c++) {
        size_t gm = r->figure[c].grade_mask;
        for (size_t g = 0; g < SPAN_PLACES && (gm >> g); g++)
            if ((gm >> g) & 1) g_figs[g]++;
        if (named_of(&r->figure[c].before, other)) mask |= gm;
    }
    /* Density-witnessed topological connected component on occupied sensory grades
     * (g_figs[g]^2 >= n_figure, matching Hearing.population_of): sparse silence turns at
     * intermediate levels cannot bridge disjoint modalities, while contiguous greyscale
     * variations stay unified (MultiModalDiffusion.lean). */
    for (size_t g = 0; g < SPAN_PLACES; g++)
        if (g_figs[g] && (unsigned __int128)g_figs[g] * g_figs[g] >= (unsigned __int128)r->n_figure)
            occ |= (size_t)1 << g;
    size_t prev = 0;
    while (mask != prev) {
        prev = mask;
        mask |= ((mask << 1) | (mask >> 1)) & occ;
    }
    return mask;
}

static void dealt(const Rings *r, size_t u, size_t other, size_t *w) { /* each figure's weight and moves, the unfounded one's last */
    size_t total = 0, n = 0, seen = 0, one = (size_t)1 << HOLD_FRACTION, after = 0, after_seen = 0, F = r->n_figure;
    for (size_t c = 0; c < F; c++) total += r->figure[c].held, n += r->figure[c].held_at[u], seen += r->figure[c].held_at[u] != 0;
    for (size_t c = 0; c < F && other != NONE; c++) { /* the turns that began after the symbol just heard (names) */
        size_t b = named_of(&r->figure[c].before, other);
        after += b, after_seen += b != 0;
    }
    size_t fresh = one / (total + 1);
    for (size_t c = 0; c < F; c++) {
        size_t low = hold_product(r->figure[c].held, one, "a figure's share") / (total + 1);
        if (n) low = hold_sum(hold_product(r->figure[c].held_at[u], one, "a figure's share"), seen * low, "a figure's share") / (n + seen);
        if (after)
            low = hold_sum(hold_product(named_of(&r->figure[c].before, other), one, "a figure's share"), after_seen * low, "a figure's share") / (after + after_seen);
        w[c << 1] = (low ? low < one ? low : one - 1 : 1) << HALF, w[(c << 1) + 1] = 0;
    }
    if (n) fresh = seen * fresh / (n + seen);
    if (after) fresh = after_seen * fresh / (after + after_seen);
    w[F << 1] = (fresh ? fresh < one ? fresh : one - 1 : 1) << HALF, w[(F << 1) + 1] = 0;
}

static void deal(Rings *r) {
    r->live = nought_for(r->live, &r->live_cap, (r->n_figure + 1) << 1, sizeof *r->live); /* nought past what is dealt: written whole */
    dealt(r, upper_place(r), r->unpaired && r->unnamed ? NONE : r->other, r->live); /* the weights as the turn is heard or said too */
    for (size_t c = 0; c < r->n_figure; c++) r->figure[c].weight = r->live[c << 1], r->figure[c].moves = 0;
    r->fresh = r->live[r->n_figure << 1], r->fresh_moves = 0, r->undealt = false;
}

/* ---- the counts on the card ----------------------------------------------------------------------------------------------- */

static size_t by_place_room(const Rings *r) { return r->zones * r->nodes * BAND * sizeof(size_t); } /* the ground's, in octets */
static size_t by_context_room(const Rings *r) { return r->zones * r->band_contexts * r->nodes * BAND * sizeof(size_t); }
static size_t fig_place_room(const Rings *r) { return r->zones * ring_held(r->ringed) * BAND * sizeof(size_t); } /* a figure's */
static size_t by_coarse_room(const Rings *r) { return r->zones_c * r->nodes * BAND * sizeof(size_t); } /* centred: the ground's */
static size_t fig_coarse_room(const Rings *r) { return r->zones_c * ring_held(r->ringed) * BAND * sizeof(size_t); } /* and a figure's */
static size_t fig_contexts(const Rings *r) { return ring_figure_contexts(r->ringed, r->band_contexts, digits_of(r)); }
static size_t fig_context_room(const Rings *r) { return r->zones * fig_contexts(r) * ring_held(r->ringed) * BAND * sizeof(size_t); }
static size_t figure_room(const Rings *r) { return fig_place_room(r) + fig_context_room(r) + (r->zones_c ? fig_coarse_room(r) : 0); }
size_t rings_figures_octets(const Rings *r) { return hold_product(r->n_figure, figure_room(r), "the figures"); }

/* A figure's one count more for kind y at place p in context k, at the nodes it holds along y's path. */
static void figure_counted(const Rings *r, size_t *by_coarse, size_t *by_place, size_t *by_context, size_t c, size_t p, size_t k, size_t y) {
    size_t H = ring_held(r->ringed), BC = fig_contexts(r), g = y ^ (y >> 1), n = 0;
    for (size_t band = r->bands; band-- > 0;) {
        size_t bit = g >> band & 1, at = ring_held(r->ringed & (((size_t)1 << n) - 1));
        if (by_coarse && r->ringed >> n & 1) by_coarse[(c * H + at) * BAND + bit]++;
        if (r->ringed >> n & 1)
            by_place[(p * H + at) * BAND + bit]++,
                by_context[((p * BC + ring_figure_context(ring_band_context(k, r->kinds, digits_of(r), band, r->bands), r->ringed, digits_of(r))) * H + at) * BAND + bit]++;
        n = (n << 1) + 1 + bit;
    }
}

/* One count more for kind y at place p in context k, in each band along its path: in a place's cells and a context's. */
static void counted_in(const Rings *r, size_t *by_coarse, size_t *by_place, size_t *by_context, size_t c, size_t p, size_t k, size_t y) {
    size_t N = r->nodes, BC = r->band_contexts, g = y ^ (y >> 1), n = 0;
    for (size_t band = r->bands; band-- > 0;) {
        size_t bit = g >> band & 1;
        if (by_coarse) by_coarse[(c * N + n) * BAND + bit]++;
        by_place[(p * N + n) * BAND + bit]++, by_context[((p * BC + ring_band_context(k, r->kinds, digits_of(r), band, r->bands)) * N + n) * BAND + bit]++;
        n = (n << 1) + 1 + bit;
    }
}

static size_t *back(Rings *r, size_t n) { /* room on the processor for n counts from the card */
    r->back = room_for(r->back, &r->back_cap, n ? n : 1, sizeof *r->back);
    return r->back;
}

static void nought_at(Rings *r, size_t at, size_t octets) { /* the card's room at `at` set to nought */
    size_t n = octets / sizeof(size_t);
    r->zeros = room_for(r->zeros, &r->zeros_cap, n ? n : 1, sizeof *r->zeros);
    memset(r->zeros, 0, octets);
    card_put(r->card, at, r->zeros, octets);
}

static void launch(Rings *r, const char *kernel, size_t lanes) {
    void *args[] = {&r->on};
    card_run(r->card, kernel, lanes, args);
}

static void figures_free(Rings *r) {
    for (size_t c = 0; c < r->n_figure; c++) {
        Figure *f = &r->figure[c];
        free(f->held_at), free(f->before.sym), free(f->before.n), free(f->after.sym), free(f->after.n);
    }
    r->n_figure = 0;
}

static void tried_free(Rings *r) {
    for (size_t i = 0; i < r->n_tried; i++) free(r->tried[i].count);
    r->n_tried = 0;
}

static void unlay(Rings *r) { /* the counts on the card let go */
    if (!r->on.g_place) return;
    card_free(r->card, r->on.g_place), card_free(r->card, r->on.g_context);
    card_unspan(r->card, r->on.f_place), card_unspan(r->card, r->on.f_context);
    card_unspan(r->card, r->on.p_place), card_unspan(r->card, r->on.p_context), card_unspan(r->card, r->on.p_coarse);
    if (r->on.zones_c) card_free(r->card, r->on.g_coarse), card_unspan(r->card, r->on.f_coarse);
    r->on.g_place = r->on.g_context = r->on.f_place = r->on.f_context = r->on.g_coarse = r->on.f_coarse = r->on.zones_c = 0;
}

static void lay(Rings *r) { /* the figures start again over the rings as they now are */
    figures_free(r), unlay(r);
    r->places = rings_places(r), r->contexts = r->kinds, r->band_contexts = BAND, r->zones = r->places;
    r->zones_c = 0;
    if (r->zoned && r->n_ring)
        for (size_t i = 0, z = r->zones = 1; i < r->n_ring; i++) r->zones = z = hold_product(z, r->centred ? zones_at(r->ring[i].period, 0) : zones_along(r->ring[i].period), "the zones");
    if (r->centred && r->n_ring)
        for (size_t i = 0, z = r->zones_c = 1; i < r->n_ring; i++) r->zones_c = z = hold_product(z, zones_along(r->ring[i].period), "the zones");
    for (size_t i = 0; i + 1 < digits_of(r); i++) r->contexts = hold_product(r->contexts, r->kinds, "the contexts"), r->band_contexts <<= 1;
    r->bands = 0;
    for (size_t k = r->kinds ? r->kinds - 1 : 0; k; k >>= 1) r->bands++;
    r->bands += !r->bands, r->nodes = ((size_t)1 << r->bands) - 1;
    if (r->bands > 1) r->band_contexts *= r->band_contexts; /* below the coarse band, the digits' coarse places too */
    r->on.g_place = card_alloc(r->card, by_place_room(r)), nought_at(r, r->on.g_place, by_place_room(r));
    r->on.g_context = card_alloc(r->card, by_context_room(r)), nought_at(r, r->on.g_context, by_context_room(r));
    r->on.f_place = card_span(r->card), r->on.f_context = card_span(r->card), r->laid = 0;
    if ((r->on.zones_c = r->zones_c))
        r->on.g_coarse = card_alloc(r->card, by_coarse_room(r)), nought_at(r, r->on.g_coarse, by_coarse_room(r)), r->on.f_coarse = card_span(r->card);
    r->n_turn = r->n_wait = r->turns = r->since_founded = 0, r->wait_closed = false, r->whole = false, r->root = 0, r->code = r->ground_code = r->scored = 0;
    r->other = r->closed = r->began = NONE, r->ended_n = 0, r->heard_close = false; /* and the names */
    free(r->o_seen), free(r->o_began), free(r->pool_of), r->o_seen = r->o_began = r->pool_of = NULL, r->o_cap = r->others = r->cut = 0;
    r->on.p_place = card_span(r->card), r->on.p_context = card_span(r->card), r->on.p_coarse = card_span(r->card);
    r->n_pool = r->pools_laid = 0; /* and the names' pools */
    if (r->knows) { /* the mirror on the cores begins again too */
        free(r->k_place), free(r->k_context), free(r->kf_place), free(r->kf_context), free(r->k_coarse), free(r->kf_coarse);
        r->k_place = nought(by_place_room(r), 1), r->k_context = nought(by_context_room(r), 1), r->k_coarse = r->zones_c ? nought(by_coarse_room(r), 1) : NULL;
        r->kf_place = r->kf_context = r->kf_coarse = NULL, r->kf_cap = 0;
    }
    deal(r);
}

/* The period tried that saves most is kept, where one pays for its name. Among whole turns that figures already hold, it lengthens
 * the turn only where its phase saves more a symbol than the figures do; else it is kept above the turn. */
static void adopt(Rings *r, size_t period, size_t phase, bool up);

/* The measure between exterior symbols is observed independently of
 * the interior frames. A succession of turns may have just one pair
 * of exterior symbols. Keep the common period only as a witness to
 * boundaries. It cannot nominate a period for the interior. */
static void completed(Rings *r) {
    size_t d = r->length;
    if (!d) return;
    if (!r->shortest || d < r->shortest) r->shortest = d, r->complete = 0;
    r->complete += d == r->shortest;
    while (d) {
        size_t next = r->common%d;
        r->common = d, d = next;
    }
    r->length = 0;
}

static void keep(Rings *r) {
    rings_settle(r);
    size_t places = r->places, best = NONE, most = 0, saved = 0;
    size_t name = (hold_places(r->n_tried) + hold_places(r->heard)) << HOLD_FRACTION;
    size_t cell[BAND];
    for (size_t i = 0; i < r->n_tried; i++) {
        const Tried *t = &r->tried[i];
        if (!t->n) continue;
        size_t with = 0, without = 0;
        for (size_t p = 0; p < places; p++) { /* on the coarse band, whether a place is lit, as the figures hold it */
            memset(cell, 0, sizeof cell);
            for (size_t f = 0; f < t->period; f++) {
                const size_t *c = t->count + (f * places + p) * BAND;
                with = hold_sum(with, said(&r->factorial, c, BAND), "a table's places");
                for (size_t x = 0; x < BAND; x++) cell[x] += c[x];
            }
            without = hold_sum(without, said(&r->factorial, cell, BAND), "a table's places");
        }
        if (without > with + name && without - with - name > most) best = i, most = without - with - name, saved = without - with;
    }
    size_t now = best == NONE ? 0 : r->tried[best].period, agreed = now && (!r->others || (now == r->best_was && r->runs > 1));
    r->best_was = now; /* where other symbols part the runs of kinds, a period is kept once two runs have ended and where the
                        * doubling before found it best too: what one raster says (a sound's third, in which 7 saved most and 28 was
                        * not yet tried; a coarse-first sound whole, in which 14 did) waits for another (December 16 evening plan,
                        * works 1.2 to 2) */
    if (!agreed) return;
    size_t period = r->tried[best].period, phase = r->tried[best].at, counted = r->tried[best].n;
    size_t figures = r->ground_code > r->code ? r->ground_code - r->code : 0;
    tried_free(r), r->ticks = 0, r->best_was = 0; /* the periods tried next are of the longer turn */
    size_t after_other = 0; /* the whole turns that began right after a symbol of none of the rings' kinds (a name before a digit) */
    for (size_t k = 0; k < r->o_cap; k++) after_other = hold_sum(after_other, r->o_began[k], "the turns after another");
    bool bounded = r->n_ring && r->turns && hold_product(after_other, 1 + 1, "the turns after another") >= r->turns; /* half or more:
                                     * the turn is already bounded by what lies between, and a ring longer than it lies above it (with
                                     * 26 figures founded by the 1,568th turn, a ring of two digits saved more than they did and went
                                     * into the turn on the whole rung, and no figure closed a turn again) */
    /* The new period already paid for its name twice. When the
     * lengthened turn also coincides with the repeated exterior
     * boundary, individual rows cannot claim the whole figure. */
    bool witnessed = r->entry && r->common && r->shortest == r->common && r->complete > hold_places(r->runs);
    bool fits = witnessed && r->common/places == period && !(r->common%places);
    bool up = r->n_above || (witnessed && places == r->common) ||
        (!fits && (bounded || (r->scored && hold_product(saved, r->scored, "what a ring saves") <= hold_product(figures, counted, "what the figures save"))));
    adopt(r, period, phase, up);
    if (r->names) adopt(r->names, period, phase, up); /* the tier that names takes the same ring */
}

/* A ring kept: above the turn (up), or of the turn, the figures starting again over the longer one. */
static void adopt(Rings *r, size_t period, size_t phase, bool up) {
    rings_settle(r);
    if (up) {
        r->above = room_for(r->above, &r->above_cap, r->n_above + 1, sizeof *r->above);
        r->above[r->n_above++] = (Ring){period, phase, NULL, r->heard};
        for (size_t c = 0; c < r->n_figure; c++) free(r->figure[c].held_at), r->figure[c].held_at = nought(upper_places(r), sizeof(size_t));
        deal(r);
        return;
    }
    r->ring = room_for(r->ring, &r->ring_cap, r->n_ring + 1, sizeof *r->ring);
    r->ring[r->n_ring++] = (Ring){period, phase, nought(period, sizeof(size_t)), r->heard};
    r->ringed |= r->fine && r->nodes > 1 + 1 ? 1 | 1 << 1 | 1 << 1 << 1 | RING_ONE_BAND : 1; /* the figures hold the coarse band, the
                                                                                        * band their rings were found on (`fine`:
                                                                                        * and the band below it) */
    lay(r);
}

/* ---- the figures ---------------------------------------------------------------------------------------------------------- */

/* Whole turns heard (B of them, their symbols in mets, each figure's weight before each in w): every figure scores every turn on
 * the card at once, a lane each. Back on the processor: by symbol of each turn the mixture's drive for every kind and the
 * ground's share, then by turn each figure's weight after it. */
static size_t name_of(const Figure *f);
static void others_room(Rings *r, size_t sym);

/* The pool of the turns begun after a symbol, made (and laid on the card, at nought) on its first. */
static size_t pool_for(Rings *r, size_t sym) {
    others_room(r, sym);
    if (r->pool_of[sym] == NONE) r->pool_of[sym] = r->n_pool++;
    for (; r->pools_laid < r->n_pool; r->pools_laid++) {
        RingOps *o = &r->on;
        card_hold(r->card, o->p_place, (r->pools_laid + 1) * fig_place_room(r)), nought_at(r, o->p_place + r->pools_laid * fig_place_room(r), fig_place_room(r));
        card_hold(r->card, o->p_context, (r->pools_laid + 1) * fig_context_room(r)), nought_at(r, o->p_context + r->pools_laid * fig_context_room(r), fig_context_room(r));
        if (r->zones_c) card_hold(r->card, o->p_coarse, (r->pools_laid + 1) * fig_coarse_room(r)), nought_at(r, o->p_coarse + r->pools_laid * fig_coarse_room(r), fig_coarse_room(r));
    }
    return r->pool_of[sym];
}

/* This is a slice of a frozen batch. No turn joins a figure until
 * the two full sets of scores have been collected. */
static void score_slice(Rings *r, size_t B, const Met *mets, const size_t *w, size_t from,
                        size_t *drive, size_t *ground, size_t *fin) {
    Card *c = r->card;
    RingOps *o = &r->on;
    size_t K = r->kinds, F = r->n_figure, n = r->places, W = sizeof(size_t), lanes = B * (F + 1);
    o->pools = r->n_pool;
    if (r->n_pool) { /* each figure's pool, by its name; each turn's, by the name it began after (t_pools, set by the caller, or none) */
        r->f_pools = room_for(r->f_pools, &r->f_pools_cap, F + 1, sizeof *r->f_pools);
        for (size_t f = 0; f < F; f++) { /* a pool beneath a figure only as she names a turn: the figures learn over the ground */
            size_t name = name_of(&r->figure[f]);
            r->f_pools[f] = r->naming && name != NONE && name < r->o_cap ? r->pool_of[name] : NONE;
        }
        card_hold(c, o->f_pool, (F + 1) * W), card_put(c, o->f_pool, r->f_pools, (F + 1) * W);
        if (r->t_pools_cap < B) {
            r->t_pools = room_for(r->t_pools, &r->t_pools_cap, B, sizeof *r->t_pools);
            for (size_t b = 0; b < B; b++) r->t_pools[b] = NONE;
        }
        card_hold(c, o->t_pool, B * W), card_put(c, o->t_pool, r->t_pools+from, B * W);
    }
    o->kinds = K, o->places = r->zones, o->contexts = r->contexts, o->n_turn = n, o->n_figure = F, o->batch = B;
    o->bands = r->bands, o->digits = digits_of(r), o->band_contexts = r->band_contexts, o->ringed = r->ringed;
    card_hold(c, o->turn, B * n * sizeof(Met)), card_put(c, o->turn, mets, B * n * sizeof(Met));
    card_hold(c, o->weight, (lanes << 1) * W), card_put(c, o->weight, w, (lanes << 1) * W);
    card_hold(c,o->share,lanes*n*W), card_hold(c,o->fin,(lanes<<1)*W);
    size_t common = hold_product(B*n,r->nodes,"the common branch table");
    card_hold(c,o->ground,hold_product(common,sizeof(RingBase),"the common branch table"));
    launch(r,"ring_prepare",common);
    for (o->group = 1; o->group * o->group <= F + 1; o->group++) {}
    if (r->naming) {
        /* Only the final weights are read. Group zero tells both
         * kernels there is no following mixture to materialise. */
        size_t group = o->group;
        o->group = 0;
        launch(r,"ring_shares",lanes*n), launch(r,"ring_score",lanes);
        card_wait(c);
        o->group = group;
        card_get(c,fin,o->fin,(lanes<<1)*W);
        return;
    }
    card_hold(c,o->below,lanes*n*W), card_hold(c,o->whole,lanes*n*W);
    card_hold(c,o->mantissa,lanes*n*W), card_hold(c,o->moves,lanes*n*W);
    size_t G = F / o->group + 1;
    card_hold(c, o->drive, B * n * DRIVES * W);
    card_hold(c, o->part, G * B * n * DRIVES * W), card_hold(c, o->parts, G * B * n * DRIVES * W);
    launch(r, "ring_shares", lanes * n), launch(r, "ring_score", lanes), launch(r, "ring_least", G * B * n), launch(r, "ring_mix", G * B * n);
    launch(r, "ring_mixed", B * n);
    card_wait(c);
    card_get(c, drive, o->drive, B * n * DRIVES * W), card_get(c, ground, o->ground, B * n * W), card_get(c, fin, o->fin, (lanes << 1) * W);
}

static size_t *scored(Rings *r, size_t B, const Met *mets, const size_t *w) {
    size_t F = r->n_figure+1, n = r->places, stride = F<<1, take = B;
    /* Five arrays of a word for every (figure, symbol, turn) would
     * grow with the lifetime of the hearing, even with a fixed number
     * of figures. Use at most a quarter of what the figures' cells
     * hold for these arrays, or the room of one turn if it needs more. */
    if (r->zoned && B > 1) {
        enum { SHARE, BELOW, WHOLE, MANTISSA, MOVES, ARRAYS };
        size_t bytes = hold_product(hold_product(n,F,"the figure lanes"),ARRAYS*sizeof(size_t),"a turn's scores");
        size_t fit = (rings_figures_octets(r)>>1>>1)/bytes;
        if (fit < take) take = fit ? fit : 1;
    }
    size_t *drive = back(r,B*(n*DRIVES+n+stride)), *ground = drive+B*n*DRIVES, *fin = ground+B*n;
    for (size_t i = 0; i < B; i += take)
        score_slice(r,B-i < take ? B-i : take,mets+i*n,w+i*stride,i,
                    drive+i*n*DRIVES,ground+i*n,fin+i*stride);
    if (take < B) {
        /* close_turns lays the chosen frames, and needs the names of
         * that same prefix of the original batch for the pool counts. */
        r->on.batch = B;
        if (r->n_pool) {
            card_hold(r->card,r->on.t_pool,B*sizeof(size_t));
            card_put(r->card,r->on.t_pool,r->t_pools,B*sizeof(size_t));
        }
    }
    return drive;
}

/* The mouth takes each symbol of a turn by the mixture, and what it cost is kept, beside what the ground alone would cost. */
static void taken(Rings *r, const size_t *drive, const size_t *ground) {
    for (size_t i = 0; i < r->places; i++) {
        const size_t *d = drive + i * DRIVES; /* below the kind heard, of it, and of all */
        if (!d[1]) refuse("a symbol no figure gives a share");
        simplex_take_at(r->mouth, d[0], d[1], d[1 + 1]);
        r->code += hold_lg(d[1 + 1]) - hold_lg(d[1]), r->scored++;
        r->ground_code += ((size_t)HOLD_FRACTION << HOLD_FRACTION) - hold_lg(ground[i]);
    }
}

static void others_room(Rings *r, size_t sym) { /* room for a symbol's counts */
    if (sym < r->o_cap) return;
    size_t cap = room_past(hold_sum(sym, 1, "a symbol"));
    r->o_seen = resized(r->o_seen, cap, sizeof *r->o_seen), r->o_began = resized(r->o_began, cap, sizeof *r->o_began);
    memset(r->o_seen + r->o_cap, 0, (cap - r->o_cap) * sizeof *r->o_seen), memset(r->o_began + r->o_cap, 0, (cap - r->o_cap) * sizeof *r->o_began);
    r->pool_of = resized(r->pool_of, cap, sizeof *r->pool_of);
    for (size_t k = r->o_cap; k < cap; k++) r->pool_of[k] = NONE;
    r->o_cap = cap;
}

/* The figure a turn joins by each figure's weight after it (fin, the unfounded one's last): the one that scored it best, or none
 * (F) where none beat the ground. */
static size_t chosen_by(const size_t *fin, size_t F) {
    size_t c = F;
    for (size_t i = 0; i < F; i++)
        if (c < F ? above(fin[i << 1], fin[(i << 1) + 1], fin[c << 1], fin[(c << 1) + 1]) : !above(fin[F << 1], fin[(F << 1) + 1], fin[i << 1], fin[(i << 1) + 1]))
            c = i;
    return c;
}

/* The figure a turn joins: the one that scored it best (chosen_by); one a name (by_name), the figure of the symbol it began after,
 * founded where none holds it. */
static size_t joins(const Rings *r, const size_t *fin, size_t began, size_t F) { /* F: the figures the turn was scored against */
    if (!r->by_name || r->unnamed || (began == NONE && !r->centred)) return chosen_by(fin, F); /* unnamed: what scored it best takes it */
    if (r->centred) { /* several a name: the one of its name that scored it best, or a new one where that one codes the turn worse
                       * than the one not yet founded by more than the places of the turns begun after the name, squared (on the
                       * whole rung 291 figures; one founded wherever the unfounded scored best, 11,080 on the 2,048-octet rung; one
                       * each time the name's turns double, 130, drawing 58 of 160 as asked; by more than those places times the
                       * places of those, 920 drawing 88; by more than those places alone, 4,560 and past 20 GB). A turn begun
                       * after no name is of the turns begun after none, its figures those none of whose turns began after one: so
                       * founded wherever the unfounded scored best, they were 1,026 of the 1,253 figures on the practice arm at 4
                       * GiB, 425 holding one turn, till the card's room for them was full. */
        size_t c = F, heard = 1;
        if (began != NONE) heard += began < r->o_cap ? r->o_began[began] : 0;
        else {
            size_t named = 0;
            for (size_t k = 0; k < r->o_cap; k++) named = hold_sum(named, r->o_began[k], "the turns after a name");
            heard += r->turns - named;
        }
        for (size_t i = 0; i < F; i++)
            if (name_of(&r->figure[i]) == began && (c == F || above(fin[i << 1], fin[(i << 1) + 1], fin[c << 1], fin[(c << 1) + 1]))) c = i;
        if (c == F) return F;
        size_t lf = HOLD_FRACTION * fin[(F << 1) + 1] + SPAN_PLACES - hold_places(fin[F << 1]), lc = HOLD_FRACTION * fin[(c << 1) + 1] + SPAN_PLACES - hold_places(fin[c << 1]);
        return lc > lf + hold_places(heard) * hold_places(heard) ? F : c;
    }
    for (size_t f = 0; f < F; f++)
        if (name_of(&r->figure[f]) == began) return f;
    return F;
}

size_t rings_beginnings(const Rings *r, const Figure *f) {
    size_t starts = 0;
    for (size_t i = 0; i < f->before.len; i++) starts += f->before.n[i];
    if (starts > f->held) refuse("more entrances than turns");
    return r->began == NONE ? f->held-starts : starts;
}

/* A concentrated figure vote need not mean the input is well covered.
 * What fraction of the support belongs to the unfounded alternative,
 * or to figures that have yet to observe an exit? Measure this before
 * the trial joins any figure, independently of its following symbol. */
static size_t unsupported(const Rings *r, const size_t *fin, size_t F) {
    size_t low = fin[1], silent = 0, total = 0, unit = (size_t)1 << HOLD_FRACTION;
    for (size_t f = 1; f <= F; f++) {
        size_t shifts = fin[(f<<1)+1];
        if (shifts < low) low = shifts;
    }
    for (size_t f = 0; f <= F; f++) {
        size_t m = ring_aligned(fin[f<<1],fin[(f<<1)+1] - low);
        total = hold_sum(total,m,"a turn's evidence");
        if (!m) continue;
        if (f == F) { silent += m; continue; }
        const Figure *a = r->figure+f;
        if (!r->entry) {
            if (!a->after.len && !a->then) silent += m;
            continue;
        }
        /* An exit witnessed somewhere in the population cannot
         * certify the entire vote of this individual figure.
         * Its guaranteed fraction, conditional on the beginning,
         * stays with it. A fraction with no witness is available
         * for a second reader of the same turn. */
        size_t begins = rings_beginnings(r,a), other = a->held-begins, proven = 0;
        for (size_t j = 0; j < a->after.len; j++)
            if (a->after.n[j] > other) proven += a->after.n[j]-other;
        if (proven > begins) refuse("more witnessed names than beginnings");
        silent += begins ? m-(size_t)((unsigned __int128)m*proven/begins) : m;
    }
    return total ? (size_t)((unsigned __int128)silent*unit/total) : unit;
}

/* B turns scored against the F figures as they stood (scored, just before) join the figure each scored best, the last founding
 * one where it chose none, and their counts are added there, on the card and on the cores' mirror. */
static void close_turns(Rings *r, size_t B, const Met *mets, const size_t *fins, const Waiting *wait) {
    size_t F = r->n_figure, n = r->places, cp = fig_place_room(r) / sizeof(size_t), cc = fig_context_room(r) / sizeof(size_t);
    size_t *chosen = nought(B, sizeof *chosen);
    for (size_t b = 0; b < B; b++) {
        const size_t *fin = fins + b * ((F + 1) << 1);
        size_t c = chosen[b] = joins(r, fin, wait[b].began, F);
        if (r->knows) { /* what each figure scored the whole turn: they name it together (names) */
            r->ended = room_for(r->ended, &r->ended_cap, (F << 1) + 1, sizeof *r->ended);
            if (r->reading) r->unsupported = unsupported(r,fin,F);
            memcpy(r->ended, fin, (F << 1) * sizeof *r->ended), r->ended_n = F;
        }
        r->since_founded = c == F ? 0 : r->since_founded + 1;
        if (c == F) {
            r->figure = room_for(r->figure, &r->figure_cap, r->n_figure + 1, sizeof *r->figure);
            c = chosen[b] = r->n_figure, r->figure[r->n_figure++] = (Figure){.held_at = nought(upper_places(r), sizeof(size_t))};
        }
        Figure *f = &r->figure[c];
        f->held++, f->held_at[wait[b].upper]++, f->then += wait[b].then, r->turns++;
        size_t seen_k = 0, grade = 0;
        for (size_t i = 0; i < n; i++) {
            size_t k = mets[b * n + i].kind;
            if (k < SPAN_PLACES && !(seen_k & ((size_t)1 << k))) seen_k |= (size_t)1 << k, grade++;
        }
        if (grade < SPAN_PLACES) f->grade_mask |= (size_t)1 << grade;
        if (wait[b].began != NONE) /* the turn began after a symbol that was none of the rings' kinds */
            named_more(&f->before, wait[b].began), others_room(r, wait[b].began), r->o_began[wait[b].began]++;
        if (wait[b].after != NONE) named_more(&f->after, wait[b].after);
        if (r->membrane) membrane_stream_fig(r->membrane, c);
        r->closed = c, r->heard_close = true;
    }
    for (; r->laid < r->n_figure; r->laid++) { /* a figure founded: its counts laid on the card, at nought */
        card_hold(r->card, r->on.f_place, (r->laid + 1) * fig_place_room(r));
        nought_at(r, r->on.f_place + r->laid * fig_place_room(r), fig_place_room(r));
        card_hold(r->card, r->on.f_context, (r->laid + 1) * fig_context_room(r));
        nought_at(r, r->on.f_context + r->laid * fig_context_room(r), fig_context_room(r));
        if (r->zones_c) card_hold(r->card, r->on.f_coarse, (r->laid + 1) * fig_coarse_room(r)), nought_at(r, r->on.f_coarse + r->laid * fig_coarse_room(r), fig_coarse_room(r));
    }
    RingOps *o = &r->on; /* the rest as they were scored; zoned, the turns put again, each in the frame it joined at */
    o->n_figure = r->n_figure, o->batch = B;
    if (r->zoned) card_hold(r->card, o->turn, B * n * sizeof *mets), card_put(r->card, o->turn, mets, B * n * sizeof *mets);
    card_hold(r->card, o->chosen, B * sizeof *chosen), card_put(r->card, o->chosen, chosen, B * sizeof *chosen);
    launch(r, "ring_count", n);
    card_wait(r->card);
    if (r->deferred) {
        if (r->n_figure > r->kf_cap) r->kf_cap = room_past(r->n_figure);
    } else if (r->knows) { /* the same counts on the cores' mirror */
        if (r->n_figure > r->kf_cap) {
            size_t cap = room_past(r->n_figure);
            r->kf_place = resized(r->kf_place, hold_product(cap, cp, "the figures' mirror"), sizeof(size_t));
            r->kf_context = resized(r->kf_context, hold_product(cap, cc, "the figures' mirror"), sizeof(size_t));
            if (r->zones_c) {
                size_t ck = fig_coarse_room(r) / sizeof(size_t);
                r->kf_coarse = resized(r->kf_coarse, hold_product(cap, ck, "the figures' mirror"), sizeof(size_t));
            }
            r->kf_cap = cap;
        }
        /* Every new figure starts empty. Reserve addresses for more,
         * but touch only the figures actually founded by this batch. */
        if (r->n_figure > F) {
            size_t more = r->n_figure-F, ck = fig_coarse_room(r) / sizeof(size_t);
            memset(r->kf_place+F*cp,0,more*cp*sizeof(size_t));
            memset(r->kf_context+F*cc,0,more*cc*sizeof(size_t));
            if (r->zones_c) memset(r->kf_coarse+F*ck,0,more*ck*sizeof(size_t));
        }
        for (size_t i = 0; i < B * n; i++) {
            const Met h = mets[i];
            size_t ck = fig_coarse_room(r) / sizeof(size_t);
            counted_in(r, r->k_coarse, r->k_place, r->k_context, h.coarse, h.place, h.context, h.kind);
            figure_counted(r, r->kf_coarse ? r->kf_coarse + chosen[i / n] * ck : NULL, r->kf_place + chosen[i / n] * cp, r->kf_context + chosen[i / n] * cc,
                           h.coarse, h.place, h.context, h.kind);
        }
    }
    free(chosen);
}

/* The turns waiting scored a batch at once, each from the weights it was dealt by the figures as they stand, and joined in order
 * up to the first that founds a figure; those after it wait to be scored again. */
static void settle_once(Rings *r) {
    size_t B = r->n_wait, F = r->n_figure, n = r->places, *w = nought(B * ((F + 1) << 1), sizeof *w);
    for (size_t b = 0; b < B; b++) dealt(r, r->wait[b].upper, r->wait[b].began, w + b * ((F + 1) << 1));
    if (r->by_name) { /* each turn's name's pool, beneath the figures it is scored by and the one it may found */
        r->t_pools = room_for(r->t_pools, &r->t_pools_cap, B, sizeof *r->t_pools);
        for (size_t b = 0; b < B; b++) r->t_pools[b] = r->wait[b].began == NONE ? NONE : pool_for(r, r->wait[b].began);
    }
    size_t L = (F + 1) << 1, room = B * n * DRIVES + B * n + B * L, *heard = NULL;
    if (r->zoned) { /* scored as heard first, and kept */
        const size_t *d = scored(r, B, r->as_heard, w);
        heard = nought(room, sizeof *heard), memcpy(heard, d, room * sizeof *heard);
    }
    size_t *drive = (size_t *)scored(r, B, r->waiting, w), *ground = drive + B * n * DRIVES, *fin = ground + B * n;
    if (r->zoned) {
        r->framed = room_for(r->framed, &r->framed_cap, B * (F + 1), sizeof *r->framed);
        for (size_t b = 0; b < B; b++) better_frame(heard + B * n * DRIVES + B * n + b * L, fin + b * L, r->framed + b * (F + 1), F + 1);
    }
    size_t done = 0;
    while (done < B && joins(r, fin + done * L, r->wait[done].began, F) != F) done++;
    done += done < B; /* the turn that founds one joins too */
    Met *mets = r->waiting;
    for (size_t b = 0; b < done; b++) {
        bool as = r->zoned && !r->framed[b * (F + 1) + joins(r, fin + b * L, r->wait[b].began, F)];
        if (as) memcpy(r->waiting + b * n, r->as_heard + b * n, n * sizeof *r->waiting); /* counted as heard */
        taken(r, (as ? heard : drive) + b * n * DRIVES, (as ? heard + B * n * DRIVES : ground) + b * n);
    }
    close_turns(r, done, mets, fin, r->wait);
    free(heard);
    r->n_wait -= done;
    memmove(r->waiting, r->waiting + done * n, r->n_wait * n * sizeof *r->waiting), memmove(r->wait, r->wait + done, r->n_wait * sizeof *r->wait);
    if (r->zoned) memmove(r->as_heard, r->as_heard + done * n, r->n_wait * n * sizeof *r->as_heard);
    if (r->n_wait || !r->wait_closed) r->closed = NONE; /* the last turn heard still waits, or something followed it */
    r->wait_closed &= r->n_wait != 0;
    free(w);
}

void rings_settle(Rings *r) {
    while (r->n_wait) settle_once(r);
    if (r->names) rings_settle(r->names);
}

/* The interior mixture uses the mirror. Scoring a complete turn,
 * including a blind trial, uses the card alone. The caller parks
 * the readers during this interval. Preserve the capacity schedule
 * so the serialized result is independent of the schedule. */
void rings_defer(Rings *r) {
    if (!r->unsaid || !r->knows || r->names || r->deferred) refuse("a live mirror still needed");
    free(r->kf_place), free(r->kf_context), free(r->kf_coarse);
    r->kf_place = r->kf_context = r->kf_coarse = NULL;
    r->deferred = true;
}

static size_t *mirror(Rings *r, size_t source, size_t room) {
    size_t bytes = hold_product(r->n_figure,room,"the occupied mirror");
    size_t *p = nought(hold_product(r->kf_cap,room,"the figures' mirror")+1,1);
    if (bytes) card_get(r->card,p,source,bytes);
    return p;
}

void rings_restore(Rings *r) {
    if (!r->deferred || r->n_wait || r->n_figure != r->laid || r->laid > r->kf_cap)
        refuse("an unsettled mirror");
    RingOps *o = &r->on;
    card_get(r->card,r->k_place,o->g_place,by_place_room(r));
    card_get(r->card,r->k_context,o->g_context,by_context_room(r));
    r->kf_place = mirror(r,o->f_place,fig_place_room(r));
    r->kf_context = mirror(r,o->f_context,fig_context_room(r));
    if (r->zones_c) {
        card_get(r->card,r->k_coarse,o->g_coarse,by_coarse_room(r));
        r->kf_coarse = mirror(r,o->f_coarse,fig_coarse_room(r));
    }
    r->deferred = false;
}

static size_t name_of(const Figure *f) { /* the symbol its turns began after most often (NONE: none) */
    size_t most = 0, name = NONE;
    for (size_t i = 0; i < f->before.len; i++)
        if (f->before.n[i] > most || (f->before.n[i] == most && f->before.sym[i] < name)) most = f->before.n[i], name = f->before.sym[i];
    return name;
}

size_t rings_exits(const Rings *r, const size_t *fin, size_t F, size_t *tilt, size_t n_sym) {
    if (F > r->n_figure || (!F && r->closed >= r->n_figure)) refuse("a turn beyond the figures");
    size_t one = (size_t)1 << HOLD_FRACTION, P = r->first, K = r->kinds;
    size_t whole = 0, followed = 0, *given = nought(r->n_figure + 1, sizeof *given);
    if (!F) given[r->closed] = one;
    else {
        /* A figure with no observations on this boundary can be the best explanation of the interior. Were it to set the common
         * scale, every figure able to speak here would be rounded to nought before it is skipped below (Astra's `eligible`, her
         * rule since December 18: a new figure nothing has followed sets no scale). */
        size_t low = NONE, most = 0;
        for (size_t f = 0; f < F; f++) {
            if (!r->figure[f].after.len && !r->figure[f].then) continue;
            if (fin[(f << 1) + 1] < low) low = fin[(f << 1) + 1];
        }
        for (size_t f = 0; f < F; f++) {
            if (!r->figure[f].after.len && !r->figure[f].then) continue;
            given[f] = ring_aligned(fin[f << 1], fin[(f << 1) + 1] - low);
            if (given[f] > most) most = given[f];
        }
        size_t fall = hold_places(most) > HALF ? hold_places(most) - HALF : 0;
        for (size_t f = 0; f < F; f++) given[f] >>= fall;
    }
    for (size_t f = 0; f < r->n_figure; f++) {
        const Named *a = &r->figure[f].after;
        size_t met = r->figure[f].then; /* its turns that she heard something follow */
        for (size_t i = 0; i < a->len; i++) met += a->n[i];
        if (!given[f] || !met) continue;
        whole += given[f];
        for (size_t i = 0; i < a->len; i++)
            if (a->sym[i] - P >= K && a->sym[i] < n_sym) tilt[a->sym[i]] += hold_product(given[f], a->n[i], "a name's share") / met;
    }
    for (size_t x = 0; x < n_sym; x++)
        if (x - P >= K) tilt[x] = whole ? (tilt[x] << HOLD_FRACTION) / whole : 0, followed += tilt[x];
    free(given);
    return followed;
}

/* Ask before this turn can join a figure. Use the same two frames and the
 * same name pools that will name an unlabelled turn at a question. */
static size_t blind_name(Rings *r, size_t b) {
    size_t F = r->n_figure, n = r->places;
    if (!F || !r->zoned) return NONE;
    size_t *w = nought((F+1)<<1, sizeof *w), *fin = nought((F+1)<<1, sizeof *fin);
    dealt(r, upper_place(r), NONE, w);
    rings_named(r, r->as_heard + b*n, r->waiting + b*n, w, fin);
    if (r->peer.coverage) r->peer.coverage(r->peer.self,unsupported(r,fin,F));
    size_t best = NONE, *mass = nought(r->o_cap, sizeof *mass);
    rings_exits(r, fin, F, mass, r->o_cap);
    for (size_t p = 0; p < r->o_cap; p++)
        if (mass[p] && (best == NONE || mass[p] > mass[best])) best = p;
    free(w), free(fin), free(mass);
    return best;
}

static void return_turn(Rings *r, size_t sym, bool learn) {
    r->reading = false;
    r->peer.answer(r->peer.self, sym, r->predicted, learn);
}

/* A whole turn heard waits, and the batch is scored once it is as long as the run since a figure was last founded, and no longer
 * than the turns a figure holds on the whole; one at a time where what is heard is told or said. */
static void wait_turn(Rings *r) {
    size_t n = r->places, batch = r->n_figure && r->unsaid && r->knows ? r->turns / r->n_figure : 1;
    batch = r->since_founded < batch ? r->since_founded : batch;
    r->waiting = room_for(r->waiting, &r->waiting_cap, (r->n_wait + 1) * n, sizeof *r->waiting);
    r->wait = room_for(r->wait, &r->wait_cap, r->n_wait + 1, sizeof *r->wait);
    memcpy(r->waiting + r->n_wait * n, r->turn, n * sizeof *r->turn);
    if (r->zoned) { /* moved to its own centre, and as heard */
        r->as_heard = room_for(r->as_heard, &r->as_heard_cap, (r->n_wait + 1) * n, sizeof *r->as_heard);
        memcpy(r->as_heard + r->n_wait * n, r->turn, n * sizeof *r->turn), heard_turn(r, r->as_heard + r->n_wait * n, n);
        zoned_turn(r, r->waiting + r->n_wait * n, n);
    }
    if (r->peer.read && r->zoned) {
        r->reading = true;
        bool price = r->peer.read(r->peer.self, r->turn, n, r->ring[0].period, true);
        r->predicted = price ? blind_name(r, r->n_wait) : NONE;
    }
    if (r->membrane && r->zoned) {
        size_t *tx = nought(n, sizeof *tx);
        for (size_t i = 0; i < n; i++) tx[i] = r->turn[i].kind;
        membrane_stream_turn(r->membrane, tx, n, r->ring[0].period, r->kinds, true);
        free(tx);
    }
    r->wait[r->n_wait++] = (Waiting){upper_place(r), r->began, NONE, 0};
    r->n_turn = 0, r->closed = NONE, r->wait_closed = true;
    if (r->n_wait >= (batch ? batch : 1)) settle_once(r);
}

/* ---- as a knower of a medium's symbols ------------------------------------------------------------------------------------ */

/* The figures' mixture at the place she is at, by what each has scored of the turn so far: into r->q each figure's shares of every
 * kind and then the ground's, into drive (room for the kinds) the mixture's drive. */
typedef struct { Rings *r; size_t p, c; RingTables figures; } Mix;

static void prepare_at(Rings *r, RingTables g, size_t context) {
    r->base = room_for(r->base,&r->base_cap,r->nodes,sizeof *r->base);
    for (size_t i = 0; i < r->nodes; i++)
        ring_basis(r->base+i,g,r->kinds,r->bands,digits_of(r),context,r->ringed,i);
}

static void mix_part(void *ctx, size_t core, size_t from, size_t to) {
    const Mix *x = ctx;
    Rings *r = x->r;
    size_t cp = fig_place_room(r)/sizeof(size_t), cc = fig_context_room(r)/sizeof(size_t);
    size_t ck = fig_coarse_room(r)/sizeof(size_t), H = ring_held(r->ringed);
    for (size_t f = from; f < to; f++) {
        RingTables fig = {x->figures.coarse ? x->figures.coarse+f*ck+x->c*H*BAND : NULL,
                          x->figures.place+f*cp+x->p*H*BAND,x->figures.context+f*cc+x->p*fig_contexts(r)*H*BAND};
        ring_distribution(r->base,fig,r->kinds,r->bands,r->rooms+core*r->nodes*BAND,r->q+f*r->kinds);
    }
}

static void mixed(Rings *r, size_t *drive) {
    if (r->undealt) deal(r);
    size_t K = r->kinds, F = r->n_figure, p = cell_place(r, rings_place(r)), k = context(r), least = r->live[(F << 1) + 1], N = r->nodes, BC = r->band_contexts;
    r->q = nought_for(r->q, &r->q_cap, (F + 1) * K, sizeof *r->q); /* nought past what is mixed: written whole */
    r->rooms = room_for(r->rooms, &r->rooms_cap, crew_size(r->crew) * N * BAND, sizeof *r->rooms);
    size_t c = cell_coarse(r, rings_place(r));
    RingTables base = {r->k_coarse,r->k_place,r->k_context};
    Mix x = {r,p,c,{r->kf_coarse,r->kf_place,r->kf_context}};
    if (r->deferred) {
        /* During a read on the processor the card tables already are
         * host memory. Borrow them for this mixture only. Their owner
         * remains the card, including when its spans are released. */
        if (!card_stands_in(r->card)) refuse("a mixture without a local image");
        const RingOps *o = &r->on;
        base = (RingTables){(const size_t *)o->g_coarse,(const size_t *)o->g_place,(const size_t *)o->g_context};
        x.figures = (RingTables){(const size_t *)o->f_coarse,(const size_t *)o->f_place,(const size_t *)o->f_context};
    }
    RingTables g = {base.coarse ? base.coarse+c*N*BAND : NULL,base.place+p*N*BAND,base.context+p*BC*N*BAND};
    prepare_at(r,g,k);
    ring_distribution(r->base,(RingTables){0},K,r->bands,r->rooms,r->q+F*K);
    crew_run(r->crew, F, mix_part, &x); /* each figure apart, on every core */
    for (size_t f = 0; f < F; f++)
        if (r->live[(f << 1) + 1] < least) least = r->live[(f << 1) + 1];
    for (size_t x = 0; x < K; x++) drive[x] = 0;
    for (size_t f = 0; f <= F; f++) {
        size_t lined = ring_aligned(r->live[f << 1], r->live[(f << 1) + 1] - least);
        for (size_t x = 0; x < K; x++) drive[x] = hold_sum(drive[x], hold_product(lined, r->q[f * K + x], "a drive"), "a drive");
    }
}

static void moved(Rings *r, size_t y) { /* the weights step on a symbol of the turn, heard or her own */
    if (!r->n_ring) return;
    size_t *drive = nought(r->kinds, sizeof *drive);
    if (!r->q_said) mixed(r, drive); /* the shares her saying read this moment stand: nothing moved between */
    r->q_said = false;
    for (size_t f = 0; f <= r->n_figure; f++) ring_step(&r->live[f << 1], &r->live[(f << 1) + 1], r->q[f * r->kinds + y]);
    free(drive);
}

/* At each possible entrance compare the clock and pair with the uncut cue
 * on exactly the same future. Even a non-entry is an observation. The
 * comparison runs before counting, in the physical order of this sense. */
static size_t entry_rate(Tube a) {
    size_t k = (size_t)1 << HOLD_FRACTION, n = hold_sum(a.carried, a.missed, "entrances");
    size_t x = (size_t)(((unsigned __int128)a.carried * k + (k >> 1)) / hold_sum(n,1,"entrance opportunities"));
    return x ? x : 1;
}

static void entry_trial(Tube *a, bool enters, size_t base, Ratio *saving) {
    size_t k = (size_t)1 << HOLD_FRACTION, x = entry_rate(*a);
    Ratio z = enters ? hold_ratio_of(x, base) : hold_ratio_of(k - x, k - base);
    size_t up = hold_sum(saving->up, z.up, "an entry gain");
    size_t down = hold_sum(saving->down, z.down, "an entry cost");
    *saving = up > down ? (Ratio){up - down, 0} : (Ratio){0, down - up};
    if (enters) a->carried++;
    else a->missed++;
}

static size_t entry_condition(const Rings *r, size_t world) {
    return cadence(r->entry,r->gap,r->origin,r->pre,r->prior,world);
}

static void entry_observe(Rings *r, size_t outside, bool learn) {
    bool enters = outside == NONE;
    if (r->gap && learn && r->entry) (void)entry_condition(r,enters);
    if (r->gap && learn && !r->entry) {
        size_t p = r->prior;
        r->clock = nought_for(r->clock, &r->n_clocks, p + 1, sizeof *r->clock);
        EntryClock *e = &r->clock[p];
        /* Before its first return a cue needs no children. */
        if (e->total.carried) {
            size_t base = entry_rate(e->total), i = hold_places(r->gap);
            e->after = nought_for(e->after, &e->after_cap, r->pre + 1, sizeof *e->after);
            e->age = nought_for(e->age, &e->age_cap, i + 1, sizeof *e->age);
            entry_trial(e->after + r->pre, enters, base, &e->pair_saving);
            entry_trial(e->age + i, enters, base, &e->age_saving);
        }
        if (enters) e->total.carried++;
        else e->total.missed++;
    }
    r->pre = r->gap ? r->prior + 1 : 0;
    r->prior = outside;
    r->gap = enters ? 0 : hold_sum(r->gap, 1, "an interval outside a band");
    r->origin |= enters;
}

static void entry_inside(Rings *r, bool learn) {
    if (r->timed && (r->gap || !r->origin)) entry_observe(r,NONE,learn);
}

static size_t entry_forecast(const Rings *r) {
    /* A self-supplied cue cannot corroborate its own invitation.
     * Before the first crossing the interval is still provisional.
     * Bound that invitation by the rate for the phase alone. */
    if (r->entry && r->composed && r->gap && !r->origin) {
        size_t width = hold_places(r->gap), peak = r->entry->peak;
        size_t phase = (width >= peak)+(size_t)(width > peak);
        size_t prior = exposure(&r->entry->rate,&phase,1,NONE,NULL);
        size_t fine = entry_condition(r,NONE);
        return prior < fine ? prior : fine;
    }
    /* At the very first cue a prompt supplies neither its predecessor
     * nor the time of the preceding turn. Marginalise both missing
     * coordinates using the observed entrances after this cue. */
    if (r->entry && !r->origin && r->gap == 1 && r->prior < r->o_cap) {
        size_t seen = r->o_seen[r->prior], began = r->o_began[r->prior];
        if (seen && seen >= began) return entry_rate((Tube){began,seen-began});
    }
    if (r->entry && r->gap) return entry_condition(r,NONE);
    if (!r->gap || r->prior >= r->n_clocks) return 0;
    const EntryClock *e = r->clock + r->prior;
    size_t i = hold_places(r->gap), k = (size_t)1 << HOLD_FRACTION;
    size_t price = hold_places(e->total.carried + e->total.missed) * k;
    size_t rate = entry_rate(e->total);
    if (e->pair_saving.up > price && r->pre < e->after_cap) {
        Tube a = e->after[r->pre];
        if (a.carried || a.missed) rate = entry_rate(a);
    }
    if (e->age_saving.up > price && i < e->age_cap) {
        Tube a = e->age[i];
        if (a.carried || a.missed) {
            size_t timed = entry_rate(a);
            if (timed < rate) rate = timed;
        }
    }
    return rate;
}

static bool rings_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    Rings *r = self;
    size_t K = r->kinds, P = r->first, total = 0, down = 0; /* the kinds are the symbols P to P + K - 1 */
    r->q_said = false;
    if (!r->n_ring || !r->n_figure) return false; /* nothing before a ring is kept and a figure founded */
    if (r->follows && r->closed == NONE) return false; /* the tier names whole turns and draws none */
    if (r->names && r->closed != NONE) return rings_says(r->names, tilt, n_sym, state); /* the tier says what follows a turn */
    if (r->closed == NONE && r->other != NONE && !rings_place(r) && !(r->other < r->o_cap && r->o_began[r->other]))
        return false; /* after a symbol no turn ever began after: no pixel, and no share to lend */
    size_t *drive = nought(K, sizeof *drive);
    mixed(r, drive), r->q_said = true;
    if (r->saying != NONE) memcpy(drive, r->q + r->saying * K, K * sizeof *drive); /* as she says a turn one figure is held for it */
    for (size_t x = 0; x < K; x++) total = hold_sum(total, drive[x], "the drives");
    while (hold_places(total >> down) > SPAN_PLACES - HOLD_FRACTION) down++; /* until one times 2^16 holds in a span */
    for (size_t x = 0; x < n_sym; x++) /* each kind's share, to 2^-16; nothing yet of a symbol past the kinds */
        tilt[x] = x - P < K ? ((drive[x - P] >> down) << HOLD_FRACTION) / (total >> down ? total >> down : 1) : 0;
    free(drive);
    *state = 0;
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (r->closed != NONE) { /* a turn has just closed: the symbols that followed its figure's turns, and a pixel as often as one
                              * followed them. One she said had one figure; one she heard, every figure by what it scored */
        size_t followed = rings_exits(r, r->ended, r->ended_n, tilt, n_sym);
        for (size_t x = P; x - P < K && x < n_sym && followed; x++) tilt[x] = followed < one && !r->follows ? tilt[x] * (one - followed) / one : 0;
        if (r->reading && r->peer.share(r->peer.self, tilt, n_sym, r->unsupported)) followed = 1;
        if (followed) *state = 1;
    } else if (r->other != NONE && !rings_place(r)) { /* a symbol that is no pixel: a turn begins as often as one did after it */
        size_t began = r->other < r->o_cap ? r->o_began[r->other] : 0, seen = r->other < r->o_cap && r->o_seen[r->other] ? r->o_seen[r->other] : 1;
        if (r->timed) {
            size_t mass = 0;
            for (size_t x = P; x - P < K && x < n_sym; x++) mass += tilt[x];
            Quota q = {entry_forecast(r), mass, 0};
            for (size_t x = P; mass && x - P < K && x < n_sym; x++) tilt[x] = quota_take(&q, tilt[x]);
        } else for (size_t x = P; x - P < K && x < n_sym; x++) tilt[x] = tilt[x] * began / seen;
        *state = 1 + 1;
    }
    return true;
}

static void tier_sync(Rings *r) { /* the tier that names where the rings stand: their first kind, their cores, unsaid or not */
    if (r->names) r->names->first = r->first, r->names->crew = r->crew, r->names->unsaid = r->unsaid;
}

void rings_other(Rings *r, size_t sym, bool learns) {
    if (r->reading) return_turn(r, sym, learns);
    if (r->membrane) membrane_stream_sym(r->membrane, sym, learns);
    if (r->timed) entry_observe(r, sym, learns);
    if (r->names) tier_sync(r), rings_other(r->names, sym, learns);
    r->q_said = false;
    if (learns) {
        if (r->in_run) completed(r), r->runs++, r->in_run = false;
        others_room(r, sym), r->o_seen[sym]++, r->others++;
        r->cut += rings_place(r) != 0; /* it cut a turn short */
        if (r->closed != NONE && r->heard_close) named_more(&r->figure[r->closed].after, sym);
        if (r->wait_closed) r->wait[r->n_wait - 1].after = sym;
    }
    r->other = sym, r->closed = NONE, r->saying = NONE, r->wait_closed = false;
    for (size_t i = 0; i < r->n_ring; i++) r->ring[i].at = 0; /* it rests the rings: a turn begins at its first place after it */
    r->n_turn = 0, r->whole = r->n_ring != 0;
    r->undealt = true; /* the figures are dealt by it when they are next asked: in a text that is seldom */
}

void rings_follow(Rings *r, size_t sym) {
    if (r->names) tier_sync(r), rings_follow(r->names, sym);
    if (r->follows) { /* the tier that names reads a turn she says as one heeded, and names it so */
        rings_heed(r, sym);
        return;
    }
    if (sym >= r->kinds) {
        rings_other(r, sym, false);
        return;
    }
    if (r->reading) return_turn(r, NONE, false);
    entry_inside(r,false);
    size_t cue = r->other != NONE ? r->other : r->began;
    if (!rings_place(r)) r->began = r->unpaired && r->unnamed ? NONE : r->other;
    if (r->undealt) deal(r); /* by the symbol before it, while that is still held */
    r->other = r->closed = NONE;
    size_t F = r->n_figure;
    if (r->saying == NONE && r->n_ring && F) { /* she begins to say: a figure is held, picked from the weights as they stand */
        size_t *given = nought(F, sizeof *given), least = r->live[1], pop_mask = figure_pop_mask(r, cue), pop_any = 0;
        for (size_t f = 1; f < F; f++) least = r->live[(f << 1) + 1] < least ? r->live[(f << 1) + 1] : least;
        for (size_t f = 0; f < F; f++) {
            given[f] = ring_aligned(r->live[f << 1], r->live[(f << 1) + 1] - least);
            if (pop_mask && (r->figure[f].grade_mask & pop_mask) && given[f]) pop_any++;
        }
        if (pop_mask && pop_any) {
            for (size_t f = 0; f < F; f++)
                if (!(r->figure[f].grade_mask & pop_mask)) given[f] = 0;
        }
        if (r->membrane && r->membrane->episodes &&
            (!pop_mask || !pop_any || r->membrane->q_n_words || r->membrane->q_len || r->membrane->q_tok_len)) {
            size_t *mtilt = nought(F, sizeof *mtilt);
            if (membrane_query_figure_tilt(r->membrane, F, mtilt))
                for (size_t f = 0; f < F; f++)
                    given[f] = hold_product(given[f], mtilt[f], "a membrane figure tilt") >> HOLD_FRACTION;
            free(mtilt);
        }
        r->saying = simplex_pick_of(r->mouth, given, F);
        free(given);
    }
    moved(r, sym);
    if (turn(r, sym) != r->n_ring || !r->n_ring) return;
    size_t said = r->saying;
    (void)turn_above(r), r->whole = true, deal(r), r->saying = NONE;
    r->closed = said, r->ended_n = 0, r->heard_close = false; /* the figure she has just said: its name may follow */
    if (!r->n_figure) return;
    size_t *given = nought(r->n_figure, sizeof *given);
    for (size_t f = 0; f < r->n_figure; f++) given[f] = r->figure[f].weight >> HALF;
    r->saying = simplex_pick_of(r->mouth, given, r->n_figure);
    free(given);
}

void rings_rest(Rings *r) {
    if (r->reading) return_turn(r, NONE, false);
    if (r->membrane) membrane_stream_rest(r->membrane);
    r->gap = 0, r->origin = r->composed = false;
    if (r->names) rings_rest(r->names);
    r->q_said = false, r->whole = false, r->n_turn = 0, r->saying = NONE, r->other = r->closed = r->began = NONE, deal(r); }

void rings_named(Rings *r, const Met *as_heard, const Met *moved, const size_t *w, size_t *fin) {
    size_t F = r->n_figure, n = r->places;
    if (r->n_pool) r->t_pools = room_for(r->t_pools, &r->t_pools_cap, 1, sizeof *r->t_pools), r->t_pools[0] = NONE; /* no name */
    r->naming = true; /* each figure over its name's pool */
    const size_t *as = scored(r, 1, as_heard, w) + n * DRIVES + n;
    size_t *heard = nought((F + 1) << 1, sizeof *heard);
    memcpy(heard, as, ((F + 1) << 1) * sizeof *heard);
    memcpy(fin, scored(r, 1, moved, w) + n * DRIVES + n, ((F + 1) << 1) * sizeof *fin);
    r->framed = room_for(r->framed, &r->framed_cap, F + 1, sizeof *r->framed), better_frame(heard, fin, r->framed, F + 1), free(heard);
    r->naming = false;
}

void rings_heed(Rings *r, size_t sym) {
    if (r->names && !r->follows) tier_sync(r), rings_heed(r->names, sym);
    if (sym >= r->kinds) {
        rings_other(r, sym, false);
        return;
    }
    if (r->reading) return_turn(r, NONE, false);
    entry_inside(r,false);
    if (!rings_place(r)) r->began = r->unpaired && r->unnamed ? NONE : r->other;
    if (r->undealt) deal(r); /* by the symbol before it, while that is still held */
    r->other = r->closed = NONE, r->saying = NONE;
    size_t p = rings_place(r);
    if (r->zoned && r->n_ring && r->n_figure) { /* the turn kept, and the weights it was dealt as it began */
        if (!p) r->heed_w = room_for(r->heed_w, &r->heed_w_cap, (r->n_figure + 1) << 1, sizeof *r->heed_w), memcpy(r->heed_w, r->live, ((r->n_figure + 1) << 1) * sizeof *r->heed_w);
        r->heeded = room_for(r->heeded, &r->heeded_cap, p + 1, sizeof *r->heeded), r->heeded[p] = (Met){p, context(r), sym, 0};
    }
    moved(r, sym); /* each figure's weight steps by its share of the symbol, as the card scores a turn heard */
    if (turn(r, sym) != r->n_ring || !r->n_ring) return;
    if (r->whole && r->n_figure) { /* a whole turn closed: what each figure scored of it names it, and it joins none */
        size_t F = r->n_figure, c = 0;
        r->ended = room_for(r->ended, &r->ended_cap, (F << 1) + 1, sizeof *r->ended);
        memcpy(r->ended, r->live, (F << 1) * sizeof *r->ended), r->ended_n = F;
        if (r->zoned) { /* scored again whole, from the weights it was dealt, as heard and at zones about its own centre: the better */
            size_t n = r->places;
            if (r->peer.read) {
                r->reading = true, r->predicted = NONE;
                (void)r->peer.read(r->peer.self, r->heeded, n, r->ring[0].period, false);
            }
            if (r->membrane) {
                size_t *tx = nought(n, sizeof *tx);
                for (size_t i = 0; i < n; i++) tx[i] = r->heeded[i].kind;
                membrane_stream_turn(r->membrane, tx, n, r->ring[0].period, r->kinds, false);
                free(tx);
            }
            r->heeded_as = room_for(r->heeded_as, &r->heeded_as_cap, n, sizeof *r->heeded_as);
            memcpy(r->heeded_as, r->heeded, n * sizeof *r->heeded), heard_turn(r, r->heeded_as, n), zoned_turn(r, r->heeded, n);
            size_t *fin = nought((F + 1) << 1, sizeof *fin);
            if (r->apart) r->apart(r->apart_ctx, r->heeded_as, r->heeded, r->heed_w, fin); /* where another process holds the card */
            else rings_named(r, r->heeded_as, r->heeded, r->heed_w, fin);
            if (r->reading) r->unsupported = unsupported(r,fin,F);
            memcpy(r->ended, fin, (F << 1) * sizeof *r->ended), free(fin);
        }
        for (size_t f = 1; f < F; f++)
            if (above(r->ended[f << 1], r->ended[(f << 1) + 1], r->ended[c << 1], r->ended[(c << 1) + 1])) c = f;
        r->closed = c, r->heard_close = true;
    }
    (void)turn_above(r), r->whole = true, deal(r);
}

static void rings_heard(void *self, size_t sym) { /* the medium's symbols: P to P + K - 1 are the kinds */
    Rings *r = self;
    r->composed = false;
    if (sym - r->first < r->kinds) rings_hear(r, sym - r->first);
    else rings_other(r, sym, true);
}

static void rings_followed(void *self, size_t sym) {
    Rings *r = self;
    r->composed = true;
    sym - r->first < r->kinds ? rings_follow(r, sym - r->first) : rings_other(r, sym, false);
}

static void rings_heeded(void *self, size_t sym) {
    Rings *r = self;
    r->composed = false;
    sym - r->first < r->kinds ? rings_heed(r, sym - r->first) : rings_other(r, sym, false);
}
static void rings_rested(void *self) { rings_rest(self); }

static void gate_hears(void *self, size_t sym) { (void)self, (void)sym; }
static void gate_rests(void *self) { (void)self; }

static bool gate_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    const Rings *r = self;
    if (!r->n_ring || !r->n_figure || !r->others) return false;
    size_t pixel = NONE; /* one: a pixel is what cannot come; nought: another symbol */
    if (r->closed != NONE) {
        bool then = false, named = false;
        for (size_t c = r->ended_n ? 0 : r->closed, end = r->ended_n ? r->ended_n : r->closed + 1; c < end; c++)
            then |= r->figure[c].then != 0, named |= r->figure[c].after.len != 0;
        pixel = !then && named ? 1 : !named && then ? 0 : NONE, *state = 1;
    } else if (r->other != NONE && !rings_place(r)) {
        /* The contexts already know what the bare cue can begin. Return the
         * evidence against it as an odds ratio, not a second outright veto.
         * The forward share alone can only ever open the band further. */
        if (!r->relative || !r->gap || (!r->entry && r->prior >= r->n_clocks)) return false;
        size_t one = (size_t)1 << HOLD_FRACTION, x = 0, total = one;
        if (r->entry) {
            /* Bound the opening by what the clock earned. Keeping the
             * odds within each side leaves the texture to its reader. */
            Simplex *m = r->boundary;
            if (!m || m->laid.card) return false;
            simplex_flow(m);
            for (size_t p = 0; p < m->n_ports; p++)
                if (m->port_sym[p] - r->first < r->kinds) x += m->flow[p];
            total = m->wave;
        } else x = entry_rate(r->clock[r->prior].total);
        size_t q = entry_forecast(r);
        if (!q || q*total >= x*one) return false;
        size_t odds = q * (total - x) * one / (x * (one - q));
        /* If even the smallest positive odds open the band too far,
         * settle the clock directly on an ambiguous cue the writer
         * supplied. An exclusive predecessor of a turn already has
         * independent evidence of what comes next. */
        if (!odds && r->entry && r->boundary && r->composed && !r->origin &&
            r->other < r->o_cap && r->o_began[r->other] && simplex_mixed_entry(r->boundary,r->other)) {
            r->boundary->entry_room = q*total/one;
            r->boundary->entry_limit = true;
        }
        for (size_t x = 0; x < n_sym; x++)
            tilt[x] = x - r->first < r->kinds ? (odds ? odds : 1) : one;
        *state = 1 + 1;
        return true;
    }
    else
        pixel = r->cut ? NONE : 0, *state = 0;
    if (pixel == NONE) return false;
    for (size_t x = 0; x < n_sym; x++) tilt[x] = (x - r->first < r->kinds) == (pixel == 1) ? 0 : (size_t)1 << HOLD_FRACTION;
    return true;
}

static bool gate_held(void *self) {
    const Rings *r = self;
    return r->relative && r->closed == NONE && r->other != NONE && !rings_place(r);
}

Knower rings_gate(Rings *r) { return (Knower){r, gate_hears, gate_hears, gate_rests, gate_says, false, false, NULL, NULL, gate_held, NULL, NULL, NULL, NULL, NULL}; }

static bool rings_holds(void *self) { /* a figure held for the turn she is saying, the turn not closed */
    const Rings *r = self;
    return r->saying != NONE && r->closed == NONE;
}

Knower rings_knower(Rings *r) {
    if (r->names) (void)rings_knower(r->names);
    if (!r->knows) {
        r->knows = true, r->saying = NONE;
        lay(r); /* nothing heard yet: the mirror laid with the counts */
    }
    return (Knower){r, rings_heard, rings_followed, rings_rested, rings_says, true, true, rings_heeded, NULL, rings_holds, NULL, NULL, NULL, NULL, NULL};
}

void rings_hear(Rings *r, size_t sym) {
    size_t K = r->kinds, places = r->places, p = rings_place(r), k = context(r);
    if (sym >= K) refuse("a symbol past the kinds the rings were given");
    if (r->reading) return_turn(r, NONE, true);
    entry_inside(r,true);
    r->in_run = true, r->length++;
    if (r->names) tier_sync(r), rings_hear(r->names, sym); /* the tier hears first: a ring kept now is taken there after it */
    if (r->knows) {
        if (r->n_ring && !p) r->began = r->unpaired && r->unnamed ? NONE : r->other; /* a turn begins: after the symbol just heard, where that was no kind of hers */
        if (r->closed != NONE && r->heard_close) r->figure[r->closed].then++; /* a pixel followed the turn she heard at once */
        if (r->wait_closed) r->wait[r->n_wait - 1].then++;
        if (r->undealt) deal(r); /* by the symbol before it, while that is still held */
        r->other = r->closed = NONE, r->wait_closed = false;
        if (!r->unsaid) moved(r, sym);
        r->saying = NONE;
    }
    if (r->n_ring && r->whole) { /* kept for the carry, where the figures score the whole turn */
        r->turn = room_for(r->turn, &r->turn_cap, r->n_turn + 1, sizeof *r->turn);
        r->turn[r->n_turn++] = (Met){p, k, sym, 0};
    }
    r->heard++;
    bool tick = !r->n_ring && !r->follows;
    size_t square = hold_places(r->ticks), fill = (r->heard << 1) / (places * BAND); /* the coarse band's two kinds fill a cell */
    square *= square;
    while ((r->root + 1) * (r->root + 1) <= fill) r->root++;
    for (size_t limit = r->follows ? 0 : square < r->root ? square : r->root; r->n_tried < limit; r->n_tried++) { /* the periods tried grow */
        r->tried = room_for(r->tried, &r->tried_cap, r->n_tried + 1, sizeof *r->tried);
        size_t period = r->n_tried + 1;
        r->tried[r->n_tried] = (Tried){period, 0, 0, nought(hold_product(hold_product(period, places, "a table"), BAND, "a table"), sizeof(size_t))};
    }
    for (size_t i = 0; i < r->n_tried; i++) /* the coarse band, whether the place is lit, at the period's phase and the kept rings' place */
        r->tried[i].count[(r->tried[i].at * places + p) * BAND + ((sym ^ (sym >> 1)) >> (r->bands - 1) & 1)]++, r->tried[i].n++;
    if (turn(r, sym) == r->n_ring && r->n_ring) { /* a whole turn closed */
        if (r->whole) wait_turn(r);
        tick = turn_above(r) == r->n_above && !r->follows;
        r->whole = true;
        deal(r);
    }
    if (tick) {
        r->ticks++;
        for (size_t i = 0; i < r->n_tried; i++) r->tried[i].at = (r->tried[i].at + 1) % r->tried[i].period;
    }
    if (!(r->heard & (r->heard - 1)) && !r->follows) keep(r);
}

size_t rings_write(Rings *r, size_t *out) {
    if (!r->n_figure) return 0;
    size_t K = r->kinds, W = sizeof(size_t), cp = by_place_room(r) / W, cc = by_context_room(r) / W, N = r->nodes, BC = r->band_contexts;
    size_t fp_n = fig_place_room(r) / W, fc_n = fig_context_room(r) / W, H = ring_held(r->ringed);
    size_t *given = nought(r->n_figure, sizeof *given);
    for (size_t c = 0; c < r->n_figure; c++) given[c] = r->figure[c].weight >> HALF;
    size_t c = simplex_pick_of(r->mouth, given, r->n_figure);
    free(given);
    /* the ground's counts and the held figure's, brought back from the card */
    size_t gk_n = by_coarse_room(r) / W, fk_n = fig_coarse_room(r) / W;
    size_t *gp = back(r, cp + cc + fp_n + fc_n + gk_n + fk_n + K + N * BAND), *gc = gp + cp, *fp = gc + cc, *fc = fp + fp_n, *gk = fc + fc_n, *fk = gk + gk_n;
    size_t *q = fk + fk_n, *room = q + K;
    card_get(r->card, gp, r->on.g_place, cp * W), card_get(r->card, gc, r->on.g_context, cc * W);
    card_get(r->card, fp, r->on.f_place + c * fp_n * W, fp_n * W), card_get(r->card, fc, r->on.f_context + c * fc_n * W, fc_n * W);
    if (gk_n) card_get(r->card, gk, r->on.g_coarse, gk_n * W), card_get(r->card, fk, r->on.f_coarse + c * fk_n * W, fk_n * W);
    for (size_t i = 0; i < r->places; i++) {
        size_t p = cell_place(r, rings_place(r)), z = cell_coarse(r, rings_place(r));
        RingTables g = {gk_n ? gk+z*N*BAND : NULL,gp+p*N*BAND,gc+p*BC*N*BAND};
        RingTables fig = {gk_n ? fk+z*H*BAND : NULL,fp+p*H*BAND,fc+p*fig_contexts(r)*H*BAND};
        prepare_at(r,g,context(r));
        ring_distribution(r->base,fig,K,r->bands,room,q);
        out[i] = simplex_pick_of(r->mouth, q, K);
        (void)turn(r, out[i]);
    }
    (void)turn_above(r), deal(r);
    return r->places;
}

/* Ring scratch belongs to this reader, even on a caller-owned surface.
 * Keep the same inventory for construction, transfer and destruction. */
static void surface_scratch(Rings *r, bool open) {
    RingOps *o = &r->on;
    size_t *work[] = {&o->turn,&o->weight,&o->chosen,&o->share,&o->below,&o->whole,&o->mantissa,
                      &o->moves,&o->fin,&o->drive,&o->ground,&o->part,&o->parts,&o->f_pool,&o->t_pool};
    for (size_t i = 0; i < sizeof work / sizeof *work; i++) {
        if (open) *work[i] = card_span(r->card);
        else card_unspan(r->card,*work[i]);
    }
}

static void close_surface(Rings *r) {
    unlay(r);
    surface_scratch(r,false);
    if (r->stands_in) card_close(r->card);
}

void rings_init(Rings *r, size_t kinds, Simplex *mouth, Card *card) {
    memset(r, 0, sizeof *r);
    r->kinds = kinds, r->mouth = mouth, r->stands_in = !card, r->card = card ? card : card_here();
    card_load(r->card, "ring", ring_lanes);
    surface_scratch(r,true);
    lay(r);
}

void rings_name(Rings *r) {
    Rings *t = r->names = nought(1, sizeof *t);
    rings_init(t, r->kinds, r->mouth, r->stands_in ? NULL : r->card), t->zoned = t->by_name = t->follows = true, t->fine = r->fine, tier_sync(r);
    for (size_t i = 0; i < r->n_ring; i++) adopt(t, r->ring[i].period, r->ring[i].at, false);
    for (size_t i = 0; i < r->n_above; i++) adopt(t, r->above[i].period, r->above[i].at, true);
}

void rings_surface(Rings *r, Card *card) {
    if (r->names) rings_surface(r->names, card);
    if (r->card == card || (!card && r->stands_in)) return;
    RingOps *o = &r->on;
    size_t gp = by_place_room(r), gc = by_context_room(r), fp = r->laid * fig_place_room(r), fc = r->laid * fig_context_room(r);
    size_t gk = r->zones_c ? by_coarse_room(r) : 0, fk = r->laid * fig_coarse_room(r);
    size_t pp = r->pools_laid * fig_place_room(r), pc = r->pools_laid * fig_context_room(r), pk = r->zones_c ? r->pools_laid * fig_coarse_room(r) : 0;
    unsigned char *b = malloc(gp + gc + fp + fc + gk + fk + 1), *p = malloc(pp + pc + pk + 1);
    card_get(r->card, b, o->g_place, gp), card_get(r->card, b + gp, o->g_context, gc);
    card_get(r->card, b + gp + gc, o->f_place, fp), card_get(r->card, b + gp + gc + fp, o->f_context, fc);
    if (gk) card_get(r->card, b + gp + gc + fp + fc, o->g_coarse, gk), card_get(r->card, b + gp + gc + fp + fc + gk, o->f_coarse, fk);
    if (pp) card_get(r->card, p, o->p_place, pp), card_get(r->card, p + pp, o->p_context, pc); /* and the names' pools */
    if (pk) card_get(r->card, p + pp + pc, o->p_coarse, pk);
    close_surface(r); /* counts copied above, the old allocations can retire */
    r->stands_in = !card, r->card = card ? card : card_here();
    card_load(r->card, "ring", ring_lanes);
    surface_scratch(r,true);
    size_t *span[] = {&o->f_place, &o->f_context, &o->p_place, &o->p_context, &o->p_coarse};
    for (size_t k = 0; k < sizeof span / sizeof *span; k++) *span[k] = card_span(r->card);
    o->g_place = card_alloc(r->card, gp), o->g_context = card_alloc(r->card, gc);
    card_hold(r->card, o->f_place, fp), card_hold(r->card, o->f_context, fc);
    card_put(r->card, o->g_place, b, gp), card_put(r->card, o->g_context, b + gp, gc);
    card_put(r->card, o->f_place, b + gp + gc, fp), card_put(r->card, o->f_context, b + gp + gc + fp, fc);
    o->zones_c = r->zones_c;
    if (gk) {
        o->g_coarse = card_alloc(r->card, gk), o->f_coarse = card_span(r->card), card_hold(r->card, o->f_coarse, fk);
        card_put(r->card, o->g_coarse, b + gp + gc + fp + fc, gk), card_put(r->card, o->f_coarse, b + gp + gc + fp + fc + gk, fk);
    }
    if (pp) card_hold(r->card, o->p_place, pp), card_hold(r->card, o->p_context, pc), card_put(r->card, o->p_place, p, pp), card_put(r->card, o->p_context, p + pp, pc);
    if (pk) card_hold(r->card, o->p_coarse, pk), card_put(r->card, o->p_coarse, p + pp + pc, pk);
    card_wait(r->card);
    free(b), free(p);
}

void rings_free(Rings *r) {
    for (size_t i = 0; i < r->n_clocks; i++) free(r->clock[i].after), free(r->clock[i].age);
    free(r->clock);
    if (r->names) rings_free(r->names), free(r->names), r->names = NULL;
    figures_free(r), tried_free(r), close_surface(r);
    for (size_t i = 0; i < r->n_ring; i++) free(r->ring[i].line);
    free(r->ring), free(r->above), free(r->tried), free(r->figure), free(r->factorial.at), free(r->turn), free(r->back), free(r->zeros);
    free(r->k_place), free(r->k_context), free(r->kf_place), free(r->kf_context), free(r->k_coarse), free(r->kf_coarse), free(r->live), free(r->q), free(r->rooms), free(r->base);
    free(r->ended), free(r->o_seen), free(r->o_began), free(r->waiting), free(r->wait), free(r->heeded), free(r->heed_w);
    free(r->as_heard), free(r->heeded_as), free(r->framed), free(r->pool_of), free(r->f_pools), free(r->t_pools);
    memset(r, 0, sizeof *r);
}

/* ---- counters ------------------------------------------------------------------------------------------------------------ */

static Word *word_of(Counters *c) { return &c->place[c->here]; }

void counters_enter(Counters *c, size_t k) {
    if (k >= c->n_place) {
        size_t cap = room_past(k + 1);
        c->place = resized(c->place, cap, sizeof *c->place);
        memset(c->place + c->n_place, 0, (cap - c->n_place) * sizeof *c->place);
        c->n_place = cap;
    }
    c->here = k;
    if (!c->place[k].at) c->place[k].at = nought(c->kinds, sizeof *c->place[k].at);
}

void counters_init(Counters *c, size_t kinds) {
    memset(c, 0, sizeof *c);
    c->kinds = kinds, c->count = nought(kinds, sizeof *c->count), c->pair = nought(hold_product(kinds, kinds, "the pairs"), sizeof *c->pair);
    c->ahead = nought(hold_product(kinds, kinds, "the pairs"), sizeof *c->ahead), c->level = nought(kinds * kinds, sizeof *c->level);
    c->opens = nought(kinds + kinds, sizeof *c->opens), c->shuts = c->opens + kinds;
    c->opened_at = nought(kinds + kinds, sizeof *c->opened_at), c->closed_at = c->opened_at + kinds;
    counters_enter(c, 0);
}

static void tables_free(Counters *c) {
    for (size_t j = 0; j < c->n_tried; j++) free(c->pair[c->tried[j]].table), c->pair[c->tried[j]].table = NULL;
    c->n_tried = 0;
}

void counters_free(Counters *c) {
    tables_free(c);
    free(c->count), free(c->pair), free(c->ahead), free(c->level), free(c->tried), free(c->factorial.at);
    for (size_t k = 0; k < c->n_place; k++) {
        Word *w = &c->place[k];
        for (size_t j = 0; j < w->n_grave; j++) free(w->grave[j].at);
        free(w->at), free(w->word), free(w->grave);
    }
    free(c->place), free(c->letter), free(c->opens), free(c->rows), free(c->tilts), free(c->tilted), free(c->opened_at);
    memset(c, 0, sizeof *c);
}

/* Every pair's level moves on a symbol at the place: its kind is heard once more there, and a pair stands as far above its
 * start or below as its two kinds' counts there are apart. The symbol's own row is read against every other kind's count at
 * once, the kinds in order beside each other (its row against itself only ever records its own count, read by no pair). */
static void move(Counters *c, size_t sym) {
    size_t K = c->kinds, *at = word_of(c)->at, a = ++at[sym], *ahead = c->ahead + sym * K, *level = c->level + sym * K;
    for (size_t other = 0; other < K; other++) {
        size_t o = at[other], d = a > o ? a - o : 0, l = a > o ? 0 : a;
        ahead[other] = d > ahead[other] ? d : ahead[other], level[other] = l > level[other] ? l : level[other];
    }
}

size_t counters_reach(const Counters *c, size_t a, size_t b) { return c->ahead[a * c->kinds + b] + c->ahead[b * c->kinds + a]; }

static size_t pair_most(const Counters *c, size_t a, size_t b) {
    size_t x = c->level[a * c->kinds + b], y = c->level[b * c->kinds + a];
    return x > y ? x : y;
}

size_t counters_letter_as(Counters *c, size_t sym, size_t heard) {
    if (sym >= c->kinds) return 0;
    if (!c->as_of) return c->opens[sym] ? 1 : c->shuts[sym] ? 1 + 1 : 0;
    while (atomic_load_explicit(&c->beside, memory_order_acquire) && atomic_load_explicit(&c->weighed, memory_order_acquire) < heard) sched_yield();
    size_t o = atomic_load_explicit(&c->opened_at[sym], memory_order_relaxed), s = atomic_load_explicit(&c->closed_at[sym], memory_order_relaxed);
    return o && o <= heard ? 1 : s && s <= heard ? 1 + 1 : 0;
}

size_t counters_innermost(const Counters *c) {
    const Word *w = &c->place[c->here];
    return w->n_word ? w->word[w->n_word - 1].letter + 1 : 0;
}

size_t counters_guard(const Counters *c, size_t sym) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!c->n_letters || sym >= c->kinds || !c->shuts[sym] || c->here >= c->n_place) return one;
    const Word *w = &c->place[c->here];
    size_t letter = c->shuts[sym] - 1;
    if (w->n_word) return w->word[w->n_word - 1].letter == letter ? one : 0;
    if (!c->rows) return one;
    size_t empty = c->rows[sym], total = 0;
    for (size_t r = 0; r <= c->n_letters; r++) total += c->rows[r * c->kinds + sym];
    size_t rate = (size_t)(((unsigned __int128)(empty + 1) << HOLD_FRACTION) / (total + 1));
    return rate ? rate : 1;
}

static size_t last_open(const Word *w, size_t letter) { /* where the word's last such letter is; the word's length for none */
    for (size_t k = w->n_word; k-- > 0;)
        if (w->word[k].letter == letter) return k;
    return w->n_word;
}

/* The places a letter lasts before it is let go: the first at which the closed that lasted as many are no more than the never
 * closed. */
static void weigh(Letter *l) {
    size_t tail = 0, p = SPAN_PLACES + 1;
    while (p > 0 && tail + l->lasted[p] <= l->gone) tail += l->lasted[p], p--;
    l->let_go_at = p + 1;
}

static Graves *graves(Word *w, size_t letter) { /* the place's let go of a letter, with room for every letter */
    if (letter >= w->n_grave) {
        size_t n = letter + 1;
        w->grave = resized(w->grave, n, sizeof *w->grave);
        memset(w->grave + w->n_grave, 0, (n - w->n_grave) * sizeof *w->grave), w->n_grave = n;
    }
    return &w->grave[letter];
}

static void bury(Counters *c, Open o) { /* a letter never closed */
    Word *w = word_of(c);
    Graves *g = graves(w, o.letter);
    g->at = room_for(g->at, &g->cap, g->n + 1, sizeof *g->at);
    g->at[g->n++] = (Gone){o.opened, hold_places(w->clock - o.opened)};
    c->letter[o.letter].gone++, weigh(&c->letter[o.letter]);
}

/* The word moves on a symbol. As she hears (learns), how long letters last is counted and letters are let go. */
static void say(Counters *c, size_t sym, bool learns) {
    Word *w = word_of(c);
    size_t now = w->clock;
    if (c->opens[sym]) {
        w->word = room_for(w->word, &w->word_cap, w->n_word + 1, sizeof *w->word);
        w->word[w->n_word++] = (Open){c->opens[sym] - 1, now};
    } else if (c->shuts[sym]) {
        Letter *l = &c->letter[c->shuts[sym] - 1];
        Graves *g = graves(w, c->shuts[sym] - 1);
        size_t at = last_open(w, c->shuts[sym] - 1);
        if (at < w->n_word && (!learns || !g->n || g->at[g->n - 1].opened < w->word[at].opened)) {
            while (w->n_word - 1 > at) { /* the letters above it were never closed */
                w->n_word--;
                if (learns) bury(c, w->word[w->n_word]), c->seen_through++;
            }
            w->n_word--;
            if (learns) l->lasted[hold_places(now - w->word[w->n_word].opened)]++, weigh(l);
        } else if (learns && g->n) { /* its letter was let go: taken back, a place past where it was let go at most */
            Gone d = g->at[--g->n];
            size_t p = hold_places(now - d.opened);
            l->gone--, l->lasted[p < d.places + 1 ? p : d.places + 1]++, weigh(l), c->taken_back++;
        } else if (learns) c->alone++;
    }
    for (size_t k = 0; k < w->n_word;) {
        Open o = w->word[k];
        if (hold_places(now - o.opened) < c->letter[o.letter].let_go_at) {
            k++;
            continue;
        }
        memmove(w->word + k, w->word + k + 1, (w->n_word - k - 1) * sizeof *w->word), w->n_word--;
        if (learns) bury(c, o), c->let_go++;
    }
}

static void join(Counters *c, size_t pair) { /* a kept pair joins the word, and the word's counts are laid anew */
    size_t K = c->kinds;
    c->letter = room_for(c->letter, &c->letters_cap, c->n_letters + 1, sizeof *c->letter);
    Letter *l = &c->letter[c->n_letters++];
    memset(l, 0, sizeof *l), l->pair = pair, l->let_go_at = 1;
    c->opens[pair / K] = c->shuts[pair % K] = c->n_letters;
    atomic_store_explicit(&c->opened_at[pair / K], c->heard, memory_order_relaxed);
    atomic_store_explicit(&c->closed_at[pair % K], c->heard, memory_order_relaxed);
    free(c->rows), c->rows = nought((c->n_letters + 1) * K, sizeof *c->rows);
}

/* A word ages on a reading as well as a lesson. Retire its stale
 * openings on the same clock without training on their expiry. */
void counters_follow(Counters *c, size_t sym) {
    word_of(c)->clock++;
    move(c, sym), say(c, sym, false);
}

void counters_rest(Counters *c) {
    Word *w = word_of(c);
    memset(w->at, 0, c->kinds * sizeof *w->at), w->n_word = 0;
}

void counters_tilts(const Counters *c, size_t *tilt) {
    size_t K = c->kinds, one = (size_t)1 << HOLD_FRACTION;
    for (size_t x = 0; x < K; x++) tilt[x] = one;
    if (!c->n_letters) return;
    size_t *whole = nought(K + K + K, sizeof *whole), *low = whole + K, *at = low + K;
    for (size_t x = 0; x < K; x++) at[x] = one / K;
    for (size_t r = 0; r <= c->n_letters; r++)
        for (size_t x = 0; x < K; x++) whole[x] += c->rows[r * K + x];
    ring_share(whole, at, K, low), ring_above_nought(low, K);
    ring_share(c->rows + counters_innermost(c) * K, low, K, at);
    for (size_t x = 0; x < K; x++) tilt[x] = (at[x] << HOLD_FRACTION) / low[x];
    if (c->banded) {
        /* A delimiter can change the odds of entering a band. It
         * has no observation of the position inside a turn. Preserve
         * the conditional proportions there, by taking the ratio of
         * sums before division. Separate roundoff had given every
         * nonzero level zero support after a sitting of prose. */
        size_t a = 0, b = 0;
        for (size_t x = 0; x < K; x++) if (x-c->first < c->banded) a += at[x], b += low[x];
        if (!b) refuse("a counter without its band");
        size_t rate = (a << HOLD_FRACTION) / b;
        for (size_t x = 0; x < K; x++) if (x-c->first < c->banded) tilt[x] = rate;
    }
    free(whole);
}

void counters_hear(Counters *c, size_t sym) {
    size_t K = c->kinds;
    if (sym >= K) refuse("a symbol past the kinds the counters were given");
    c->heard++, word_of(c)->clock++;
    if (word_of(c)->clock > c->longest) c->longest = word_of(c)->clock;
    const size_t *at = word_of(c)->at;
    for (size_t j = 0; j < c->n_tried; j++) { /* every pair tried counts the symbol at its level, before the level moves: its start
                                                * and above first, then below */
        Counter *p = &c->pair[c->tried[j]];
        size_t lesser = at[c->tried[j] / K], greater = at[c->tried[j] % K];
        if (p->table) p->table[(lesser >= greater ? lesser - greater : c->bound + greater - lesser) * K + sym]++, p->counted++;
    }
    c->count[sym]++;
    move(c, sym);
    if (c->rows) c->rows[counters_innermost(c) * K + sym]++; /* counted at the innermost letter, before the word moves */
    say(c, sym, true);
    for (size_t j = 0; j < c->n_tried; j++) { /* a pair past the bound its table was laid over is tried no more */
        Counter *p = &c->pair[c->tried[j]];
        if (p->table && counters_reach(c, c->tried[j] / K, c->tried[j] % K) > c->bound) free(p->table), p->table = NULL;
    }
    if (c->heard & (c->heard - 1)) return;
    /* what she has heard has doubled: the pairs tried are weighed, and the pairs within the new bound are tried */
    size_t name = (hold_places(K * (K - 1) >> 1) + hold_places(c->heard)) << HOLD_FRACTION, rows = c->bound + c->bound + 1;
    size_t *cell = nought(K, sizeof *cell);
    for (size_t j = 0; j < c->n_tried; j++) {
        Counter *p = &c->pair[c->tried[j]];
        if (!p->table || p->kept_at || !p->counted) continue;
        size_t with = 0;
        memset(cell, 0, K * sizeof *cell);
        for (size_t r = 0; r < rows; r++) {
            with = hold_sum(with, said(&c->factorial, p->table + r * K, K), "a table's places");
            for (size_t x = 0; x < K; x++) cell[x] += p->table[r * K + x];
        }
        if (said(&c->factorial, cell, K) <= with + name) continue;
        p->kept_at = c->heard;
        size_t a = c->tried[j] / K, b = c->tried[j] % K; /* a kind is a letter of the first pair kept with it */
        if (!c->opens[a] && !c->shuts[a] && !c->opens[b] && !c->shuts[b]) join(c, c->tried[j]);
    }
    free(cell);
    tables_free(c);
    c->bound = hold_places(c->longest); /* a level wanders over a place's own stream: the places of the longest one's */
    for (size_t a = 0; a < K; a++)
        for (size_t b = a + 1; b < K; b++) {
            Counter *p = &c->pair[a * K + b];
            if (counters_reach(c, a, b) > c->bound || pair_most(c, a, b) < c->bound * c->bound) continue;
            p->table = nought((c->bound + c->bound + 1) * K, sizeof *p->table), p->counted = 0;
            c->tried = room_for(c->tried, &c->tried_cap, c->n_tried + 1, sizeof *c->tried);
            c->tried[c->n_tried++] = a * K + b;
        }
    atomic_store_explicit(&c->weighed, c->heard, memory_order_release); /* the letters as of it, for a reader beside */
}

/* ---- steps --------------------------------------------------------------------------------------------------------------- */

#define FIELD ((((span)1) << RING_PLACES) - 1)

static span ring_closed(span x) { /* x on the ring: its places past the ring's fall back on it */
    x = (x & FIELD) + (x >> RING_PLACES);
    return x >= FIELD ? x - FIELD : x;
}

/* A product on the ring, with no place dropped: the whole product in two spans, the processor's one multiplication, its places
 * past the ring's falling back on it once (each part is below the ring's places and their sum below a span's). */
static span ring_times(span a, span b) {
    unsigned __int128 p = (unsigned __int128)a * b;
    return ring_closed((span)(p & FIELD) + (span)(p >> RING_PLACES));
}

static span ring_less(span a, span b) { return a >= b ? a - b : a + FIELD - b; }

static span ring_inverse(span a) { /* a to the ring's places less two: one over it, the ring having no factor */
    span r = 1;
    for (span e = FIELD - 1 - 1; e; e >>= 1, a = ring_times(a, a))
        if (e & 1) r = ring_times(r, a);
    return r;
}

/* Equations with a fixed alphabet never change in place. A reading
 * inserts or withdraws a whole row. During a load, intern identical
 * ordered pairs of column and coefficient in a balanced tree. The
 * index dies before a row can be withdrawn. The row's owners keep
 * their own predictions, evidence, positions and lifetimes. */
typedef struct SharedRow {
    _Atomic(size_t) owners;
    Term term[];
} SharedRow;

typedef struct { size_t n, height, side[1+1]; SharedRow *row; } Pivot;
typedef struct { Pivot *by; size_t n, room, root; Vector scratch; } Catalogue;

static void vector_free(Vector *v) {
    if (!v->source) free(v->term);
    else if (atomic_fetch_sub_explicit(&v->source->owners,1,memory_order_acq_rel) == 1) free(v->source);
    *v = (Vector){0};
}

static size_t height(Pivot *p, size_t i) {
    size_t l = p[p[i].side[0]].height, r = p[p[i].side[1]].height;
    return p[i].height = (l < r ? r : l)+1;
}

static size_t rotate(Pivot *p, size_t i, size_t side) {
    size_t child = p[i].side[side];
    p[i].side[side] = p[child].side[1-side], p[child].side[1-side] = i;
    height(p,i), height(p,child);
    return child;
}

static size_t record_row(Catalogue *c, size_t at, size_t bytes, Vector *out) {
    Pivot *p = c->by;
    const Vector *v = &c->scratch;
    if (!at) {
        at = ++c->n;
        SharedRow *r = nought(1,hold_sum(sizeof *r,bytes,"an equation"));
        r->owners = 1;
        memcpy(r->term,v->term,bytes);
        p[at] = (Pivot){.n=v->n, .height=1, .row=r};
        out->term = r->term, out->source = r;
        return at;
    }
    SharedRow *r = p[at].row;
    if (v->n == p[at].n && !memcmp(v->term,r->term,bytes)) {
        r->owners++;
        out->term = r->term, out->source = r;
        return at;
    }
    size_t k = v->n == p[at].n ? (size_t)(memcmp(v->term,r->term,bytes)>0) : (size_t)(v->n>p[at].n);
    size_t j = p[at].side[k] = record_row(c,p[at].side[k],bytes,out);
    height(p,at);
    if (p[j].height <= p[p[at].side[1-k]].height+1) return at;
    if (p[p[j].side[1-k]].height > p[p[j].side[k]].height) p[at].side[k] = rotate(p,j,1-k);
    return rotate(p,at,k);
}

static void read_equation(Io *io, Catalogue *c, Vector *v) {
    io_size(io,&v->n);
    if (!v->n) return;
    size_t bytes = hold_product(v->n,sizeof *v->term,"an equation");
    Vector *x = &c->scratch;
    x->n = v->n, x->term = room_for(x->term,&x->cap,v->n,sizeof *x->term);
    io_bytes(io,x->term,bytes);
    c->by = room_for(c->by,&c->room,c->n+1+1,sizeof *c->by);
    if (!c->n) c->by[0] = (Pivot){0};
    c->root = record_row(c,c->root,bytes,v);
}

static void vector_push(Vector *v, size_t col, span val) { /* at its end: a column past every one it holds */
    if (!val) return;
    v->term = room_for(v->term, &v->cap, v->n + 1, sizeof *v->term);
    v->term[v->n++] = (Term){col, val};
}

static void vector_add(Vector *v, size_t col, span val) { /* anywhere: the column's value more by val */
    size_t at = 0;
    while (at < v->n && v->term[at].col < col) at++;
    if (at < v->n && v->term[at].col == col) {
        v->term[at].val = ring_closed(v->term[at].val + val);
        if (!v->term[at].val) memmove(v->term + at, v->term + at + 1, (v->n - at - 1) * sizeof *v->term), v->n--;
        return;
    }
    if (!val) return;
    v->term = room_for(v->term, &v->cap, v->n + 1, sizeof *v->term);
    memmove(v->term + at + 1, v->term + at, (v->n - at) * sizeof *v->term);
    v->term[at] = (Term){col, val}, v->n++;
}

static Vector vector_copy(const Vector *v) {
    Vector out = {0};
    out.term = room_for(NULL, &out.cap, v->n, sizeof *out.term);
    if (v->n) memcpy(out.term, v->term, v->n * sizeof *v->term);
    out.n = v->n;
    return out;
}

static span vector_at(const Vector *v, size_t col) {
    for (size_t i = 0; i < v->n && v->term[i].col <= col; i++)
        if (v->term[i].col == col) return v->term[i].val;
    return 0;
}

static bool vector_same(const Vector *a, const Vector *b) {
    if (a->n != b->n) return false;
    for (size_t i = 0; i < a->n; i++)
        if (a->term[i].col != b->term[i].col || a->term[i].val != b->term[i].val) return false;
    return true;
}

/* v less c times the row, in v's own room: the terms from the row's first column on (at `from` or past it) are moved up by the
 * row's length, and the two merged down into their place, which a term is written to only after it has been read. */
static void vector_take_from(Vector *v, span c, const Vector *row, size_t from) {
    size_t m = row->n, w;
    if (!m || !c) return;
    while (from < v->n && v->term[from].col < row->term[0].col) from++; /* the terms before the row's first column stay */
    if (m == 1 && from < v->n && v->term[from].col == row->term[0].col) {
        span delta = row->term[0].val == 1 ? c : ring_times(c,row->term[0].val);
        v->term[from].val = ring_less(v->term[from].val,delta);
        if (!v->term[from].val) {
            v->n--;
            memmove(v->term+from,v->term+from+1,(v->n-from)*sizeof *v->term);
        }
        return;
    }
    v->term = room_for(v->term, &v->cap, v->n + m, sizeof *v->term);
    Term *t = v->term, *rest = t + from + m;
    size_t n = v->n - from, i = 0, j = 0;
    memmove(rest, t + from, n * sizeof *t);
    for (w = from; j < m;) {
        span val;
        size_t col;
        if (i < n && rest[i].col < row->term[j].col) col = rest[i].col, val = rest[i].val, i++;
        else if (i == n || row->term[j].col < rest[i].col) col = row->term[j].col, val = ring_less(0, ring_times(c, row->term[j].val)), j++;
        else col = rest[i].col, val = ring_less(rest[i].val, ring_times(c, row->term[j].val)), i++, j++;
        if (val) t[w++] = (Term){col, val};
    }
    /* Everything beyond the last column of the other row is intact. */
    if (i < n) memmove(t+w,rest+i,(n-i)*sizeof *t);
    v->n = w+(n-i);
}

static void vector_take(Vector *v, span c, const Vector *row) { vector_take_from(v, c, row, 0); }

/* What is left of v when every equation of the try has been taken from it, in the order of their first columns. An equation's
 * first column is past every column of those before it, and a take changes no term before it: so v's terms are walked once, each
 * met by the first equation whose first column is not before it (found by halving), taken where the two are the same column. */
static void reduce_by(const Vector *row, size_t rows, Vector *v, const Vector *made, Vector *trace) {
    for (size_t at = 0, r = 0; at < v->n && r < rows;) {
        size_t col = v->term[at].col, lo = r, hi = rows;
        while (lo < hi) {
            size_t mid = lo + ((hi - lo) >> 1);
            if (row[mid].term[0].col < col) lo = mid + 1;
            else hi = mid;
        }
        if (lo == rows) break;
        if (row[lo].term[0].col == col) {
            span c = v->term[at].val;
            vector_take_from(v,c,row+lo,at);
            if (trace) vector_take(trace,c,made+lo);
            r = lo+1;
        } else at++, r = lo;
    }
}

static void reduced(const Try *t, Vector *v) { reduce_by(t->row,t->n_rows,v,NULL,NULL); }

size_t steps_column(const Steps *s, size_t place, size_t segment, size_t kind) { return (place * STEP_SEGMENTS + segment) * s->kinds + kind; }

/* The pairs met: where (z, r) stands among them in order, by halving; the pair, or one never met (read, made at nought); and the
 * pair's number, made on its first meeting. When kinds <= STEPS_GRID, a derived O(1) grid and dead/spent bitset mirror them. */
static bool pair_skipped(const Reveals *pair) {
    return pair->dead || ((pair->n_tries || pair->n_ended) && !pair->live && !pair->n_pending);
}

static void pair_cache_sync(Steps *s, size_t idx) {
    if (!s->pair_idx) { s->skip_gen++; return; }
    const Reveals *p = &s->pair[idx];
    size_t K = s->pair_grid_k;
    if (p->rest >= K || p->reveal >= K) { s->skip_gen++; return; }
    size_t cell = p->rest * K + p->reveal, bit = (size_t)1 << (cell % SPAN_PLACES);
    bool was = (s->pair_skip[cell / SPAN_PLACES] & bit) != 0, now = pair_skipped(p);
    s->pair_idx[cell] = idx;
    if (now) s->pair_skip[cell / SPAN_PLACES] |= bit;
    else s->pair_skip[cell / SPAN_PLACES] &= ~bit;
    if (was != now) s->skip_gen++;
}

static void pair_cache_rebuild(Steps *s) {
    free(s->pair_idx), free(s->pair_skip), s->pair_idx = s->pair_skip = NULL, s->pair_grid_k = 0;
    if (!s->n_pair || s->kinds > STEPS_GRID) return;
    size_t K = s->kinds, cells = K * K, words = (cells + SPAN_PLACES - 1) / SPAN_PLACES;
    s->pair_idx = nought(cells, sizeof *s->pair_idx);
    for (size_t i = 0; i < cells; i++) s->pair_idx[i] = NONE;
    s->pair_skip = nought(words, sizeof *s->pair_skip);
    s->pair_grid_k = K;
    for (size_t idx = 0; idx < s->n_pair; idx++) pair_cache_sync(s, idx);
}

static size_t pair_at(const Steps *s, size_t z, size_t r) {
    size_t lo = 0, hi = s->n_pair;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        const Reveals *p = &s->pair[s->pair_order[mid]];
        if (p->rest < z || (p->rest == z && p->reveal < r)) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static const Reveals *pair_seen(const Steps *s, size_t z, size_t r) {
    static const Reveals never = {0};
    if (!s->n_pair) return &never;
    if (s->pair_idx && z < s->pair_grid_k && r < s->pair_grid_k) {
        size_t idx = s->pair_idx[z * s->pair_grid_k + r];
        return idx != NONE ? &s->pair[idx] : &never;
    }
    size_t at = pair_at(s, z, r);
    return at < s->n_pair && s->pair[s->pair_order[at]].rest == z && s->pair[s->pair_order[at]].reveal == r ? &s->pair[s->pair_order[at]] : &never;
}

static size_t pair_made(Steps *s, size_t z, size_t r) {
    if (s->pair_idx && z < s->pair_grid_k && r < s->pair_grid_k) {
        size_t hit = s->pair_idx[z * s->pair_grid_k + r];
        if (hit != NONE) return hit;
    }
    size_t at = pair_at(s, z, r), cap = s->pair_cap;
    if (at < s->n_pair && s->pair[s->pair_order[at]].rest == z && s->pair[s->pair_order[at]].reveal == r) return s->pair_order[at];
    s->pair = room_for(s->pair, &s->pair_cap, s->n_pair + 1, sizeof *s->pair);
    if (s->pair_cap != cap || !s->pair_order) s->pair_order = resized(s->pair_order, s->pair_cap, sizeof *s->pair_order);
    memmove(s->pair_order + at + 1, s->pair_order + at, (s->n_pair - at) * sizeof *s->pair_order);
    size_t idx = s->n_pair++;
    s->pair[idx] = (Reveals){.rest = z, .reveal = r}, s->pair_order[at] = idx;
    if (!s->pair_idx && s->kinds <= STEPS_GRID) pair_cache_rebuild(s);
    else pair_cache_sync(s, idx);
    return idx;
}

static Reveals *pair_of(Steps *s, size_t z, size_t r) { /* the pair, made on its first meeting (the room first: it may move) */
    size_t at = pair_made(s, z, r);
    return &s->pair[at];
}

/* A history: each kind at its place from the right, the kinds after the mark (where the try has one) in a segment of their own.
 * False where the try has a mark and the history does not hold it. */
static bool history_of(const Steps *s, const size_t *sym, size_t n, size_t mark, Vector *h) {
    size_t at = mark == s->kinds ? n : 0;
    *h = (Vector){0};
    while (at < n && sym[at] != mark) at++;
    if (mark != s->kinds && at == n) return false;
    for (size_t i = 0; i < n; i++)
        if (i != at) vector_add(h, i < at ? steps_column(s, (at < n ? at : n) - 1 - i, STEP_BEFORE, sym[i]) : steps_column(s, n - 1 - i, STEP_AFTER, sym[i]), 1);
    return true;
}

/* A label taken from v, as the try reads it: whole (its number j among the labels heard), or each kind at its place from the
 * right, the kinds before and after the try's turn (where the label holds it) in segments of their own. */
static void label_less(const Steps *s, const Try *t, const size_t *label, size_t n, size_t j, Vector *v) {
    if (t->read == READ_WHOLE) {
        vector_add(v, steps_column(s, j, LABEL_WHOLE, 0), FIELD - 1);
        return;
    }
    size_t at = n;
    if (t->read >= READ_TURNED)
        for (at = 0; at < n && label[at] != t->read - READ_TURNED;) at++;
    for (size_t i = 0; i < n; i++) {
        if (i == at) continue;
        size_t col = at == n ? steps_column(s, n - 1 - i, LABEL_PLAIN, label[i])
                             : i < at ? steps_column(s, at - 1 - i, LABEL_UNTURNED, label[i]) : steps_column(s, n - 1 - i, LABEL_TURNED, label[i]);
        vector_add(v, col, FIELD - 1);
    }
}

static void try_retired(Try *t) {
    if (t->reachable) bf_free(t->reachable), free(t->reachable);
    free(t->returns);
    for (size_t j = 0; j < t->n_labels; j++) free(t->label[j]);
    for (size_t r = 0; r < t->n_rows; r++) vector_free(&t->row[r]);
    for (size_t w = 0; w < t->n_wrongs; w++) free(t->wrongs[w].sym);
    for (size_t w = 0; w < t->n_seen; w++) free(t->seen[w].sym);
    for (size_t i = 0; i < t->n_left; i++) vector_free(&t->left[i]);
    free(t->left), free(t->label), free(t->label_n), free(t->row), free(t->answer.sym), free(t->digit), free(t->digit_kind), free(t->worth), free(t->wrongs), free(t->seen), free(t->held);
    size_t rest = t->rest, reveal = t->reveal, mark = t->mark, read = t->read;
    *t = (Try){.rest = rest, .reveal = reveal, .mark = mark, .read = read, .dead = true};
}

static size_t tries_from(const Steps *s, const Reveals *pair, size_t m, size_t read);
static bool unmendable_collision_to(const Steps *s, const Reveals *pair, const Try *t, size_t limit, bool *collided);
static bool unmendable_collision(const Steps *s, const Reveals *pair, const Try *t, bool *collided) {
    return unmendable_collision_to(s, pair, t, pair->n_passages, collided);
}

static size_t ended_from(const Reveals *pair, size_t m, size_t read) {
    size_t lo = 0, hi = pair->n_ended;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        const Retired *u = &pair->ended[mid];
        if (u->mark < m || (u->mark == m && u->read < read)) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static bool turned_closed(const Reveals *pair, size_t m) {
    size_t e = ended_from(pair, m, NONE);
    return e < pair->n_ended && pair->ended[e].mark == m && pair->ended[e].read == NONE;
}

static void ended_add(Steps *s, Reveals *pair, size_t m, size_t read) {
    size_t at = ended_from(pair, m, read);
    if (at < pair->n_ended && pair->ended[at].mark == m && pair->ended[at].read == read) return;
    pair->ended = room_for(pair->ended, &pair->ended_cap, pair->n_ended + 1, sizeof *pair->ended);
    memmove(pair->ended + at + 1, pair->ended + at, (pair->n_ended - at) * sizeof *pair->ended);
    pair->ended[at] = (Retired){m, read}, pair->n_ended++;
    pair_cache_sync(s, (size_t)(pair - s->pair));
}

static size_t pending_from(const Reveals *pair, size_t m) {
    size_t lo = 0, hi = pair->n_pending;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (pair->pending[mid].mark < m) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static void pending_add(Steps *s, Reveals *pair, size_t at, size_t m, const size_t *label, size_t ln) {
    pair->pending = room_for(pair->pending, &pair->pending_cap, pair->n_pending + 1, sizeof *pair->pending);
    memmove(pair->pending + at + 1, pair->pending + at, (pair->n_pending - at) * sizeof *pair->pending);
    size_t *copy = ln ? nought(ln, sizeof *copy) : NULL;
    if (ln) memcpy(copy, label, ln * sizeof *copy);
    pair->pending[at] = (Pending){m, copy, ln, 1}, pair->n_pending++;
    pair_cache_sync(s, (size_t)(pair - s->pair));
}

static void pending_drop(Steps *s, Reveals *pair, size_t at) {
    free(pair->pending[at].label);
    memmove(pair->pending + at, pair->pending + at + 1, (pair->n_pending - at - 1) * sizeof *pair->pending);
    pair->n_pending--;
    pair_cache_sync(s, (size_t)(pair - s->pair));
}

static bool pair_has_base(const Steps *s, const Reveals *pair, size_t m) {
    for (size_t read = READ_WHOLE; read < READ_TURNED; read++) {
        size_t e = ended_from(pair, m, read);
        if (e < pair->n_ended && pair->ended[e].mark == m && pair->ended[e].read == read) return true;
        size_t a = tries_from(s, pair, m, read);
        if (a < pair->n_tries && s->tries[pair->tries[a]].mark == m && s->tries[pair->tries[a]].read == read) return true;
    }
    return false;
}

static void try_dies(Steps *s, Try *t) {
    if (t->dead) return;
    bool kept = t->kept_at != 0;
    size_t which = (size_t)(t - s->tries), z = t->rest, r = t->reveal, m = t->mark, read = t->read;
    Reveals *pair = pair_of(s, z, r);
    try_retired(t);
    s->n_dead++, s->scale_gen++, s->kept_gen++, pair->live--;
    if (!kept) {
        size_t at = tries_from(s, pair, m, read);
        if (at < pair->n_tries && pair->tries[at] == which) {
            memmove(pair->tries + at, pair->tries + at + 1, (pair->n_tries - at - 1) * sizeof *pair->tries);
            pair->n_tries--;
        }
        if (!pair->dead) ended_add(s, pair, m, read);
        s->free_try = room_for(s->free_try, &s->free_try_cap, s->n_free_try + 1, sizeof *s->free_try);
        s->free_try[s->n_free_try++] = which;
    }
    pair_cache_sync(s, (size_t)(pair - s->pair));
}

/* Whether two labels heard stand at one place: the first two, into a and b (the earlier first). */
static bool collision(const Steps *s, const Try *t, size_t *a, size_t *b) {
    Vector *left = nought(t->n_labels ? t->n_labels : 1, sizeof *left);
    bool met = false;
    for (size_t j = 0; j < t->n_labels && !met; j++) {
        label_less(s, t, t->label[j], t->label_n[j], j, &left[j]), reduced(t, &left[j]);
        for (size_t i = 0; i < j && !met; i++)
            if (vector_same(&left[i], &left[j])) *a = i, *b = j, met = true;
    }
    for (size_t j = 0; j < t->n_labels; j++) vector_free(&left[j]);
    free(left);
    return met;
}

static bool sound(const Steps *s, const Try *t) { /* no two labels heard at one place */
    size_t a, b;
    return !collision(s, t, &a, &b);
}

static size_t label_of(Try *t, const size_t *label, size_t n) { /* the label's number among those heard, made if new */
    size_t j = 0;
    while (j < t->n_labels && !(t->label_n[j] == n && !memcmp(t->label[j], label, n * sizeof *label))) j++;
    if (j == t->n_labels) {
        t->label = room_for(t->label, &t->labels_cap, j + 1, sizeof *t->label);
        t->label_n = resized(t->label_n, t->labels_cap, sizeof *t->label_n);
        t->label[j] = nought(n ? n : 1, sizeof *label), memcpy(t->label[j], label, n * sizeof *label), t->label_n[j] = n, t->n_labels++;
    }
    return j;
}

static void wrong_label(Try *t, const size_t *seg, size_t n) { /* a stretch whose label the try got wrong */
    t->wrongs = room_for(t->wrongs, &t->wrongs_cap, t->n_wrongs + 1, sizeof *t->wrongs);
    t->wrongs[t->n_wrongs] = (Passage){nought(n ? n : 1, sizeof *seg), n}, memcpy(t->wrongs[t->n_wrongs].sym, seg, n * sizeof *seg);
    t->n_wrongs++, t->wrong++;
}

static bool digits(const Steps *s, Try *t);
static bool value(const Steps *s, const Try *num, const size_t *kind, size_t n, size_t *out);
static bool read_off(const Steps *s, Try *t, const Vector *history, Said *out);
static void held_columns(Try *t);
static bool held_at(const Try *t, size_t col);

/* Whether every history term lies in a kept try's held history alphabet, and matches any single-kind contact boundary (place 0
 * of its segment): stretches outside this domain cannot be foretold by the try, so they neither pollute its equations nor charge it. */
static bool in_held_domain(const Steps *s, Try *t, const Vector *history) {
    size_t K = s->kinds, only0[LABEL_PLAIN] = {NONE, NONE}, seen0[LABEL_PLAIN] = {0, 0};
    held_columns(t);
    for (size_t j = 0; j < t->n_held; j++) {
        size_t h = t->held[j], seg = h / K % STEP_SEGMENTS, pos = h / K / STEP_SEGMENTS, kind = h % K;
        if (!pos && seg < LABEL_PLAIN && seen0[seg] <= 1) {
            if (!seen0[seg]) only0[seg] = kind, seen0[seg] = 1;
            else if (only0[seg] != kind) only0[seg] = NONE, seen0[seg]++;
        }
    }
    for (size_t i = 0; i < history->n; i++) {
        size_t col = history->term[i].col, seg = col / K % STEP_SEGMENTS, kind = col % K, pos = col / K / STEP_SEGMENTS;
        if (!pos && seg < LABEL_PLAIN && seen0[seg] == 1 && kind != only0[seg]) return false;
        bool ok = false;
        for (size_t j = 0; j < t->n_held && !ok; j++) {
            size_t h = t->held[j];
            ok = h / K % STEP_SEGMENTS < LABEL_PLAIN && h % K == kind;
        }
        if (!ok) return false;
    }
    return true;
}

/* A try learns a stretch: its history and label, made one equation that the equations heard do not already give. True where it
 * has then more equations than the places squared and ends (try_dies, left to the caller): it touches no other try, so the tries a
 * stretch teaches learn on any core at once. */
static bool learned_try(const Steps *s, Try *t, const Vector *history, const size_t *label, size_t n, const size_t *seg, size_t n_seg, bool check) {
    size_t bound = hold_places(s->heard), had = t->n_labels;
    if (t->kept_at) {
        if (t->read == READ_PLACED && (t->base || (!t->digit_rows && digits(s, t)))) {
            Vector v = vector_copy(history);
            label_less(s, t, label, n, 0, &v), reduced(t, &v);
            if (!v.n) {
                (void)label_of(t, label, n);
                t->foretold++;
                vector_free(&v);
                return false;
            }
            vector_free(&v);
            Said ans = {0};
            if (!read_off(s, t, history, &ans)) return free(ans.sym), false;
            size_t av = 0, lv = 0;
            bool match = (ans.n == n && (!n || !memcmp(ans.sym, label, n * sizeof *label))) ||
                         (value(s, t, ans.sym, ans.n, &av) && value(s, t, label, n, &lv) && av == lv);
            free(ans.sym);
            if (match) (void)label_of(t, label, n), t->foretold++;
            else wrong_label(t, seg, n_seg);
            return false;
        }
        if (!in_held_domain(s, t, history)) return false;
    }
    size_t j = label_of(t, label, n);
    Vector v = vector_copy(history);
    label_less(s, t, label, n, j, &v), reduced(t, &v);
    if (!v.n) { /* the equations heard already gave this one: the steps said its label before it was heard. A reading with a turn
                 * is weighed by the labels that hold its turn alone */
        bool its = t->read < READ_TURNED;
        for (size_t i = 0; i < n && !its; i++) its = label[i] == t->read - READ_TURNED;
        t->foretold += its;
        vector_free(&v);
        if (!check || t->kept_at || t->n_labels == had || t->read < READ_WHOLE || t->n_labels <= 1 || t->n_rows < bound) return false;
        size_t span_n = t->n_rows + t->n_labels, step = t->col_wait ? t->col_wait : bound;
        if (span_n < t->col_at + step) return false;
        t->col_at = span_n;
        const Reveals *pair = pair_seen(s, t->rest, t->reveal);
        bool col = false;
        bool dead = unmendable_collision(s, pair, t, &col);
        t->collided = t->collided || col;
        if (!dead) t->col_wait = col ? step + step : step + bound;
        return dead;
    }
    span inverse = ring_inverse(v.term[0].val);
    for (size_t i = 0; i < v.n; i++) v.term[i].val = ring_times(v.term[i].val, inverse);
    v.term = resized(v.term, v.n, sizeof *v.term), v.cap = v.n; /* kept in its own room: a take left room for both (the tries'
                                                                 * equations held 0.7 GB on the whole rung's world) */
    size_t at = 0;
    while (at < t->n_rows && t->row[at].term[0].col < v.term[0].col) at++;
    t->row = room_for(t->row, &t->rows_cap, t->n_rows + 1, sizeof *t->row);
    memmove(t->row + at + 1, t->row + at, (t->n_rows - at) * sizeof *t->row);
    t->row[at] = v, t->n_rows++, t->version++;
    if (t->kept_at && !sound(s, t)) { /* a kept try's label that would put two at one place: a label it got wrong */
        vector_free(&t->row[at]);
        memmove(t->row + at, t->row + at + 1, (t->n_rows - at - 1) * sizeof *t->row), t->n_rows--;
        if (t->n_labels > had) free(t->label[j]), t->n_labels--;
        wrong_label(t, seg, n_seg);
        return false;
    }
    if (t->n_rows > bound * bound) return true;
    if (!check) return false;
    if (!t->kept_at && t->read == READ_PLACED && !t->collided && t->n_labels > 1 && t->n_rows < bound) {
        size_t ca, cb;
        t->collided = collision(s, t, &ca, &cb);
    }
    if (!t->kept_at && t->read >= READ_WHOLE && t->n_labels > 1 && t->n_rows >= bound) {
        size_t span_n = t->n_rows + t->n_labels, step = t->col_wait ? t->col_wait : bound;
        if (span_n >= t->col_at + step) {
            t->col_at = span_n;
            const Reveals *pair = pair_seen(s, t->rest, t->reveal);
            bool col = false;
            bool dead = unmendable_collision(s, pair, t, &col);
            t->collided = t->collided || col;
            if (!dead) t->col_wait = col ? step + step : step + bound;
            return dead;
        }
    }
    return false;
}

static bool learned(const Steps *s, size_t which, const Vector *history, const size_t *label, size_t n, const size_t *seg, size_t n_seg) {
    return learned_try(s, &s->tries[which], history, label, n, seg, n_seg, true);
}

/* Where among a pair's tries, in order of mark and then of reading, the first at or past a mark and a reading lies: by halving. */
static size_t tries_from(const Steps *s, const Reveals *pair, size_t m, size_t read) {
    size_t lo = 0, hi = pair->n_tries;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        const Try *u = &s->tries[pair->tries[mid]];
        if (u->mark < m || (u->mark == m && u->read < read)) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

/* The place of the try of a rest, a reveal, a mark and a way of reading a label, made if new; NONE where retired. */
static size_t try_of(Steps *s, size_t z, size_t r, size_t m, size_t read) {
    Reveals *pair = pair_of(s, z, r);
    if (read >= READ_TURNED && turned_closed(pair, m)) return NONE;
    size_t e = ended_from(pair, m, read);
    if (e < pair->n_ended && pair->ended[e].mark == m && pair->ended[e].read == read) return NONE;
    size_t at = tries_from(s, pair, m, read);
    if (at < pair->n_tries && s->tries[pair->tries[at]].mark == m && s->tries[pair->tries[at]].read == read) return pair->tries[at];
    size_t which;
    if (s->n_free_try) which = s->free_try[--s->n_free_try];
    else {
        s->tries = room_for(s->tries, &s->tries_cap, s->n_tries + 1, sizeof *s->tries);
        which = s->n_tries++;
    }
    s->tries[which] = (Try){.rest = z, .reveal = r, .mark = m, .read = read};
    pair->tries = room_for(pair->tries, &pair->tries_cap, pair->n_tries + 1, sizeof *pair->tries);
    memmove(pair->tries + at + 1, pair->tries + at, (pair->n_tries - at) * sizeof *pair->tries);
    pair->tries[at] = which, pair->n_tries++, pair->live++;
    pair_cache_sync(s, (size_t)(pair - s->pair));
    return which;
}

static Way passage_order(const Passage *a, const size_t *sym, size_t n) { /* where a stretch heard lies from another */
    if (a->n != n) return a->n < n ? BELOW : ABOVE;
    for (size_t i = 0; i < n; i++)
        if (a->sym[i] != sym[i]) return a->sym[i] < sym[i] ? BELOW : ABOVE;
    return SAME;
}

static void pair_ends(Steps *s, size_t z, size_t r) { /* a rest and a reveal are tried no more: their tries end */
    Reveals *pair = pair_of(s, z, r);
    pair->dead = true, s->ends++;
    for (size_t q = pair->n_tries; q-- > 0;) try_dies(s, &s->tries[pair->tries[q]]);
    for (size_t i = 0; i < pair->n_passages; i++) free(pair->passage[i].sym);
    free(pair->passage), pair->passage = NULL, pair->n_passages = pair->passages_cap = 0;
    free(pair->ended), pair->ended = NULL, pair->n_ended = pair->ended_cap = 0;
    for (size_t i = 0; i < pair->n_pending; i++) free(pair->pending[i].label);
    free(pair->pending), pair->pending = NULL, pair->n_pending = pair->pending_cap = 0;
    if (!pair->n_tries) free(pair->tries), pair->tries = NULL, pair->tries_cap = 0;
    pair_cache_sync(s, (size_t)(pair - s->pair));
}

/* Whether a living try of a rest and a reveal is kept, or genuinely foretells more than the places (a single-label try saves
 * zero bits, and unkept tries with provably unmendable collisions cannot claim collided reductions to hold a dead pair open). */
static bool foretelling(Steps *s, Reveals *pair, size_t bound) {
    for (size_t q = 0; q < pair->n_tries; q++) {
        const Try *t = &s->tries[pair->tries[q]];
        if (!t->dead && t->kept_at) return true;
    }
    for (size_t q = pair->n_tries; q-- > 0;) {
        Try *t = &s->tries[pair->tries[q]];
        if (t->dead || t->n_labels <= 1 || t->foretold <= bound) continue;
        if (t->read >= READ_WHOLE && t->n_rows >= bound) {
            size_t span_n = t->n_rows + t->n_labels, step = t->col_wait ? t->col_wait : bound;
            if (!t->col_at || span_n >= t->col_at + step) {
                t->col_at = span_n;
                bool col = false;
                bool dead = unmendable_collision(s, pair, t, &col);
                t->collided = t->collided || col;
                if (dead) { try_dies(s, t); continue; }
                t->col_wait = col ? step + step : step + bound;
            }
        }
        return true;
    }
    return false;
}

static Course *course_of(Steps *s) { return &s->place[s->here]; }

static Clean *clean_of(Course *c, size_t z, size_t r) { /* the place's run of a pair, made at nought where it has none */
    size_t lo = 0, hi = c->n_clean;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (c->clean[mid].rest < z || (c->clean[mid].rest == z && c->clean[mid].reveal < r)) lo = mid + 1;
        else hi = mid;
    }
    if (lo == c->n_clean || c->clean[lo].rest != z || c->clean[lo].reveal != r) {
        c->clean = room_for(c->clean, &c->clean_cap, c->n_clean + 1, sizeof *c->clean);
        memmove(c->clean + lo + 1, c->clean + lo, (c->n_clean - lo) * sizeof *c->clean), c->n_clean++;
        c->clean[lo] = (Clean){z, r, 0, 0};
        if (z < STEPS_GRID) c->clean_mask[z / SPAN_PLACES] |= (size_t)1 << (z % SPAN_PLACES);
    }
    return &c->clean[lo];
}

/* A rest's runs at a place let go where they no longer run: a run its last stretch did not hold (or held twice) begins again at
 * one as a run never begun does, so the place keeps no more of a rest's runs than its last stretch held (each run a pair the
 * place had ever met kept every one: 2,480 a place after 268 MB of the training stream, 1.4 GB, and the kinds squared at most). */
static void cleans_let_go(Course *c, size_t z, size_t turns, size_t max_gap) {
    if (!c->n_clean) return;
    if (z < STEPS_GRID && !(c->clean_mask[z / SPAN_PLACES] & ((size_t)1 << (z % SPAN_PLACES)))) return;
    size_t lo = 0, hi = c->n_clean;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (c->clean[mid].rest < z) lo = mid + 1;
        else hi = mid;
    }
    size_t w = lo, r = lo;
    for (; r < c->n_clean && c->clean[r].rest == z; r++)
        if (c->clean[r].clean && c->clean[r].last <= turns && turns - c->clean[r].last <= max_gap) c->clean[w++] = c->clean[r];
    if (w == lo && z < STEPS_GRID) c->clean_mask[z / SPAN_PLACES] &= ~((size_t)1 << (z % SPAN_PLACES));
    if (w == r) return;
    memmove(c->clean + w, c->clean + r, (c->n_clean - r) * sizeof *c->clean), c->n_clean -= r - w;
}

static Since *since_of(Course *c, size_t k) { /* a kind's record at the place, made where it was never heard there */
    if (k < STEPS_GRID) {
        if (!c->since_at) {
            c->since_at = nought(STEPS_GRID, sizeof *c->since_at);
            for (size_t j = 0; j < c->n_since && c->since[j].kind < STEPS_GRID; j++) c->since_at[c->since[j].kind] = j < UCHAR_MAX ? (unsigned char)j : UCHAR_MAX;
        }
        size_t idx = c->since_at[k];
        if (idx < c->n_since && c->since[idx].kind == k) return &c->since[idx];
    }
    size_t lo = 0, hi = c->n_since;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (c->since[mid].kind < k) lo = mid + 1;
        else hi = mid;
    }
    if (lo == c->n_since || c->since[lo].kind != k) {
        c->since = room_for(c->since, &c->since_cap, c->n_since + 1, sizeof *c->since);
        memmove(c->since + lo + 1, c->since + lo, (c->n_since - lo) * sizeof *c->since), c->n_since++;
        c->since[lo] = (Since){k, 0, 0, false};
        if (c->since_at && k < STEPS_GRID)
            for (size_t j = lo; j < c->n_since && c->since[j].kind < STEPS_GRID; j++) c->since_at[c->since[j].kind] = j < UCHAR_MAX ? (unsigned char)j : UCHAR_MAX;
    }
    return &c->since[lo];
}


static bool digits(const Steps *s, Try *t);

/* The kept placed reading of a rest and a reveal whose numerals its equations give (digits), or NONE. */
static size_t numerals(const Steps *s, size_t z, size_t r) {
    for (size_t k = 0; k < s->n_kept; k++) {
        Try *t = &s->tries[s->kept[k]];
        if (t->rest == z && t->reveal == r && t->read == READ_PLACED && !t->dead && digits(s, t)) return s->kept[k];
    }
    return NONE;
}

/* A numeral's worth in its digits' base, the kinds that are no digit at its two ends let go (a line's spaces); false where one
 * stands inside it, or no digit is left. */
static bool kind_held(const Steps *s, const Try *t, size_t kind) { /* whether any of a try's equations holds the kind at some place */
    for (size_t r = 0; r < t->n_rows; r++)
        for (size_t i = 0; i < t->row[r].n; i++)
            if (t->row[r].term[i].col % s->kinds == kind) return true;
    return false;
}

/* A kind appearing in a solved equation need not be silent at
 * the end of a numeral. Use a whole margin only if two different
 * digit strings have actually stood beside it on labels of the
 * reading that supplies the scale. Either side is allowed. */
static bool margin_of(const Steps *s, const Try *t, const size_t *edge, size_t n) {
    if (!n) return true;
    const size_t *first = NULL;
    size_t width = 0;
    for (size_t j = 0; j < t->n_labels; j++) {
        if (t->label_n[j] <= n) continue;
        size_t m = t->label_n[j]-n;
        const size_t *text = t->label[j];
        if (!memcmp(text,edge,n*sizeof *edge)) text += n;
        else if (memcmp(text+m,edge,n*sizeof *edge)) continue;
        size_t i = 0;
        while (i < m && text[i] < s->kinds && t->digit[text[i]] != NONE) i++;
        if (i != m) continue;
        if (first && (m != width || memcmp(text,first,m*sizeof *text))) return true;
        first = text, width = m;
    }
    return false;
}

static bool value(const Steps *s, const Try *num, const size_t *kind, size_t n, size_t *out) {
    size_t from = 0, to = n, v = 0;
    while (from < to && (kind[from] >= s->kinds || num->digit[kind[from]] == NONE)) from++;
    while (to > from && (kind[to - 1] >= s->kinds || num->digit[kind[to - 1]] == NONE)) to--;
    if (from == to) return false;
    if (!margin_of(s,num,kind,from) || !margin_of(s,num,kind+to,n-to)) return false;
    for (size_t i = 0; i < n; i++) /* about the numeral, only kinds its reading's lines held: "IHTMLDocument2 *pHtmlDoc2 = 0" is no
                                     * product of 2 and 2 (C's pointers, read so, ended her products after 256 MB of the web) */
        if ((i < from || i >= to) && kind[i] < s->kinds && !kind_held(s, num, kind[i])) return false;
    for (size_t i = from; i < to; i++) /* none past a word's places: a text's long numerals have no worth here */
        if (kind[i] >= s->kinds || num->digit[kind[i]] == NONE || ckd_mul(&v, v, num->base) || ckd_add(&v, v, num->digit[kind[i]])) return false;
    return *out = v, true;
}

/* The kinds no digit that every label the reading heard begins with, into out (room for the longest label): a numeral it writes
 * begins with them too. Returns how many. */
static bool numeral_ends(const Steps *s, const Try *num, const size_t *label, size_t n) { /* a label ending in a digit of the reading */
    return n && label[n - 1] < s->kinds && num->digit[label[n - 1]] != NONE;
}

static size_t frame(const Steps *s, const Try *t, const Try *num, size_t *out) { /* of the labels that end in a digit (a web line's
                                                                                   * "'btnNext'>\r" after "=" had left the sums none) */
    size_t n = 0, shortest = NONE, first = NONE;
    for (size_t j = 0; j < t->n_labels; j++)
        if (numeral_ends(s, num, t->label[j], t->label_n[j])) {
            shortest = t->label_n[j] < shortest ? t->label_n[j] : shortest;
            if (first == NONE) first = j;
        }
    for (size_t i = 0; first != NONE && i < shortest; i++) {
        size_t k = t->label[first][i];
        bool all = k >= s->kinds || num->digit[k] == NONE;
        for (size_t j = first + 1; j < t->n_labels && all; j++) all = !numeral_ends(s, num, t->label[j], t->label_n[j]) || t->label[j][i] == k;
        if (!all) break;
        out[n++] = k;
    }
    return n;
}

/* The frame of the labels that begin as the line after the reveal does so far (given, written kinds; past a label's length it is
 * all of it): a reading whose labels came in two frames writes in the one the line has begun (the division lines of curriculum
 * v3 heard ` 15` and five more, and `4` and `2` from lines that had no space: no kind began them all, and `7` could not follow the
 * `= ` written). None that begins so: the frame of them all. */
static size_t frame_begun(const Steps *s, const Try *t, const Try *num, const size_t *given, size_t written, size_t *out) {
    size_t n = 0, shortest = NONE, first = NONE, *begun = nought(t->n_labels + 1, sizeof *begun);
    for (size_t j = 0; j < t->n_labels; j++) {
        if (!numeral_ends(s, num, t->label[j], t->label_n[j])) continue;
        size_t m = written < t->label_n[j] ? written : t->label_n[j], i = 0; /* the kinds no digit written, up to the numeral */
        while (i < m && (given[i] >= s->kinds || num->digit[given[i]] == NONE) && given[i] == t->label[j][i]) i++;
        if (i < m && (given[i] >= s->kinds || num->digit[given[i]] == NONE)) continue;
        begun[j] = 1, shortest = t->label_n[j] < shortest ? t->label_n[j] : shortest;
        if (first == NONE) first = j;
    }
    if (first == NONE) return free(begun), frame(s, t, num, out);
    for (size_t i = 0; i < shortest; i++) {
        size_t k = t->label[first][i];
        bool all = k >= s->kinds || num->digit[k] == NONE;
        for (size_t j = first + 1; j < t->n_labels && all; j++) all = !begun[j] || t->label[j][i] == k;
        if (!all) break;
        out[n++] = k;
    }
    free(begun);
    return n;
}

/* The mark read as a product, on the ring the steps are solved on: the label's worth is the worth before the mark times the worth
 * after it, in the numerals a kept placed reading gives. Foretold where it holds; where it does not, a label got wrong, and the
 * try ends where it has foretold fewer than the places a wrong one. It needs the worths from a kept sum, and nothing else. */
static void learn_product(Steps *s, size_t which, const size_t *seg, size_t i, const size_t *label, size_t n) {
    size_t num = numerals(s, s->tries[which].rest, s->tries[which].reveal), q = 0, a, b, c;
    if (num == NONE) return;
    const Try *nt = &s->tries[num];
    while (seg[q] != s->tries[which].mark) q++;
    if (!value(s, nt, seg, q, &a) || !value(s, nt, seg + q + 1, i - q - 1, &b) || !value(s, nt, label, n, &c)) return;
    Try *t = &s->tries[which];
    if (ring_times(ring_closed(a), ring_closed(b)) == ring_closed(c)) {
        (void)label_of(t, label, n);
        t->foretold++;
        if (t->kept_at) s->kept_gen++;
    } else {
        if (!t->kept_at) (void)label_of(t, label, n);
        t->wrong++;
        if (!t->kept_at && t->wrong * hold_places(s->heard) > t->foretold) try_dies(s, t);
    }
}

/* The label's number where a code's two other places hold a (the history before the mark) and b (after it), into c: read before,
 * the history before the mark stands at the code's last place, read after, the history after it does. False where the code holds
 * no such number. */
static bool order_read(size_t order, size_t a, size_t b, size_t *c) {
    if (order == READ_SUM_AFTER || order == READ_PRODUCT_AFTER) {
        size_t x = a;
        a = b, b = x;
    }
    if (order == READ_SUM_AFTER || order == READ_SUM_BEFORE) return a >= b ? (*c = a - b, true) : false;
    return b && !(a % b) ? (*c = a / b, true) : false;
}

/* The kept reading by places of a rest whose digits are found, or NONE: the sum she holds. */
size_t steps_scale(const Steps *s, size_t z) {
    for (size_t k = 0; k < s->n_kept; k++) {
        Try *t = &s->tries[s->kept[k]];
        if (t->rest == z && t->read == READ_PLACED && !t->dead && digits(s, t)) return s->kept[k];
    }
    return NONE;
}

/* Lazy per-rest cache of steps_scale: avoids scanning every kept try on every stretch while keeping digits() lazy per rest. */
static size_t steps_scale_cached(Steps *s, size_t z) {
    if (z >= s->kinds) return NONE;
    if (s->scale_at != s->scale_gen + 1 || s->scale_cap < s->kinds) {
        if (s->scale_cap < s->kinds) {
            s->scale_of = resized(s->scale_of, s->kinds, sizeof *s->scale_of);
            s->scale_known = resized(s->scale_known, s->kinds, sizeof *s->scale_known);
            s->scale_cap = s->kinds;
        }
        memset(s->scale_known, 0, s->kinds * sizeof *s->scale_known);
        s->scale_at = s->scale_gen + 1;
    }
    if (!s->scale_known[z]) s->scale_of[z] = steps_scale(s, z), s->scale_known[z] = true;
    return s->scale_of[z];
}

/* A code she holds read in another order. A mark in a stretch whose rest has a kept reading by places, with digits found, gets
 * four more tries: the sum or the ring's own product, with the label at the code's first place and the history before the mark,
 * or after it, at its last. A try holds no equations: it checks each line on the ring, each once. A wrong label ends it where its
 * wrongs times the places pass what it foretold, as the product's does. It is kept at the line, not at a doubling, when what it
 * foretold, each label the places one of the code's labels takes, passes its name (the places of the kinds, two for the code and
 * the order, and the places of what she has heard), and no kept reading of its mark has foretold as much. */
void steps_ordered(Steps *s, size_t z, const size_t *seg, size_t n) {
    static const size_t orders[] = {READ_SUM_BEFORE, READ_PRODUCT_BEFORE, READ_SUM_AFTER, READ_PRODUCT_AFTER};
    if (s->reading) refuse("an order learned in a frozen reading");
    size_t K = s->kinds, bound = hold_places(s->heard), code = steps_scale_cached(s, z), r, i = NONE, times = 0;
    if (n > bound || code == NONE) return;
    r = s->tries[code].reveal;
    for (size_t q = 0; q < n; q++) {
        if (seg[q] >= K) return;
        if (seg[q] == r) times++, i = i == NONE ? q : i;
    }
    if (times != 1) return;
    size_t *marks = nought(i + 1, sizeof *marks), n_marks = 0; /* the kinds before the reveal, in order */
    for (size_t j = 0; j < i; j++) {
        size_t at = 0;
        while (at < n_marks && marks[at] < seg[j]) at++;
        if (at < n_marks && marks[at] == seg[j]) continue;
        memmove(marks + at + 1, marks + at, (n_marks - at) * sizeof *marks), marks[at] = seg[j], n_marks++;
    }
    for (size_t x = 0; x < n_marks; x++) { /* each kind before the reveal, once there and no digit, as the mark */
        size_t m = marks[x], once = 0, q = NONE, a, b, c;
        for (size_t j = 0; j < i; j++)
            if (seg[j] == m) once++, q = q == NONE ? j : q;
        if (once != 1 || s->tries[code].digit[m] != NONE) continue;
        if (!value(s, &s->tries[code], seg, q, &a) || !value(s, &s->tries[code], seg + q + 1, i - q - 1, &b) ||
            !value(s, &s->tries[code], seg + i + 1, n - i - 1, &c))
            continue;
        for (size_t o = 0; o < sizeof orders / sizeof *orders; o++) {
            size_t which = try_of(s, z, r, m, orders[o]), got; /* found or made first: making one may move the tries */
            if (which == NONE) continue;
            Try *t = &s->tries[which];
            bool seen = false;
            for (size_t w = 0; w < t->n_seen && !seen; w++) seen = passage_order(&t->seen[w], seg, n) == SAME;
            if (t->dead || seen) continue;
            t->seen = room_for(t->seen, &t->seen_cap, t->n_seen + 1, sizeof *t->seen);
            t->seen[t->n_seen] = (Passage){nought(n, sizeof *seg), n}, memcpy(t->seen[t->n_seen].sym, seg, n * sizeof *seg), t->n_seen++;
            if (order_read(orders[o], a, b, &got) && got == c) {
                (void)label_of(t, seg + i + 1, n - i - 1);
                t->foretold++;
                if (t->kept_at) s->kept_gen++;
            } else {
                if (!t->kept_at) (void)label_of(t, seg + i + 1, n - i - 1);
                t->wrong++;
                if (!t->kept_at) {
                    if (t->wrong * bound > t->foretold) try_dies(s, t);
                    continue;
                }
                size_t labels = s->tries[code].n_labels > 1 ? s->tries[code].n_labels : 1 + 1;
                size_t saved = hold_product(t->foretold, hold_lg(labels), "what a reading foretold");
                size_t name = (hold_places(K) + 1 + 1 + hold_places(s->heard)) << HOLD_FRACTION;
                if (saved <= hold_sum(name, hold_product(t->wrong, HALF << HOLD_FRACTION, "what a try got wrong"), "a try's name and wrongs"))
                    try_dies(s, t);
                continue;
            }
            if (t->kept_at) continue;
            size_t labels = s->tries[code].n_labels > 1 ? s->tries[code].n_labels : 1 + 1;
            size_t saved = hold_product(t->foretold, hold_lg(labels), "what a reading foretold");
            size_t name = (hold_places(K) + 1 + 1 + hold_places(s->heard)) << HOLD_FRACTION;
            bool more = false; /* a kept reading of its mark that has foretold as much */
            for (size_t k = 0; k < s->n_kept && !more; k++) {
                const Try *u = &s->tries[s->kept[k]];
                more = s->kept[k] != which && u->rest == z && u->reveal == r && u->mark == m && u->foretold >= t->foretold;
            }
            if (saved <= name || more) continue;
            t->kept_at = s->heard;
            s->kept = room_for(s->kept, &s->kept_cap, s->n_kept + 1, sizeof *s->kept);
            s->kept[s->n_kept++] = which;
            s->scale_gen++, s->kept_gen++;
        }
    }
    free(marks);
}

/* A stretch of rest kind z heard at the place: seg, the n symbols since its last. */
/* Whether a stretch is one of a pair's heard before (the passages in order), and where it lies or would go among them. */
static bool known_at(const Reveals *pair, const size_t *seg, size_t n, size_t *at) {
    size_t lo = 0, hi = pair->n_passages;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        Way w = passage_order(&pair->passage[mid], seg, n);
        if (w == SAME) return *at = mid, true;
        if (w == BELOW) lo = mid + 1;
        else hi = mid;
    }
    return *at = lo, false;
}

/* A stretch's lessons: each a try and the history of its mark, every try a different one, learned on every core at once and
 * ended in their order where they end. Without a kept placed reading of the pair a product is read of nothing, so the products
 * wait for no lesson; with one, the lessons before a product are learned first. */
typedef struct {
    Steps *s;
    const size_t *label, ln, *seg, n;
    Vector *history;
    size_t *lesson, n_lesson, lesson_cap; /* (try, history) */
    bool *dies;
} Lessons;

static void lesson(Lessons *ls, size_t which, size_t h) {
    ls->lesson = room_for(ls->lesson, &ls->lesson_cap, (ls->n_lesson + 1) << 1, sizeof *ls->lesson);
    ls->lesson[ls->n_lesson << 1] = which, ls->lesson[(ls->n_lesson << 1) + 1] = h, ls->n_lesson++;
}

static void lessons_part(void *ctx, size_t core, size_t from, size_t to) {
    Lessons *ls = ctx;
    (void)core;
    for (size_t k = from; k < to; k++)
        ls->dies[k] = learned(ls->s, ls->lesson[k << 1], &ls->history[ls->lesson[(k << 1) + 1]], ls->label, ls->ln, ls->seg, ls->n);
}

static void lessons_learned(Lessons *ls) {
    if (!ls->n_lesson) return;
    ls->dies = resized(ls->dies, ls->lesson_cap, sizeof *ls->dies);
    crew_run(ls->s->crew, ls->n_lesson, lessons_part, ls);
    bool touched_kept = false;
    for (size_t k = 0; k < ls->n_lesson; k++) {
        Try *t = &ls->s->tries[ls->lesson[k << 1]];
        touched_kept |= t->kept_at != 0;
        if (ls->dies[k]) try_dies(ls->s, t);
    }
    if (touched_kept) ls->s->scale_gen++, ls->s->kept_gen++;
    ls->n_lesson = 0;
}

static bool placed_blocked(const Steps *s, const Reveals *pair, size_t m) {
    size_t ep = ended_from(pair, m, READ_PLACED);
    if (ep < pair->n_ended && pair->ended[ep].mark == m && pair->ended[ep].read == READ_PLACED) return true;
    size_t ap = tries_from(s, pair, m, READ_PLACED);
    if (ap < pair->n_tries && s->tries[pair->tries[ap]].mark == m && s->tries[pair->tries[ap]].read == READ_PLACED) {
        const Try *pt = &s->tries[pair->tries[ap]];
        return pt->dead || pt->wrong;
    }
    return false;
}

static void turned_prune(const Steps *s, const Reveals *pair, size_t m, bool *dead_c, bool *all_dead);

static void spawn_turned_one(const Steps *s, const Reveals *pair, size_t m, size_t c, Try *out, bool *alive) {
    Try t = {.rest = pair->rest, .reveal = pair->reveal, .mark = m, .read = READ_TURNED + c};
    bool dead = false;
    for (size_t k = 0; k < pair->n_passages && !dead; k++) {
        const Passage *g = &pair->passage[k];
        size_t i = 0;
        while (i < g->n && g->sym[i] != pair->reveal) i++;
        if (i == g->n) continue;
        Vector h;
        if (!history_of(s, g->sym, i, m, &h)) continue;
        dead = learned_try(s, &t, &h, g->sym + i + 1, g->n - i - 1, g->sym, g->n, false);
        vector_free(&h);
    }
    size_t bound = hold_places(s->heard);
    if (!dead && t.n_labels > 1 && t.n_rows >= bound) {
        bool col = false;
        t.col_at = t.n_rows + t.n_labels;
        dead = unmendable_collision(s, pair, &t, &col);
        t.collided = t.collided || col;
        if (!dead) t.col_wait = col ? bound + bound : bound;
    }
    if (dead) try_retired(&t), *alive = false;
    else *out = t, *alive = true;
}

static void spawn_turned(Steps *s, size_t z, size_t r, size_t m, size_t c) {
    Reveals *pair = pair_of(s, z, r);
    if (turned_closed(pair, m)) return;
    size_t read = READ_TURNED + c;
    size_t e = ended_from(pair, m, read);
    if (e < pair->n_ended && pair->ended[e].mark == m && pair->ended[e].read == read) return;
    size_t at = tries_from(s, pair, m, read);
    if (at < pair->n_tries && s->tries[pair->tries[at]].mark == m && s->tries[pair->tries[at]].read == read) return;
    size_t hits = 0;
    for (size_t k = 0; k < pair->n_passages && hits <= 1; k++) {
        const Passage *g = &pair->passage[k];
        size_t i = 0;
        while (i < g->n && g->sym[i] != r) i++;
        if (i == g->n) continue;
        bool has_m = m == s->kinds;
        for (size_t q = 0; q < i && !has_m; q++) has_m = g->sym[q] == m;
        if (!has_m) continue;
        bool has_c = false;
        for (size_t q = i + 1; q < g->n && !has_c; q++) has_c = g->sym[q] == c;
        hits += has_c;
    }
    if (hits <= 1) return;
    Try built = {0};
    bool alive = false;
    spawn_turned_one(s, pair, m, c, &built, &alive);
    if (!alive) {
        ended_add(s, pair_of(s, z, r), m, read);
        s->n_dead++;
        return;
    }
    size_t which = try_of(s, z, r, m, read);
    if (which == NONE) { try_retired(&built); return; }
    s->tries[which] = built;
}

typedef struct {
    const Steps *s;
    const Reveals *pair;
    size_t m, *cand;
    Try *out;
    bool *alive;
} SpawnTurned;

static void spawn_turned_part(void *ctx, size_t core, size_t from, size_t to) {
    SpawnTurned *st = ctx;
    (void)core;
    for (size_t k = from; k < to; k++) spawn_turned_one(st->s, st->pair, st->m, st->cand[k], &st->out[k], &st->alive[k]);
}

static void spawn_turned_some(Steps *s, size_t z, size_t r, size_t m, const size_t *only, size_t n_only) {
    const Reveals *pair = pair_seen(s, z, r);
    if (!n_only || pair->dead || turned_closed(pair, m)) return;
    size_t K = s->kinds, *cand = nought(n_only, sizeof *cand), n_cand = 0;
    for (size_t x = 0; x < n_only; x++) {
        size_t c = only[x], read = READ_TURNED + c;
        size_t e = ended_from(pair, m, read);
        if (e < pair->n_ended && pair->ended[e].mark == m && pair->ended[e].read == read) continue;
        size_t at = tries_from(s, pair, m, read);
        if (at < pair->n_tries && s->tries[pair->tries[at]].mark == m && s->tries[pair->tries[at]].read == read) continue;
        cand[n_cand++] = c;
    }
    if (!n_cand) { free(cand); return; }
    size_t *hits = nought(n_cand, sizeof *hits);
    for (size_t k = 0; k < pair->n_passages; k++) {
        const Passage *g = &pair->passage[k];
        size_t i = 0;
        while (i < g->n && g->sym[i] != r) i++;
        if (i == g->n) continue;
        bool has_m = m == K;
        for (size_t q = 0; q < i && !has_m; q++) has_m = g->sym[q] == m;
        if (!has_m) continue;
        for (size_t j = 0; j < n_cand; j++) {
            if (hits[j] > 1) continue;
            size_t c = cand[j];
            for (size_t q = i + 1; q < g->n; q++)
                if (g->sym[q] == c) { hits[j]++; break; }
        }
    }
    size_t n_go = 0;
    for (size_t j = 0; j < n_cand; j++)
        if (hits[j] > 1) cand[n_go++] = cand[j];
    free(hits);
    if (n_go) {
        Try *out = nought(n_go, sizeof *out);
        bool *alive = nought(n_go, sizeof *alive);
        SpawnTurned st = {s, pair_seen(s, z, r), m, cand, out, alive};
        crew_run(s->crew, n_go, spawn_turned_part, &st);
        for (size_t k = 0; k < n_go; k++) {
            size_t read = READ_TURNED + cand[k];
            if (!alive[k]) {
                ended_add(s, pair_of(s, z, r), m, read);
                s->n_dead++;
            } else {
                size_t which = try_of(s, z, r, m, read);
                if (which == NONE) try_retired(&out[k]);
                else s->tries[which] = out[k];
            }
        }
        free(out), free(alive);
    }
    free(cand);
}

static bool spawn_turned_all(Steps *s, size_t z, size_t r, size_t m) {
    const Reveals *pair = pair_seen(s, z, r);
    if (pair->dead || turned_closed(pair, m)) return false;
    size_t K = s->kinds;
    bool *dead_c = nought(K, sizeof *dead_c), all_dead = false;
    turned_prune(s, pair, m, dead_c, &all_dead);
    if (all_dead) {
        ended_add(s, pair_of(s, z, r), m, NONE);
        free(dead_c);
        return false;
    }
    size_t *hits = nought(K, sizeof *hits), *mark_at = nought(K, sizeof *mark_at);
    for (size_t k = 0; k < pair->n_passages; k++) {
        const Passage *g = &pair->passage[k];
        size_t i = 0;
        while (i < g->n && g->sym[i] != r) i++;
        if (i == g->n) continue;
        bool has_m = m == K;
        for (size_t q = 0; q < i && !has_m; q++) has_m = g->sym[q] == m;
        if (!has_m) continue;
        for (size_t q = i + 1; q < g->n; q++)
            if (g->sym[q] < K && mark_at[g->sym[q]] != k + 1) mark_at[g->sym[q]] = k + 1, hits[g->sym[q]]++;
    }
    free(mark_at);
    size_t *cand = nought(K, sizeof *cand), n_cand = 0;
    for (size_t c = 0; c < K; c++) {
        size_t read = READ_TURNED + c;
        if (dead_c[c]) {
            if (hits[c]) ended_add(s, pair_of(s, z, r), m, read);
            continue;
        }
        if (hits[c] <= 1) continue;
        pair = pair_seen(s, z, r);
        size_t e = ended_from(pair, m, read);
        if (e < pair->n_ended && pair->ended[e].mark == m && pair->ended[e].read == read) continue;
        size_t at = tries_from(s, pair, m, read);
        if (at < pair->n_tries && s->tries[pair->tries[at]].mark == m && s->tries[pair->tries[at]].read == read) continue;
        cand[n_cand++] = c;
    }
    bool spawned = false;
    if (n_cand) {
        Try *out = nought(n_cand, sizeof *out);
        bool *alive = nought(n_cand, sizeof *alive);
        SpawnTurned st = {s, pair_seen(s, z, r), m, cand, out, alive};
        crew_run(s->crew, n_cand, spawn_turned_part, &st);
        for (size_t k = 0; k < n_cand; k++) {
            size_t read = READ_TURNED + cand[k];
            if (!alive[k]) {
                ended_add(s, pair_of(s, z, r), m, read);
                s->n_dead++;
            } else {
                size_t which = try_of(s, z, r, m, read);
                if (which == NONE) try_retired(&out[k]);
                else s->tries[which] = out[k], spawned = true;
            }
        }
        free(out), free(alive);
    }
    free(cand), free(hits), free(dead_c);
    return spawned;
}

/* Exact 1-label deferral: while every stretch of (pair, mark) carries one label and at most bound^2 passages have arrived,
 * worth_keeping() is zero (lg(1) = 0), no collision exists, and neither READ_WHOLE nor READ_PLACED can exceed bound^2 rows.
 * Materialize both in parallel on the first stretch bringing a second distinct label (or passing bound^2), replaying earlier
 * stretches first so label 0 stays first and collision/bound checks run on the triggering stretch. */
static void spawn_base_one(const Steps *s, const Reveals *pair, size_t m, size_t read, size_t trigger, Try *out, bool *alive) {
    Try t = {.rest = pair->rest, .reveal = pair->reveal, .mark = m, .read = read};
    bool dead = false;
    for (size_t pass = 0; pass < 1 + 1 && !dead; pass++) {
        size_t from = pass ? trigger : 0, to = pass ? trigger + 1 : pair->n_passages;
        for (size_t k = from; k < to && !dead; k++) {
            if (!pass && k == trigger) continue;
            const Passage *g = &pair->passage[k];
            size_t i = 0;
            while (i < g->n && g->sym[i] != pair->reveal) i++;
            if (i == g->n) continue;
            Vector h;
            if (!history_of(s, g->sym, i, m, &h)) continue;
            dead = learned_try(s, &t, &h, g->sym + i + 1, g->n - i - 1, g->sym, g->n, pass != 0);
            vector_free(&h);
        }
    }
    if (dead) try_retired(&t), *alive = false;
    else *out = t, *alive = true;
}

typedef struct {
    const Steps *s;
    const Reveals *pair;
    const size_t *marks;
    size_t trigger;
    Try *out;
    bool *alive;
} SpawnBase;

static void spawn_base_part(void *ctx, size_t core, size_t from, size_t to) {
    SpawnBase *sb = ctx;
    (void)core;
    for (size_t k = from; k < to; k++)
        spawn_base_one(sb->s, sb->pair, sb->marks[k >> 1], (k & 1) ? READ_PLACED : READ_WHOLE, sb->trigger, &sb->out[k], &sb->alive[k]);
}

static void spawn_base_all(Steps *s, size_t z, size_t r, size_t trigger, const size_t *marks, size_t n_marks) {
    if (!n_marks) return;
    size_t n_jobs = n_marks << 1;
    Try *out = nought(n_jobs, sizeof *out);
    bool *alive = nought(n_jobs, sizeof *alive);
    SpawnBase sb = {s, pair_seen(s, z, r), marks, trigger, out, alive};
    crew_run(s->crew, n_jobs, spawn_base_part, &sb);
    for (size_t k = 0; k < n_jobs; k++) {
        size_t m = marks[k >> 1], read = (k & 1) ? READ_PLACED : READ_WHOLE;
        if (!alive[k]) {
            ended_add(s, pair_of(s, z, r), m, read);
            s->n_dead++;
        } else {
            size_t which = try_of(s, z, r, m, read);
            if (which == NONE) try_retired(&out[k]);
            else s->tries[which] = out[k];
        }
    }
    free(out), free(alive);
}

/* Reveal i of a stretch, a stretch of its pair not heard before: kept among the pair's, and its tries learn it. */
static void reveal_new(Steps *s, size_t z, const size_t *seg, size_t n, size_t i) {
    size_t K = s->kinds, bound = hold_places(s->heard), first;
    Reveals *pair = pair_of(s, z, seg[i]);
    size_t lo;
    if (known_at(pair, seg, n, &lo)) return; /* a stretch heard before says nothing new, and her contexts know it too */
    pair->passage = room_for(pair->passage, &pair->passages_cap, pair->n_passages + 1, sizeof *pair->passage);
    memmove(pair->passage + lo + 1, pair->passage + lo, (pair->n_passages - lo) * sizeof *pair->passage);
    pair->passage[lo] = (Passage){nought(n, sizeof *seg), n}, memcpy(pair->passage[lo].sym, seg, n * sizeof *seg), pair->n_passages++;
    if (pair->n_passages > bound * bound && !foretelling(s, pair, bound)) { /* past the places squared in stretches: some try
                                                                             * of theirs must be foretelling */
        pair_ends(s, z, seg[i]);
        return;
    }
    /* Semelparous passage cap: once a calibrated pair already holds a kept try and >= bound^2
     * distinct passages, stop hoarding raw line copies forever. */
    if (s->calibrated && pair->n_passages >= bound * bound) {
        bool has_kept = false, has_unkept_base = false;
        for (size_t q = 0; q < pair->n_tries; q++) {
            const Try *t = &s->tries[pair->tries[q]];
            if (t->dead) continue;
            if (t->kept_at) has_kept = true;
            else if (t->read >= READ_WHOLE) has_unkept_base = true;
        }
        if (has_kept && pair->valued && !has_unkept_base) {
            pair->n_passages--;
            free(pair->passage[lo].sym);
            memmove(pair->passage + lo, pair->passage + lo + 1, (pair->n_passages - lo) * sizeof *pair->passage);
            return;
        }
    }
    const size_t *label = seg + i + 1;
    size_t ln = n - i - 1;
    bool numbered = s->calibrated && pair->valued;
    for (size_t k = 0; !s->calibrated && k < s->n_kept && !numbered; k++) {
        const Try *t = &s->tries[s->kept[k]];
        numbered = t->rest == z && t->reveal == seg[i] && t->read == READ_PLACED && !t->dead;
    }
    Lessons ls = {s, label, ln, seg, n, nought(i + 1, sizeof *ls.history), NULL, 0, 0, NULL};
    size_t *marks = nought(i + 1, sizeof *marks), n_marks = 0;
    size_t *promote = nought(i + 1, sizeof *promote), n_promote = 0;
    bool *was_blocked = nought(i + 1, sizeof *was_blocked);
    for (size_t at = 0, h = 0; at <= i; at++) { /* no mark, then each kind before the reveal at its first place */
        size_t m = at ? seg[at - 1] : K;
        first = true;
        for (size_t q = 0; at && q + 1 < at && first; q++) first = seg[q] != m;
        if (!first) continue;
        pair = pair_of(s, z, seg[i]);
        marks[h] = m, was_blocked[h] = placed_blocked(s, pair, m);
        size_t ap = pending_from(pair, m);
        bool deferred = false;
        if (ap < pair->n_pending && pair->pending[ap].mark == m) {
            Pending *pm = &pair->pending[ap];
            bool same = ln == pm->label_n && (!ln || !memcmp(label, pm->label, ln * sizeof *label));
            if (same && pm->count < bound * bound) pm->count++, deferred = true;
            else pending_drop(s, pair, ap), promote[n_promote++] = m, deferred = true;
        } else if (!pair_has_base(s, pair, m)) {
            pending_add(s, pair, ap, m, label, ln), deferred = true;
        }
        if (!deferred) {
            (void)history_of(s, seg, i, m, &ls.history[h]);
            for (size_t read = READ_WHOLE; read < READ_TURNED; read++) { /* whole and by its places; turned readings wait on a placed collision */
                size_t which = try_of(s, z, seg[i], m, read); /* found or made first: making one may move the tries */
                if (which != NONE && !s->tries[which].dead) lesson(&ls, which, h);
            }
        }
        if (m < K) { /* with a mark, its reading as a product too */
            size_t which = try_of(s, z, seg[i], m, READ_PRODUCT);
            if (numbered && which != NONE && !s->tries[which].dead) lessons_learned(&ls), learn_product(s, which, seg, i, label, ln);
        }
        if (!deferred) {
            pair = pair_of(s, z, seg[i]);
            for (size_t q = tries_from(s, pair, m, READ_TURNED); q < pair->n_tries && s->tries[pair->tries[q]].mark == m; q++)
                if (!s->tries[pair->tries[q]].dead) lesson(&ls, pair->tries[q], h);
        }
        h++, n_marks = h;
    }
    lessons_learned(&ls);
    spawn_base_all(s, z, seg[i], lo, promote, n_promote);
    if (ln) {
        size_t *lbl = nought(ln, sizeof *lbl), n_lbl = 0;
        for (size_t x = 0; x < ln; x++) {
            first = true;
            for (size_t q = 0; q < x && first; q++) first = label[q] != label[x];
            if (first) lbl[n_lbl++] = label[x];
        }
        for (size_t h = 0; h < n_marks; h++) {
            size_t m = marks[h];
            if (!placed_blocked(s, pair_seen(s, z, seg[i]), m)) continue;
            if (!was_blocked[h]) spawn_turned_all(s, z, seg[i], m);
            else if (n_lbl == 1) spawn_turned(s, z, seg[i], m, lbl[0]);
            else spawn_turned_some(s, z, seg[i], m, lbl, n_lbl);
        }
        free(lbl);
    } else {
        for (size_t h = 0; h < n_marks; h++) {
            size_t m = marks[h];
            if (!placed_blocked(s, pair_seen(s, z, seg[i]), m)) continue;
            if (!was_blocked[h]) spawn_turned_all(s, z, seg[i], m);
        }
    }
    for (size_t h = 0; h <= i; h++) vector_free(&ls.history[h]);
    free(ls.history), free(ls.lesson), free(ls.dies), free(marks), free(promote), free(was_blocked);
}

/* What a place's stretch kept apart learns, place by place in order: each reveal not heard before, then the other orders. */
static void stretch_learn(Steps *s, size_t z) {
    Course *c = course_of(s);
    for (size_t k = 0; k < c->n_news && c->n_news != NONE; k++) {
        size_t pos = c->news[k];
        size_t off = c->seg_tail && k < c->news_off_cap ? c->news_off[k] : 0;
        const Reveals *pair = pair_seen(s, z, c->seg[pos]);
        if (!pair->dead && !((pair->n_tries || pair->n_ended) && !pair->live && !pair->n_pending))
            reveal_new(s, z, c->seg + off, c->n_seg - off, pos - off), c = course_of(s);
    }
    if (c->n_news != NONE) {
        if (!c->seg_tail) steps_ordered(s, z, c->seg, c->n_seg);
        else if (c->n_news) {
            size_t off = c->news_off_cap ? c->news_off[0] : 0;
            steps_ordered(s, z, c->seg + off, c->n_seg - off);
        }
    }
}

/* For an unblinded trailing window of a long line (> bound), find the tightest inline clause
 * starting after the highest-frequency separator (discovered dynamically from s->count, zero ASCII)
 * around candidate reveal index `i`: enclosing token if embedded (e.g. "12+35=47"), or up to
 * three preceding non-sep tokens if sep-spaced (e.g. "12 + 35 = 47"). */
static size_t inline_clause_off(const size_t *seg, size_t i, size_t sep) {
    if (sep == NONE || !i) return 0;
    size_t p = i;
    if (seg[i - 1] != sep) {
        while (p && seg[p - 1] != sep) p--;
        return p;
    }
    size_t toks = 1 + 1 + 1;
    while (p && toks) {
        while (p && seg[p - 1] == sep) p--;
        if (!p) break;
        while (p && seg[p - 1] != sep) p--;
        toks--;
    }
    return p;
}

static bool is_unblind_rest(const Steps *s, size_t z, size_t bound) {
    if (!s->unblind || !bound || z >= s->kinds || !s->heard) return false;
    if (s->rest_sym != NONE) return z == s->rest_sym;
    return hold_product(s->count[z], bound, "rest rate") <= s->heard &&
           hold_product(s->count[z], hold_product(bound, bound, "rest band"), "rest band") >= s->heard;
}

/* A stretch ended at place c, what its place makes of it apart, the pairs as they stood: the rest's turns, each reveal's clean run
 * (logged, to be undone), and the reveals no stretch heard before (c->news, learned in place order by stretch_learn). */
static void stretch_own(const Steps *s, Course *c, size_t z, Since *at, size_t heard) {
    size_t bound = hold_places(heard), turns = ++(at ? at : since_of(c, z))->turns, n = c->n_seg;
    const size_t *seg = c->seg;
    c->n_undo = c->n_news = 0, c->own = true;
    if (s->rest_mask && (z >= s->rest_mask_n || !s->rest_mask[z]))
        return c->n_news = NONE, cleans_let_go(c, z, turns, 0);
    bool long_rest = is_unblind_rest(s, z, bound);
    size_t max_gap = long_rest ? hold_places(bound) : 0;
    if (!c->seg_tail && n > bound) return c->n_news = NONE, cleans_let_go(c, z, turns, max_gap); /* a stretch longer than the places is passed over */
    if (c->seg_tail && !long_rest) return c->n_news = NONE, cleans_let_go(c, z, turns, 0);
    size_t dom_sep = NONE, dom_cnt = 0;
    if (c->seg_tail) {
        for (size_t i = 0; i < n; i++) {
            size_t x = seg[i];
            if (x < s->kinds && s->count[x] > dom_cnt) dom_cnt = s->count[x], dom_sep = x;
        }
    }
    const size_t *skip_row = s->pair_skip && z < s->pair_grid_k ? s->pair_skip : NULL;
    size_t row_base = skip_row ? z * s->pair_grid_k : 0;
    size_t once_m[STEPS_WORDS] = {0}, dup_m[STEPS_WORDS] = {0};
    bool fast_dup = true;
    for (size_t i = 0; i < n; i++) {
        size_t x = seg[i];
        if (x >= STEPS_GRID) { fast_dup = false; break; }
        size_t w = x / SPAN_PLACES, b = (size_t)1 << (x % SPAN_PLACES);
        if (once_m[w] & b) dup_m[w] |= b;
        else once_m[w] |= b;
    }
    if (fast_dup) memset(once_m, 0, sizeof once_m);
    for (size_t i = 0; i < n; i++) {
        size_t sym = seg[i];
        if (c->seg_tail && sym == dom_sep) continue;
        if (skip_row && sym < s->pair_grid_k) {
            size_t cell = row_base + sym;
            if ((skip_row[cell / SPAN_PLACES] >> (cell % SPAN_PLACES)) & 1) continue;
        }
        bool again = false;
        if (fast_dup) {
            size_t w = sym / SPAN_PLACES, b = (size_t)1 << (sym % SPAN_PLACES);
            if (once_m[w] & b) continue;
            once_m[w] |= b;
            again = (dup_m[w] & b) != 0;
        } else {
            bool first = true;
            for (size_t q = 0; q < i && first; q++) first = seg[q] != sym;
            if (!first) continue;
        }
        const Reveals *pair = pair_seen(s, z, sym);
        if (pair_skipped(pair)) continue;
        if (!fast_dup)
            for (size_t q = i + 1; q < n && !again; q++) again = seg[q] == sym;
        size_t off = c->seg_tail ? inline_clause_off(seg, i, dom_sep) : 0;
        if (c->seg_tail && (!off || i <= off || i + 1 >= n || n - off > bound)) continue;
        Clean *run = clean_of(c, z, sym);
        c->undo = room_for(c->undo, &c->undo_cap, c->n_undo + 1, sizeof *c->undo), c->undo[c->n_undo++] = *run;
        if (again) { run->clean = 0; continue; }
        if (c->seg_tail) {
            bool iso = i && seg[i - 1] == dom_sep && i + 1 < n && seg[i + 1] == dom_sep;
            bool rare = s->heard && sym < s->kinds && hold_product(s->count[sym], bound, "reveal rate") <= s->heard;
            if (!iso && !rare) { run->clean = 0; continue; }
        }
        bool contiguous = long_rest ? (run->last && turns >= run->last && turns - run->last <= max_gap)
                                    : (run->last + 1 == turns);
        run->clean = contiguous ? run->clean + 1 : 1, run->last = turns;
        size_t pos;
        if (run->clean > bound && !known_at(pair, seg + off, n - off, &pos)) {
            c->news = room_for(c->news, &c->news_cap, c->n_news + 1, sizeof *c->news);
            if (c->seg_tail) {
                c->news_off = room_for(c->news_off, &c->news_off_cap, c->n_news + 1, sizeof *c->news_off);
                c->news_off[c->n_news] = off;
            }
            c->news[c->n_news++] = i;
        }
    }
    cleans_let_go(c, z, turns, max_gap);
}

/* Whether a try foretells the label of a stretch heard (its passage, the reveal at its first place): its equations bring the
 * history before the reveal to it. */
static bool foretells(Steps *s, size_t which, const Passage *p) {
    Try *t = &s->tries[which];
    size_t i = 0;
    while (i < p->n && p->sym[i] != t->reveal) i++;
    if (i == p->n || t->read < READ_PRODUCT) return false;
    if (t->read == READ_PRODUCT) {
        size_t num = numerals(s, t->rest, t->reveal), q = 0, a, b, c;
        while (q < i && p->sym[q] != t->mark) q++;
        if (num == NONE || q == i) return false;
        const Try *nt = &s->tries[num];
        return value(s, nt, p->sym, q, &a) && value(s, nt, p->sym + q + 1, i - q - 1, &b) && value(s, nt, p->sym + i + 1, p->n - i - 1, &c) &&
               hold_product(a, b, "a product") == c;
    }
    Vector history; /* its equations bring the history to the label, as when it learned it */
    bool holds = history_of(s, p->sym, i, t->mark, &history), said = false;
    if (holds) {
        size_t j = 0, n = p->n - i - 1;
        while (j < t->n_labels && !(t->label_n[j] == n && !memcmp(t->label[j], p->sym + i + 1, n * sizeof *p->sym))) j++;
        label_less(s, t, p->sym + i + 1, n, j, &history), reduced(t, &history), said = !history.n;
    }
    vector_free(&history);
    return said;
}

/* A reading with a turn is kept once: only for what it foretells that the readings of its rest, reveal and mark kept by their
 * places (plain, or with a turn) do not. A reading whose turn never changes what it foretells is the plain reading again. */
/* What a try foretold less what it got wrong, in places, past its name: a label foretold saves the places one of its labels takes,
 * and a label got wrong costs what her tell put on the kind it said above every other, a half span. */
static bool worth_keeping(const Try *t, size_t name) {
    return hold_product(t->foretold, hold_lg(t->n_labels), "what a try foretold") > hold_sum(name, hold_product(t->wrong, HALF << HOLD_FRACTION, "what a try got wrong"), "a try's name and wrongs");
}

typedef struct {
    Vector *row, *made; /* equations in echelon, each with the lines it is made of (a line's number as its column) */
    size_t n, cap;
} Solved;

static void solved_free(Solved *e) {
    for (size_t r = 0; r < e->n; r++) {
        vector_free(e->row+r);
        if (e->made) vector_free(e->made+r);
    }
    free(e->row), free(e->made), *e = (Solved){0};
}

/* Record which observations support an equation on the first
 * passage. Later trials omitting a line consume only the rows. */
static Solved solve(const Vector *eq, size_t n, bool *leaned) {
    Solved e = {0};
    for (size_t k = 0; k < n; k++) {
        Vector v = vector_copy(&eq[k]), p = {0};
        vector_push(&p,k,1);
        reduce_by(e.row,e.n,&v,e.made,&p);
        if (!v.n) {
            for (size_t i = 0; i < p.n; i++)
                if (p.term[i].col != k) leaned[p.term[i].col] = true;
            vector_free(&v), vector_free(&p);
            continue;
        }
        span inverse = ring_inverse(v.term[0].val);
        for (size_t i = 0; i < v.n; i++) v.term[i].val = ring_times(v.term[i].val, inverse);
        for (size_t i = 0; i < p.n; i++) p.term[i].val = ring_times(p.term[i].val, inverse);
        size_t at = 0;
        while (at < e.n && e.row[at].term[0].col < v.term[0].col) at++;
        if (e.n == e.cap) {
            e.cap = room_past(e.n+1);
            e.row = resized(e.row,e.cap,sizeof *e.row);
            e.made = resized(e.made,e.cap,sizeof *e.made);
        }
        memmove(e.row+at+1,e.row+at,(e.n-at)*sizeof *e.row);
        memmove(e.made+at+1,e.made+at,(e.n-at)*sizeof *e.made);
        e.row[at] = v, e.made[at] = p, e.n++;
    }
    return e;
}

/* The last term of a row's provenance is its arriving observation.
 * Rows are stored in pivot order. Keep the inverse map so we can
 * visit those same rows in arrival order. */
static size_t *arrivals(const Solved *all, size_t n) {
    size_t *at = nought(n+1,sizeof *at);
    for (size_t i = 0; i < all->n; i++) {
        const Vector *v = all->made+i;
        if (!v->n || v->term[v->n-1].col >= n) refuse("an equation without an origin");
        at[v->term[v->n-1].col] = i+1;
    }
    return at;
}

/* Remove an independent observation used by no dependent one.
 * One pivot is missing. Its row u, reduced against every surviving
 * pivot so far, still has coefficient a on the omitted observation.
 * Cancel that same coefficient in each new row. When the missing
 * pivot is earlier, this fills it and the vacancy moves to the new
 * pivot. Otherwise the new pivot stands. Keep each original row
 * order and monic normalisation, including the tail of the row. */
static Solved without_line(const Solved *all, const size_t *at, size_t n, size_t omit) {
    if (omit >= n || !at[omit]) refuse("a dependent observation removed");
    size_t hole = at[omit]-1;
    Vector u = vector_copy(all->row+hole);
    span inverse = ring_inverse(vector_at(all->made+hole,omit));
    Solved out = {.row=nought(all->n,sizeof(Vector)), .n=all->n-1, .cap=all->n};
    for (size_t j = 0; j < n; j++) {
        if (!at[j] || j == omit) continue;
        size_t r = at[j]-1;
        const Vector *original = all->row+r;
        Vector v = vector_copy(original);
        span c = j < omit ? 0 : vector_at(all->made+r,omit);
        if (c) {
            vector_take(&v,ring_times(c,inverse),&u);
            if (r > hole) {
                if (!v.n || v.term[0].col != u.term[0].col) refuse("a lost pivot");
                span factor = ring_inverse(v.term[0].val);
                for (size_t x = 0; x < v.n; x++) v.term[x].val = ring_times(factor,v.term[x].val);
                out.row[hole] = v, hole = r;
                vector_free(&u), u = vector_copy(original), inverse = ring_inverse(c);
                continue;
            }
        } else if (j > omit && r > hole) {
            span x = vector_at(&u,original->term[0].col);
            if (x) vector_take(&u,x,original);
        }
        out.row[r] = v;
    }
    vector_free(&u);
    if (hole < out.n) memmove(out.row+hole,out.row+hole+1,(out.n-hole)*sizeof *out.row);
    return out;
}

static void rows_become(Try *t, Solved *e) { /* the try's equations become these; what was read off them is read again */
    for (size_t r = 0; r < t->n_rows; r++) vector_free(&t->row[r]);
    free(t->row);
    for (size_t r = 0; e->made && r < e->n; r++) vector_free(&e->made[r]);
    free(e->made);
    t->row = e->row, t->n_rows = e->n, t->rows_cap = e->cap, *e = (Solved){0};
    t->digit_rows = t->worth_rows = 0, t->n_worth = 0, t->version++;
}

static bool named(const Steps *s, Try *t, const Vector *history, Said *out);

/* Two labels at one place (the a-th and b-th heard), mended by the one line to blame: a line no other line's equation leans on,
 * without which no two labels stand at one place and the others name another label at its history. True where one is found: it
 * is a label got wrong, and the try's equations are solved again without it. The lines are the pair's stretches, each once, the
 * shorter first, less those the try got wrong. */
static bool mend(Steps *s, const Reveals *pair, Try *t, size_t a, size_t b) {
    size_t n = 0, *from = nought(pair->n_passages ? pair->n_passages : 1, sizeof *from);
    Vector *eq = nought(pair->n_passages ? pair->n_passages : 1, sizeof *eq);
    for (size_t k = 0; k < pair->n_passages; k++) {
        const Passage *g = &pair->passage[k];
        bool wrong = false;
        for (size_t w = 0; w < t->n_wrongs && !wrong; w++) wrong = passage_order(&t->wrongs[w], g->sym, g->n) == SAME;
        size_t i = 0;
        while (i < g->n && g->sym[i] != t->reveal) i++;
        if (wrong || !history_of(s, g->sym, i, t->mark, &eq[n])) continue;
        size_t j = t->read == READ_WHOLE ? label_of(t, g->sym + i + 1, g->n - i - 1) : 0;
        label_less(s, t, g->sym + i + 1, g->n - i - 1, j, &eq[n]), from[n++] = k;
    }
    bool *leaned = nought(n ? n : 1, sizeof *leaned), mended = false;
    Solved all = solve(eq,n,leaned);
    size_t *origin = arrivals(&all,n);
    Vector d = {0}, p = {0}, other = {0};
    label_less(s, t, t->label[b], t->label_n[b], b, &d), label_less(s, t, t->label[a], t->label_n[a], a, &other), vector_take(&d, 1, &other);
    reduce_by(all.row,all.n,&d,all.made,&p);
    for (size_t c = 0; c < p.n && !mended; c++) {
        size_t line = p.term[c].col;
        if (leaned[line]) continue;
        Solved without = without_line(&all,origin,n,line);
        rows_become(t, &without);
        const Passage *g = &pair->passage[from[line]];
        size_t i = 0;
        while (g->sym[i] != t->reveal) i++;
        Vector h;
        (void)history_of(s, g->sym, i, t->mark, &h);
        mended = sound(s, t) && named(s, t, &h, &t->answer) && !(t->answer.n == g->n - i - 1 && !memcmp(t->answer.sym, g->sym + i + 1, t->answer.n * sizeof *t->answer.sym));
        vector_free(&h);
        t->version++;
        if (mended) wrong_label(t, g->sym, g->n);
    }
    free(origin);
    if (!mended) rows_become(t,&all); /* the original equations never changed */
    for (size_t k = 0; k < n; k++) vector_free(&eq[k]);
    vector_free(&d), vector_free(&p), vector_free(&other), solved_free(&all), free(eq), free(from), free(leaned);
    return mended;
}

static bool sound_with(const Steps *s, const Try *t, const Vector *row, size_t n_rows) {
    Try tmp = *t;
    tmp.row = (Vector *)row, tmp.n_rows = n_rows;
    size_t a, b;
    return !collision(s, &tmp, &a, &b);
}

static bool half_collides(const Steps *s, const Try *t, const Vector *eq, size_t n, size_t mode, size_t side) {
    Vector *row = nought(n + 1, sizeof *row);
    size_t nr = 0;
    for (size_t k = 0; k < n; k++) {
        bool take = mode ? (((k >> (mode - 1)) & 1) == side) : (side ? k >= (n >> 1) : k < (n >> 1));
        if (!take) continue;
        Vector v = vector_copy(&eq[k]);
        reduce_by(row, nr, &v, NULL, NULL);
        if (!v.n) { vector_free(&v); continue; }
        span inv = ring_inverse(v.term[0].val);
        for (size_t i = 0; i < v.n; i++) v.term[i].val = ring_times(v.term[i].val, inv);
        size_t at = 0;
        while (at < nr && row[at].term[0].col < v.term[0].col) at++;
        memmove(row + at + 1, row + at, (nr - at) * sizeof *row);
        row[at] = v, nr++;
    }
    bool col = !sound_with(s, t, row, nr);
    for (size_t r = 0; r < nr; r++) vector_free(&row[r]);
    free(row);
    return col;
}

/* Matroid collapse certificate: a try with a label collision whose colliding pairs' uncorroborated line supports share no
 * single passage whose removal restores soundness can never be saved by mend(). Fast disjoint-half certificates run first
 * without tracking made[]; full solve() runs while n <= 2*bound. Purely read-only on s, pair and t. */
static bool unmendable_collision_to(const Steps *s, const Reveals *pair, const Try *t, size_t limit, bool *collided) {
    if (collided) *collided = false;
    if (t->n_labels <= 1) return false;
    size_t ca, cb;
    if (!collision(s, t, &ca, &cb)) return false;
    if (collided) *collided = true;
    size_t n = 0, cap = limit < pair->n_passages ? limit : pair->n_passages;
    Vector *eq = nought(cap ? cap : 1, sizeof *eq);
    for (size_t k = 0; k < cap; k++) {
        const Passage *g = &pair->passage[k];
        bool wrong = false;
        for (size_t w = 0; w < t->n_wrongs && !wrong; w++) wrong = passage_order(&t->wrongs[w], g->sym, g->n) == SAME;
        size_t i = 0;
        while (i < g->n && g->sym[i] != t->reveal) i++;
        if (wrong || !history_of(s, g->sym, i, t->mark, &eq[n])) continue;
        size_t j = 0;
        if (t->read == READ_WHOLE) {
            size_t ln = g->n - i - 1;
            const size_t *lab = g->sym + i + 1;
            while (j < t->n_labels && !(t->label_n[j] == ln && !memcmp(t->label[j], lab, ln * sizeof *lab))) j++;
            if (j == t->n_labels) { vector_free(&eq[n]); continue; }
        }
        label_less(s, t, g->sym + i + 1, g->n - i - 1, j, &eq[n]), n++;
    }
    bool disjoint = false;
    for (size_t mode = 0; mode <= 1 + 1 && !disjoint && n > 1; mode++)
        disjoint = half_collides(s, t, eq, n, mode, 0) && half_collides(s, t, eq, n, mode, 1);
    if (disjoint) {
        for (size_t k = 0; k < n; k++) vector_free(&eq[k]);
        free(eq);
        return true;
    }
    size_t bound = hold_places(s->heard);
    if (n > bound + bound) {
        for (size_t k = 0; k < n; k++) vector_free(&eq[k]);
        free(eq);
        return false;
    }
    Vector *left = nought(t->n_labels, sizeof *left);
    size_t *pa = nought(t->n_labels, sizeof *pa), *pb = nought(t->n_labels, sizeof *pb), np = 0;
    for (size_t j = 0; j < t->n_labels; j++) {
        label_less(s, t, t->label[j], t->label_n[j], j, &left[j]), reduced(t, &left[j]);
        for (size_t i = 0; i < j; i++)
            if (vector_same(&left[i], &left[j])) { pa[np] = i, pb[np] = j, np++; break; }
    }
    for (size_t j = 0; j < t->n_labels; j++) vector_free(&left[j]);
    free(left);
    bool *leaned = nought(n ? n : 1, sizeof *leaned), *cand = nought(n ? n : 1, sizeof *cand), *hit = nought(n ? n : 1, sizeof *hit);
    Solved all = solve(eq, n, leaned);
    size_t n_cand = 0;
    for (size_t k = 0; k < n; k++) if (!leaned[k]) cand[k] = true, n_cand++;
    for (size_t q = 0; q < np && n_cand; q++) {
        Vector d = {0}, p = {0}, other = {0};
        label_less(s, t, t->label[pb[q]], t->label_n[pb[q]], pb[q], &d);
        label_less(s, t, t->label[pa[q]], t->label_n[pa[q]], pa[q], &other);
        vector_take(&d, 1, &other), reduce_by(all.row, all.n, &d, all.made, &p);
        memset(hit, 0, n * sizeof *hit);
        for (size_t c = 0; c < p.n; c++) hit[p.term[c].col] = true;
        n_cand = 0;
        for (size_t k = 0; k < n; k++) cand[k] = cand[k] && hit[k], n_cand += cand[k];
        vector_free(&d), vector_free(&p), vector_free(&other);
    }
    bool saveable = false;
    if (n_cand) {
        size_t *origin = arrivals(&all, n);
        for (size_t line = 0; line < n && !saveable; line++) {
            if (!cand[line] || !origin[line]) continue;
            Solved without = without_line(&all, origin, n, line);
            saveable = sound_with(s, t, without.row, without.n);
            solved_free(&without);
        }
        free(origin);
    }
    for (size_t k = 0; k < n; k++) vector_free(&eq[k]);
    solved_free(&all), free(eq), free(leaned), free(cand), free(hit), free(pa), free(pb);
    return !saveable;
}

/* Exact turn-character support theorem: in READ_TURNED + c, every passage whose label lacks c produces the exact same
 * equation as in READ_PLACED. If the READ_PLACED collision pairs whose labels and equation supports never contain c have
 * empty support intersection, then no single line dropped by mend() can clear them: READ_TURNED + c is provably unmendable. */
static void turned_prune(const Steps *s, const Reveals *pair, size_t m, bool *dead_c, bool *all_dead) {
    *all_dead = false;
    size_t K = s->kinds, ap = tries_from(s, pair, m, READ_PLACED);
    if (ap < pair->n_tries && s->tries[pair->tries[ap]].mark == m && s->tries[pair->tries[ap]].read == READ_PLACED && s->tries[pair->tries[ap]].n_wrongs)
        return;
    Try pt = {.rest = pair->rest, .reveal = pair->reveal, .mark = m, .read = READ_PLACED};
    size_t n = 0, cap = pair->n_passages ? pair->n_passages : 1;
    Vector *eq = nought(cap, sizeof *eq);
    size_t *from = nought(cap, sizeof *from), *rev_at = nought(cap, sizeof *rev_at);
    for (size_t k = 0; k < pair->n_passages; k++) {
        const Passage *g = &pair->passage[k];
        size_t i = 0;
        while (i < g->n && g->sym[i] != pair->reveal) i++;
        if (i == g->n || !history_of(s, g->sym, i, m, &eq[n])) continue;
        (void)label_of(&pt, g->sym + i + 1, g->n - i - 1);
        label_less(s, &pt, g->sym + i + 1, g->n - i - 1, 0, &eq[n]);
        from[n] = k, rev_at[n] = i, n++;
    }
    size_t bound = hold_places(s->heard);
    if (n <= 1 || pt.n_labels <= 1 || n > bound + bound) {
        for (size_t k = 0; k < n; k++) vector_free(&eq[k]);
        try_retired(&pt), free(eq), free(from), free(rev_at);
        return;
    }
    bool *leaned = nought(n, sizeof *leaned);
    Solved all = solve(eq, n, leaned);
    Vector *left = nought(pt.n_labels, sizeof *left);
    size_t *pa = nought(pt.n_labels, sizeof *pa), *pb = nought(pt.n_labels, sizeof *pb), np = 0;
    for (size_t j = 0; j < pt.n_labels; j++) {
        label_less(s, &pt, pt.label[j], pt.label_n[j], j, &left[j]), reduce_by(all.row, all.n, &left[j], NULL, NULL);
        for (size_t i = 0; i < j; i++)
            if (vector_same(&left[i], &left[j])) { pa[np] = i, pb[np] = j, np++; break; }
    }
    for (size_t j = 0; j < pt.n_labels; j++) vector_free(&left[j]);
    free(left);
    if (np) {
        Vector *supp = nought(np, sizeof *supp);
        bool *has_char = nought(np * K, sizeof *has_char), *in_any = nought(K, sizeof *in_any);
        size_t *cnt = nought(n, sizeof *cnt);
        for (size_t q = 0; q < np; q++) {
            Vector d = {0}, other = {0};
            label_less(s, &pt, pt.label[pb[q]], pt.label_n[pb[q]], pb[q], &d);
            label_less(s, &pt, pt.label[pa[q]], pt.label_n[pa[q]], pa[q], &other);
            vector_take(&d, 1, &other), reduce_by(all.row, all.n, &d, all.made, &supp[q]);
            vector_free(&d), vector_free(&other);
            bool *row = has_char + q * K;
            for (size_t x = 0; x < pt.label_n[pa[q]]; x++) if (pt.label[pa[q]][x] < K) row[pt.label[pa[q]][x]] = in_any[pt.label[pa[q]][x]] = true;
            for (size_t x = 0; x < pt.label_n[pb[q]]; x++) if (pt.label[pb[q]][x] < K) row[pt.label[pb[q]][x]] = in_any[pt.label[pb[q]][x]] = true;
            for (size_t x = 0; x < supp[q].n; x++) {
                size_t ek = supp[q].term[x].col;
                cnt[ek]++;
                const Passage *g = &pair->passage[from[ek]];
                for (size_t y = rev_at[ek] + 1; y < g->n; y++) if (g->sym[y] < K) row[g->sym[y]] = in_any[g->sym[y]] = true;
            }
        }
        bool unseen_dead = true;
        for (size_t k = 0; k < n && unseen_dead; k++) unseen_dead = cnt[k] != np;
        bool every = unseen_dead;
        for (size_t c = 0; c < K; c++) {
            if (!in_any[c]) { dead_c[c] = unseen_dead; continue; }
            memset(cnt, 0, n * sizeof *cnt);
            size_t nu = 0;
            for (size_t q = 0; q < np; q++) {
                if (has_char[q * K + c]) continue;
                nu++;
                for (size_t x = 0; x < supp[q].n; x++) cnt[supp[q].term[x].col]++;
            }
            bool ok = true;
            if (nu) for (size_t k = 0; k < n && ok; k++) ok = cnt[k] != nu;
            else ok = false;
            dead_c[c] = ok;
            if (!ok) every = false;
        }
        *all_dead = every;
        for (size_t q = 0; q < np; q++) vector_free(&supp[q]);
        free(supp), free(has_char), free(in_any), free(cnt);
    }
    for (size_t k = 0; k < n; k++) vector_free(&eq[k]);
    solved_free(&all), try_retired(&pt), free(eq), free(from), free(rev_at), free(leaned), free(pa), free(pb);
}

static bool adds(Steps *s, const Reveals *pair, size_t which) {
    Try *t = &s->tries[which];
    if (t->read == READ_PLACED && !digits(s, t)) {
        bool has_whole = false;
        for (size_t q = 0; q < pair->n_tries; q++) {
            const Try *u = &s->tries[pair->tries[q]];
            has_whole |= u->mark == t->mark && u->read == READ_WHOLE && u->kept_at && !u->dead && u->n_rows <= t->n_rows;
        }
        if (has_whole) {
            bool novel = false;
            for (size_t k = 0; k < pair->n_passages && !novel; k++) {
                if (!foretells(s, which, &pair->passage[k])) continue;
                bool known = false;
                for (size_t q = 0; q < pair->n_tries && !known; q++) {
                    const Try *u = &s->tries[pair->tries[q]];
                    known = u->mark == t->mark && u->read == READ_WHOLE && u->kept_at && !u->dead &&
                            u->n_rows <= t->n_rows && foretells(s, pair->tries[q], &pair->passage[k]);
                }
                if (!known) novel = true;
            }
            if (!novel) return false;
        }
    }
    if (t->read < READ_TURNED) return true;
    bool any = false;
    for (size_t q = 0; q < pair->n_tries; q++) {
        const Try *u = &s->tries[pair->tries[q]];
        any |= u->mark == t->mark && u->read >= READ_PLACED && u->kept_at && !u->dead;
    }
    if (!any) return true;
    for (size_t k = 0; k < pair->n_passages; k++) {
        if (!foretells(s, which, &pair->passage[k])) continue;
        bool known = false;
        for (size_t q = 0; q < pair->n_tries && !known; q++) {
            const Try *u = &s->tries[pair->tries[q]];
            known = u->mark == t->mark && u->read >= READ_PLACED && u->kept_at && !u->dead && foretells(s, pair->tries[q], &pair->passage[k]);
        }
        if (!known) return true;
    }
    return false;
}

void steps_enter(Steps *s, size_t k) {
    if (k >= s->n_place) {
        size_t cap = room_past(k + 1);
        s->place = resized(s->place, cap, sizeof *s->place);
        memset(s->place + s->n_place, 0, (cap - s->n_place) * sizeof *s->place);
        s->n_place = cap;
    }
    s->here = k;
}

void steps_init(Steps *s, size_t kinds) {
    memset(s, 0, sizeof *s);
    s->kinds = kinds, s->rest_sym = NONE, s->count = nought(kinds, sizeof *s->count);
    steps_enter(s, 0);
}

void steps_free(Steps *s) {
    for (size_t i = 0; i < s->n_tries; i++) {
        if (!s->reading) { if (!s->tries[i].dead) try_retired(s->tries + i); }
        else if (s->tries[i].kept_at) try_retired(s->tries + i);
    }
    for (size_t k = 0; k < s->n_place; k++) {
        Course *c = &s->place[k];
        for (size_t m = 0; m < c->n_named; m++) free(c->named[m].asked), free(c->named[m].answer.sym);
        for (size_t i = 0; i < c->positions_cap; i++) free(c->positions[i].at);
        free(c->positions);
        free(c->heard), free(c->since), free(c->since_at), free(c->clean), free(c->line), free(c->line_cnt), free(c->named), free(c->seg);
        free(c->undo), free(c->news), free(c->news_off);
    }
    for (size_t at = 0; at < s->n_pair; at++) {
        for (size_t i = 0; i < s->pair[at].n_passages; i++) free(s->pair[at].passage[i].sym);
        for (size_t i = 0; i < s->pair[at].n_pending; i++) free(s->pair[at].pending[i].label);
        free(s->pair[at].passage), free(s->pair[at].tries), free(s->pair[at].ended), free(s->pair[at].pending);
    }
    free(s->count), free(s->place), free(s->tries), free(s->free_try), free(s->pair), free(s->pair_order), free(s->pair_idx), free(s->pair_skip), free(s->kept), free(s->told), free(s->scale_of), free(s->scale_known), free(s->rest_mask);
    memset(s, 0, sizeof *s);
}

void steps_filter_rests(Steps *s, const bool *allowed, size_t n) {
    if (!allowed || !n) {
        free(s->rest_mask), s->rest_mask = NULL, s->rest_mask_n = 0;
        return;
    }
    if (s->rest_mask && s->rest_mask_n == n && !memcmp(s->rest_mask, allowed, n * sizeof *allowed))
        return;
    s->rest_mask = resized(s->rest_mask, n, sizeof *s->rest_mask);
    memcpy(s->rest_mask, allowed, n * sizeof *allowed);
    s->rest_mask_n = n;
    if (s->reading) return;
    bool changed = false;
    for (size_t pi = 0; pi < s->n_pair; pi++) {
        Reveals *pair = s->pair + pi;
        if (pair->dead || (pair->rest < n && allowed[pair->rest])) continue;
        bool has_kept = false;
        for (size_t j = 0; j < pair->n_tries && !has_kept; j++)
            has_kept = s->tries[pair->tries[j]].kept_at && !s->tries[pair->tries[j]].dead;
        if (has_kept) continue;
        pair_ends(s, pair->rest, pair->reveal), changed = true;
    }
    if (changed) {
        size_t left = 0;
        for (size_t k = 0; k < s->n_kept; k++)
            if (!s->tries[s->kept[k]].dead) s->kept[left++] = s->kept[k];
        s->n_kept = left, s->discarded = s->n_dead;
        s->scale_gen++, s->kept_gen++;
    }
}

static void steps_widen(Steps *s, size_t sym);

/* Many places each hold a short moving line. A single speaking
 * place instead follows an entire passage. Index its occurrences
 * in order, including the prefix brought back from a saved state. */
static void unindex(Course *c) {
    if (!c->indexed) return;
    for (size_t i = 0; i < c->positions_cap; i++) c->positions[i].n = 0;
    c->indexed = 0;
}

void steps_follow(Steps *s, size_t sym) {
    if (s->grows) steps_widen(s, sym);
    Course *c = course_of(s);
    c->proposed = 0;
    c->line = room_for(c->line, &c->line_cap, c->n_line + 1, sizeof *c->line);
    c->line[c->n_line++] = sym;
    c->line_bits_ok = false;
    if (s->calibrated && c->n_line > hold_places(s->heard)) while (c->indexed < c->n_line) {
        size_t x = c->line[c->indexed];
        c->positions = nought_for(c->positions,&c->positions_cap,x+1,sizeof *c->positions);
        Locations *v = c->positions+x;
        v->at = room_for(v->at,&v->cap,v->n+1,sizeof *v->at);
        v->at[v->n++] = c->indexed++;
    }
}

void steps_rest(Steps *s) { /* and every stretch being heard let go: what comes next does not follow it; she alone tells now (her
                              * state written as many places told: asked after it was read back, she built no label she had not
                              * heard, and her unsaid sums fell to 90 of 200 at 1 GiB) */
    Course *c = course_of(s);
    unindex(c);
    c->n_line = c->proposed = 0, c->line_bits_ok = false, s->tellers = false;
    for (size_t k = 0; k < c->n_since; k++) c->since[k].open = false;
}

/* The same lane in a new partition is a different interval of the
 * source. A run of evidence for a reveal cannot bridge that gap.
 * Leave every complete equation, price and clock in place. */
void steps_retire_place(Steps *s, size_t p) {
    if (p >= s->n_place) return;
    Course *c = s->place + p;
    unindex(c);
    c->n_line = c->proposed = c->n_clean = 0, c->line_bits_ok = false;
    memset(c->clean_mask, 0, sizeof c->clean_mask);
    c->oldest = c->clock, c->n_seg = NONE;
    for (size_t k = 0; k < c->n_since; k++) c->since[k].open = false;
    for (size_t m = 0; m < c->n_named; m++) free(c->named[m].asked), free(c->named[m].answer.sym);
    free(c->named), c->named = NULL, c->n_named = c->named_cap = 0;
}

void steps_separate(Steps *s) {
    for (size_t p = 0; p < s->n_place; p++) steps_retire_place(s, p);
}

/* Semelparous scaffold dissolution (GenerativeFlock.lean: productive_dissolution):
 * dissolve provably sterile unkept scaffolds during budget compaction while preserving
 * 100% of kept tries, active generalizing tries (foretold > 0), uncollided generalizing
 * READ_PLACED tries (for digit discovery and spawn_turned_all), and pair liveness:
 *  1. Empty READ_PRODUCT shells on unvalued pairs when removing them cannot drop
 *     pair->live to 0 on a pair with ended marks (preserving future mark admission);
 *  2. Dormant unkept READ_TURNED tries with >= 4 rows and zero foretold stretches:
 *     permanently dissolved via try_dies once n_rows >= bound, or revocably retired
 *     below bound when pair liveness permits;
 *  3. Sterile unkept READ_WHOLE / READ_PLACED / READ_TURNED tries with >= 2*bound rows
 *     and < 25% prediction hit rate ((foretold << 2) < n_rows), preserving uncollided
 *     generalizing READ_PLACED tries. */
void steps_compact(Steps *s) {
    if (s->reading || !s->n_pair || !s->n_tries) return;
    size_t bound = hold_places(s->heard);
    size_t sterile_rows = bound << 1;
    size_t min_turned = 1 + 1 + 1 + 1;
    for (size_t pi = 0; pi < s->n_pair; pi++) {
        Reveals *pair = s->pair + pi;
        if (pair->dead) continue;
        for (size_t q = pair->n_tries; q-- > 0;) {
            size_t which = pair->tries[q];
            Try *t = s->tries + which;
            if (t->dead || t->kept_at) continue;
            if (t->read == READ_PRODUCT && !pair->valued && !t->n_rows && !t->n_labels &&
                (pair->live > 1 || pair->n_pending || !pair->n_ended)) {
                try_retired(t);
                s->n_dead++, pair->live--;
                memmove(pair->tries + q, pair->tries + q + 1, (pair->n_tries - q - 1) * sizeof *pair->tries);
                pair->n_tries--;
                s->free_try = room_for(s->free_try, &s->free_try_cap, s->n_free_try + 1, sizeof *s->free_try);
                s->free_try[s->n_free_try++] = which;
                pair_cache_sync(s, pi);
                continue;
            }
            if (t->read >= READ_TURNED && !t->foretold && t->n_rows >= min_turned) {
                if (t->n_rows >= bound) {
                    try_dies(s, t);
                } else if (pair->live > 1 || pair->n_pending || !pair->n_ended) {
                    try_retired(t);
                    s->n_dead++, pair->live--;
                    memmove(pair->tries + q, pair->tries + q + 1, (pair->n_tries - q - 1) * sizeof *pair->tries);
                    pair->n_tries--;
                    s->free_try = room_for(s->free_try, &s->free_try_cap, s->n_free_try + 1, sizeof *s->free_try);
                    s->free_try[s->n_free_try++] = which;
                    pair_cache_sync(s, pi);
                }
                continue;
            }
            if (t->read >= READ_WHOLE && t->n_rows >= sterile_rows &&
                (t->foretold << 1 << 1) < t->n_rows &&
                (t->read != READ_PLACED || t->collided || !t->foretold))
                try_dies(s, t);
        }
        if (s->calibrated && pair->valued && pair->n_passages > bound * bound) {
            bool has_kept = false, has_unkept_base = false;
            for (size_t q = 0; q < pair->n_tries; q++) {
                const Try *t = &s->tries[pair->tries[q]];
                if (t->dead) continue;
                if (t->kept_at) has_kept = true;
                else if (t->read >= READ_WHOLE) has_unkept_base = true;
            }
            if (has_kept && !has_unkept_base) {
                for (size_t i = 0; i < pair->n_passages; i++) free(pair->passage[i].sym);
                free(pair->passage), pair->passage = NULL, pair->n_passages = pair->passages_cap = 0;
            }
        }
    }
}

static void heard_rest(Steps *s, size_t sym);
static void tries_weighed(Steps *s);

/* The places a try's name takes: the pair of kinds, its mark where it has one, how it reads, and what she has heard. */
static size_t try_name(const Steps *s, const Try *t) {
    size_t K = s->kinds;
    return (hold_places(K * (K - 1)) + (t->mark < K ? hold_places(K) : 0) + hold_places(K + 1 + 1) + hold_places(s->heard)) << HOLD_FRACTION;
}

/* The tries weighed when what she has heard doubles, in order: each its pair, itself, whether it is worth keeping, and whether
 * it ends (two of its labels at one place, even with one line mended). That touches its own try alone (its passages are read, not
 * changed), so every try is weighed on every core at once; what is kept is then decided in order, as a kept reading with a turn
 * asks what the others kept before it foretell. */
enum { WEIGHED = 1 + 1 + 1 + 1 };
typedef struct { Steps *s; size_t *weighed, n, cap, *before; } Weighing; /* before: the work of the tries before each, guessed by the
                                                                         * square of its labels (it sets each label against each) */

static size_t weighed_before(void *ctx, size_t part) { return ((const Weighing *)ctx)->before[part]; }

static bool collision(const Steps *s, const Try *t, size_t *a, size_t *b);
static bool mend(Steps *s, const Reveals *pair, Try *t, size_t a, size_t b);

static void weigh_tries(void *ctx, size_t core, size_t from, size_t to) {
    Weighing *w = ctx;
    (void)core;
    for (size_t k = from; k < to; k++) {
        size_t *e = w->weighed + k * WEIGHED, name, a, b;
        Try *t = &w->s->tries[e[1]];
        e[1 + 1] = worth_keeping(t, name = try_name(w->s, t)), e[1 + 1 + 1] = false;
        if (!e[1 + 1] && !t->kept_at) {
            if (t->read >= READ_WHOLE && (t->n_rows >= hold_places(w->s->heard) || (t->read == READ_PLACED && t->collided))) {
                bool col = false;
                e[1 + 1 + 1] = unmendable_collision(w->s, &w->s->pair[e[0]], t, &col);
                t->collided = t->collided || col;
            }
            continue;
        }
        if (!e[1 + 1] || t->kept_at) continue;
        bool apart = t->read != READ_PRODUCT && collision(w->s, t, &a, &b); /* one line mended between two doublings */
        if (apart && mend(w->s, &w->s->pair[e[0]], t, a, b) && worth_keeping(t, name)) apart = collision(w->s, t, &a, &b);
        e[1 + 1 + 1] = apart || !worth_keeping(t, name);
    }
}

/* Place c's own part of hearing sym when she has heard `heard` symbols: its line and ring, the stretch since sym's last that ends
 * there (into c->seg, its length in c->n_seg; NONE: none), and the kinds' stretches past the bound let go. It touches place c
 * alone, so many places hear their own parts on many cores at once. */
static Since *heard_own_ex(Course *c, size_t sym, size_t heard, bool unblind, bool need_seg) {
    if (c->indexed) unindex(c);
    size_t bound = hold_places(heard), now = c->clock;
    c->line = room_for(c->line, &c->line_cap, c->n_line + 1, sizeof *c->line), c->line[c->n_line++] = sym;
    size_t drop = 0;
    if (c->n_line > bound + bound) { /* the kept tries need no more than a stretch */
        drop = c->n_line - bound - bound;
        if (c->line_bits_ok) {
            size_t lim = SPAN_PLACES << 1 << 1;
            for (size_t d = 0; d < drop; d++) {
                size_t old = c->line[d];
                if (old < lim && !--c->line_cnt[old]) c->line_bits[old / SPAN_PLACES] &= ~((size_t)1 << (old % SPAN_PLACES));
            }
        }
        memmove(c->line, c->line + drop, (c->n_line - drop) * sizeof *c->line), c->n_line -= drop;
    }
    size_t lim_b = SPAN_PLACES << 1 << 1;
    if (c->n_line > ((size_t)1 << CHAR_BIT) - 1) c->line_bits_ok = false;
    else if (c->line_bits_ok) {
        if (sym < lim_b && !c->line_cnt[sym]++) c->line_bits[sym / SPAN_PLACES] |= (size_t)1 << (sym % SPAN_PLACES);
    } else {
        if (!c->line_cnt) c->line_cnt = nought(lim_b, sizeof *c->line_cnt);
        else memset(c->line_cnt, 0, lim_b * sizeof *c->line_cnt);
        size_t b0 = 0, b1 = 0, b2 = 0, b3 = 0;
        for (size_t i = 0; i < c->n_line; i++) {
            size_t x = c->line[i];
            if (x < lim_b && !c->line_cnt[x]++) {
                size_t w = x / SPAN_PLACES, bit = (size_t)1 << (x % SPAN_PLACES);
                if (!w) b0 |= bit;
                else if (w == 1) b1 |= bit;
                else if (w == (1 << 1)) b2 |= bit;
                else b3 |= bit;
            }
        }
        c->line_bits[0] = b0, c->line_bits[1] = b1, c->line_bits[1 << 1] = b2, c->line_bits[(1 << 1) + 1] = b3;
        c->line_bits_ok = true;
    }
    if (c->heard_cap < bound + bound + 1) { /* the ring holds the longest stretch heard, as the places grow by one */
        size_t cap = room_past(bound + bound + 1), *ring = nought(cap, sizeof *ring);
        for (size_t i = c->clock > c->heard_cap ? c->clock - c->heard_cap : 0; i < c->clock; i++) ring[i % cap] = c->heard[i % c->heard_cap];
        free(c->heard), c->heard = ring, c->heard_cap = cap;
    }
    size_t cap = c->heard_cap;
    bool pow2 = !(cap & (cap - 1));
    c->n_seg = NONE, c->seg_tail = false;
    Since *at = since_of(c, sym);
    if (at->open && now - at->last > 1) { /* a stretch since the last of this kind ends */
        size_t full = now - at->last - 1;
        if (!need_seg) {
            c->n_seg = 0;
        } else if (full <= bound) {
            c->n_seg = full;
            c->seg = room_for(c->seg, &c->seg_cap, c->n_seg + 1, sizeof *c->seg);
            size_t start = pow2 ? (at->last + 1) & (cap - 1) : (at->last + 1) % cap;
            size_t first = cap - start < c->n_seg ? cap - start : c->n_seg;
            memcpy(c->seg, c->heard + start, first * sizeof *c->seg);
            if (first < c->n_seg) memcpy(c->seg + first, c->heard, (c->n_seg - first) * sizeof *c->seg);
        } else if (unblind && bound) {
            size_t want = bound + bound;
            if (full < want) want = full;
            if (now < want) want = now;
            if (want > cap) want = cap;
            c->n_seg = want, c->seg_tail = true;
            c->seg = room_for(c->seg, &c->seg_cap, want + 1, sizeof *c->seg);
            size_t from_pos = now - want;
            size_t start = pow2 ? from_pos & (cap - 1) : from_pos % cap;
            size_t first = cap - start < want ? cap - start : want;
            memcpy(c->seg, c->heard + start, first * sizeof *c->seg);
            if (first < want) memcpy(c->seg + first, c->heard, (want - first) * sizeof *c->seg);
        } else {
            c->n_seg = full;
        }
    }
    at->open = true, at->last = now, c->heard[pow2 ? (now & (cap - 1)) : (now % cap)] = sym, c->clock = now + 1;
    if (now - c->oldest <= bound * bound) return at; /* no kind open here has lain past the places squared */
    size_t oldest = now;
    for (size_t k = 0; k < c->n_since; k++) { /* a gap past the places squared is no stretch of any pair's */
        Since *z = &c->since[k];
        if (z->open && z->kind != sym && now - z->last > bound * bound) z->open = false, z->turns++;
        else if (z->open && z->last < oldest) oldest = z->last;
    }
    c->oldest = oldest;
    return at;
}
static Since *heard_own(Course *c, size_t sym, size_t heard, bool unblind) {
    return heard_own_ex(c, sym, heard, unblind, true);
}

/* The kinds doubled past sym (Steps.grows): each try's equations laid again on the wider columns (a column's place, segment and kind
 * kept in their order), the mark of none with the kinds, and what was read off the columns read again as it is asked. */
static void steps_widen(Steps *s, size_t sym) {
    size_t K = s->kinds, K2 = room_past(sym + 1);
    if (sym < K) return;
    if (!s->grows) refuse("a symbol past the kinds the steps were given");
    for (size_t i = 0; i < s->n_tries; i++) {
        Try *t = &s->tries[i];
        if (t->mark == K) t->mark = K2;
        if (t->dead) continue;
        for (size_t r = 0; r < t->n_rows; r++) {
            Vector *v = t->row+r;
            if (v->source) {
                Vector copy = vector_copy(v);
                vector_free(v), *v = copy;
            }
            for (size_t q = 0; q < v->n; q++) v->term[q].col = v->term[q].col / K * K2 + v->term[q].col % K;
        }
        for (size_t l = 0; l < t->n_left; l++) vector_free(&t->left[l]);
        t->n_left = t->left_version = t->n_worth = t->worth_rows = t->digit_rows = t->held_version = 0;
    }
    for (size_t p = 0; p < s->n_pair; p++) {
        for (size_t q = 0; q < s->pair[p].n_ended; q++)
            if (s->pair[p].ended[q].mark == K) s->pair[p].ended[q].mark = K2;
        for (size_t q = 0; q < s->pair[p].n_pending; q++)
            if (s->pair[p].pending[q].mark == K) s->pair[p].pending[q].mark = K2;
    }
    s->count = resized(s->count, K2, sizeof *s->count), memset(s->count + K, 0, (K2 - K) * sizeof *s->count), s->kinds = K2;
    pair_cache_rebuild(s);
    s->scale_gen++, s->kept_gen++;
}

void steps_hear(Steps *s, size_t sym) {
    if (s->reading) refuse("a lesson in a frozen reading");
    steps_widen(s, sym);
    bool tail_ok = is_unblind_rest(s, sym, hold_places(s->heard + 1));
    heard_own(course_of(s), sym, s->heard + 1, tail_ok), heard_rest(s, sym);
}

/* The rest of hearing sym at the place she is at, place by place in order where many hear at once: the stretch that ended there
 * taught to the tries, and the tries weighed when what she has heard doubles. */
static void heard_rest(Steps *s, size_t sym) {
    Course *c = course_of(s);
    /* The forecast was made before any place of this moment was heard.
     * Only an external observation can pay. Another place may already
     * have ended this try. Its number cannot be reassigned. */
    if (c->proposed) {
        Try *t = s->tries + (c->proposed-1);
        if (!t->dead) {
            t->returns = nought_for(t->returns,&t->n_returns,c->position+1,sizeof *t->returns);
            Tube *r = t->returns+c->position;
            if (sym == c->prediction) r->carried++;
            else r->missed++;
        }
        c->proposed = 0;
    }
    s->heard++, s->count[sym]++;
    if (c->own) {
        bool stale = c->stood_tail ? (c->stood != s->n_dead + s->ends)
                                   : (c->stood_skip != s->skip_gen || c->stood_bound != hold_places(s->heard));
        if (stale) { /* a relevant skip flipped, a tail saw churn, or bound grew */
            for (size_t k = c->n_undo; k-- > 0;) *clean_of(c, c->undo[k].rest, c->undo[k].reveal) = c->undo[k];
            since_of(c, sym)->turns--, c->own = false;
        }
    }
    if (!c->own && c->n_seg != NONE) stretch_own(s, c, sym, NULL, s->heard); /* one place at a time: its own part made now */
    if (c->own) stretch_learn(s, sym);
    c->own = false;
    /* All retirements pass through try_dies. Keep the same point
     * of removal, but pass over the ordered list only when at
     * least one try has retired since the last visit. A restored
     * instance starts with a cold cache. */
    if (s->discarded != s->n_dead) {
        size_t left = 0;
        for (size_t k = 0; k < s->n_kept; k++)
            if (!s->tries[s->kept[k]].dead) s->kept[left++] = s->kept[k];
        s->n_kept = left, s->discarded = s->n_dead;
        s->scale_gen++, s->kept_gen++;
    }
    if (s->heard & (s->heard - 1)) return;
    tries_weighed(s); /* what she has heard has doubled */
}

void steps_weigh(Steps *s) {
    tries_weighed(s);
    for (size_t k = 0; k < s->n_kept; k++) /* and each kept placed reading's numerals found again as its equations give them now */
        if (s->tries[s->kept[k]].read == READ_PLACED && !s->tries[s->kept[k]].dead) s->tries[s->kept[k]].digit_rows = 0, (void)digits(s, &s->tries[s->kept[k]]);
    s->scale_gen++, s->kept_gen++;
}

static void keep_try(Steps *s, size_t which) {
    s->tries[which].kept_at = s->heard;
    s->kept = room_for(s->kept, &s->kept_cap, s->n_kept + 1, sizeof *s->kept);
    s->kept[s->n_kept++] = which;
    s->scale_gen++, s->kept_gen++;
}

/* The scale found by a placed reading can arrive after a whole
 * lesson that needed it. Each distinct stretch is already retained
 * by the pair. Give it to the dependent readings once, then admit
 * new stretches directly. Never feed an old stretch to the medium
 * or count it as another independent observation. */
static void scale_found(Steps *s, Reveals *pair) {
    if (pair->dead || pair->valued || numerals(s,pair->rest,pair->reveal) == NONE) return;
    pair->valued = true;
    for (size_t j = 0; j < pair->n_tries; j++) {
        size_t which = pair->tries[j];
        Try *t = s->tries+which;
        if (t->dead || t->read != READ_PRODUCT) continue;
        for (size_t k = 0; !t->dead && k < pair->n_passages; k++) {
            const Passage *p = pair->passage+k;
            size_t i = 0, q = 0;
            while (i < p->n && p->sym[i] != pair->reveal) i++;
            while (q < i && p->sym[q] != t->mark) q++;
            if (q < i && i < p->n) learn_product(s,which,p->sym,i,p->sym+i+1,p->n-i-1);
        }
        if (!t->dead && t->n_labels > 1 && worth_keeping(t,try_name(s,t))) keep_try(s,which);
    }
}

static void tries_weighed(Steps *s) {
    Weighing w = {s, NULL, 0, 0, NULL}; /* the tries are weighed */
    for (size_t o = 0, at; o < s->n_pair; o++) /* the pairs in the order of (rest, reveal) */
        for (size_t q = 0, at_ = at = s->pair_order[o]; q < s->pair[at_].n_tries; q++) {
            const Try *t = &s->tries[s->pair[at].tries[q]];
            if (t->dead || t->n_labels < 1 + 1 || (t->kept_at && !t->wrong) || t->read < READ_PRODUCT) continue; /* a reading in
                                                                                                                * another order is weighed at each line */
            w.weighed = room_for(w.weighed, &w.cap, (w.n + 1) * WEIGHED, sizeof *w.weighed);
            w.weighed[w.n * WEIGHED] = at, w.weighed[w.n * WEIGHED + 1] = s->pair[at].tries[q], w.n++;
        }
    w.before = nought(w.n + 1, sizeof *w.before);
    for (size_t k = 0; k < w.n; k++) {
        size_t labels = s->tries[w.weighed[k * WEIGHED + 1]].n_labels;
        w.before[k + 1] = hold_sum(w.before[k], hold_sum(hold_product(labels, labels, "a try's work"), 1, "a try's work"), "the tries' work");
    }
    crew_weighed(s->crew, w.n, weighed_before, weigh_tries, &w); /* each try's worth and whether two of its labels meet, read on
                                                                  * every core at once, each a run of equal work (by equal counts
                                                                  * the cores' work was half the weighing's wall, 14.2 MB) */
    free(w.before);
    typedef struct { size_t z, r, m; } Blocked_placed;
    Blocked_placed *bp = NULL;
    size_t n_bp = 0, bp_cap = 0;
    for (size_t k = 0; k < w.n; k++) {
        size_t *e = w.weighed + k * WEIGHED, at = e[0], which = e[1];
        Try *t = &s->tries[which];
        if (!e[1 + 1]) {
            if (t->kept_at || e[1 + 1 + 1]) {
                if (t->read == READ_PLACED) {
                    bp = room_for(bp, &bp_cap, n_bp + 1, sizeof *bp);
                    bp[n_bp++] = (Blocked_placed){t->rest, t->reveal, t->mark};
                }
                try_dies(s, t); /* a kept try gone wrong, or an unkept try with unmendable collision, ends */
            }
            continue;
        }
        if (t->kept_at) continue;
        if (e[1 + 1 + 1]) {
            if (t->read == READ_PLACED) {
                bp = room_for(bp, &bp_cap, n_bp + 1, sizeof *bp);
                bp[n_bp++] = (Blocked_placed){t->rest, t->reveal, t->mark};
            }
            try_dies(s, t);
            continue;
        }
        if (!adds(s, &s->pair[at], which)) continue;
        keep_try(s,which);
    }
    free(w.weighed);
    bool spawned = false;
    for (size_t k = 0; k < n_bp; k++) spawned = spawn_turned_all(s, bp[k].z, bp[k].r, bp[k].m) || spawned;
    free(bp);
    if (spawned) tries_weighed(s);
    if (s->calibrated) for (size_t k = 0; k < s->n_kept; k++) {
        const Try *t = s->tries+s->kept[k];
        if (!t->dead && t->read == READ_PLACED) scale_found(s,pair_of(s,t->rest,t->reveal));
    }
    if (s->discarded != s->n_dead) {
        size_t left = 0;
        for (size_t k = 0; k < s->n_kept; k++)
            if (!s->tries[s->kept[k]].dead) s->kept[left++] = s->kept[k];
        s->n_kept = left, s->discarded = s->n_dead;
        s->scale_gen++, s->kept_gen++;
    }
}

static bool brings_back(const Steps *s, const Try *t, const Vector *left, const size_t *label, size_t n, size_t j) {
    Vector v = vector_copy(left); /* whether the label's steps are what is left of the history */
    label_less(s, t, label, n, j, &v), reduced(t, &v);
    bool nothing = !v.n;
    vector_free(&v);
    return nothing;
}

static size_t worth_of(const Steps *s, const Try *t, size_t col, size_t unit, size_t nought_col, bool back);
static size_t worth_over(const Vector *a, const Vector *step, size_t most);

/* A placed reading's numerals, read off its equations: a nought and a one among the kinds its labels end in, every such kind
 * worth 0, 1, ..., base - 1 of the step from the nought to the one, and the one a place further left worth the base. False
 * where the equations give no such set; found again when they change. */
static bool digits(const Steps *s, Try *t) {
    size_t K = s->kinds;
    if (t->digit_rows == t->n_rows + 1) return t->base != 0;
    t->digit = resized(t->digit, K, sizeof *t->digit), t->digit_rows = t->n_rows + 1, t->base = 0;
    for (size_t k = 0; k < K; k++) t->digit[k] = NONE;
    size_t *ends = nought(t->n_labels + 1, sizeof *ends), n_ends = 0; /* the kinds its labels end in, in order */
    for (size_t j = 0; j < t->n_labels; j++) {
        if (!t->label_n[j]) continue;
        size_t e = t->label[j][t->label_n[j] - 1], at = 0;
        while (at < n_ends && ends[at] < e) at++;
        if (at < n_ends && ends[at] == e) continue;
        memmove(ends + at + 1, ends + at, (n_ends - at) * sizeof *ends), ends[at] = e, n_ends++;
    }
    /* Each end's column reduced once. The reduction is linear, so a kind's worth from a nought z to a one u is its column less z's
     * over u's less z's (worth_of): with each end less z made to begin with one (`lead` the term it began with), two ends have
     * worths about z where they begin alike, and the worth is the ratio of their leads. Each worth tried as a reduction of its own,
     * the search for a reading's digits was cubic in the reductions: a reading of the books with many label ends held f4 three
     * minutes a moment. */
    Vector *end = nought(n_ends + 1, sizeof *end), *less = nought(n_ends + 1, sizeof *less);
    span *lead = nought(n_ends + 1, sizeof *lead);
    size_t *alike = nought(n_ends + 1, sizeof *alike), most = hold_places(s->heard) * hold_places(s->heard);
    for (size_t i = 0; i < n_ends; i++) vector_add(&end[i], steps_column(s, 0, LABEL_PLAIN, ends[i]), 1), reduced(t, &end[i]);
    for (size_t x = 0; x < n_ends && !t->base; x++) {
        for (size_t i = 0; i < n_ends; i++) { /* each end less z, begun with one, and the first end it begins alike with */
            vector_free(&less[i]), less[i] = vector_copy(&end[i]), vector_take(&less[i], 1, &end[x]);
            lead[i] = less[i].n ? less[i].term[0].val : 0;
            span over = lead[i] ? ring_inverse(lead[i]) : 0;
            for (size_t q = 0; q < less[i].n; q++) less[i].term[q].val = ring_times(less[i].term[q].val, over);
            alike[i] = i;
            for (size_t j = 0; j < i && lead[i] && alike[i] == i; j++)
                if (lead[j] && vector_same(&less[j], &less[i])) alike[i] = alike[j];
        }
        for (size_t y = 0; y < n_ends && !t->base; y++) {
            size_t z = ends[x], u = ends[y];
            if (u == z) continue;
            size_t one = steps_column(s, 0, LABEL_PLAIN, u), nil = steps_column(s, 0, LABEL_PLAIN, z), *had = nought(n_ends + 1, sizeof *had), base = 0;
            span step = lead[y] ? ring_inverse(lead[y]) : 0;
            bool whole = true;
            for (size_t i = 0; i < n_ends && whole; i++) { /* a kind its equations give no worth is no digit (a label of the web ended
                                                            * in a carriage return, and her sums' numerals were lost) */
                size_t k = ends[i], w = !lead[i] ? 0 : lead[y] && alike[i] == alike[y] ? (size_t)ring_times(lead[i], step) : NONE;
                t->digit[k] = w = w != NONE && w < most ? w : NONE;
                if (w == NONE) continue;
                whole = w < n_ends && !had[w];
                if (whole) had[w] = true, base++;
            }
            for (size_t w = 0; w < base && whole; w++) whole = had[w];
            free(had);
            bool place_ok = whole && base > 1 && worth_of(s, t, steps_column(s, 1, LABEL_PLAIN, u), one, nil, false) == base;
            bool need_orient = false;
            if (!place_ok && whole && base > (1 + 1)) {
                size_t two = s->kinds;
                for (size_t i = 0; i < n_ends && two == s->kinds; i++)
                    if (t->digit[ends[i]] == (1 + 1)) two = ends[i];
                if (two < s->kinds) {
                    Vector a = {0}, step_v = {0};
                    vector_add(&a, steps_column(s, 1, LABEL_PLAIN, two), 1);
                    vector_add(&a, steps_column(s, 1, LABEL_PLAIN, u), FIELD - 1);
                    reduced(t, &a);
                    vector_add(&step_v, one, 1);
                    vector_add(&step_v, nil, FIELD - 1);
                    reduced(t, &step_v);
                    place_ok = worth_over(&a, &step_v, most) == base;
                    need_orient = place_ok;
                    vector_free(&a), vector_free(&step_v);
                }
            }
            if (place_ok) {
                /* Verify zero/unit orientation across a 1-digit -> 2-digit carry pair whenever
                 * labels of both lengths exist, preventing inverted scales (e.g. '9'=0, '8'=1). */
                bool orient_checked = false, orient_ok = true;
                for (size_t j1 = 0; j1 < t->n_labels && !orient_checked; j1++) {
                    size_t n1 = t->label_n[j1];
                    if (!n1) continue;
                    size_t d0 = t->label[j1][n1 - 1];
                    if (d0 >= K || t->digit[d0] == NONE) continue;
                    if (n1 > 1 && t->label[j1][n1 - 1 - 1] < K && t->digit[t->label[j1][n1 - 1 - 1]] != NONE) continue;
                    for (size_t j2 = 0; j2 < t->n_labels && !orient_checked; j2++) {
                        if (t->label_n[j2] != n1 + 1) continue;
                        if (n1 > 1 && memcmp(t->label[j1], t->label[j2], (n1 - 1) * sizeof *t->label[j1])) continue;
                        size_t d1 = t->label[j2][n1 - 1], d2 = t->label[j2][n1];
                        if (d1 >= K || d2 >= K || t->digit[d1] == NONE || t->digit[d2] == NONE || d1 == z) continue;
                        size_t want = t->digit[d1] * base + t->digit[d2] - t->digit[d0];
                        Vector v1 = {0}, v2 = {0}, step_v = {0};
                        label_less(s, t, t->label[j1], n1, j1, &v1);
                        label_less(s, t, t->label[j2], n1 + 1, j2, &v2);
                        vector_take(&v1, 1, &v2), reduced(t, &v1);
                        vector_add(&step_v, one, 1), vector_add(&step_v, nil, FIELD - 1), reduced(t, &step_v);
                        size_t lim = want + 1 > most ? want + 1 : most;
                        orient_checked = true;
                        orient_ok = worth_over(&v1, &step_v, lim) == want;
                        vector_free(&v1), vector_free(&v2), vector_free(&step_v);
                    }
                }
                if (orient_ok && (!need_orient || orient_checked)) t->nought = z, t->one = u, t->base = base;
            }
        }
    }
    if (t->base) {
        t->digit_kind = resized(t->digit_kind, t->base, sizeof *t->digit_kind);
        for (size_t i = 0, d = 0; i < n_ends; i++)
            if (t->digit[ends[i]] != NONE) t->digit_kind[d++] = ends[i];
    } else for (size_t i = 0; i < n_ends; i++) t->digit[ends[i]] = NONE;
    for (size_t i = 0; i < n_ends; i++) vector_free(&end[i]), vector_free(&less[i]);
    free(ends), free(end), free(less), free(lead), free(alike);
    return t->base != 0;
}

static size_t kind_of_digit(const Steps *s, const Try *t, size_t d) { /* the kind that is digit d, or the kinds where none is */
    for (size_t i = 0; i < t->base; i++)
        if (t->digit[t->digit_kind[i]] == d) return t->digit_kind[i];
    return s->kinds;
}

/* A placed reading's label read off the worths into its answer: first by the equations alone; past the places they hold, each
 * segment of the history a numeral in the digits' base (a step is rigid), worth forth or back as the equations say of the one at
 * its lowest place, and the label their sum written in the base. False where a segment is no numeral, or the number is below
 * nought. */
static void written_in(const Steps *s, const Try *t, size_t number, Said *out); /* its label: the frame, then the number in the base */

/* First by the equations alone, for a label as long as one heard: the history less a label of its first kind and noughts, in the
 * frame, is a number of ones (the step from the nought to the one) below the first kind's place. */
/* Whether a + b is nothing: the same columns, each pair of values summing to nought on the ring. */
static bool cancels(const Vector *a, const Vector *b) {
    if (a->n != b->n) return false;
    for (size_t i = 0; i < a->n; i++)
        if (a->term[i].col != b->term[i].col || ring_closed(a->term[i].val + b->term[i].val)) return false;
    return true;
}

static Vector vector_sum(const Vector *a, const Vector *b) { /* a + b */
    Vector out = {0};
    out.term = room_for(NULL, &out.cap, a->n + b->n, sizeof *out.term);
    size_t i = 0, j = 0;
    while (i < a->n || j < b->n) {
        if (j == b->n || (i < a->n && a->term[i].col < b->term[j].col)) vector_push(&out, a->term[i].col, a->term[i].val), i++;
        else if (i == a->n || b->term[j].col < a->term[i].col) vector_push(&out, b->term[j].col, b->term[j].val), j++;
        else vector_push(&out, a->term[i].col, ring_closed(a->term[i].val + b->term[j].val)), i++, j++;
    }
    return out;
}

/* What the try's equations leave of each heard label's steps, and for a placed reading of the step from nought to one and of each
 * number after its frame (a digit, then noughts): taken from a sum part by part (each a line on the ring), a history is tried
 * against a label by a sum and a look. Made before many places tell (make); read while the try stands (false: not made). */
static bool lefts(const Steps *s, Try *t, bool make) {
    if (t->left_version == t->version + 1 && t->left_labels == t->n_labels) return true;
    if (!make) return false;
    size_t longest = 0, n_frame = 0, extra = 0;
    for (size_t i = 0; i < t->n_left; i++) vector_free(&t->left[i]);
    for (size_t j = 0; j < t->n_labels; j++) longest = t->label_n[j] > longest ? t->label_n[j] : longest;
    bool placed = t->read == READ_PLACED && digits(s, t);
    size_t *kinds = nought(longest + 1, sizeof *kinds);
    if (placed) n_frame = frame(s, t, t, kinds), extra = 1 + (longest > n_frame ? (longest - n_frame) * t->base : 0);
    t->n_left = t->n_labels + extra, t->left = resized(t->left, t->n_left + 1, sizeof *t->left);
    for (size_t j = 0; j < t->n_left; j++) t->left[j] = (Vector){0};
    for (size_t j = 0; j < t->n_labels; j++) label_less(s, t, t->label[j], t->label_n[j], j, &t->left[j]), reduced(t, &t->left[j]);
    if (placed) {
        Vector *one = &t->left[t->n_labels];
        vector_add(one, steps_column(s, 0, LABEL_PLAIN, t->one), 1), vector_add(one, steps_column(s, 0, LABEL_PLAIN, t->nought), FIELD - 1);
        reduced(t, one);
    }
    for (size_t n = 1; placed && n_frame + n <= longest; n++)
        for (size_t x = 0; x < t->base; x++) { /* each digit's kind, in order */
            size_t first = t->digit_kind[x];
            if (n > 1 && first == t->nought) continue;
            kinds[n_frame] = first;
            for (size_t i = 1; i < n; i++) kinds[n_frame + i] = t->nought;
            Vector *v = &t->left[t->n_labels + 1 + (n - 1) * t->base + t->digit[first]];
            label_less(s, t, kinds, n_frame + n, 0, v), reduced(t, v);
        }
    free(kinds);
    t->left_version = t->version + 1, t->left_labels = t->n_labels;
    return true;
}

static bool read_exactly(const Steps *s, Try *t, const Vector *history, Said *out) {
    size_t longest = 0, n_frame;
    for (size_t j = 0; j < t->n_labels; j++) longest = t->label_n[j] > longest ? t->label_n[j] : longest;
    size_t *kinds = nought(longest + 1, sizeof *kinds);
    n_frame = frame(s, t, t, kinds);
    bool made = lefts(s, t, false);
    Vector left = vector_copy(history), one = {0};
    reduced(t, &left);
    if (made) reduced(t, &left), one = vector_copy(&t->left[t->n_labels]); /* taken twice, as each number below takes it again */
    else {
        vector_add(&one, steps_column(s, 0, LABEL_PLAIN, t->one), 1), vector_add(&one, steps_column(s, 0, LABEL_PLAIN, t->nought), FIELD - 1);
        reduced(t, &one);
    }
    bool found = false; /* the label's first kind its own, the rest noughts: what is left of the history a number of ones below */
    span inverse = one.n ? ring_inverse(one.term[0].val) : 0;
    for (size_t n = 1, below = 1; one.n && !found && n_frame + n <= longest; n++, below = hold_product(below, t->base, "a place's worth"))
        for (size_t x = 0; x < t->base && !found; x++) {
            size_t first = t->digit_kind[x];
            if (n > 1 && first == t->nought) continue;
            kinds[n_frame] = first;
            for (size_t i = 1; i < n; i++) kinds[n_frame + i] = t->nought;
            Vector rest = made ? vector_sum(&left, &t->left[t->n_labels + 1 + (n - 1) * t->base + t->digit[first]]) : vector_copy(&left);
            if (!made) label_less(s, t, kinds, n_frame + n, 0, &rest), reduced(t, &rest);
            span number = ring_times(vector_at(&rest, one.term[0].col), inverse);
            vector_take(&rest, number, &one);
            if (!rest.n && number < below) written_in(s, t, hold_sum(hold_product(t->digit[first], below, "a worth"), (size_t)number, "a worth"), out), found = true;
            vector_free(&rest);
        }
    vector_free(&left), vector_free(&one), free(kinds);
    return found;
}

/* A column's worth over the one's, the step from the nought to the one, forth or back: read once while the equations stand. */
static size_t worth_kept(const Steps *s, Try *t, size_t col, bool back) {
    if (t->worth_rows != t->n_rows + 1 && s->tellers) /* many places telling at once: the worths are read, and none is kept */
        return worth_of(s, t, col, steps_column(s, 0, LABEL_PLAIN, t->one), steps_column(s, 0, LABEL_PLAIN, t->nought), back);
    if (t->worth_rows != t->n_rows + 1) t->n_worth = 0, t->worth_rows = t->n_rows + 1;
    size_t key = (col << 1) + back, lo = 0, hi = t->n_worth;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (t->worth[mid << 1] < key) lo = mid + 1;
        else hi = mid;
    }
    if (lo < t->n_worth && t->worth[lo << 1] == key) return t->worth[(lo << 1) + 1];
    size_t w = worth_of(s, t, col, steps_column(s, 0, LABEL_PLAIN, t->one), steps_column(s, 0, LABEL_PLAIN, t->nought), back);
    if (s->tellers) return w;
    t->worth = room_for(t->worth, &t->worth_cap, (t->n_worth + 1) << 1, sizeof *t->worth);
    memmove(t->worth + ((lo + 1) << 1), t->worth + (lo << 1), ((t->n_worth - lo) << 1) * sizeof *t->worth);
    t->worth[lo << 1] = key, t->worth[(lo << 1) + 1] = w, t->n_worth++;
    return w;
}

static bool read_off(const Steps *s, Try *t, const Vector *history, Said *out) {
    if (read_exactly(s, t, history, out)) return true;
    size_t K = s->kinds, most = 0, up = 0, down = 0; /* past the places heard: each segment of the history read as a numeral (its
                                                     * kinds no digit at its two ends let go), worth forth or back as its
                                                     * equations say of the one at its lowest place holding a digit */
    for (size_t i = 0; i < history->n; i++) most = history->term[i].col / K / STEP_SEGMENTS + 1 > most ? history->term[i].col / K / STEP_SEGMENTS + 1 : most;
    size_t *kinds = nought(most + 1, sizeof *kinds);
    bool fine = true;
    for (size_t seg = 0; seg < STEP_SEGMENTS && fine; seg++) {
        size_t n = 0, low = NONE, v;
        for (size_t i = 0; i < history->n; i++) {
            size_t col = history->term[i].col, pos = col / K / STEP_SEGMENTS;
            if (col / K % STEP_SEGMENTS != seg) continue;
            n = pos + 1 > n ? pos + 1 : n;
        }
        if (!n) continue;
        for (size_t pos = 0; pos < n; pos++) kinds[pos] = NONE;
        for (size_t i = 0; i < history->n; i++) {
            size_t col = history->term[i].col;
            if (col / K % STEP_SEGMENTS == seg) kinds[n - 1 - col / K / STEP_SEGMENTS] = col % K; /* the leftmost first */
        }
        for (size_t pos = 0; pos < n && fine; pos++) {
            fine = kinds[n - 1 - pos] != NONE;
            if (fine && t->digit[kinds[n - 1 - pos]] != NONE && low == NONE) low = pos;
        }
        if (!fine || low == NONE || !value(s, t, kinds, n, &v)) {
            fine = false;
            break;
        }
        size_t col = steps_column(s, low, seg, t->one), fwd = worth_kept(s, t, col, false), back = fwd == 1 ? NONE : worth_kept(s, t, col, true);
        if (fwd == 1) up = hold_sum(up, v, "a worth");
        else if (back == 1) down = hold_sum(down, v, "a worth");
        else fine = false;
    }
    free(kinds);
    if (!fine || down > up) return false;
    written_in(s, t, up - down, out);
    return true;
}

static void written_in(const Steps *s, const Try *t, size_t number, Said *out) {
    size_t n = 0, longest = 0, *rev = nought(SPAN_PLACES + 1, sizeof *rev);
    do { /* the number written in the base, the last place first */
        size_t d = number % t->base, k = kind_of_digit(s, t, d);
        rev[n++] = k, number /= t->base;
    } while (number);
    for (size_t j = 0; j < t->n_labels; j++) longest = t->label_n[j] > longest ? t->label_n[j] : longest;
    out->sym = room_for(out->sym, &out->cap, n + longest + 1, sizeof *out->sym);
    out->n = frame(s, t, t, out->sym); /* in the kinds every label it heard begins with, then the number */
    for (size_t i = 0; i < n; i++) out->sym[out->n++] = rev[n - 1 - i];
    free(rev);
}

/* The label whose steps are the history's, into the try's answer: one heard, or where labels are read by their places one read
 * off the worths (read_off), or, read with a turn, one built, the shortest first, from the kinds heard at each place from the
 * right of any label. False where there is none. */
static void columns_sorted(size_t *a, size_t *tmp, size_t n) { /* in halves */
    if (n <= 1) return;
    size_t mid = n >> 1, i = 0, j = mid, k = 0;
    columns_sorted(a, tmp, mid), columns_sorted(a + mid, tmp + mid, n - mid);
    while (i < mid && j < n) tmp[k++] = a[j] < a[i] ? a[j++] : a[i++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

static void held_columns(Try *t) { /* the columns its equations hold, in order, made where they have changed */
    if (t->held_version == t->version + 1) return;
    size_t n = 0;
    for (size_t r = 0; r < t->n_rows; r++) n += t->row[r].n;
    t->held = resized(t->held, n + 1, sizeof *t->held), t->n_held = 0;
    for (size_t r = 0; r < t->n_rows; r++)
        for (size_t q = 0; q < t->row[r].n; q++) t->held[t->n_held++] = t->row[r].term[q].col;
    size_t *tmp = nought(t->n_held + 1, sizeof *tmp);
    columns_sorted(t->held, tmp, t->n_held), free(tmp);
    size_t m = 0;
    for (size_t i = 0; i < t->n_held; i++)
        if (!m || t->held[m - 1] != t->held[i]) t->held[m++] = t->held[i];
    t->n_held = m, t->held_version = t->version + 1;
}

static bool held_at(const Try *t, size_t col) { /* whether its equations hold the column, by halving their held columns */
    size_t lo = 0, hi = t->n_held;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (t->held[mid] < col) lo = mid + 1;
        else hi = mid;
    }
    return lo < t->n_held && t->held[lo] == col;
}

/* Start with every possible answer column. In increasing pivot
 * order, a row with reachable pivot can contribute at its later
 * columns. Mark only the history side. An unmarked coordinate
 * left there in a reduced history cannot be cancelled by an
 * answer, including one never observed as a whole. */
static void reading_support(const Steps *s, Try *t) {
    held_columns(t);
    t->reachable = nought(1,sizeof *t->reachable);
    for (size_t i = 0; i < t->n_rows; i++) {
        const Vector *v = t->row+i;
        if (!v->n || v->term[0].val != 1) refuse("a reading without its pivot");
        size_t pivot = v->term[0].col;
        if (pivot/s->kinds%STEP_SEGMENTS < LABEL_PLAIN && !bf_has(t->reachable,pivot)) continue;
        for (size_t j = 1; j < v->n; j++) {
            size_t col = v->term[j].col;
            if (col/s->kinds%STEP_SEGMENTS < LABEL_PLAIN) bf_set(t->reachable,col);
        }
    }
}

/* Fix the first turn of a label (including no turn). Each place now
 * contributes one column, independently of the other places. Subtract
 * the first available column at every place. The remaining question is
 * which changes of column add up to the residual in the quotient by the
 * learned equations. All differences here are between reduced columns. */
typedef struct {
    size_t col, stride;
    Turning fore, back;
} ColumnArc;

typedef struct {
    size_t *index, n, at;
    Vector *change;
    ColumnArc *arc;
    size_t n_arc, cap;
} Alternatives;

/* Enter the changes from the rightmost place first. A new pivot
 * enlarges the basis without changing any old row. In these coordinates
 * a suffix uses only the pivots it introduced. Its original columns
 * can cover every coordinate separately and still miss a whole
 * direction. A required pivot missing in the final read rejects the
 * shape before any branches are visited. */
typedef struct { Vector *row; size_t n, cap; } Directions;

static bool coordinates(Directions *d, Vector *v, bool grow) {
    Vector out = {0};
    while (v->n) {
        Term t = v->term[0];
        size_t lo = 0, hi = d->n;
        while (lo < hi) {
            size_t mid = lo+((hi-lo)>>1);
            if (d->row[mid].term[0].col < t.col) lo = mid+1;
            else hi = mid;
        }
        vector_push(&out,t.col,t.val);
        if (lo < d->n && d->row[lo].term[0].col == t.col) {
            vector_take(v,t.val,d->row+lo);
            continue;
        }
        if (!grow) { vector_free(&out); return false; }
        span inv = ring_inverse(t.val);
        for (size_t j = 0; j < v->n; j++) v->term[j].val = ring_times(v->term[j].val,inv);
        d->row = room_for(d->row,&d->cap,d->n+1,sizeof *d->row);
        memmove(d->row+lo+1,d->row+lo,(d->n-lo)*sizeof *d->row);
        d->row[lo] = *v, d->n++, *v = (Vector){0};
    }
    vector_free(v), *v = out;
    return true;
}

static size_t arc_at(const Alternatives *a, size_t col) {
    size_t lo = 0, hi = a->n_arc;
    while (lo < hi) {
        size_t mid = lo+((hi-lo)>>1);
        if (a->arc[mid].col < col) lo = mid+1;
        else hi = mid;
    }
    return lo;
}

static ColumnArc *arc_for(Alternatives *a, size_t col) {
    size_t i = arc_at(a,col);
    if (i < a->n_arc && a->arc[i].col == col) return a->arc+i;
    a->arc = room_for(a->arc,&a->cap,a->n_arc+1,sizeof *a->arc);
    memmove(a->arc+i+1,a->arc+i,(a->n_arc-i)*sizeof *a->arc);
    a->n_arc++;
    a->arc[i] = (ColumnArc){.col=col,.fore.d=FIELD,.back.d=FIELD};
    return a->arc+i;
}

/* Lift each change in its shorter direction. At one place the
 * alternatives exclude each other, so take the maximum either way.
 * Across places the reaches add. Their common stride also has to
 * divide any lifted sum, including where the reach wraps. */
static void reaches(Alternatives *a, const Alternatives *after) {
    for (size_t k = 1; k < a->n; k++) {
        const Vector *d = a->change+k;
        for (size_t j = 0; j < d->n; j++) {
            Term t = d->term[j];
            ColumnArc *b = arc_for(a,t.col);
            bool fore = t.val <= (FIELD >> 1);
            Turning *z = fore ? &b->fore : &b->back;
            size_t by = fore ? t.val : FIELD-t.val;
            if (z->at < by) z->at = by;
            b->stride = common_stride(b->stride,by);
        }
    }
    for (size_t j = 0; j < after->n_arc; j++) {
        const ColumnArc *tail = after->arc+j;
        ColumnArc *b = arc_for(a,tail->col);
        b->stride = common_stride(b->stride,tail->stride);
        count_copy(&b->fore.turns,&tail->fore.turns), turning_step(&b->fore,tail->fore.at);
        count_copy(&b->back.turns,&tail->back.turns), turning_step(&b->back,tail->back.at);
    }
}

static bool within(const Alternatives *a, const Vector *x) {
    for (size_t i = 0; i < x->n; i++) {
        Term t = x->term[i];
        size_t j = arc_at(a,t.col);
        if (j == a->n_arc || a->arc[j].col != t.col) return false;
        const ColumnArc *b = a->arc+j;
        if (!turning_reaches(&b->fore,&b->back,b->stride,t.val)) return false;
    }
    return true;
}

/* A failed interval check eliminates an entire suffix. The interval
 * can contain holes. Only exact closure at the last cut admits a label.
 * Take the first solution in the original order within this shape. */
static bool closes(Alternatives *a, size_t n, Vector *x) {
    if (!within(a,x)) return false;
    for (size_t i = 0;;) {
        if (!x->n) return true; /* every remaining first choice contributes zero */
        if (i == n) return false;
        Alternatives *p = a+i;
        if (p->at < p->n) {
            vector_take(x,1,p->change+p->at);
            if (within(p+1,x)) { i++; continue; }
        } else {
            if (!i) return false;
            p->at = 0, p = a+--i;
        }
        vector_take(x,FIELD-1,p->change+p->at);
        p->at++;
    }
}

static bool shape(const Steps *s, const Try *t, const Vector *left, size_t n, size_t turn,
                  const size_t *seen, const size_t *count, size_t *indices) {
    size_t mark = t->read >= READ_TURNED ? t->read-READ_TURNED : NONE;
    Alternatives *a = nought(n+1,sizeof *a);
    Vector x = vector_copy(left);
    Directions d = {0};
    bool possible = true;
    for (size_t i = n; i-- && possible;) {
        size_t pos = n-1-i, seg = turn == n ? LABEL_PLAIN : i < turn ? LABEL_UNTURNED : LABEL_TURNED;
        Alternatives *p = a+i;
        p->index = nought(count[pos],sizeof *p->index);
        p->change = nought(count[pos],sizeof *p->change);
        for (size_t k = 0; k < count[pos]; k++) {
            size_t kind = seen[pos*(t->n_labels+1)+k];
            if (i <= turn && (i == turn) != (kind == mark)) continue;
            Vector *v = p->change+p->n;
            if (i != turn) {
                size_t col = steps_column(s,i < turn ? turn-1-i : pos,seg,kind);
                /* No other place introduces this column. If no equation
                 * mentions it, no completion can take it back. */
                if (!held_at(t,col)) continue;
                vector_add(v,col,1), reduced(t,v);
            }
            size_t j = 0;
            while (j < p->n && !vector_same(v,p->change+j)) j++;
            if (j < p->n) vector_free(v);
            else p->index[p->n++] = k;
        }
        if (!p->n) { possible = false; break; }
        vector_take(&x,1,p->change);
        for (size_t k = 1; k < p->n; k++) {
            vector_take(p->change+k,1,p->change);
            (void)coordinates(&d,p->change+k,true);
        }
        vector_free(p->change);
    }
    if (possible) possible = coordinates(&d,&x,false);
    for (size_t i = 0; i < d.n; i++) vector_free(d.row+i);
    free(d.row);
    if (possible) for (size_t i = n; i--;) reaches(a+i,a+i+1);
    bool found = possible && closes(a,n,&x);
    for (size_t i = 0; i < n; i++) {
        Alternatives *p = a+i;
        if (found) indices[i] = p->index[p->at];
        for (size_t k = 0; k < p->n; k++) vector_free(p->change+k);
        for (size_t j = 0; j < p->n_arc; j++)
            count_free(&p->arc[j].fore.turns), count_free(&p->arc[j].back.turns);
        free(p->arc), free(p->change), free(p->index);
    }
    vector_free(&x), free(a);
    return found;
}

static bool named(const Steps *s, Try *t, const Vector *history, Said *out) {
    if (t->read == READ_PLACED && digits(s, t)) return read_off(s, t, history, out);
    bool fresh = t->held_version == t->version + 1;
    for (size_t i = 0; i < history->n && fresh; i++) { /* a kind at a place none of its equations holds is left as it was by them:
                                                        * the history let go before it is reduced (while many places told, each
                                                        * teller reduced its history first, and that was a moment's wall) */
        size_t col = history->term[i].col, seg = col / s->kinds % STEP_SEGMENTS;
        if ((seg == STEP_BEFORE || seg == STEP_AFTER) && !held_at(t, col)) return false;
    }
    size_t most = 0;
    Vector left = vector_copy(history);
    reduced(t, &left);
    bool found = false;
    for (size_t i = 0; i < left.n && !fresh; i++) { /* a kind at a place none of its equations held: no label's steps are its */
        size_t col = left.term[i].col;
        bool held = col / s->kinds % STEP_SEGMENTS != STEP_BEFORE && col / s->kinds % STEP_SEGMENTS != STEP_AFTER;
        for (size_t r = 0; r < t->n_rows && !held; r++) held = vector_at(&t->row[r], col) != 0;
        if (held) continue;
        vector_free(&left);
        return false;
    }
    for (size_t i = 0; t->reachable && i < left.n; i++) {
        size_t col = left.term[i].col;
        if (col/s->kinds%STEP_SEGMENTS < LABEL_PLAIN && !bf_has(t->reachable,col)) {
            vector_free(&left);
            return false;
        }
    }
    Vector twice = {0};
    bool made = lefts(s, t, false);
    if (made) twice = vector_copy(&left), reduced(t, &twice); /* what is left, taken again, as each label's steps take it */
    for (size_t j = 0; j < t->n_labels && !found; j++) {
        if (made ? !cancels(&twice, &t->left[j]) : !brings_back(s, t, &left, t->label[j], t->label_n[j], j)) continue;
        out->sym = room_for(out->sym, &out->cap, t->label_n[j] + 1, sizeof *out->sym);
        memcpy(out->sym, t->label[j], t->label_n[j] * sizeof *out->sym), out->n = t->label_n[j], found = true;
    }
    if (found || t->read == READ_WHOLE || s->tellers) {
        vector_free(&left), vector_free(&twice);
        return found;
    }
    for (size_t j = 0; j < t->n_labels; j++) most = t->label_n[j] > most ? t->label_n[j] : most;
    size_t L = t->n_labels + 1; /* at each place, no more kinds than labels */
    size_t *seen = nought(hold_product(most+1,L,"the kinds of a label"),sizeof *seen);
    size_t *n_seen = nought(most + 1 + most + 1 + most + 1, sizeof *n_seen);
    size_t *which = n_seen + most + 1, *label = which + most + 1;
    for (size_t j = 0; j < t->n_labels; j++) /* the kinds heard at each place from the right of a label of any length, in the
                                              * order heard */
        for (size_t at = 0; at < t->label_n[j]; at++) {
            size_t kind = t->label[j][t->label_n[j] - 1 - at], k = 0;
            while (k < n_seen[at] && seen[at * L + k] != kind) k++;
            if (k == n_seen[at]) seen[at * L + n_seen[at]++] = kind;
        }
    held_columns(t);
    if (!made) twice = vector_copy(&left), reduced(t,&twice);
    for (size_t n = 1; n <= most && !found; n++) {
        for (size_t turn = t->read >= READ_TURNED ? 0 : n; turn <= n; turn++) {
            if (!shape(s,t,&twice,n,turn,seen,n_seen,which)) continue;
            size_t at = 0;
            while (found && at < n && which[at] == label[at]) at++;
            if (!found || (at < n && which[at] < label[at])) memcpy(label,which,n*sizeof *label);
            found = true;
        }
        if (found) {
            out->sym = room_for(out->sym,&out->cap,n+1,sizeof *out->sym), out->n = n;
            for (size_t i = 0; i < n; i++) out->sym[i] = seen[(n-1-i)*L+label[i]];
            if (!brings_back(s,t,&left,out->sym,n,0)) refuse("a label outside its equations");
        }
    }
    free(seen), free(n_seen), vector_free(&left), vector_free(&twice);
    return found;
}

/* Under a kept try, the kind its steps say comes next on the line since the last rest: NONE where they say nothing. */
/* Where a try's stretch stands in place c's line: after the last of its rest (from), at the first of its reveal after that (at;
 * NONE: none). */
static void stands(const Course *c, size_t rest, size_t reveal, size_t *from_, size_t *at_) {
    if (c->indexed && c->indexed == c->n_line) {
        const Locations *a = rest < c->positions_cap ? c->positions+rest : NULL;
        const Locations *b = reveal < c->positions_cap ? c->positions+reveal : NULL;
        size_t from = a && a->n ? a->at[a->n-1]+1 : 0, lo = 0, hi = b ? b->n : 0;
        while (lo < hi) {
            size_t mid = lo+((hi-lo)>>1);
            if (b->at[mid] < from) lo = mid+1;
            else hi = mid;
        }
        *from_ = from, *at_ = b && lo < b->n ? b->at[lo] : NONE;
        return;
    }
    const size_t *line = c->line;
    size_t from = 0, at = NONE;
    for (size_t i = c->n_line; i-- > 0 && !from;)
        if (line[i] == rest) from = i + 1;
    for (size_t i = from; i < c->n_line && at == NONE; i++)
        if (line[i] == reveal) at = i;
    *from_ = from, *at_ = at;
}

/* A placed answer can have several frames. A new frame in the
 * vocabulary may shorten the common prefix to nothing. At a single
 * place accept a frame already supplied by the receiver when it
 * also borders the other side of the reveal, and when two distinct
 * digit strings of this reading have occurred with and without it.
 * Only the boundary can move. Neither an unseen sign nor a different
 * value can be supplied by this operation. */
static size_t expressed(const Steps *s, const Try *t, const Try *scale, const size_t *answer, size_t n,
                        const size_t *line, size_t from, size_t at, size_t written) {
    const size_t *given = line + at + 1;
    if (written <= n && (!written || !memcmp(answer,given,written*sizeof *given)))
        return written < n ? answer[written] : t->rest;
    if (s->tellers || !s->calibrated || !scale || !scale->base || !n || !written) return NONE;
    size_t gap = 0;
    while (gap < written && given[gap] < s->kinds && scale->digit[given[gap]] == NONE) gap++;
    if (!gap || gap >= at-from || memcmp(line+at-gap,given,gap*sizeof *given)) return NONE;
    size_t used = written-gap;
    if (used > n || memcmp(answer,given+gap,used*sizeof *given)) return NONE;
    for (size_t i = 0; i < n; i++)
        if (answer[i] >= s->kinds || scale->digit[answer[i]] == NONE) return NONE;
    size_t witnesses = 0;
    for (size_t i = 0; i < t->n_labels; i++) {
        const size_t *v = t->label[i];
        size_t len = t->label_n[i], k = gap;
        if (len <= gap || memcmp(v,given,gap*sizeof *v)) continue;
        while (k < len && v[k] < s->kinds && scale->digit[v[k]] != NONE) k++;
        if (k != len) continue;
        for (size_t j = 0; j < t->n_labels; j++) {
            if (t->label_n[j] != len-gap || memcmp(v+gap,t->label[j],(len-gap)*sizeof *v)) continue;
            if (++witnesses > 1) return used < n ? answer[used] : t->rest;
            break;
        }
    }
    return NONE;
}

static size_t foretold_span(const Steps *s, Course *c, Try *t, size_t from, size_t at) {
    const size_t *line = c->line;
    if (at == NONE) return NONE;
    size_t n = at - from, written = c->n_line - at - 1;
    if (t->read <= READ_PRODUCT) { /* the product of the worths before the mark and after it, or a code she holds read in another
                                    * order, written in the numerals' base */
        size_t num = numerals(s, t->rest, t->reveal), q = from, a, b, p;
        while (q < at && line[q] != t->mark) q++;
        if (num == NONE || q == at) return NONE;
        const Try *nt = &s->tries[num];
        if (!value(s, nt, line + from, q - from, &a) || !value(s, nt, line + q + 1, at - q - 1, &b)) return NONE;
        if (t->read == READ_PRODUCT) p = hold_product(a, b, "a product");
        else if (!order_read(t->read, a, b, &p)) return NONE;
        size_t longest = 0, len, n_digits = 0, *say, rev[SPAN_PLACES + 1];
        for (size_t j = 0; j < t->n_labels; j++) longest = t->label_n[j] > longest ? t->label_n[j] : longest;
        say = nought(longest + SPAN_PLACES + 1, sizeof *say), len = frame_begun(s, t, nt, line + at + 1, written, say);
        do {
            size_t d = p % nt->base, k = kind_of_digit(s, nt, d);
            rev[n_digits++] = k, p /= nt->base;
        } while (p);
        for (size_t i = 0; i < n_digits; i++) say[len++] = rev[n_digits - 1 - i]; /* the frame, then the numeral */
        size_t next = expressed(s,t,nt,say,len,line,from,at,written);
        free(say);
        return next;
    }
    size_t which = (size_t)(t - s->tries), k = 0, hi = c->n_named; /* by try, in order, found by halving: each kept try read at every
                                                                    * place a moment, 511 kept after 268 MB of the web, read one by
                                                                    * one held a moment a second and more */
    while (k < hi) {
        size_t mid = k + ((hi - k) >> 1);
        if (c->named[mid].try < which) k = mid + 1;
        else hi = mid;
    }
    if (k == c->n_named || c->named[k].try != which) {
        c->named = room_for(c->named, &c->named_cap, c->n_named + 1, sizeof *c->named);
        memmove(c->named + k + 1, c->named + k, (c->n_named - k) * sizeof *c->named), c->n_named++;
        c->named[k] = (Named_at){.try = which, .version = NONE};
    }
    Named_at *mo = &c->named[k];
    if (mo->version == NONE || (mo->version != t->version && !s->tellers) || mo->n_asked != n || memcmp(mo->asked, line + from, n * sizeof *line)) {
        /* a history not the last named here, or a try that has learned since (while many places tell, the history alone: each kept
         * try named again at every place as it learned held a moment some 130 ms after 300 MB of the web) */
        Vector history;
        bool holds = history_of(s, line + from, n, t->mark, &history);
        mo->asked = room_for(mo->asked, &mo->asked_cap, n + 1, sizeof *mo->asked);
        memcpy(mo->asked, line + from, n * sizeof *line), mo->n_asked = n, mo->version = t->version;
        mo->has_answer = holds && named(s, t, &history, &mo->answer);
        vector_free(&history);
    }
    if (!mo->has_answer) return NONE;
    return expressed(s,t,t->read == READ_PLACED ? t : NULL,mo->answer.sym,mo->answer.n,line,from,at,written);
}

static size_t foretold(const Steps *s, Course *c, Try *t, size_t from, size_t at) {
    size_t y = foretold_span(s, c, t, from, at);
    if (y != NONE || !s->unblind || s->tellers || at == NONE || at <= from) return y;
    /* Unblinded inline math inside prose/code (Stage 21.B): trim left prefix strictly to the
     * left operand's learned digit vocabulary right before t->mark (zero hardcoded ASCII). */
    const Try *nt = NULL;
    if (t->read == READ_PLACED && t->base) nt = t;
    else if (t->read <= READ_PRODUCT) {
        for (size_t k = 0; k < s->n_kept; k++) {
            const Try *tk = &s->tries[s->kept[k]];
            if (tk->rest == t->rest && tk->reveal == t->reveal && tk->read == READ_PLACED && !tk->dead && tk->base) {
                nt = tk;
                break;
            }
        }
    }
    if (!nt || t->mark >= s->kinds) return NONE;
    const size_t *line = c->line;
    bool right_dig = false;
    for (size_t i = at; i-- > from;) {
        if (line[i] == t->mark && right_dig) {
            size_t p = i;
            while (p > from && (line[p - 1] >= s->kinds || nt->digit[line[p - 1]] == NONE) &&
                   (kind_held(s, nt, line[p - 1]) || (i + 1 < at && line[p - 1] == line[i + 1]))) p--;
            size_t p_end = p;
            while (p > from && line[p - 1] < s->kinds && nt->digit[line[p - 1]] != NONE) p--;
            if (p < p_end && p > from) {
                y = foretold_span(s, c, t, p, at);
                /* Trim leading zero-valued margin symbols without stripping a genuine single-symbol zero operand. */
                while (y == NONE && p + 1 < p_end && line[p] < s->kinds && nt->digit[line[p]] == 0) {
                    p++;
                    y = foretold_span(s, c, t, p, at);
                }
                if (y != NONE) return y;
            }
        }
        if (line[i] < s->kinds && nt->digit[line[i]] != NONE) right_dig = true;
    }
    return NONE;
}

/* Three numerals in a row with a rest between are one line of the sum she holds: the first and the third sum to twice the second.
 * Where the line ends in such a row whose last line held (three numerals in the digits a kept placed reading found, whole, the
 * rests between them the same), the kind the row says comes next: the rest, the last numeral twice less the one before it, and
 * the rest again. With a kept product reading, a row whose last line holds as the product's twin (the first times the third is
 * the second times itself) says the last numeral times itself over the one before it. NONE where none. */
enum { ROW_BEGUN, ROW_AFTER, ROW_LAST, ROW_REST, ROW_BEFORE, ROW_GAP, ROW_FIRST, ROW_RUNS }; /* a row's runs, from the line's end */

static size_t rowed(const Steps *s, const Course *c) {
    size_t num = NONE, K = s->kinds, at = c->n_line, from[ROW_RUNS], to[ROW_RUNS], w, x, y, z, xx, yy, nd = 0, rev[SPAN_PLACES + 1];
    if (s->tellers && s->told_at == s->kept_gen + 1) num = s->row_num;
    else for (size_t k = 0; k < s->n_kept && num == NONE; k++) {
        Try *t = &s->tries[s->kept[k]];
        if (t->read == READ_PLACED && !t->dead && digits(s, t)) num = s->kept[k];
    }
    if (num == NONE) return NONE;
    const Try *nt = &s->tries[num];
    const size_t *line = c->line;
    for (size_t r = 0; r < ROW_RUNS; r++) { /* the numeral begun (or none), a rest, the last, a rest, the one before, a rest, the first */
        to[r] = at;
        while (at && (line[at - 1] < K && nt->digit[line[at - 1]] != NONE) == !(r & 1)) at--;
        from[r] = at;
        if (r && at == to[r]) return NONE;
    }
    size_t rest = to[ROW_REST] - from[ROW_REST];
    const size_t *last = line + to[ROW_LAST];
    if (!at || to[ROW_GAP] - from[ROW_GAP] != rest || memcmp(line + from[ROW_GAP], line + from[ROW_REST], rest * sizeof *line) ||
        !value(s, nt, line + from[ROW_FIRST], to[ROW_FIRST] - from[ROW_FIRST], &w) ||
        !value(s, nt, line + from[ROW_BEFORE], to[ROW_BEFORE] - from[ROW_BEFORE], &x) ||
        !value(s, nt, line + from[ROW_LAST], to[ROW_LAST] - from[ROW_LAST], &y))
        return NONE; /* the first whole (something before it), the rests the same */
    bool product = false; /* the product she holds: a kept reading of a mark as the ring's product */
    if (s->tellers && s->told_at == s->kept_gen + 1) product = s->has_product;
    else for (size_t k = 0; k < s->n_kept && !product; k++) product = s->tries[s->kept[k]].read == READ_PRODUCT && !s->tries[s->kept[k]].dead;
    if (!ckd_add(&z, w, y) && !ckd_add(&xx, x, x) && z == xx && !ckd_add(&yy, y, y) && yy >= x) z = yy - x; /* the row's last line held
                                                                                                          * as a sum */
    else if (product && x && !ckd_mul(&z, w, y) && !ckd_mul(&xx, x, x) && z == xx && !ckd_mul(&yy, y, y) && !(yy % x)) z = yy / x; /* or
                                                     * as the product she holds: the first times the third, the second times itself */
    else return NONE;
    do { /* the next numeral in the base, the last place first */
        size_t d = z % nt->base, k = kind_of_digit(s, nt, d);
        rev[nd++] = k, z /= nt->base;
    } while (z && nd < SPAN_PLACES);
    size_t written = c->n_line - to[ROW_LAST], said = NONE;
    for (size_t i = 0; i <= written && i < rest + nd + 1; i++) { /* the rest, the numeral and the rest's first kind */
        said = i < rest ? line[from[ROW_REST] + i] : i < rest + nd ? rev[nd - 1 - (i - rest)] : line[from[ROW_REST]];
        if (i < written && last[i] != said) return NONE;
    }
    return written < rest + nd + 1 ? said : NONE;
}

size_t steps_said(Steps *s) { return steps_said_at(s, s->here); }

/* The kind the kept tries say, or the row (into *row, true): the tries first.
 * Under calibrated pricing, algebraic code tries (a pair with a numeral scale)
 * strictly supersede lexical table tries so a high-frequency table cannot
 * silence or displace an exact code answer. */
/* Collect distinct (rest, reveal) pairs with a kept positional numeral scale so
 * calibrated code-vs-lexical checks run in O(n_kept) instead of O(n_kept^2). */
static size_t collect_scales(const Steps *s, size_t scales[SPAN_PLACES][1 + 1]) {
    size_t n = 0;
    for (size_t k = 0; k < s->n_kept && n < SPAN_PLACES; k++) {
        Try *t = &s->tries[s->kept[k]];
        if (t->read != READ_PLACED || t->dead || !digits(s, t)) continue;
        bool dup = false;
        for (size_t q = 0; q < n; q++)
            if (scales[q][0] == t->rest && scales[q][1] == t->reveal) { dup = true; break; }
        if (!dup) scales[n][0] = t->rest, scales[n++][1] = t->reveal;
    }
    return n;
}

static bool has_scale(const Steps *s, const size_t scales[SPAN_PLACES][1 + 1], size_t n_scales, size_t z, size_t r) {
    for (size_t q = 0; q < n_scales; q++)
        if (scales[q][0] == z && scales[q][1] == r) return true;
    return n_scales == SPAN_PLACES && numerals(s, z, r) != NONE;
}

static bool better_try(const Steps *s, const Try *a, const Try *b) {
    if (s->calibrated && a->code != b->code) return a->code;
    return a->foretold > b->foretold;
}

static size_t said_how(const Steps *s, size_t place, bool *row, size_t *who) { /* who: the try that says, or NONE */
    size_t said = NONE, most = 0;
    *who = NONE;
    bool apart = false, said_code = false;
    *row = false;
    if (place >= s->n_place || !s->n_kept) return NONE; /* a place that has heard nothing, or no kept tries */
    const Course *cp = &s->place[place];
    size_t present[1 << 1 << 1] = {0}, rev_hit = 0, dig_hit = 0;
    bool fast = !cp->indexed && s->tellers && s->told && s->told_at == s->kept_gen + 1 && !s->reveal_all;
    if (fast) {
        size_t p0, p1, p2, p3;
        if (cp->line_bits_ok) {
            p0 = cp->line_bits[0], p1 = cp->line_bits[1], p2 = cp->line_bits[1 << 1], p3 = cp->line_bits[(1 << 1) + 1];
        } else {
            size_t lim = SPAN_PLACES << 1 << 1;
            for (size_t i = 0; i < cp->n_line; i++) {
                size_t x = cp->line[i];
                if (x < lim) present[x / SPAN_PLACES] |= (size_t)1 << (x % SPAN_PLACES);
            }
            p0 = present[0], p1 = present[1], p2 = present[1 << 1], p3 = present[(1 << 1) + 1];
        }
        present[0] = p0, present[1] = p1, present[1 << 1] = p2, present[(1 << 1) + 1] = p3;
        rev_hit = (p0 & s->reveal_mask[0]) | (p1 & s->reveal_mask[1]) | (p2 & s->reveal_mask[1 << 1]) | (p3 & s->reveal_mask[(1 << 1) + 1]);
        dig_hit = (p0 & s->digit_mask[0]) | (p1 & s->digit_mask[1]) | (p2 & s->digit_mask[1 << 1]) | (p3 & s->digit_mask[(1 << 1) + 1]);
    }
    size_t scales[SPAN_PLACES][1 + 1], n_scales = 0;
    if (s->calibrated && !(s->tellers && s->told)) n_scales = collect_scales(s, scales);
    size_t seen[SPAN_PLACES][1 + 1 + 1 + 1], n_seen = 0; /* the stretches' places in the line, read once a rest and reveal (the kept
                                                         * tries are many on few pairs: 511 kept after 268 MB of the web, read each
                                                         * at every place, held a moment a second) */
    size_t limit = s->tellers && s->told ? hold_places(s->heard) : s->n_kept;
    for (size_t k = 0; (!fast || rev_hit) && k < s->n_kept && k < limit; k++) { /* where they say different kinds, the try that has foretold most: none where two have */
        size_t which = s->tellers && s->told ? s->told[k] : s->kept[k];
        const Try *t = &s->tries[which];
        if (t->dead) continue; /* a retirement at the most recent doubling can still be on the list */
        bool code = s->calibrated ? (s->tellers && s->told ? t->code : has_scale(s, scales, n_scales, t->rest, t->reveal)) : false;
        if (s->tellers && s->told && said != NONE) {
            if (said_code && !code) break;
            if (code == said_code && t->foretold < most) break;
        }
        if (said_code && !code) continue;
        if (fast && !(present[t->reveal / SPAN_PLACES] & ((size_t)1 << (t->reveal % SPAN_PLACES)))) continue;
        size_t j = 0, from, at;
        while (j < n_seen && (seen[j][0] != t->rest || seen[j][1] != t->reveal)) j++;
        if (j < n_seen) from = seen[j][1 + 1], at = seen[j][1 + 1 + 1];
        else {
            if (fast && t->rest < (SPAN_PLACES << 1 << 1) && !(present[t->rest / SPAN_PLACES] & ((size_t)1 << (t->rest % SPAN_PLACES)))) {
                from = 0, at = NONE;
                for (size_t i = 0; i < cp->n_line && at == NONE; i++) if (cp->line[i] == t->reveal) at = i;
            } else stands(cp, t->rest, t->reveal, &from, &at);
            if (!cp->indexed && n_seen < SPAN_PLACES)
                seen[n_seen][0] = t->rest, seen[n_seen][1] = t->reveal, seen[n_seen][1 + 1] = from, seen[n_seen++][1 + 1 + 1] = at;
        }
        /* An empty argument reduces to zero under every equation. Its
         * cancellation against a memorised output is no evidence that
         * a transformation of the incoming sequence took place. */
        if (at == NONE || (s->calibrated && at == from)) continue;
        size_t y = foretold(s, &s->place[place], &s->tries[which], from, at), told = t->foretold;
        if (y == NONE && s->unblind && !s->tellers && at + 1 < cp->n_line) {
            size_t at2 = NONE;
            for (size_t i = cp->n_line; i-- > at + 1;)
                if (cp->line[i] == t->reveal) { at2 = i; break; }
            if (at2 != NONE) y = foretold(s, &s->place[place], &s->tries[which], at + 1, at2);
        }
        if (y == NONE) continue;
        if (said == NONE || (code && !said_code) || (code == said_code && told > most))
            said = y, most = told, said_code = code, apart = false, *who = which;
        else if (code == said_code && told == most && y != said) apart = true;
    }
    if (said == NONE && !apart && (!fast || dig_hit)) said = rowed(s, cp), *row = said != NONE, *who = NONE;
    if (apart) *who = NONE;
    return apart ? NONE : said;
}

size_t steps_said_at(const Steps *s, size_t place) {
    bool row;
    size_t who;
    return said_how(s, place, &row, &who);
}

/* The worth below the places squared at which a column less its own nought is that many steps from the nought to the unit, as a
 * try's equations give it, or NONE. The reduction is linear, so the column less its nought and the step are each reduced once, and
 * the worth is the first over the second at the step's first column where the two are one apart (each worth tried as a reduction
 * of its own, the markup reading between > and <, 130 equations and 18 kinds its labels end in, took 63 s to find its digits, and
 * the training stood three minutes at each moment its equations grew). */
static size_t worth_over(const Vector *a, const Vector *step, size_t most) { /* the w below most at which a is w steps, or NONE */
    if (!a->n) return 0;
    if (a->n != step->n) return NONE;
    span w = ring_times(a->term[0].val, ring_inverse(step->term[0].val));
    bool same = w < most;
    for (size_t i = 0; i < a->n && same; i++) same = a->term[i].col == step->term[i].col && a->term[i].val == ring_times(w, step->term[i].val);
    return same ? w : NONE;
}

static size_t worth_of(const Steps *s, const Try *t, size_t col, size_t unit, size_t nought_col, bool back) {
    size_t bound = hold_places(s->heard), own = col - col % s->kinds + nought_col % s->kinds;
    span way = back ? FIELD - 1 : 1;
    Vector a = {0}, step = {0};
    vector_add(&a, col, 1), vector_add(&a, own, FIELD - 1), reduced(t, &a);
    vector_add(&step, unit, way), vector_add(&step, nought_col, ring_less(0, way)), reduced(t, &step);
    size_t worth = worth_over(&a, &step, bound * bound);
    vector_free(&a), vector_free(&step);
    return worth;
}

size_t steps_worth(const Steps *s, size_t kept, size_t col, size_t unit, size_t nought_col, bool back) {
    return worth_of(s, &s->tries[s->kept[kept]], col, unit, nought_col, back);
}

/* ---- knowers ------------------------------------------------------------------------------------------------------------ */

static void counters_heard(void *self, size_t sym) {
    if (sym < ((Counters *)self)->kinds) counters_hear(self, sym);
}

static void counters_followed(void *self, size_t sym) {
    if (sym < ((Counters *)self)->kinds) counters_follow(self, sym);
}

static void counters_rested(void *self) { counters_rest(self); }
static void counters_entered(void *self, size_t k) { counters_enter(self, k); }

static bool counters_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    Counters *c = self;
    if (!c->n_letters) return false;
    size_t K = c->kinds, rows = c->n_letters + 1, r = counters_innermost(c);
    if (c->tilts_heard != c->heard + 1) { /* she has heard since: every row's tilts found again as it is asked */
        c->tilts = resized(c->tilts, rows * K, sizeof *c->tilts), c->tilted = resized(c->tilted, rows, sizeof *c->tilted);
        memset(c->tilted, 0, rows * sizeof *c->tilted), c->tilts_heard = c->heard + 1;
    }
    if (!c->tilted[r]) counters_tilts(c, c->tilts + r * K), c->tilted[r] = true;
    for (size_t x = 0; x < n_sym; x++) tilt[x] = x < K ? c->tilts[r * K + x] : (size_t)1 << HOLD_FRACTION;
    *state = r;
    return true;
}

Knower counters_knower(Counters *c) { return (Knower){c, counters_heard, counters_followed, counters_rested, counters_says, false, false, NULL, counters_entered, NULL, NULL, NULL, NULL, NULL, NULL}; }

static void steps_heard(void *self, size_t sym) {
    if (sym < ((Steps *)self)->kinds || ((Steps *)self)->grows) steps_hear(self, sym);
}

static void steps_followed(void *self, size_t sym) {
    if (sym < ((Steps *)self)->kinds || ((Steps *)self)->grows) steps_follow(self, sym);
}

static void steps_rested(void *self) { steps_rest(self); }
static void steps_entered(void *self, size_t k) { steps_enter(self, k); }

static bool steps_says_at(void *self, size_t place, size_t *tilt, size_t n_sym, size_t *state) {
    bool row;
    size_t who, said = said_how(self, place, &row, &who);
    if (said == NONE) return false;
    Steps *s = self;
    if (s->calibrated && who != NONE) {
        Course *c = s->place+place;
        Try *t = s->tries+who;
        size_t from, at;
        stands(c,t->rest,t->reveal,&from,&at);
        c->proposed = who+1, c->prediction = said, c->position = hold_places(c->n_line-at-1);
        bool code = s->tellers ? t->code : numerals(s,t->rest,t->reveal) != NONE;
        if (!code) {
            /* Lexical readings earn a relative tilt at the mouth. In
             * bulk they observe the outcome without disturbing the
             * lower wave. A tube indexed only by mass pooled their
             * record with every other reading, including the codes. */
            if (s->tellers || c->position >= t->n_returns) return false;
            Tube r = t->returns[c->position];
            if (r.carried <= r.missed || r.carried-r.missed <= hold_places(r.carried+r.missed)) return false;
            size_t one = (size_t)1 << HOLD_FRACTION;
            unsigned __int128 odds = (unsigned __int128)(r.carried+1)*one/(r.missed+1);
            size_t high = odds > one*one ? one*one : (size_t)odds;
            for (size_t x = 0; x < n_sym; x++) tilt[x] = x == said ? high : one;
            *state = 0;
            return true;
        }
    }
    for (size_t x = 0; x < n_sym; x++) tilt[x] = x == said ? (size_t)1 << HOLD_FRACTION << HOLD_FRACTION : 0;
    *state = row; /* a row's saying in a tube of its own: the world's rows are counts less often than a school's lines are sums */
    return true;
}

static bool steps_says(void *self, size_t *tilt, size_t n_sym, size_t *state) { return steps_says_at(self, ((Steps *)self)->here, tilt, n_sym, state); }

static void steps_telling(void *self, bool many) { /* before many places tell at once each kept placed reading's numerals are found */
    Steps *s = self;
    if (many) {
        size_t limit = hold_places(s->heard);
        if (limit > s->n_kept) limit = s->n_kept;
        if (s->told_at != s->kept_gen + 1 || s->told_limit != limit) {
            for (size_t k = 0; k < s->n_kept; k++)
                if (s->tries[s->kept[k]].read >= READ_WHOLE && !s->tries[s->kept[k]].dead) (void)lefts(s, &s->tries[s->kept[k]], true), held_columns(&s->tries[s->kept[k]]);
            if (s->calibrated) {
                size_t scales[SPAN_PLACES][1 + 1], n_scales = collect_scales(s, scales);
                for (size_t k = 0; k < s->n_kept; k++) {
                    Try *t = s->tries + s->kept[k];
                    t->code = !t->dead && has_scale(s, scales, n_scales, t->rest, t->reveal);
                }
            }
            if (s->n_kept) { /* only the binary places heard can speak at once, in stable order */
                s->told = room_for(s->told, &s->told_cap, limit + 1, sizeof *s->told);
                for (size_t k = 0; k < s->n_kept; k++) {
                    size_t at = k;
                    const Try *tk = s->tries + s->kept[k];
                    if (at >= limit) {
                        if (!limit || !better_try(s, tk, s->tries + s->told[limit - 1])) continue;
                        at = limit - 1;
                    }
                    while (at && better_try(s, tk, s->tries + s->told[at - 1])) s->told[at] = s->told[at - 1], at--;
                    s->told[at] = s->kept[k];
                }
            }
            s->row_num = NONE, s->has_product = false, s->reveal_all = false;
            memset(s->reveal_mask, 0, sizeof s->reveal_mask), memset(s->digit_mask, 0, sizeof s->digit_mask);
            for (size_t k = 0; k < limit; k++) {
                const Try *t = &s->tries[s->told[k]];
                if (t->dead) continue;
                if (t->reveal < (SPAN_PLACES << 1 << 1)) s->reveal_mask[t->reveal / SPAN_PLACES] |= (size_t)1 << (t->reveal % SPAN_PLACES);
                else s->reveal_all = true;
            }
            for (size_t k = 0; k < s->n_kept; k++) {
                Try *t = &s->tries[s->kept[k]];
                if (t->dead) continue;
                if (s->row_num == NONE && t->read == READ_PLACED && digits(s, t)) s->row_num = s->kept[k];
                if (t->read == READ_PRODUCT) s->has_product = true;
            }
            if (s->row_num != NONE) {
                const Try *nt = &s->tries[s->row_num];
                for (size_t x = 0; x < s->kinds; x++)
                    if (nt->digit[x] != NONE) {
                        if (x < (SPAN_PLACES << 1 << 1)) s->digit_mask[x / SPAN_PLACES] |= (size_t)1 << (x % SPAN_PLACES);
                        else s->reveal_all = true;
                    }
            }
            s->told_at = s->kept_gen + 1, s->told_limit = limit;
        }
    }
    s->tellers = many;
}

static void steps_hear_at(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to) {
    Steps *s = self;
    if (s->reading) refuse("a lesson in a frozen reading");
    const bool *cskip = (s->chord_skip && s->chord_skip_n >= n) ? s->chord_skip : NULL;
    size_t nth = 0; /* the places before that hear: she will have heard as many more */
    for (size_t i = 0; i < from && i < n; i++) nth += sym[i] < s->kinds;
    for (size_t i = from; i < to; i++) {
        if (i + (1 << (1 << 1)) < to && place[i + (1 << (1 << 1))] < s->n_place)
            __builtin_prefetch(&s->place[place[i + (1 << (1 << 1))]], 1, 1);
        size_t sy = sym[i];
        if (sy >= s->kinds) continue;
        Course *c = &s->place[place[i]];
        size_t next_h = s->heard + ++nth, next_b = hold_places(next_h);
        bool unblind = is_unblind_rest(s, sy, next_b);
        if (cskip && cskip[i] && s->calibrated && c->n_seg == NONE && !c->proposed && !unblind) {
            c->own = false;
            continue;
        }
        bool need_seg = !s->rest_mask || (sy < s->rest_mask_n && s->rest_mask[sy]);
        Since *at = heard_own_ex(c, sy, next_h, unblind, need_seg);
        c->own = false, c->stood = s->n_dead + s->ends;
        c->stood_tail = c->seg_tail, c->stood_bound = next_b, c->stood_skip = s->skip_gen;
        if (c->n_seg != NONE) stretch_own(s, c, sy, at, next_h);
    }
}

static void steps_hear_rest(void *self, size_t sym) {
    if (sym < ((Steps *)self)->kinds) heard_rest(self, sym);
}

static size_t steps_next_pow2(size_t x) {
    if (!x) return 1;
    size_t b = hold_places(x);
    return b < SPAN_PLACES ? ((size_t)1 << b) : SIZE_MAX;
}

static void steps_hear_rest_all(void *self, size_t n, const size_t *place, const size_t *sym) {
    Steps *s = self;
    enum : size_t { S_GRID = (size_t)1 << CHAR_BIT };
    size_t skip_cnt = 0;
    size_t lcnt[S_GRID] = {0};
    bool batch = s->kinds <= S_GRID;
    size_t next_pow2 = steps_next_pow2(s->heard);
    size_t cur_bound = hold_places(s->heard + 1);
    for (size_t i = 0; i < n; i++) {
        if (i + (1 << (1 << 1)) < n && place[i + (1 << (1 << 1))] < s->n_place)
            __builtin_prefetch(&s->place[place[i + (1 << (1 << 1))]], 1, 1);
        size_t sy = sym[i];
        if (sy >= s->kinds) continue;
        size_t pl = place[i];
        Course *c = &s->place[pl];
        bool noop_own = c->own && c->n_news == NONE &&
            (c->stood_tail ? c->stood == s->n_dead + s->ends
                           : (c->stood_skip == s->skip_gen && c->stood_bound == cur_bound));
        bool noop_empty = !c->own && c->n_seg == NONE;
        if ((noop_empty || noop_own) && !c->proposed && s->discarded == s->n_dead &&
            s->heard + skip_cnt + 1 < next_pow2) {
            if (noop_own) c->own = false;
            if (batch) lcnt[sy]++;
            else s->count[sy]++;
            skip_cnt++;
            continue;
        }
        if (skip_cnt) {
            size_t before = s->heard, after = before + skip_cnt;
            if (batch) {
                for (size_t q = 0; q < s->kinds; q++) if (lcnt[q]) s->count[q] += lcnt[q], lcnt[q] = 0;
            }
            s->heard = after;
            skip_cnt = 0;
            if (hold_places(before) != hold_places(after)) tries_weighed(s);
            next_pow2 = steps_next_pow2(s->heard);
            cur_bound = hold_places(s->heard + 1);
        }
        s->here = pl;
        heard_rest(s, sy);
        next_pow2 = steps_next_pow2(s->heard);
        cur_bound = hold_places(s->heard + 1);
    }
    if (skip_cnt) {
        size_t before = s->heard, after = before + skip_cnt;
        if (batch) {
            for (size_t q = 0; q < s->kinds; q++) if (lcnt[q]) s->count[q] += lcnt[q];
        }
        s->heard = after;
        if (hold_places(before) != hold_places(after)) tries_weighed(s);
    }
    if (n) s->here = place[n - 1];
}

typedef struct { Steps *s; size_t n; const size_t *place, *sym; } StepsMoment;

static void steps_part(void *self, size_t core, size_t from, size_t to) {
    const StepsMoment *m = self;
    (void)core;
    steps_hear_at(m->s,m->n,m->place,m->sym,from,to);
}

void steps_moment(Steps *s, size_t n, const size_t *place, const size_t *sym) {
    for (size_t i = 0; i < n; ) {
        /* A new kind may change both the column layout and the cost of
         * keeping a try. Only parallelise stretches on one such layout. */
        steps_widen(s,sym[i]);
        size_t end = i+1, high = place[i];
        while (end < n && sym[end] < s->kinds && place[end] > high) high = place[end++];
        steps_enter(s,high);
        StepsMoment m = {s,end-i,place+i,sym+i};
        crew_run(s->crew,m.n,steps_part,&m);
        for (; i < end; i++) steps_enter(s,place[i]), heard_rest(s,sym[i]);
    }
}

/* The steps hold what they say at her place where the try that says it is of a pair whose code is found: a numeral read off its
 * equations. After 1 GB of the web the binder bound `37` between spaces and, telling after the steps, covered their 8 after
 * `1 + 37 = 3` with its copy (24 of 800 sums lost); a held telling is told last (knowers_tell). */
static bool steps_holds(void *self) {
    const Steps *s = self;
    if (s->calibrated) return true; /* apply an already priced ratio only once */
    bool row;
    size_t who;
    (void)said_how(s, s->here, &row, &who);
    return who != NONE && numerals(s, s->tries[who].rest, s->tries[who].reveal) != NONE;
}

Knower steps_knower(Steps *s) {
    return (Knower){s, steps_heard, steps_followed, steps_rested, steps_says, false, false, NULL, steps_entered, steps_holds, steps_telling, steps_says_at,
                    steps_hear_at, steps_hear_rest, steps_hear_rest_all};
}

/* ---- the organs written whole and read back (counters_io, steps_io, rings_io) ------------------------------------------------ */

/* An array of n words at *at, every word of it: read, fresh room for n words, nought past them, and *cap set where given. */
static void io_words(Io *io, size_t **at, size_t n, size_t *cap) {
    io_fixed(io, at, n, sizeof **at);
    if (!io->out && cap) *cap = n + 1;
}

static void io_atomic(Io *io, _Atomic(size_t) *x) {
    size_t v = atomic_load_explicit(x, memory_order_acquire);
    io_size(io, &v);
    if (!io->out) atomic_store_explicit(x, v, memory_order_release);
}

void counters_io(Io *io, Counters *c) {
    size_t K = c->kinds;
    io_word(io, "counters"), io_size(io, &K);
    if (K != c->kinds) refuse("counters of other kinds");
    if (atomic_load(&c->beside)) refuse("counters written while they hear beside");
    io_size(io, &c->heard), io_size(io, &c->bound);
    io_words(io, &c->count, K, NULL), io_words(io, &c->ahead, K * K, NULL), io_words(io, &c->level, K * K, NULL);
    for (size_t j = 0; j < K * K; j++) { /* every pair: what its table has counted, when it was kept, and the table it is tried by */
        Counter *p = &c->pair[j];
        bool tried = p->table != NULL;
        io_size(io, &p->counted), io_size(io, &p->kept_at), io_bool(io, &tried);
        if (!io->out) free(p->table), p->table = NULL;
        if (tried) io_words(io, &p->table, (c->bound + c->bound + 1) * K, NULL);
    }
    io_run(io, &c->tried, &c->n_tried, &c->tried_cap, sizeof *c->tried);
    io_run(io, &c->letter, &c->n_letters, &c->letters_cap, sizeof *c->letter); /* a letter is words alone */
    size_t *opens = c->opens;
    io_words(io, &opens, K + K, NULL), c->opens = opens, c->shuts = opens + K;
    size_t places = c->n_place;
    io_size(io, &places);
    if (!io->out) { /* the places' words let go, and as many made as were written */
        for (size_t k = 0; k < c->n_place; k++) {
            Word *w = &c->place[k];
            for (size_t j = 0; j < w->n_grave; j++) free(w->grave[j].at);
            free(w->at), free(w->word), free(w->grave);
        }
        free(c->place), c->place = nought(places + 1, sizeof *c->place), c->n_place = places;
    }
    for (size_t k = 0; k < places; k++) {
        Word *w = &c->place[k];
        bool made = w->at != NULL;
        io_bool(io, &made);
        if (made) io_words(io, &w->at, K, NULL);
        io_run(io, &w->word, &w->n_word, &w->word_cap, sizeof *w->word);
        io_size(io, &w->n_grave), io_size(io, &w->clock);
        if (!io->out) w->grave = nought(w->n_grave + 1, sizeof *w->grave);
        for (size_t j = 0; j < w->n_grave; j++) io_run(io, &w->grave[j].at, &w->grave[j].n, &w->grave[j].cap, sizeof *w->grave[j].at);
    }
    io_size(io, &c->here), io_size(io, &c->longest);
    bool rows = c->rows != NULL;
    io_bool(io, &rows);
    if (!io->out) free(c->rows), c->rows = NULL;
    if (rows) io_words(io, &c->rows, (c->n_letters + 1) * K, NULL);
    io_size(io, &c->let_go), io_size(io, &c->taken_back), io_size(io, &c->seen_through), io_size(io, &c->alone);
    if (!io->out) free(c->tilts), free(c->tilted), c->tilts = NULL, c->tilted = NULL, c->tilts_heard = 0; /* found again as asked */
    for (size_t k = 0; k < K + K; k++) io_atomic(io, &c->opened_at[k]);
    io_atomic(io, &c->weighed);
}

static void io_vector(Io *io, Vector *v) { io_run(io, &v->term, &v->n, &v->cap, sizeof *v->term); } /* a term is two words */
static void io_passage(Io *io, Passage *p) { io_run(io, &p->sym, &p->n, NULL, sizeof *p->sym); }
static void io_said(Io *io, Said *a) { io_run(io, &a->sym, &a->n, &a->cap, sizeof *a->sym); }

static void io_try(Io *io, const Steps *s, Try *t, Catalogue *book, bool pruned) {
    io_size(io, &t->rest), io_size(io, &t->reveal), io_size(io, &t->mark), io_size(io, &t->read);
    if (pruned) io_size(io, &t->col_at), io_size(io, &t->col_wait);
    io_bool(io, &t->dead);
    if (pruned) io_bool(io, &t->collided);
    io_size(io, &t->n_labels);
    if (!io->out) t->label = nought(t->n_labels + 1, sizeof *t->label), t->label_n = nought(t->n_labels + 1, sizeof *t->label_n), t->labels_cap = t->n_labels + 1;
    for (size_t j = 0; j < t->n_labels; j++) io_size(io, &t->label_n[j]), io_fixed(io, &t->label[j], t->label_n[j], sizeof *t->label[j]);
    io_size(io, &t->n_rows);
    if (!io->out) t->row = nought(t->n_rows + 1, sizeof *t->row), t->rows_cap = t->n_rows + 1;
    for (size_t r = 0; r < t->n_rows; r++)
        if (book && !t->dead) read_equation(io,book,t->row+r);
        else io_vector(io,t->row+r);
    io_size(io, &t->foretold), io_size(io, &t->kept_at), io_size(io, &t->wrong);
    if (s->calibrated) {
        io_size(io,&t->n_returns);
        io_fixed(io,&t->returns,t->n_returns,sizeof *t->returns);
    }
    io_size(io, &t->n_wrongs);
    if (!io->out) t->wrongs = nought(t->n_wrongs + 1, sizeof *t->wrongs), t->wrongs_cap = t->n_wrongs + 1;
    for (size_t w = 0; w < t->n_wrongs; w++) io_passage(io, &t->wrongs[w]);
    io_size(io, &t->n_seen);
    if (!io->out) t->seen = nought(t->n_seen + 1, sizeof *t->seen), t->seen_cap = t->n_seen + 1;
    for (size_t w = 0; w < t->n_seen; w++) io_passage(io, &t->seen[w]);
    io_said(io, &t->answer), io_size(io, &t->version);
    io_size(io, &t->n_worth), io_size(io, &t->worth_rows);
    io_fixed(io, &t->worth, t->n_worth << 1, sizeof *t->worth);
    if (!io->out) t->worth_cap = (t->n_worth << 1) + 1;
    io_size(io, &t->digit_rows), io_size(io, &t->nought), io_size(io, &t->one), io_size(io, &t->base);
    bool digits = t->digit_rows && !t->dead; /* the numerals as its equations gave them, by kind: read again where they are stale */
    io_bool(io, &digits);
    if (!io->out) free(t->digit), free(t->digit_kind), t->digit = t->digit_kind = NULL;
    if (digits) io_words(io, &t->digit, s->kinds, NULL), io_words(io, &t->digit_kind, t->base, NULL);
    io_size(io, &t->n_left), io_size(io, &t->left_version), io_size(io, &t->left_labels);
    if (!io->out) t->left = nought(t->n_left + 1, sizeof *t->left);
    for (size_t l = 0; l < t->n_left; l++) io_vector(io, &t->left[l]);
    /* Empty saved runs also acquire a spare element on input. A
     * retired try will never pass through try_dies again. */
    if (!io->out && t->dead) try_retired(t);
}

static void named_sorted(Named_at *a, Named_at *tmp, size_t n) { /* by try, in halves */
    if (n <= 1) return;
    size_t mid = n >> 1, i = 0, j = mid, k = 0;
    named_sorted(a, tmp, mid), named_sorted(a + mid, tmp + mid, n - mid);
    while (i < mid && j < n) tmp[k++] = a[j].try < a[i].try ? a[j++] : a[i++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

static void io_course(Io *io, Course *c) {
    io_size(io, &c->heard_cap), io_size(io, &c->clock); /* the ring's room is its turn: a symbol lies at its clock modulo it */
    io_fixed(io, &c->heard, c->heard_cap, sizeof *c->heard);
    io_size(io, &c->n_since);
    if (!io->out) free(c->since), free(c->since_at), c->since_at = NULL, c->since = nought(c->n_since + 1, sizeof *c->since), c->since_cap = c->n_since + 1;
    for (size_t k = 0; k < c->n_since; k++) {
        Since *z = &c->since[k];
        io_size(io, &z->kind), io_size(io, &z->last), io_size(io, &z->turns), io_bool(io, &z->open);
    }
    io_size(io, &c->oldest);
    io_run(io, &c->clean, &c->n_clean, &c->clean_cap, sizeof *c->clean); /* a run of a pair is words alone */
    if (!io->out) {
        memset(c->clean_mask, 0, sizeof c->clean_mask);
        for (size_t k = 0; k < c->n_clean; k++)
            if (c->clean[k].rest < STEPS_GRID) c->clean_mask[c->clean[k].rest / SPAN_PLACES] |= (size_t)1 << (c->clean[k].rest % SPAN_PLACES);
    }
    io_run(io, &c->line, &c->n_line, &c->line_cap, sizeof *c->line);
    if (!io->out) c->line_bits_ok = false;
    io_size(io, &c->n_seg); /* the stretch that ended at the last symbol heard is taught as it is heard: its symbols are not kept */
    if (!io->out) free(c->seg), c->seg = NULL, c->seg_cap = 0;
    io_run(io, &c->undo, &c->n_undo, &c->undo_cap, sizeof *c->undo);
    io_size(io, &c->n_news); /* NONE: a stretch passed over */
    io_fixed(io, &c->news, c->n_news == NONE ? 0 : c->n_news, sizeof *c->news);
    if (!io->out) c->news_cap = (c->n_news == NONE ? 0 : c->n_news) + 1;
    io_size(io, &c->stood), io_bool(io, &c->own);
    io_size(io, &c->n_named);
    if (!io->out) free(c->named), c->named = nought(c->n_named + 1, sizeof *c->named), c->named_cap = c->n_named + 1;
    for (size_t m = 0; m < c->n_named; m++) {
        Named_at *a = &c->named[m];
        io_size(io, &a->try), io_size(io, &a->version), io_run(io, &a->asked, &a->n_asked, &a->asked_cap, sizeof *a->asked);
        io_said(io, &a->answer), io_bool(io, &a->has_answer);
    }
    if (!io->out && c->n_named > 1) { /* a state written before they were kept by try: put in order */
        Named_at *tmp = nought(c->n_named, sizeof *tmp);
        named_sorted(c->named, tmp, c->n_named), free(tmp);
    }
}

void steps_io(Io *io, Steps *s) {
    if (s->reading && io->out) refuse("a partial reading saved as a whole state");
    const char *old_tag = s->calibrated ? "steps with scales" : "steps";
    const char *new_tag = s->calibrated ? "steps with pruned" : "step2";
    size_t tag_n = strlen(new_tag) + 1;
    char *tag = nought(tag_n, 1);
    if (io->out) memcpy(tag, new_tag, tag_n);
    io_bytes(io, tag, tag_n);
    bool pruned = !memcmp(tag, new_tag, tag_n);
    if (!pruned && memcmp(tag, old_tag, tag_n)) refuse("a state of another kind");
    free(tag);
    if (!io->out) { /* what it held let go: it is made again as written */
        Crew *crew = s->crew;
        bool grows = s->grows, calibrated = s->calibrated, reading = s->reading, unblind = s->unblind;
        size_t rest_sym = s->rest_sym;
        steps_free(s), *s = (Steps){.crew = crew, .grows = grows, .calibrated=calibrated, .reading=reading, .unblind=unblind, .rest_sym=rest_sym};
    }
    io_size(io, &s->kinds), io_size(io, &s->heard), io_words(io, &s->count, s->kinds, NULL);
    io_size(io, &s->n_place), io_size(io, &s->here);
    if (!io->out) s->place = nought(s->n_place + 1, sizeof *s->place);
    for (size_t k = 0; k < s->n_place; k++) io_course(io, &s->place[k]);
    io_size(io, &s->n_tries), io_size(io, &s->n_dead);
    if (pruned) io_run(io, &s->free_try, &s->n_free_try, &s->free_try_cap, sizeof *s->free_try);
    if (!io->out) s->discarded = 0;
    if (!io->out) s->tries = nought(s->n_tries + 1, sizeof *s->tries), s->tries_cap = s->n_tries + 1;
    /* A projected state can answer and follow, never teach. Keep
     * the established addresses at their original offsets so each
     * place still finds the right memory of its preceding answer. */
    Catalogue book = {0};
    for (size_t i = 0; i < s->n_tries; i++)
        if (s->reading) {
            Try t = {0};
            io_try(io,s,&t,NULL,pruned);
            if (t.kept_at) s->tries[i] = t;
            else if (!t.dead) try_retired(&t);
        } else io_try(io,s,s->tries+i,io->out || s->grows ? NULL : &book,pruned);
    free(book.by), vector_free(&book.scratch);
    io_size(io, &s->n_pair);
    if (!io->out) s->pair = nought(s->n_pair + 1, sizeof *s->pair), s->pair_cap = s->n_pair + 1;
    for (size_t at = 0; at < s->n_pair; at++) {
        Reveals *p = &s->pair[at];
        io_size(io, &p->n_passages);
        if (!io->out) p->passage = nought(p->n_passages + 1, sizeof *p->passage), p->passages_cap = p->n_passages + 1;
        for (size_t i = 0; i < p->n_passages; i++) io_passage(io, &p->passage[i]);
        io_run(io, &p->tries, &p->n_tries, &p->tries_cap, sizeof *p->tries);
        if (pruned) io_run(io, &p->ended, &p->n_ended, &p->ended_cap, sizeof *p->ended);
        io_size(io, &p->live), io_bool(io, &p->dead), io_size(io, &p->rest), io_size(io, &p->reveal);
        if (s->calibrated) io_bool(io,&p->valued);
        if (!io->out && !s->reading && !p->dead) {
            for (size_t k = 0; k < p->n_passages; k++) {
                const Passage *g = &p->passage[k];
                size_t i = 0;
                while (i < g->n && g->sym[i] != p->reveal) i++;
                if (i == g->n) continue;
                for (size_t q = 0; q <= i; q++) {
                    size_t m = q ? g->sym[q - 1] : s->kinds;
                    bool first = true;
                    for (size_t u = 0; q && u + 1 < q && first; u++) first = g->sym[u] != m;
                    if (!first || pair_has_base(s, p, m)) continue;
                    size_t ap = pending_from(p, m);
                    if (ap < p->n_pending && p->pending[ap].mark == m) p->pending[ap].count++;
                    else pending_add(s, p, ap, m, g->sym + i + 1, g->n - i - 1);
                }
            }
        }
    }
    if (!io->out && !s->reading) pair_cache_rebuild(s);
    io_words(io, &s->pair_order, s->n_pair, NULL);
    if (!io->out) s->pair_order = resized(s->pair_order, s->pair_cap, sizeof *s->pair_order); /* its room the pairs' (pair_made) */
    io_run(io, &s->kept, &s->n_kept, &s->kept_cap, sizeof *s->kept);
    io_bool(io, &s->tellers), io_size(io, &s->ends);
    if (s->reading) {
        size_t n = 0;
        for (size_t k = 0; k < s->n_kept; k++) {
            if (s->kept[k] >= s->n_tries) refuse("a try outside the ledger");
            Try *t = s->tries+s->kept[k];
            if (!t->kept_at) continue;
            if (t->read >= READ_WHOLE) reading_support(s,t);
            s->kept[n++] = s->kept[k];
        }
        s->n_kept = n;
    }
}

/* A room of n words written whole, nought past what it holds (*cap of them): read, a room of n words. */
static void io_whole(Io *io, size_t **at, size_t *cap, size_t n) {
    if (io->out) {
        size_t *w = nought(n + 1, sizeof *w);
        if (*at) memcpy(w, *at, (*cap < n ? *cap : n) * sizeof *w);
        io_bytes(io, w, n * sizeof *w), free(w);
    } else io_words(io, at, n, cap);
}

static void io_named(Io *io, Named *m) {
    io_size(io, &m->len);
    io_fixed(io, &m->sym, m->len, sizeof *m->sym), io_fixed(io, &m->n, m->len, sizeof *m->n);
    if (!io->out) m->cap = m->len + 1;
}

static void io_ring(Io *io, Ring *g, bool of_turn) {
    io_size(io, &g->period), io_size(io, &g->at), io_size(io, &g->kept_at);
    if (of_turn) io_words(io, &g->line, g->period, NULL);
    else if (!io->out) g->line = NULL;
}

/* The counts on the card, as octets: brought back, or laid where they are read again (as rings_surface lays them): the ground's by
 * place, by context and by coarse zone, the figures' the same, and the names' pools the same. */
enum { G_PLACE, G_CONTEXT, F_PLACE, F_CONTEXT, G_COARSE, F_COARSE, P_PLACE, P_CONTEXT, P_COARSE, COUNTS };
/* A span addresses SPAN_PLACES cells. Its bits tell which have a
 * count. Lay one span of such addresses together, then all their
 * counts in place order. Zeroes need no count and even the largest
 * count keeps every place. No table-sized scratch or prior density. */
static void io_cells(Io *io, size_t *cells, size_t n, bool fresh, size_t *mirror) {
    enum : size_t { STRIPE = SPAN_PLACES * SPAN_PLACES };
    size_t value[STRIPE];
    for (size_t k = 0; k < n;) {
        span found[SPAN_PLACES] = {0};
        size_t len = n-k < STRIPE ? n-k : STRIPE;
        size_t words = (len-1)/SPAN_PLACES+1, used = 0;
        if (io->out) {
            for (size_t i = 0; i < len; i++) if (cells[k+i]) {
                found[i/SPAN_PLACES] |= (span)1 << (i%SPAN_PLACES);
                value[used++] = cells[k+i];
            }
        }
        io_bytes(io,found,words*sizeof *found);
        if (!io->out) {
            if (len%SPAN_PLACES && (found[words-1] >> (len%SPAN_PLACES))) refuse("a cell outside its table");
            for (size_t i = 0; i < words; i++) used += stdc_count_ones(found[i]);
        }
        io_bytes(io,value,used*sizeof *value);
        if (!io->out) {
            if (!fresh) memset(cells+k,0,len*sizeof *cells);
            size_t at = 0;
            for (size_t i = 0; i < words; i++)
                for (span bits = found[i]; bits; bits &= bits-1) {
                    if (!value[at]) refuse("a present cell with no count");
                    size_t index = k+i*SPAN_PLACES+stdc_trailing_zeros(bits);
                    if (mirror) mirror[index] = value[at];
                    cells[index] = value[at++];
                }
        }
        k += len;
    }
}

static void io_card(Io *io, Rings *r, bool packed) {
    RingOps *o = &r->on;
    size_t room[COUNTS] = {by_place_room(r), by_context_room(r), r->laid * fig_place_room(r), r->laid * fig_context_room(r),
                           r->zones_c ? by_coarse_room(r) : 0, r->zones_c ? r->laid * fig_coarse_room(r) : 0, r->pools_laid * fig_place_room(r),
                           r->pools_laid * fig_context_room(r), r->zones_c ? r->pools_laid * fig_coarse_room(r) : 0}, all = 0;
    for (size_t i = 0; i < COUNTS; i++) all = hold_sum(all, room[i], "the rings' counts");
    if (!io->out) {
        unlay(r);
        size_t *span[] = {&o->f_place, &o->f_context, &o->p_place, &o->p_context, &o->p_coarse};
        for (size_t k = 0; k < sizeof span / sizeof *span; k++) *span[k] = card_span(r->card);
        o->g_place = card_alloc(r->card, room[G_PLACE]), o->g_context = card_alloc(r->card, room[G_CONTEXT]);
        o->zones_c = r->zones_c;
        if (r->zones_c) o->g_coarse = card_alloc(r->card,room[G_COARSE]), o->f_coarse = card_span(r->card);
    }
    /* The host already has the figures' mirror. One figure's room
     * suffices to stream the complete card state in the same order,
     * including the pools which have no corresponding host table. */
    size_t addr[COUNTS] = {o->g_place,o->g_context,o->f_place,o->f_context,o->g_coarse,o->f_coarse,
                           o->p_place,o->p_context,o->p_coarse};
    size_t *host[COUNTS] = {r->k_place,r->k_context,r->kf_place,r->kf_context,r->k_coarse,r->kf_coarse};
    size_t chunk = figure_room(r);
    if (!chunk) chunk = all; /* before a first ring only the ground is laid */
    unsigned char *b = nought(chunk+1,1);
    for (size_t i = 0; i < COUNTS; i++) {
        if (!io->out && room[i] && i != G_PLACE && i != G_CONTEXT && i != G_COARSE)
            card_hold(r->card,addr[i],room[i]);
        for (size_t at = 0; at < room[i];) {
            size_t n = room[i]-at < chunk ? room[i]-at : chunk;
            /* The stand-in has just acquired these zeroed tables
             * above. Deposit directly under the occupancy masks.
             * A reused buffer still needs every absent cell cleared. */
            bool fresh = packed && !io->out && card_stands_in(r->card);
            unsigned char *block = fresh ? (unsigned char *)(addr[i]+at) : b;
            if (io->out) card_get(r->card,b,addr[i]+at,n);
            if (packed) {
                /* A cell on both surfaces has one value. Check this
                 * at the write and give the value back to both on a
                 * read. The name pools belong only to the card. */
                /* The mirror is freshly zeroed as well. Restoring
                 * only occupied positions leaves empty pages free.
                 * The physical device still gets the entire chunk. */
                size_t *mirror = r->knows && !r->deferred && i < P_PLACE ?
                                 host[i]+at/sizeof(size_t) : NULL;
                io_cells(io,(size_t *)block,n/sizeof(size_t),fresh,io->out ? NULL : mirror);
                if (io->out && mirror && memcmp(mirror,b,n)) refuse("a figure's two surfaces disagree");
            } else io_bytes(io,b,n);
            if (!io->out && !fresh) card_put(r->card,addr[i]+at,b,n);
            at += n;
        }
    }
    if (!io->out) card_wait(r->card);
    free(b);
}

void rings_io(Io *io, Rings *r) {
    if (r->deferred && (!io->out || !r->card_only)) refuse("a mirror still on the card");
    /* The first state-4 trials wrote two dense copies. Accept that
     * section on input. The section tag disambiguates an empty state
     * and carries per-figure sensory grade bitmasks ("cellg"). */
    char section[] = "cellg";
    io_bytes(io,section,sizeof section);
    bool has_grade = !memcmp(section,"cellg",sizeof section);
    bool packed = has_grade || !memcmp(section,"cells",sizeof section);
    if (!packed && memcmp(section,"rings",sizeof section)) refuse("an unknown figure table");
    if (r->entry) {
        io_word(io,"durations");
        io_size(io,&r->length), io_size(io,&r->common), io_size(io,&r->shortest), io_size(io,&r->complete);
    }
    if (r->names || r->n_clocks || ((r->timed || r->relative) && !r->entry))
        refuse("a laboratory tier or an unowned clock written");
    /* The peer and entry clock are owned and visited by Athena.
     * Verify their presence before continuing into any arrays. */
    bool timed = r->timed, relative = r->relative, peer = r->peer.self != NULL;
    io_bool(io,&timed), io_bool(io,&relative), io_bool(io,&peer);
    if (timed != r->timed || relative != r->relative || peer != (r->peer.self != NULL))
        refuse("a turn with different readers");
    if (r->n_wait) refuse("rings written with turns waiting: settle them first (rings_settle)");
    size_t K = r->kinds, first = r->first;
    io_size(io, &K), io_size(io, &first);
    if (K != r->kinds || first != r->first) refuse("rings of other kinds");
    if (!io->out) figures_free(r), tried_free(r);
    bool *truth[] = {&r->reading, &r->unpaired, &r->unnamed, &r->fine, &r->wait_closed, &r->whole, &r->knows, &r->heard_close,
                     &r->undealt, &r->q_said, &r->in_run, &r->centred, &r->zoned, &r->by_name, &r->follows};
    for (size_t i = 0; i < sizeof truth / sizeof *truth; i++) io_bool(io, truth[i]);
    /* The low bit is the original origin flag. Early sections
     * end with an observed cue and have their upper bit clear. */
    size_t clock = (size_t)r->origin | ((size_t)r->composed<<1);
    io_size(io,&clock);
    if (clock>>1>>1) refuse("an unknown clock origin");
    r->origin = (clock & 1) != 0, r->composed = (clock >> 1) != 0;
    size_t *word[] = {&r->predicted, &r->unsupported, &r->heard, &r->ticks, &r->last, &r->root, &r->places, &r->contexts, &r->bands, &r->nodes,
                      &r->band_contexts, &r->ringed, &r->fresh, &r->fresh_moves, &r->turns, &r->since_founded, &r->code, &r->ground_code,
                      &r->scored, &r->laid, &r->saying, &r->other, &r->closed, &r->began, &r->others, &r->cut, &r->runs, &r->best_was,
                      &r->zones_c, &r->upleft, &r->zones, &r->n_pool, &r->pools_laid, &r->gap, &r->prior, &r->pre};
    for (size_t i = 0; i < sizeof word / sizeof *word; i++) io_size(io, word[i]);
    RingOps *o = &r->on; /* the numbers its kernels were last given (their addresses are laid again) */
    size_t *ops[] = {&o->kinds, &o->places, &o->contexts, &o->n_turn, &o->n_figure, &o->batch, &o->group, &o->bands, &o->digits, &o->band_contexts,
                     &o->ringed, &o->pools};
    for (size_t i = 0; i < sizeof ops / sizeof *ops; i++) io_size(io, ops[i]);
    if (!io->out) for (size_t i = 0; i < r->n_ring; i++) free(r->ring[i].line);
    io_size(io, &r->n_ring);
    if (!io->out) free(r->ring), r->ring = nought(r->n_ring + 1, sizeof *r->ring), r->ring_cap = r->n_ring + 1;
    for (size_t i = 0; i < r->n_ring; i++) io_ring(io, &r->ring[i], true);
    io_size(io, &r->n_above);
    if (!io->out) free(r->above), r->above = nought(r->n_above + 1, sizeof *r->above), r->above_cap = r->n_above + 1;
    for (size_t i = 0; i < r->n_above; i++) io_ring(io, &r->above[i], false);
    io_size(io, &r->n_tried);
    if (!io->out) free(r->tried), r->tried = nought(r->n_tried + 1, sizeof *r->tried), r->tried_cap = r->n_tried + 1;
    for (size_t i = 0; i < r->n_tried; i++) {
        Tried *t = &r->tried[i];
        io_size(io, &t->period), io_size(io, &t->at), io_size(io, &t->n);
        io_words(io, &t->count, hold_product(hold_product(t->period, r->places, "a table"), BAND, "a table"), NULL);
    }
    io_size(io, &r->n_figure);
    if (!io->out) free(r->figure), r->figure = nought(r->n_figure + 1, sizeof *r->figure), r->figure_cap = r->n_figure + 1;
    for (size_t c = 0; c < r->n_figure; c++) {
        Figure *f = &r->figure[c];
        io_size(io, &f->held), io_words(io, &f->held_at, upper_places(r), NULL), io_size(io, &f->weight), io_size(io, &f->moves);
        io_named(io, &f->before), io_named(io, &f->after), io_size(io, &f->then);
        if (has_grade) io_size(io, &f->grade_mask);
        else if (!io->out) f->grade_mask = 0;
    }
    io_run(io, &r->turn, &r->n_turn, &r->turn_cap, sizeof *r->turn);
    io_size(io, &r->ended_n), io_fixed(io, &r->ended, r->ended_n << 1, sizeof *r->ended);
    if (!io->out) r->ended_cap = (r->ended_n << 1) + 1;
    if (r->knows) { /* the mirror on the cores: the ground's counts, then the figures' */
        size_t cp = fig_place_room(r) / sizeof(size_t), cc = fig_context_room(r) / sizeof(size_t), ck = fig_coarse_room(r) / sizeof(size_t);
        if (!packed) {
            io_words(io, &r->k_place, by_place_room(r) / sizeof(size_t), NULL), io_words(io, &r->k_context, by_context_room(r) / sizeof(size_t), NULL);
            if (r->zones_c) io_words(io, &r->k_coarse, by_coarse_room(r) / sizeof(size_t), NULL);
        } else if (!io->out) {
            free(r->k_place), free(r->k_context), free(r->k_coarse);
            r->k_place = nought(by_place_room(r)+1,1), r->k_context = nought(by_context_room(r)+1,1);
            r->k_coarse = r->zones_c ? nought(by_coarse_room(r)+1,1) : NULL;
        }
        io_size(io, &r->kf_cap);
        if (packed && (r->n_figure != r->laid || r->n_figure > r->kf_cap)) refuse("an incomplete figure table");
        /* Bulk hearings need only the card. A read on the stand-in
         * can see the same counts without a second physical copy. */
        if (packed && !io->out && r->card_only) r->deferred = true;
        size_t F = r->n_figure < r->kf_cap ? r->n_figure : r->kf_cap;
        if (!io->out && !r->deferred) {
            free(r->kf_place), free(r->kf_context), free(r->kf_coarse);
            r->kf_place = nought(hold_product(r->kf_cap, cp, "the figures' mirror") + 1, sizeof(size_t));
            r->kf_context = nought(hold_product(r->kf_cap, cc, "the figures' mirror") + 1, sizeof(size_t));
            r->kf_coarse = r->zones_c ? nought(hold_product(r->kf_cap, ck, "the figures' mirror") + 1, sizeof(size_t)) : NULL;
        }
        if (!packed) {
            io_bytes(io, r->kf_place, F * cp * sizeof(size_t)), io_bytes(io, r->kf_context, F * cc * sizeof(size_t));
            if (r->zones_c) io_bytes(io, r->kf_coarse, F * ck * sizeof(size_t));
        }
    }
    io_whole(io, &r->live, &r->live_cap, (r->n_figure + 1) << 1); /* the weights as the turn is heard, and the figures' shares there */
    io_whole(io, &r->q, &r->q_cap, (r->n_figure + 1) * K);
    io_size(io, &r->o_cap);
    io_words(io, &r->o_seen, r->o_cap, NULL), io_words(io, &r->o_began, r->o_cap, NULL), io_words(io, &r->pool_of, r->o_cap, NULL);
    io_card(io,r,packed);
}
