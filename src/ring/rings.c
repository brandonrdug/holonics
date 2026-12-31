/* rings.c: state that turns, and a class held across a whole turn (ring.h).
 * Split from monolith ring.c (Holonics v2 Phase 1). */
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
size_t ring_said(Factorials *f, const size_t *count, size_t kinds) {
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

size_t rings_export_phases(const Rings *r, size_t *periods, size_t *crt_out, size_t cap) {
    if (!r || !cap) return 0;
    size_t n = 0;
    for (size_t i = 0; i < r->n_ring && n < cap; i++) {
        size_t p = r->ring[i].period, rem = p;
        if (p <= 1) {
            if (periods) periods[n] = p;
            if (crt_out) crt_out[n] = p;
            n++;
            continue;
        }
        for (size_t d = 1 << 1; d * d <= rem && n < cap; d++) {
            if (rem % d) continue;
            size_t q = 1;
            while (!(rem % d)) rem /= d, q *= d;
            if (periods) periods[n] = p;
            if (crt_out) crt_out[n] = q;
            n++;
        }
        if (rem > 1 && n < cap) {
            if (periods) periods[n] = p;
            if (crt_out) crt_out[n] = rem;
            n++;
        }
    }
    return n;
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

static size_t digits_of(const Rings *r) { return r->centred && r->n_ring ? ((size_t)1 << (1 << 1)) : r->n_ring + 1; } /* a context's symbols */

static size_t context(const Rings *r) { /* what each ring holds under its head, and the symbol before, in the radix of the kinds */
    size_t k = 0, radix = 1, K = r->kinds;
    if (r->centred && r->n_ring) { /* the four neighbours already heard: left, above, above-left, above-right */
        const Ring *g = &r->ring[0];
        return r->last + K * (g->line[g->at] + K * ((g->at ? r->upleft : 0) + K * (g->at + 1 < g->period ? g->line[g->at + 1] : 0)));
    }
    for (size_t i = 0; i < r->n_ring; i++) k += r->ring[i].line[r->ring[i].at] * radix, radix *= r->kinds;
    return k + r->last * radix;
}

/* Zones about a centre (zoned). When centred, clamp displacement to [P/2, P/2 + P - 1] so fine place
 * tables stay sharp at P x P (no wasted 4x padding) and coarse tables coarsen by step ~ P/4 (4x4=16
 * zones for 28x28 MNIST), cutting per-figure memory from ~2.45 MiB to ~49.5 KiB (~50x reduction). */
static size_t zone_step(size_t period) { return hold_places(period >> (1 << 1)); }
static size_t zones_at_centred(size_t period, size_t s) { return (((period ? period - 1 : 0) + ((size_t)1 << s >> 1)) >> s) + 1; }
static size_t zones_at(size_t period, size_t s) { return (((period << 1) - 1 + ((size_t)1 << s >> 1)) >> s) + 1; }
static size_t zones_along(size_t period) { return zones_at(period, zone_step(period)); }

static size_t zone_at(const Rings *r, size_t p, const size_t *centre, bool fine) { /* fine: a pixel's step; else zone_step's */
    size_t z = 0, radix = 1;
    for (size_t i = 0; i < r->n_ring; i++) {
        size_t P = r->ring[i].period, s = fine ? 0 : zone_step(P), a = p % P;
        size_t d = a + P - centre[i];
        if (r->centred) {
            size_t lo = P >> 1, hi = lo + P - 1;
            if (d < lo) d = lo;
            else if (d > hi) d = hi;
            d -= lo;
            z += ((d + ((size_t)1 << s >> 1)) >> s) * radix, radix *= zones_at_centred(P, s), p /= P;
        } else {
            z += ((d + ((size_t)1 << s >> 1)) >> s) * radix, radix *= zones_at(P, s), p /= P;
        }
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
static size_t fig_ctx_zones(const Rings *r) { return r->zones_c ? r->zones_c : r->zones; }
static size_t fig_context_room(const Rings *r) { return fig_ctx_zones(r) * fig_contexts(r) * ring_held(r->ringed) * BAND * sizeof(size_t); }
static size_t figure_room(const Rings *r) { return fig_place_room(r) + fig_context_room(r) + (r->zones_c ? fig_coarse_room(r) : 0); }
size_t rings_figures_octets(const Rings *r) { return hold_product(r->n_figure, figure_room(r), "the figures"); }

/* A figure's one count more for kind y at place p in context k, at the nodes it holds along y's path. */
static void figure_counted(const Rings *r, size_t *by_coarse, size_t *by_place, size_t *by_context, size_t c, size_t p, size_t k, size_t y) {
    size_t H = ring_held(r->ringed), BC = fig_contexts(r), g = y ^ (y >> 1), n = 0;
    size_t cp = by_coarse ? c : p;
    for (size_t band = r->bands; band-- > 0;) {
        size_t bit = g >> band & 1, at = ring_held(r->ringed & (((size_t)1 << n) - 1));
        if (by_coarse && r->ringed >> n & 1) by_coarse[(c * H + at) * BAND + bit]++;
        if (r->ringed >> n & 1)
            by_place[(p * H + at) * BAND + bit]++,
                by_context[((cp * BC + ring_figure_context(ring_band_context(k, r->kinds, digits_of(r), band, r->bands), r->ringed, digits_of(r))) * H + at) * BAND + bit]++;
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
        for (size_t i = 0, z = r->zones = 1; i < r->n_ring; i++) r->zones = z = hold_product(z, r->centred ? zones_at_centred(r->ring[i].period, 0) : zones_along(r->ring[i].period), "the zones");
    if (r->centred && r->n_ring)
        for (size_t i = 0, z = r->zones_c = 1; i < r->n_ring; i++) r->zones_c = z = hold_product(z, zones_at_centred(r->ring[i].period, zone_step(r->ring[i].period)), "the zones");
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
                with = hold_sum(with, ring_said(&r->factorial, c, BAND), "a table's places");
                for (size_t x = 0; x < BAND; x++) cell[x] += c[x];
            }
            without = hold_sum(without, ring_said(&r->factorial, cell, BAND), "a table's places");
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
    if (r->zoned && B > 1 && !r->naming) {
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
        size_t tx_stk[SPAN_PLACES], *tx = n <= SPAN_PLACES ? tx_stk : nought(n, sizeof *tx);
        for (size_t i = 0; i < n; i++) tx[i] = r->turn[i].kind;
        membrane_stream_turn(r->membrane, tx, n, r->ring[0].period, r->kinds, true);
        if (tx != tx_stk) free(tx);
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
                          x->figures.place+f*cp+x->p*H*BAND,x->figures.context+f*cc+(x->figures.coarse ? x->c : x->p)*fig_contexts(r)*H*BAND};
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

static void rings_other_ex(Rings *r, size_t sym, bool learns, bool to_mem) {
    if (r->reading) return_turn(r, sym, learns);
    if (to_mem && r->membrane) membrane_stream_sym(r->membrane, sym, learns);
    if (r->timed) entry_observe(r, sym, learns);
    if (r->names) tier_sync(r), rings_other_ex(r->names, sym, learns, to_mem);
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
void rings_other(Rings *r, size_t sym, bool learns) { rings_other_ex(r, sym, learns, true); }
void rings_hear_arch_cell(Rings *r, const unsigned char *cell, size_t cell_len, const unsigned char *lbl, size_t lbl_len, const atomic_bool *cancel) {
    if (!r || !cell || !cell_len) return;
    size_t last_sen = cell_len;
    while (last_sen && (size_t)cell[last_sen - 1] - r->first >= r->kinds) last_sen--;
    bool pair_lbl = r->membrane && lbl && lbl_len && last_sen < cell_len;
    r->composed = false;
    for (size_t i = 0; i < cell_len && (!cancel || !atomic_load_explicit(cancel, memory_order_relaxed)); i++) {
        size_t sym = (size_t)cell[i];
        if (sym - r->first < r->kinds) rings_hear(r, sym - r->first);
        else rings_other_ex(r, sym, true, !(pair_lbl && i >= last_sen));
    }
    if (pair_lbl && (!cancel || !atomic_load_explicit(cancel, memory_order_relaxed)))
        membrane_couple_label(r->membrane, lbl, lbl_len, (size_t)cell[cell_len - 1]);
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
    size_t F = r->n_figure, n = r->places, stride = (F + 1) << 1, pair_b = 1 << 1;
    if (r->n_pool) r->t_pools = room_for(r->t_pools, &r->t_pools_cap, pair_b, sizeof *r->t_pools), r->t_pools[0] = r->t_pools[1] = NONE;
    r->naming = true; /* score as_heard and moved together in one B=2 GPU launch */
    Met *pair = nought(pair_b * n, sizeof *pair);
    size_t *w2 = nought(pair_b * stride, sizeof *w2);
    memcpy(pair, as_heard, n * sizeof *pair), memcpy(pair + n, moved, n * sizeof *pair);
    memcpy(w2, w, stride * sizeof *w2), memcpy(w2 + stride, w, stride * sizeof *w2);
    const size_t *all = scored(r, pair_b, pair, w2) + pair_b * (n * DRIVES + n);
    memcpy(fin, all + stride, stride * sizeof *fin);
    r->framed = room_for(r->framed, &r->framed_cap, F + 1, sizeof *r->framed), better_frame(all, fin, r->framed, F + 1);
    free(pair), free(w2), r->naming = false;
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
        RingTables fig = {gk_n ? fk+z*H*BAND : NULL,fp+p*H*BAND,fc+(gk_n ? z : p)*fig_contexts(r)*H*BAND};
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


/* ---- the organs written whole and read back (counters_io, steps_io, rings_io) ------------------------------------------------ */

/* An array of n words at *at, every word of it: read, fresh room for n words, nought past them, and *cap set where given. */
void ring_io_words(Io *io, size_t **at, size_t n, size_t *cap) {
    io_fixed(io, at, n, sizeof **at);
    if (!io->out && cap) *cap = n + 1;
}

void ring_io_atomic(Io *io, _Atomic(size_t) *x) {
    size_t v = atomic_load_explicit(x, memory_order_acquire);
    io_size(io, &v);
    if (!io->out) atomic_store_explicit(x, v, memory_order_release);
}

/* A room of n words written whole, nought past what it holds (*cap of them): read, a room of n words. */
static void io_whole(Io *io, size_t **at, size_t *cap, size_t n) {
    if (io->out) {
        size_t *w = nought(n + 1, sizeof *w);
        if (*at) memcpy(w, *at, (*cap < n ? *cap : n) * sizeof *w);
        io_bytes(io, w, n * sizeof *w), free(w);
    } else ring_io_words(io, at, n, cap);
}

static void io_named(Io *io, Named *m) {
    io_size(io, &m->len);
    io_fixed(io, &m->sym, m->len, sizeof *m->sym), io_fixed(io, &m->n, m->len, sizeof *m->n);
    if (!io->out) m->cap = m->len + 1;
}

static void io_ring(Io *io, Ring *g, bool of_turn) {
    io_size(io, &g->period), io_size(io, &g->at), io_size(io, &g->kept_at);
    if (of_turn) ring_io_words(io, &g->line, g->period, NULL);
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
    enum : size_t { STRIPE = SPAN_PLACES * SPAN_PLACES, W1 = 1, W2 = 1 << 1, W4 = 1 << (1 << 1), W8 = sizeof(size_t) };
    size_t value[STRIPE];
    for (size_t k = 0; k < n;) {
        span found[SPAN_PLACES] = {0};
        size_t len = n-k < STRIPE ? n-k : STRIPE;
        size_t words = (len-1)/SPAN_PLACES+1, used = 0, mx = 0;
        if (io->out) {
            for (size_t i = 0; i < len; i++) if (cells[k+i]) {
                found[i/SPAN_PLACES] |= (span)1 << (i%SPAN_PLACES);
                if (cells[k+i] > mx) mx = cells[k+i];
                value[used++] = cells[k+i];
            }
        }
        io_bytes(io,found,words*sizeof *found);
        if (!io->out) {
            if (len%SPAN_PLACES && (found[words-1] >> (len%SPAN_PLACES))) refuse("a cell outside its table");
            for (size_t i = 0; i < words; i++) used += stdc_count_ones(found[i]);
        }
        if (used) {
            unsigned char w = io->out ? (unsigned char)(mx <= UCHAR_MAX ? W1 : mx <= USHRT_MAX ? W2 : mx <= UINT_MAX ? W4 : W8) : 0;
            io_bytes(io, &w, 1);
            size_t wd = w;
            if (wd == W1) {
                unsigned char b1[STRIPE];
                if (io->out) { for (size_t i = 0; i < used; i++) b1[i] = (unsigned char)value[i]; io_bytes(io, b1, used); }
                else { io_bytes(io, b1, used); for (size_t i = 0; i < used; i++) value[i] = b1[i]; }
            } else if (wd == W2) {
                unsigned short b2[STRIPE];
                if (io->out) { for (size_t i = 0; i < used; i++) b2[i] = (unsigned short)value[i]; io_bytes(io, b2, used * sizeof *b2); }
                else { io_bytes(io, b2, used * sizeof *b2); for (size_t i = 0; i < used; i++) value[i] = b2[i]; }
            } else if (wd == W4) {
                word b4[STRIPE];
                if (io->out) { for (size_t i = 0; i < used; i++) b4[i] = (word)value[i]; io_bytes(io, b4, used * sizeof *b4); }
                else { io_bytes(io, b4, used * sizeof *b4); for (size_t i = 0; i < used; i++) value[i] = b4[i]; }
            } else if (wd == W8) {
                io_bytes(io, value, used * sizeof *value);
            } else refuse("an unknown cell width");
        }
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

static void io_card(Io *io, Rings *r) {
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
            bool fresh = !io->out && card_stands_in(r->card);
            unsigned char *block = fresh ? (unsigned char *)(addr[i]+at) : b;
            if (io->out) card_get(r->card,b,addr[i]+at,n);
            size_t *mirror = r->knows && !r->deferred && i < P_PLACE ?
                             host[i]+at/sizeof(size_t) : NULL;
            io_cells(io,(size_t *)block,n/sizeof(size_t),fresh,io->out ? NULL : mirror);
            if (io->out && mirror && memcmp(mirror,b,n)) refuse("a figure's two surfaces disagree");
            if (!io->out && !fresh) card_put(r->card,addr[i]+at,b,n);
            at += n;
        }
    }
    if (!io->out) card_wait(r->card);
    free(b);
}

void rings_io(Io *io, Rings *r) {
    if (r->deferred && (!io->out || !r->card_only)) refuse("a mirror still on the card");
    io_word(io, "cellv");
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
        size_t tn = hold_product(hold_product(t->period, r->places, "a table"), BAND, "a table");
        if (!io->out) t->count = nought(tn + 1, sizeof *t->count);
        io_cells(io, t->count, tn, !io->out, NULL);
    }
    io_size(io, &r->n_figure);
    if (!io->out) free(r->figure), r->figure = nought(r->n_figure + 1, sizeof *r->figure), r->figure_cap = r->n_figure + 1;
    for (size_t c = 0; c < r->n_figure; c++) {
        Figure *f = &r->figure[c];
        io_size(io, &f->held), ring_io_words(io, &f->held_at, upper_places(r), NULL), io_size(io, &f->weight), io_size(io, &f->moves);
        io_named(io, &f->before), io_named(io, &f->after), io_size(io, &f->then);
        io_size(io, &f->grade_mask);
    }
    io_run(io, &r->turn, &r->n_turn, &r->turn_cap, sizeof *r->turn);
    io_size(io, &r->ended_n), io_fixed(io, &r->ended, r->ended_n << 1, sizeof *r->ended);
    if (!io->out) r->ended_cap = (r->ended_n << 1) + 1;
    if (r->knows) { /* the mirror on the cores: the ground's counts, then the figures' */
        size_t cp = fig_place_room(r) / sizeof(size_t), cc = fig_context_room(r) / sizeof(size_t), ck = fig_coarse_room(r) / sizeof(size_t);
        if (!io->out) {
            free(r->k_place), free(r->k_context), free(r->k_coarse);
            r->k_place = nought(by_place_room(r)+1,1), r->k_context = nought(by_context_room(r)+1,1);
            r->k_coarse = r->zones_c ? nought(by_coarse_room(r)+1,1) : NULL;
        }
        io_size(io, &r->kf_cap);
        if (r->n_figure != r->laid || r->n_figure > r->kf_cap) refuse("an incomplete figure table");
        /* Bulk hearings need only the card. A read on the stand-in
         * can see the same counts without a second physical copy. */
        if (!io->out && r->card_only) r->deferred = true;
        if (!io->out && !r->deferred) {
            free(r->kf_place), free(r->kf_context), free(r->kf_coarse);
            r->kf_place = nought(hold_product(r->kf_cap, cp, "the figures' mirror") + 1, sizeof(size_t));
            r->kf_context = nought(hold_product(r->kf_cap, cc, "the figures' mirror") + 1, sizeof(size_t));
            r->kf_coarse = r->zones_c ? nought(hold_product(r->kf_cap, ck, "the figures' mirror") + 1, sizeof(size_t)) : NULL;
        }
    }
    io_whole(io, &r->live, &r->live_cap, (r->n_figure + 1) << 1); /* the weights as the turn is heard, and the figures' shares there */
    io_whole(io, &r->q, &r->q_cap, (r->n_figure + 1) * K);
    io_size(io, &r->o_cap);
    ring_io_words(io, &r->o_seen, r->o_cap, NULL), ring_io_words(io, &r->o_began, r->o_cap, NULL), ring_io_words(io, &r->pool_of, r->o_cap, NULL);
    io_card(io, r);
}
