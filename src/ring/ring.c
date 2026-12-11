/* ring.c: state that turns, and a class held across a whole turn (ring.h). */
#include "ring/ring.h"

#include <stdlib.h>
#include <string.h>

enum { HALF = SPAN_PLACES >> 1 };

/* ---- what a table costs --------------------------------------------------------------------------------------------------- */

static size_t lg_factorial(Rings *r, size_t n) { /* lg n!, the sum of hold_lg(i) for i to n */
    while (r->n_factorial <= n) {
        size_t k = r->n_factorial;
        r->factorial = room_for(r->factorial, &r->factorial_cap, k + 1, sizeof *r->factorial);
        r->factorial[k] = k > 1 ? hold_sum(r->factorial[k - 1], hold_lg(k), "lg n!") : 0;
        r->n_factorial++;
    }
    return r->factorial[n];
}

/* The places a cell's symbols take said one by one, each by the counts before it and one more for every kind. */
static size_t said(Rings *r, const size_t *count, size_t kinds) {
    size_t total = 0, parts = lg_factorial(r, kinds - 1);
    for (size_t x = 0; x < kinds; x++) total += count[x], parts = hold_sum(parts, lg_factorial(r, count[x]), "a cell's places");
    size_t whole = lg_factorial(r, total + kinds - 1);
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

static size_t context(const Rings *r) { /* what each ring holds under its head, and the symbol before, in the radix of the kinds */
    size_t k = 0, radix = 1;
    for (size_t i = 0; i < r->n_ring; i++) k += r->ring[i].line[r->ring[i].at] * radix, radix *= r->kinds;
    return k + r->last * radix;
}

static size_t turn(Rings *r, size_t sym) { /* the rings turn on a symbol; how many carried */
    size_t carried = 0;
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
 * share of all turns, a figure not yet founded counted as one turn. */
static void deal(Rings *r) {
    size_t total = 0, u = upper_place(r), n = 0, seen = 0, one = (size_t)1 << HOLD_FRACTION;
    for (size_t c = 0; c < r->n_figure; c++) total += r->figure[c].held, n += r->figure[c].held_at[u], seen += r->figure[c].held_at[u] != 0;
    size_t fresh = one / (total + 1);
    for (size_t c = 0; c < r->n_figure; c++) {
        size_t low = hold_product(r->figure[c].held, one, "a figure's share") / (total + 1);
        if (n) low = hold_sum(hold_product(r->figure[c].held_at[u], one, "a figure's share"), seen * low, "a figure's share") / (n + seen);
        r->figure[c].weight = (low ? low : 1) << HALF;
    }
    if (n) fresh = seen * fresh / (n + seen);
    r->fresh = (fresh ? fresh : 1) << HALF;
}

static void figures_free(Rings *r) {
    for (size_t c = 0; c < r->n_figure; c++) free(r->figure[c].by_place), free(r->figure[c].by_context), free(r->figure[c].held_at);
    free(r->by_place), free(r->by_context);
    r->by_place = r->by_context = NULL, r->n_figure = 0;
}

static void tried_free(Rings *r) {
    for (size_t i = 0; i < r->n_tried; i++) free(r->tried[i].count);
    r->n_tried = 0;
}

static void lay(Rings *r) { /* the figures start again over the rings as they now are */
    figures_free(r);
    r->places = rings_places(r), r->contexts = r->kinds;
    for (size_t i = 0; i < r->n_ring; i++) r->contexts = hold_product(r->contexts, r->kinds, "the contexts");
    r->by_place = nought(hold_product(r->places, r->kinds, "the ground"), sizeof *r->by_place);
    r->by_context = nought(hold_product(hold_product(r->places, r->contexts, "the ground"), r->kinds, "the ground"), sizeof *r->by_context);
    r->n_turn = 0, r->whole = false, r->root = 0, r->code = r->ground_code = r->scored = 0;
    deal(r);
}

/* The period tried that saves most is kept, where one pays for its name. Among whole turns that figures already hold, it lengthens
 * the turn only where its phase saves more a symbol than the figures do; else it is kept above the turn. */
static void keep(Rings *r) {
    size_t places = r->places, K = r->kinds, best = NONE, most = 0, saved = 0;
    size_t name = (hold_places(r->n_tried) + hold_places(r->heard)) << HOLD_FRACTION;
    size_t *cell = nought(K, sizeof *cell);
    for (size_t i = 0; i < r->n_tried; i++) {
        const Tried *t = &r->tried[i];
        if (!t->n) continue;
        size_t with = 0, without = 0;
        for (size_t p = 0; p < places; p++) {
            memset(cell, 0, K * sizeof *cell);
            for (size_t f = 0; f < t->period; f++) {
                const size_t *c = t->count + (f * places + p) * K;
                with = hold_sum(with, said(r, c, K), "a table's places");
                for (size_t x = 0; x < K; x++) cell[x] += c[x];
            }
            without = hold_sum(without, said(r, cell, K), "a table's places");
        }
        if (without > with + name && without - with - name > most) best = i, most = without - with - name, saved = without - with;
    }
    free(cell);
    if (best == NONE) return;
    size_t period = r->tried[best].period, phase = r->tried[best].at, counted = r->tried[best].n;
    size_t figures = r->ground_code > r->code ? r->ground_code - r->code : 0;
    tried_free(r), r->ticks = 0;
    if (r->n_above || (r->scored && hold_product(saved, r->scored, "what a ring saves") <= hold_product(figures, counted, "what the figures save"))) {
        r->above = room_for(r->above, &r->above_cap, r->n_above + 1, sizeof *r->above);
        r->above[r->n_above++] = (Ring){period, phase, NULL, r->heard};
        for (size_t c = 0; c < r->n_figure; c++) free(r->figure[c].held_at), r->figure[c].held_at = nought(upper_places(r), sizeof(size_t));
        deal(r);
        return;
    }
    r->ring = room_for(r->ring, &r->ring_cap, r->n_ring + 1, sizeof *r->ring);
    r->ring[r->n_ring++] = (Ring){period, phase, nought(period, sizeof(size_t)), r->heard};
    lay(r);
}

/* ---- the figures ----------------------------------------------------------------------------------------------------------- */

/* A cell's shares out of one (2^16): each kind's count, and as many escapes as kinds seen, passed to the shares below. */
static void share(const size_t *count, const size_t *lower, size_t kinds, size_t *out) {
    size_t total = 0, seen = 0;
    for (size_t x = 0; x < kinds; x++) total += count[x], seen += count[x] != 0;
    for (size_t x = 0; x < kinds; x++)
        out[x] = total ? hold_sum(hold_product(count[x], (size_t)1 << HOLD_FRACTION, "a share"), seen * lower[x], "a share") / (total + seen) : lower[x];
}

static void above_nought(size_t *s, size_t kinds) {
    for (size_t x = 0; x < kinds; x++) s[x] += !s[x];
}

/* Two paths that share `meet`, multiplied with what they share divided out, out of one again. */
static void junction(const size_t *a, const size_t *b, const size_t *meet, size_t kinds, size_t *out) {
    size_t whole = 0;
    for (size_t x = 0; x < kinds; x++) out[x] = a[x] * b[x] / (meet[x] ? meet[x] : 1), whole += out[x];
    for (size_t x = 0; x < kinds; x++) out[x] = whole ? (out[x] << HOLD_FRACTION) / whole : b[x];
}

static void ground_shares(const Rings *r, size_t p, size_t k, size_t *p1, size_t *pg) {
    size_t K = r->kinds;
    for (size_t x = 0; x < K; x++) pg[x] = ((size_t)1 << HOLD_FRACTION) / K; /* every kind alike, beneath the ground */
    share(r->by_place + p * K, pg, K, p1), above_nought(p1, K);
    share(r->by_context + (p * r->contexts + k) * K, p1, K, pg), above_nought(pg, K);
}

static void figure_shares(const Rings *r, size_t c, size_t p, size_t k, const size_t *p1, const size_t *pg, size_t *room, size_t *out) {
    size_t K = r->kinds, *c2 = room, *met = room + K;
    share(r->figure[c].by_place + p * K, p1, K, c2);
    junction(c2, pg, p1, K, met);
    share(r->figure[c].by_context + (p * r->contexts + k) * K, met, K, out), above_nought(out, K);
}

static void close_turn(Rings *r) { /* a whole turn heard: it joins the figure that scored it best, or founds one */
    size_t K = r->kinds, c = r->n_figure;
    for (size_t i = 0; i < r->n_figure; i++)
        if (c < r->n_figure ? r->figure[i].weight > r->figure[c].weight : r->figure[i].weight >= r->fresh) c = i;
    if (c == r->n_figure) {
        r->figure = room_for(r->figure, &r->figure_cap, r->n_figure + 1, sizeof *r->figure);
        r->figure[r->n_figure++] = (Figure){nought(r->places * K, sizeof(size_t)), nought(r->places * r->contexts * K, sizeof(size_t)), 0,
                                            nought(upper_places(r), sizeof(size_t)), 0};
    }
    Figure *s = &r->figure[c];
    s->held++, s->held_at[upper_place(r)]++;
    for (size_t i = 0; i < r->n_turn; i++) {
        const Met *h = &r->turn[i];
        size_t at = h->place * K + h->kind, in = (h->place * r->contexts + h->context) * K + h->kind;
        r->by_place[at]++, r->by_context[in]++, s->by_place[at]++, s->by_context[in]++;
    }
    r->n_turn = 0;
}

static size_t *moment_room(Rings *r, size_t n) {
    r->share = room_for(r->share, &r->share_cap, n, sizeof *r->share);
    return r->share;
}

void rings_hear(Rings *r, size_t sym) {
    size_t K = r->kinds, places = r->places, p = rings_place(r), k = context(r);
    if (sym >= K) refuse("a symbol past the kinds the rings were given");
    if (r->n_ring && r->whole) { /* the figures score the symbol, and the mouth takes it */
        size_t *p1 = moment_room(r, (K + K + K) + (K + K + K) + r->n_figure); /* three shares, the drives, a figure's two, what each gave */
        size_t *pg = p1 + K, *q = pg + K, *drive = q + K, *work = drive + K, *of = work + K + K, most = 0, total = 0;
        ground_shares(r, p, k, p1, pg);
        for (size_t x = 0; x < K; x++) drive[x] = (r->fresh >> HOLD_FRACTION) * pg[x];
        for (size_t c = 0; c < r->n_figure; c++) {
            figure_shares(r, c, p, k, p1, pg, work, q);
            for (size_t x = 0; x < K; x++) drive[x] = hold_sum(drive[x], (r->figure[c].weight >> HOLD_FRACTION) * q[x], "a drive");
            of[c] = q[sym];
        }
        for (size_t x = 0; x < K; x++) total = hold_sum(total, drive[x], "the drives");
        if (!drive[sym]) refuse("a symbol no figure gives a share");
        simplex_take_of(r->mouth, drive, K, sym);
        r->code += hold_lg(total) - hold_lg(drive[sym]), r->scored++;
        r->ground_code += ((size_t)HOLD_FRACTION << HOLD_FRACTION) - hold_lg(pg[sym]);
        for (size_t c = 0; c < r->n_figure; c++) {
            r->figure[c].weight = hold_product(r->figure[c].weight, of[c], "a figure's weight") >> HOLD_FRACTION;
            if (r->figure[c].weight > most) most = r->figure[c].weight;
        }
        r->fresh = hold_product(r->fresh, pg[sym], "a figure's weight") >> HOLD_FRACTION;
        if (r->fresh > most) most = r->fresh;
        for (; !(most >> HALF); most <<= HOLD_FRACTION) {
            for (size_t c = 0; c < r->n_figure; c++) r->figure[c].weight <<= HOLD_FRACTION;
            r->fresh <<= HOLD_FRACTION;
        }
        r->turn = room_for(r->turn, &r->turn_cap, r->n_turn + 1, sizeof *r->turn);
        r->turn[r->n_turn++] = (Met){p, k, sym};
    }
    r->heard++;
    bool tick = !r->n_ring;
    size_t square = hold_places(r->ticks), fill = (r->heard << 1) / (places * K);
    square *= square;
    while ((r->root + 1) * (r->root + 1) <= fill) r->root++;
    for (size_t limit = square < r->root ? square : r->root; r->n_tried < limit; r->n_tried++) { /* the periods tried grow */
        r->tried = room_for(r->tried, &r->tried_cap, r->n_tried + 1, sizeof *r->tried);
        size_t period = r->n_tried + 1;
        r->tried[r->n_tried] = (Tried){period, 0, 0, nought(hold_product(hold_product(period, places, "a table"), K, "a table"), sizeof(size_t))};
    }
    for (size_t i = 0; i < r->n_tried; i++) r->tried[i].count[(r->tried[i].at * places + p) * K + sym]++, r->tried[i].n++;
    if (turn(r, sym) == r->n_ring && r->n_ring) { /* a whole turn closed */
        if (r->whole) close_turn(r);
        tick = turn_above(r) == r->n_above;
        r->whole = true;
        deal(r);
    }
    if (tick) {
        r->ticks++;
        for (size_t i = 0; i < r->n_tried; i++) r->tried[i].at = (r->tried[i].at + 1) % r->tried[i].period;
    }
    if (!(r->heard & (r->heard - 1))) keep(r);
}

size_t rings_write(Rings *r, size_t *out) {
    if (!r->n_figure) return 0;
    size_t K = r->kinds, *given = nought(r->n_figure, sizeof *given);
    for (size_t c = 0; c < r->n_figure; c++) given[c] = r->figure[c].weight >> HALF;
    size_t c = simplex_pick_of(r->mouth, given, r->n_figure);
    free(given);
    for (size_t i = 0; i < r->places; i++) {
        size_t *p1 = moment_room(r, (K + K + K) + K + K), *pg = p1 + K, *q = pg + K, *work = q + K, p = rings_place(r), k = context(r);
        ground_shares(r, p, k, p1, pg);
        figure_shares(r, c, p, k, p1, pg, work, q);
        out[i] = simplex_pick_of(r->mouth, q, K);
        (void)turn(r, out[i]);
    }
    (void)turn_above(r), deal(r);
    return r->places;
}

void rings_init(Rings *r, size_t kinds, Simplex *mouth) {
    memset(r, 0, sizeof *r);
    r->kinds = kinds, r->mouth = mouth;
    lay(r);
}

void rings_free(Rings *r) {
    figures_free(r), tried_free(r);
    for (size_t i = 0; i < r->n_ring; i++) free(r->ring[i].line);
    free(r->ring), free(r->above), free(r->tried), free(r->figure), free(r->factorial), free(r->turn), free(r->share);
    memset(r, 0, sizeof *r);
}
