/* ring.c: state that turns, and a class held across a whole turn (ring.h). */
#include "ring/ring.h"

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
 * share of all turns, a figure not yet founded counted as one turn. A share is above nought and below one. */
static void deal(Rings *r) {
    size_t total = 0, u = upper_place(r), n = 0, seen = 0, one = (size_t)1 << HOLD_FRACTION;
    for (size_t c = 0; c < r->n_figure; c++) total += r->figure[c].held, n += r->figure[c].held_at[u], seen += r->figure[c].held_at[u] != 0;
    size_t fresh = one / (total + 1);
    for (size_t c = 0; c < r->n_figure; c++) {
        size_t low = hold_product(r->figure[c].held, one, "a figure's share") / (total + 1);
        if (n) low = hold_sum(hold_product(r->figure[c].held_at[u], one, "a figure's share"), seen * low, "a figure's share") / (n + seen);
        r->figure[c].weight = (low ? low < one ? low : one - 1 : 1) << HALF, r->figure[c].moves = 0;
    }
    if (n) fresh = seen * fresh / (n + seen);
    r->fresh = (fresh ? fresh < one ? fresh : one - 1 : 1) << HALF, r->fresh_moves = 0;
}

/* ---- the counts on the card ----------------------------------------------------------------------------------------------- */

static size_t by_place_room(const Rings *r) { return r->places * r->kinds * sizeof(size_t); } /* a figure's, in octets */
static size_t by_context_room(const Rings *r) { return r->places * r->contexts * r->kinds * sizeof(size_t); }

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
    for (size_t c = 0; c < r->n_figure; c++) free(r->figure[c].held_at);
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
    r->on.g_place = r->on.g_context = r->on.f_place = r->on.f_context = 0;
}

static void lay(Rings *r) { /* the figures start again over the rings as they now are */
    figures_free(r), unlay(r);
    r->places = rings_places(r), r->contexts = r->kinds;
    for (size_t i = 0; i < r->n_ring; i++) r->contexts = hold_product(r->contexts, r->kinds, "the contexts");
    r->on.g_place = card_alloc(r->card, by_place_room(r)), nought_at(r, r->on.g_place, by_place_room(r));
    r->on.g_context = card_alloc(r->card, by_context_room(r)), nought_at(r, r->on.g_context, by_context_room(r));
    r->on.f_place = card_span(r->card), r->on.f_context = card_span(r->card), r->laid = 0;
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
                with = hold_sum(with, said(&r->factorial, c, K), "a table's places");
                for (size_t x = 0; x < K; x++) cell[x] += c[x];
            }
            without = hold_sum(without, said(&r->factorial, cell, K), "a table's places");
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

/* ---- the figures ---------------------------------------------------------------------------------------------------------- */

/* A whole turn heard: every figure scores it on the card, each on its own lane, and the mouth takes each symbol by their mixture. */
static void score(Rings *r) {
    Card *c = r->card;
    RingOps *o = &r->on;
    size_t K = r->kinds, F = r->n_figure, n = r->n_turn, W = sizeof(size_t), lanes = F + 1;
    o->kinds = K, o->places = r->places, o->contexts = r->contexts, o->n_turn = n, o->n_figure = F;
    card_hold(c, o->turn, n * sizeof(Met)), card_put(c, o->turn, r->turn, n * sizeof(Met));
    size_t *w = back(r, lanes << 1);
    for (size_t f = 0; f < F; f++) w[f << 1] = r->figure[f].weight, w[(f << 1) + 1] = r->figure[f].moves;
    w[F << 1] = r->fresh, w[(F << 1) + 1] = r->fresh_moves;
    card_hold(c, o->weight, (lanes << 1) * W), card_put(c, o->weight, w, (lanes << 1) * W);
    card_hold(c, o->share, lanes * n * K * W), card_hold(c, o->mantissa, lanes * n * W), card_hold(c, o->moves, lanes * n * W);
    card_hold(c, o->work, lanes * (K + K + K + K) * W), card_hold(c, o->fin, (lanes << 1) * W);
    card_hold(c, o->drive, n * K * W), card_hold(c, o->ground, n * W);
    launch(r, "ring_score", lanes), launch(r, "ring_mix", n);
    card_wait(c);
    size_t *drive = back(r, n * K + n + (lanes << 1)), *ground = drive + n * K, *fin = ground + n;
    card_get(c, drive, o->drive, n * K * W), card_get(c, ground, o->ground, n * W), card_get(c, fin, o->fin, (lanes << 1) * W);
    for (size_t i = 0; i < n; i++) {
        size_t y = r->turn[i].kind, total = 0, *d = drive + i * K;
        for (size_t x = 0; x < K; x++) total = hold_sum(total, d[x], "the drives");
        if (!d[y]) refuse("a symbol no figure gives a share");
        simplex_take_of(r->mouth, d, K, y);
        r->code += hold_lg(total) - hold_lg(d[y]), r->scored++;
        r->ground_code += ((size_t)HOLD_FRACTION << HOLD_FRACTION) - hold_lg(ground[i]);
    }
    for (size_t f = 0; f < F; f++) r->figure[f].weight = fin[f << 1], r->figure[f].moves = fin[(f << 1) + 1];
    r->fresh = fin[F << 1], r->fresh_moves = fin[(F << 1) + 1];
}

static bool above(size_t a, size_t a_moves, size_t b, size_t b_moves) { /* whether weight a is more than weight b */
    return a_moves < b_moves || (a_moves == b_moves && a > b);
}

/* The turn joins the figure that scored it best, or founds one where none beat the ground, and its counts are added there. */
static void close_turn(Rings *r) {
    size_t c = r->n_figure;
    for (size_t i = 0; i < r->n_figure; i++) {
        const Figure *f = &r->figure[i], *b = c < r->n_figure ? &r->figure[c] : NULL;
        if (b ? above(f->weight, f->moves, b->weight, b->moves) : !above(r->fresh, r->fresh_moves, f->weight, f->moves)) c = i;
    }
    if (c == r->n_figure) {
        r->figure = room_for(r->figure, &r->figure_cap, r->n_figure + 1, sizeof *r->figure);
        r->figure[r->n_figure++] = (Figure){0, nought(upper_places(r), sizeof(size_t)), 0, 0};
    }
    for (; r->laid < r->n_figure; r->laid++) { /* its counts laid on the card, at nought */
        card_hold(r->card, r->on.f_place, (r->laid + 1) * by_place_room(r));
        nought_at(r, r->on.f_place + r->laid * by_place_room(r), by_place_room(r));
        card_hold(r->card, r->on.f_context, (r->laid + 1) * by_context_room(r));
        nought_at(r, r->on.f_context + r->laid * by_context_room(r), by_context_room(r));
    }
    r->figure[c].held++, r->figure[c].held_at[upper_place(r)]++;
    r->on.chosen = c, r->on.n_figure = r->n_figure;
    launch(r, "ring_count", r->n_turn);
    card_wait(r->card);
    r->n_turn = 0;
}

void rings_hear(Rings *r, size_t sym) {
    size_t K = r->kinds, places = r->places, p = rings_place(r), k = context(r);
    if (sym >= K) refuse("a symbol past the kinds the rings were given");
    if (r->n_ring && r->whole) { /* kept for the carry, where the figures score the whole turn */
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
        if (r->whole) score(r), close_turn(r);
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
    size_t K = r->kinds, W = sizeof(size_t), cp = r->places * K, cc = r->places * r->contexts * K;
    size_t *given = nought(r->n_figure, sizeof *given);
    for (size_t c = 0; c < r->n_figure; c++) given[c] = r->figure[c].weight >> HALF;
    size_t c = simplex_pick_of(r->mouth, given, r->n_figure);
    free(given);
    /* the ground's counts and the held figure's, brought back from the card */
    size_t *gp = back(r, cp + cc + cp + cc + (K + K + K) + K + K), *gc = gp + cp, *fp = gc + cc, *fc = fp + cp;
    size_t *p1 = fc + cc, *pg = p1 + K, *q = pg + K, *room = q + K;
    card_get(r->card, gp, r->on.g_place, cp * W), card_get(r->card, gc, r->on.g_context, cc * W);
    card_get(r->card, fp, r->on.f_place + c * cp * W, cp * W), card_get(r->card, fc, r->on.f_context + c * cc * W, cc * W);
    for (size_t i = 0; i < r->places; i++) {
        size_t p = rings_place(r), in = p * r->contexts + context(r);
        ring_ground(gp + p * K, gc + in * K, K, p1, pg);
        ring_figure(fp + p * K, fc + in * K, p1, pg, K, room, q);
        out[i] = simplex_pick_of(r->mouth, q, K);
        (void)turn(r, out[i]);
    }
    (void)turn_above(r), deal(r);
    return r->places;
}

void rings_init(Rings *r, size_t kinds, Simplex *mouth, Card *card) {
    memset(r, 0, sizeof *r);
    r->kinds = kinds, r->mouth = mouth, r->stands_in = !card, r->card = card ? card : card_here();
    card_load(r->card, "ring", ring_lanes);
    RingOps *o = &r->on;
    o->turn = card_span(r->card), o->weight = card_span(r->card), o->share = card_span(r->card), o->mantissa = card_span(r->card);
    o->moves = card_span(r->card), o->work = card_span(r->card), o->fin = card_span(r->card), o->drive = card_span(r->card);
    o->ground = card_span(r->card);
    lay(r);
}

void rings_free(Rings *r) {
    const RingOps *o = &r->on;
    figures_free(r), tried_free(r), unlay(r);
    card_unspan(r->card, o->turn), card_unspan(r->card, o->weight), card_unspan(r->card, o->share), card_unspan(r->card, o->mantissa);
    card_unspan(r->card, o->moves), card_unspan(r->card, o->work), card_unspan(r->card, o->fin), card_unspan(r->card, o->drive);
    card_unspan(r->card, o->ground);
    if (r->stands_in) card_close(r->card);
    for (size_t i = 0; i < r->n_ring; i++) free(r->ring[i].line);
    free(r->ring), free(r->above), free(r->tried), free(r->figure), free(r->factorial.at), free(r->turn), free(r->back), free(r->zeros);
    memset(r, 0, sizeof *r);
}

/* ---- counters ------------------------------------------------------------------------------------------------------------ */

void counters_init(Counters *c, size_t kinds) {
    memset(c, 0, sizeof *c);
    c->kinds = kinds, c->count = nought(kinds, sizeof *c->count), c->pair = nought(hold_product(kinds, kinds, "the pairs"), sizeof *c->pair);
    c->opens = nought(kinds + kinds, sizeof *c->opens), c->shuts = c->opens + kinds;
}

static void tables_free(Counters *c) {
    for (size_t j = 0; j < c->n_tried; j++) free(c->pair[c->tried[j]].table), c->pair[c->tried[j]].table = NULL;
    c->n_tried = 0;
}

void counters_free(Counters *c) {
    tables_free(c);
    free(c->count), free(c->pair), free(c->tried), free(c->factorial.at);
    for (size_t j = 0; j < c->n_letters; j++) free(c->letter[j].grave);
    free(c->letter), free(c->opens), free(c->word), free(c->rows);
    memset(c, 0, sizeof *c);
}

static void move(Counters *c, size_t sym) { /* every pair's level moves on a symbol */
    size_t K = c->kinds;
    for (size_t other = 0; other < K; other++) {
        if (other == sym) continue;
        Counter *p = &c->pair[sym < other ? sym * K + other : other * K + sym];
        if (sym < other) { /* the lesser kind raises the pair, the greater lowers it */
            if (p->back) p->back--;
            else if (++p->fore > p->rise) p->rise = p->fore;
        } else if (p->fore) p->fore--;
        else if (++p->back > p->fall) p->fall = p->back;
    }
}

size_t counters_innermost(const Counters *c) { return c->n_word ? c->word[c->n_word - 1].letter + 1 : 0; }

static size_t last_open(const Counters *c, size_t letter) { /* where the word's last such letter is; the word's length for none */
    for (size_t k = c->n_word; k-- > 0;)
        if (c->word[k].letter == letter) return k;
    return c->n_word;
}

size_t counters_innermost_after(const Counters *c, size_t sym) {
    if (c->opens[sym]) return c->opens[sym];
    if (c->shuts[sym]) {
        size_t at = last_open(c, c->shuts[sym] - 1);
        if (at < c->n_word) return at ? c->word[at - 1].letter + 1 : 0;
    }
    return counters_innermost(c);
}

/* The places a letter lasts before it is let go: the first at which the closed that lasted as many are no more than the never
 * closed. */
static void weigh(Letter *l) {
    size_t tail = 0, p = SPAN_PLACES + 1;
    while (p > 0 && tail + l->lasted[p] <= l->gone) tail += l->lasted[p], p--;
    l->let_go_at = p + 1;
}

static void bury(Counters *c, Open o) { /* a letter never closed */
    Letter *l = &c->letter[o.letter];
    l->grave = room_for(l->grave, &l->grave_cap, l->n_grave + 1, sizeof *l->grave);
    l->grave[l->n_grave++] = (Gone){o.opened, hold_places(c->heard - o.opened)};
    l->gone++, weigh(l);
}

/* The word moves on a symbol. As she hears (learns), how long letters last is counted and letters are let go. */
static void say(Counters *c, size_t sym, bool learns) {
    size_t now = c->heard;
    if (c->opens[sym]) {
        c->word = room_for(c->word, &c->word_cap, c->n_word + 1, sizeof *c->word);
        c->word[c->n_word++] = (Open){c->opens[sym] - 1, now};
    } else if (c->shuts[sym]) {
        Letter *l = &c->letter[c->shuts[sym] - 1];
        size_t at = last_open(c, c->shuts[sym] - 1);
        if (at < c->n_word && (!learns || !l->n_grave || l->grave[l->n_grave - 1].opened < c->word[at].opened)) {
            while (c->n_word - 1 > at) { /* the letters above it were never closed */
                c->n_word--;
                if (learns) bury(c, c->word[c->n_word]), c->seen_through++;
            }
            c->n_word--;
            if (learns) l->lasted[hold_places(now - c->word[c->n_word].opened)]++, weigh(l);
        } else if (learns && l->n_grave) { /* its letter was let go: taken back, a place past where it was let go at most */
            Gone g = l->grave[--l->n_grave];
            size_t p = hold_places(now - g.opened);
            l->gone--, l->lasted[p < g.places + 1 ? p : g.places + 1]++, weigh(l), c->taken_back++;
        } else if (learns) c->alone++;
    }
    for (size_t k = 0; learns && k < c->n_word;) {
        Open o = c->word[k];
        if (hold_places(now - o.opened) < c->letter[o.letter].let_go_at) {
            k++;
            continue;
        }
        memmove(c->word + k, c->word + k + 1, (c->n_word - k - 1) * sizeof *c->word), c->n_word--;
        bury(c, o), c->let_go++;
    }
}

static void join(Counters *c, size_t pair) { /* a kept pair joins the word, and the word's counts are laid anew */
    size_t K = c->kinds;
    c->letter = room_for(c->letter, &c->letters_cap, c->n_letters + 1, sizeof *c->letter);
    Letter *l = &c->letter[c->n_letters++];
    memset(l, 0, sizeof *l), l->pair = pair, l->let_go_at = 1;
    c->opens[pair / K] = c->shuts[pair % K] = c->n_letters;
    free(c->rows), c->rows = nought((c->n_letters + 1) * K, sizeof *c->rows);
}

void counters_follow(Counters *c, size_t sym) { move(c, sym), say(c, sym, false); }

void counters_rest(Counters *c) {
    for (size_t i = 0; i < c->kinds * c->kinds; i++) c->pair[i].fore = c->pair[i].back = 0;
    c->n_word = 0;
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
    free(whole);
}

void counters_hear(Counters *c, size_t sym) {
    size_t K = c->kinds;
    if (sym >= K) refuse("a symbol past the kinds the counters were given");
    c->heard++;
    for (size_t j = 0; j < c->n_tried; j++) { /* every pair tried counts the symbol at its level, before the level moves */
        Counter *p = &c->pair[c->tried[j]];
        if (p->table) p->table[(p->back ? c->bound + p->back : p->fore) * K + sym]++, p->counted++;
    }
    c->count[sym]++;
    move(c, sym);
    if (c->rows) c->rows[counters_innermost(c) * K + sym]++; /* counted at the innermost letter, before the word moves */
    say(c, sym, true);
    for (size_t j = 0; j < c->n_tried; j++) { /* a pair past the bound its table was laid over is tried no more */
        Counter *p = &c->pair[c->tried[j]];
        if (p->table && p->rise + p->fall > c->bound) free(p->table), p->table = NULL;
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
    c->bound = hold_places(c->heard);
    for (size_t a = 0; a < K; a++)
        for (size_t b = a + 1; b < K; b++) {
            Counter *p = &c->pair[a * K + b];
            size_t least = c->count[a] < c->count[b] ? c->count[a] : c->count[b];
            if (p->rise + p->fall > c->bound || least < c->bound * c->bound) continue;
            p->table = nought((c->bound + c->bound + 1) * K, sizeof *p->table), p->counted = 0;
            c->tried = room_for(c->tried, &c->tried_cap, c->n_tried + 1, sizeof *c->tried);
            c->tried[c->n_tried++] = a * K + b;
        }
}
