/* ring.card.c: a whole turn scored by every figure on the card, plain C23 for both media (ring.h). A lane a figure and symbol finds
 * that figure's shares of the symbol; a lane a figure runs the turn through them; a lane a symbol sums the mixture's drive; a lane a symbol adds the turn's counts where it joined.
 * No lane reads what another writes in the same launch. */
#include "card/kernel.h"
#include "ring/ring.h"

static size_t *word_at(size_t a) { return (size_t *)a; }
static const Met *met_at(size_t a) { return (const Met *)a; }

/* Lane (f, i), figure f's for the turn's symbol i (the last figure is the one not yet founded, which has the ground's shares):
 * its shares of every kind there. Every figure's every share of the turn at once. */
KERNEL ring_shares(RingOps o) {
    size_t t = thread_index(), K = o.kinds, f = t / (o.n_turn ? o.n_turn : 1), i = t % (o.n_turn ? o.n_turn : 1);
    if (f > o.n_figure || i >= o.n_turn) return;
    const Met *turn = met_at(o.turn);
    size_t N = ((size_t)1 << o.bands) - 1, BC = o.band_contexts, *room = word_at(o.work) + t * N * NODE_ROOM;
    size_t p = turn[i].place, *q = word_at(o.share) + (f * o.n_turn + i) * K;
    const size_t *gp = word_at(o.g_place) + p * N * BAND, *gc = word_at(o.g_context) + p * BC * N * BAND;
    if (f == o.n_figure) ring_cell(gp, gc, NULL, NULL, K, o.bands, o.digits, turn[i].context, 0, room, q, NULL);
    else
        ring_cell(gp, gc, word_at(o.f_place) + (f * o.places + p) * ring_held(o.ringed) * BAND,
                  word_at(o.f_context) + (f * o.places + p) * ring_figure_contexts(o.ringed, BC, o.digits) * ring_held(o.ringed) * BAND, K, o.bands,
                  o.digits, turn[i].context, o.ringed, room, NULL, q);
}

/* Figure f's lane: its weight before each symbol of the turn, stepped by its share of the symbol, and its weight after the turn. */
KERNEL ring_score(RingOps o) {
    size_t f = thread_index(), K = o.kinds;
    if (f > o.n_figure) return;
    const Met *turn = met_at(o.turn);
    size_t mantissa = word_at(o.weight)[f << 1], moves = word_at(o.weight)[(f << 1) + 1];
    for (size_t i = 0; i < o.n_turn; i++) {
        word_at(o.mantissa)[f * o.n_turn + i] = mantissa, word_at(o.moves)[f * o.n_turn + i] = moves;
        ring_step(&mantissa, &moves, word_at(o.share)[(f * o.n_turn + i) * K + turn[i].kind]);
    }
    word_at(o.fin)[f << 1] = mantissa, word_at(o.fin)[(f << 1) + 1] = moves;
}

/* Symbol i's lane: the figures' weights before it lined up on the least moved, the mixture's drive for every kind, and the
 * ground's share of the symbol heard. */
KERNEL ring_mix(RingOps o) {
    size_t i = thread_index(), K = o.kinds;
    if (i >= o.n_turn) return;
    const size_t *moves = word_at(o.moves), *mantissa = word_at(o.mantissa), *share = word_at(o.share);
    size_t least = moves[i], *drive = word_at(o.drive) + i * K;
    for (size_t f = 1; f <= o.n_figure; f++)
        if (moves[f * o.n_turn + i] < least) least = moves[f * o.n_turn + i];
    for (size_t x = 0; x < K; x++) drive[x] = 0;
    for (size_t f = 0; f <= o.n_figure; f++) {
        size_t at = f * o.n_turn + i, lined = ring_aligned(mantissa[at], moves[at] - least);
        for (size_t x = 0; x < K; x++) drive[x] = hold_sum(drive[x], lined * share[at * K + x], "a drive");
    }
    word_at(o.ground)[i] = share[(o.n_figure * o.n_turn + i) * K + met_at(o.turn)[i].kind];
}

/* Symbol i's lane: one count more for it in the ground and in the figure the turn joined. A turn's symbols fall at different
 * places, so no two lanes meet in a cell. */
KERNEL ring_count(RingOps o) {
    size_t i = thread_index(), K = o.kinds;
    if (i >= o.n_turn) return;
    const Met h = met_at(o.turn)[i];
    size_t N = ((size_t)1 << o.bands) - 1, BC = o.band_contexts, H = ring_held(o.ringed), g = h.kind ^ (h.kind >> 1), n = 0;
    for (size_t band = o.bands; band-- > 0;) { /* each band along the kind's path; the figure's only at the nodes it holds */
        size_t bit = g >> band & 1, bc = ring_band_context(h.context, K, o.digits, band, o.bands), r = ring_held(o.ringed & (((size_t)1 << n) - 1));
        word_at(o.g_place)[(h.place * N + n) * BAND + bit]++, word_at(o.g_context)[((h.place * BC + bc) * N + n) * BAND + bit]++;
        if (o.ringed >> n & 1)
            word_at(o.f_place)[(o.chosen * o.places + h.place) * H * BAND + r * BAND + bit]++,
                word_at(o.f_context)[((o.chosen * o.places + h.place) * ring_figure_contexts(o.ringed, BC, o.digits) + bc) * H * BAND + r * BAND + bit]++;
        n = (n << 1) + 1 + bit;
    }
}

#ifndef __NVPTX__
CARD_RUN(ring_shares, RingOps)
CARD_RUN(ring_score, RingOps)
CARD_RUN(ring_mix, RingOps)
CARD_RUN(ring_count, RingOps)
const CardLane ring_lanes[] = {{"ring_shares", ring_shares_lane}, {"ring_score", ring_score_lane}, {"ring_mix", ring_mix_lane}, {"ring_count", ring_count_lane}, {NULL, NULL}};
#endif
