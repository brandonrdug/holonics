/* ring.card.c: whole turns scored by every figure on the card, plain C23 for both media (ring.h). A lane a turn of the batch and figure runs the turn through that figure's shares, then again adding its part of the mixture's
 * drive; a lane a symbol adds each turn's counts where it joined. No lane reads what another writes in the same launch. */
#include "card/kernel.h"
#include "ring/ring.h"

static size_t *word_at(size_t a) { return (size_t *)a; }
#define ADD(p) __atomic_fetch_add((p), (size_t)1, __ATOMIC_RELAXED) /* zoned, two symbols of a turn may share a cell */
static const Met *met_at(size_t a) { return (const Met *)a; }

/* A frozen batch. Before the final mixture is formed, its ground
 * buffer holds the common branch shares. No figure changes a count
 * from this pass until both frames have been scored. */
KERNEL ring_prepare(RingOps o) {
    size_t i = thread_index(), n = ((size_t)1 << o.bands)-1, p = i/n;
    if (p >= o.n_turn*o.batch) return;
    const Met h = met_at(o.turn)[p];
    RingTables g = {o.zones_c ? word_at(o.g_coarse)+h.coarse*n*BAND : NULL,
                    word_at(o.g_place)+h.place*n*BAND,
                    word_at(o.g_context)+h.place*o.band_contexts*n*BAND};
    ring_basis((RingBase *)o.ground+i,g,o.kinds,o.bands,o.digits,h.context,o.ringed,i%n);
}

static void shares_of(RingOps o, size_t b, size_t f, size_t i, size_t *share, size_t *below, size_t *whole) {
    size_t turn = b*o.n_turn+i, n = ((size_t)1 << o.bands)-1;
    const Met h = met_at(o.turn)[turn];
    RingTables fig = {0}, names = {0};
    if (f != o.n_figure) {
        size_t H = ring_held(o.ringed), FC = ring_figure_contexts(o.ringed,o.band_contexts,o.digits);
        size_t cz = o.zones_c ? o.zones_c : o.places, cp = o.zones_c ? h.coarse : h.place;
        if (o.figures) f = word_at(o.figures)[f];
        size_t pool = o.pools ? word_at(o.f_pool)[f] : NONE;
        if (pool != NONE) names = (RingTables){
            o.zones_c ? word_at(o.p_coarse)+(pool*o.zones_c+h.coarse)*H*BAND : NULL,
            word_at(o.p_place)+(pool*o.places+h.place)*H*BAND,
            word_at(o.p_context)+(pool*cz+cp)*FC*H*BAND};
        fig = (RingTables){
            o.zones_c ? word_at(o.f_coarse)+(f*o.zones_c+h.coarse)*H*BAND : NULL,
            word_at(o.f_place)+(f*o.places+h.place)*H*BAND,
            word_at(o.f_context)+(f*cz+cp)*FC*H*BAND};
    }
    ring_kinds((const RingBase *)o.ground+turn*n,fig,names,o.kinds,o.bands,h.kind,share,below,whole);
}

/* Rooms by (symbol i, figure f, turn b), symbol by symbol so that neighbouring lanes meet neighbouring words. */
static size_t u_of(RingOps o, size_t i, size_t f, size_t b) { return (i * (o.n_figure + 1) + f) * o.batch + b; }

/* Lane (i, f, b): figure f's shares at turn b's symbol i of the kind heard, of the kinds below it, and of every kind. */
KERNEL ring_shares(RingOps o) {
    size_t t = thread_index(), b = t % o.batch, f = t / o.batch % (o.n_figure + 1), i = t / o.batch / (o.n_figure + 1);
    if (i >= o.n_turn) return;
    shares_of(o, b, f, i, &word_at(o.share)[t], o.group ? word_at(o.below)+t : NULL, o.group ? word_at(o.whole)+t : NULL);
}

/* Lane (f, b): the figure's weight before each symbol of turn b, stepped by its share of the symbol, and its weight after the
 * turn. Turns are scored against the counts as they stood. */
KERNEL ring_score(RingOps o) {
    size_t t = thread_index(), b = t % o.batch, f = t / o.batch, lane = (b * (o.n_figure + 1) + f) * BAND;
    if (f > o.n_figure) return;
    size_t mantissa = word_at(o.weight)[lane], moves = word_at(o.weight)[lane + 1];
    for (size_t i = 0; i < o.n_turn; i++) {
        size_t u = u_of(o, i, f, b);
        if (o.group) word_at(o.mantissa)[u] = mantissa, word_at(o.moves)[u] = moves;
        ring_step(&mantissa, &moves, word_at(o.share)[u]);
    }
    word_at(o.fin)[lane] = mantissa, word_at(o.fin)[lane + 1] = moves;
}

/* The figures are summed a group at a time, o.group of them: lane (i, g, b) the least moves of group g's weights before turn b's
 * symbol i; then lane (i, g, b) the least of all, and group g's part of the mixture's drive below the kind heard, of it and of
 * all, its weights lined up on that least; then lane (i, b) the parts summed, with the ground's share of the kind heard. */
static size_t groups(RingOps o) { return o.n_figure / o.group + 1; }

KERNEL ring_least(RingOps o) {
    size_t t = thread_index(), b = t % o.batch, g = t / o.batch % groups(o), i = t / o.batch / groups(o), least = NONE;
    if (i >= o.n_turn) return;
    for (size_t f = g * o.group; f < (g + 1) * o.group && f <= o.n_figure; f++)
        least = word_at(o.moves)[u_of(o, i, f, b)] < least ? word_at(o.moves)[u_of(o, i, f, b)] : least;
    word_at(o.part)[t * DRIVES] = least;
}

KERNEL ring_mix(RingOps o) {
    size_t t = thread_index(), b = t % o.batch, g = t / o.batch % groups(o), i = t / o.batch / groups(o), least = NONE, d[DRIVES] = {0};
    if (i >= o.n_turn) return;
    for (size_t h = 0; h < groups(o); h++) {
        size_t l = word_at(o.part)[((i * groups(o) + h) * o.batch + b) * DRIVES];
        least = l < least ? l : least;
    }
    for (size_t f = g * o.group; f < (g + 1) * o.group && f <= o.n_figure; f++) {
        size_t u = u_of(o, i, f, b), lined = ring_aligned(word_at(o.mantissa)[u], word_at(o.moves)[u] - least);
        d[0] = hold_sum(d[0], lined * word_at(o.below)[u], "a drive"), d[1] = hold_sum(d[1], lined * word_at(o.share)[u], "a drive");
        d[BAND] = hold_sum(d[BAND], lined * word_at(o.whole)[u], "a drive");
    }
    for (size_t k = 0; k < DRIVES; k++) word_at(o.parts)[t * DRIVES + k] = d[k];
}

KERNEL ring_mixed(RingOps o) {
    size_t t = thread_index(), b = t % o.batch, i = t / o.batch, *drive = word_at(o.drive) + (b * o.n_turn + i) * DRIVES;
    if (i >= o.n_turn) return;
    for (size_t k = 0; k < DRIVES; k++) drive[k] = 0;
    for (size_t g = 0; g < groups(o); g++)
        for (size_t k = 0; k < DRIVES; k++) drive[k] = hold_sum(drive[k], word_at(o.parts)[((i * groups(o) + g) * o.batch + b) * DRIVES + k], "a drive");
    word_at(o.ground)[b * o.n_turn + i] = word_at(o.share)[u_of(o, i, o.n_figure, b)];
}

/* Symbol i's lane: one count more for it in the ground and in the figure its turn joined, turn by turn of the batch. A turn's
 * symbols fall at different places, or zoned in shared zones, where lanes meet in a cell and add at once. */
KERNEL ring_count(RingOps o) {
    size_t i = thread_index(), K = o.kinds;
    if (i >= o.n_turn) return;
    for (size_t b = 0; b < o.batch; b++) {
        const Met h = met_at(o.turn)[b * o.n_turn + i];
        size_t N = ((size_t)1 << o.bands) - 1, BC = o.band_contexts, H = ring_held(o.ringed), g = h.kind ^ (h.kind >> 1), n = 0;
        size_t chosen = word_at(o.chosen)[b], pool = o.pools ? word_at(o.t_pool)[b] : NONE;
        for (size_t band = o.bands; band-- > 0;) { /* each band along the kind's path; the figure's only at the nodes it holds */
            size_t bit = g >> band & 1, bc = ring_band_context(h.context, K, o.digits, band, o.bands), r = ring_held(o.ringed & (((size_t)1 << n) - 1));
            ADD(&word_at(o.g_place)[(h.place * N + n) * BAND + bit]), ADD(&word_at(o.g_context)[((h.place * BC + bc) * N + n) * BAND + bit]);
            if (o.zones_c) ADD(&word_at(o.g_coarse)[(h.coarse * N + n) * BAND + bit]);
            if (o.zones_c && o.ringed >> n & 1) ADD(&word_at(o.f_coarse)[(chosen * o.zones_c + h.coarse) * H * BAND + r * BAND + bit]);
            size_t cz = o.zones_c ? o.zones_c : o.places, cp = o.zones_c ? h.coarse : h.place;
            if (pool != NONE && o.ringed >> n & 1) { /* and in the pool of the name it began after */
                if (o.zones_c) ADD(&word_at(o.p_coarse)[(pool * o.zones_c + h.coarse) * H * BAND + r * BAND + bit]);
                ADD(&word_at(o.p_place)[(pool * o.places + h.place) * H * BAND + r * BAND + bit]);
                ADD(&word_at(o.p_context)[((pool * cz + cp) * ring_figure_contexts(o.ringed, BC, o.digits) + ring_figure_context(bc, o.ringed, o.digits)) * H * BAND + r * BAND + bit]);
            }
            if (o.ringed >> n & 1)
                ADD(&word_at(o.f_place)[(chosen * o.places + h.place) * H * BAND + r * BAND + bit]),
                    ADD(&word_at(o.f_context)[((chosen * cz + cp) * ring_figure_contexts(o.ringed, BC, o.digits) + ring_figure_context(bc, o.ringed, o.digits)) * H * BAND + r * BAND + bit]);
            n = (n << 1) + 1 + bit;
        }
    }
}

#ifndef __NVPTX__
CARD_RUN(ring_prepare, RingOps)
CARD_RUN(ring_shares, RingOps)
CARD_RUN(ring_score, RingOps)
CARD_RUN(ring_least, RingOps)
CARD_RUN(ring_mix, RingOps)
CARD_RUN(ring_mixed, RingOps)
CARD_RUN(ring_count, RingOps)
const CardLane ring_lanes[] = {{"ring_prepare", ring_prepare_lane}, {"ring_shares", ring_shares_lane}, {"ring_score", ring_score_lane}, {"ring_least", ring_least_lane}, {"ring_mix", ring_mix_lane}, {"ring_mixed", ring_mixed_lane}, {"ring_count", ring_count_lane}, {NULL, NULL}};
#endif
