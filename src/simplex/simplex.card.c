/* simplex.card.c: the medium's face sweep, plain C23 for both media. One lane a face sigma = (u0, u1) -> v: it fires where u0 was
 * active the moment before and u1 is active now, and hands on the lesser of their two waves. */
#include "card/kernel.h"
#include "simplex/simplex.h"

KERNEL simplex_propagate_faces(SimplexOps o) {
    size_t f = thread_index();
    if (f >= o.n_faces) return;
    const span *prev_bf = (const span *)o.prev_bf, *act_bf = (const span *)o.act_bf;
    const size_t *prev_wave = (const size_t *)o.prev_wave, *v_wave = (const size_t *)o.v_wave;
    const size_t *f_u0 = (const size_t *)o.f_u0, *f_u1 = (const size_t *)o.f_u1;
    size_t *f_out = (size_t *)o.f_out;
    size_t u0 = f_u0[f], u1 = f_u1[f], w0 = u0 / SPAN_PLACES, w1 = u1 / SPAN_PLACES;
    f_out[f] = 0;
    if (w0 >= o.bf_words || w1 >= o.bf_words) return;
    if (!((prev_bf[w0] >> (u0 % SPAN_PLACES)) & (span)1) || !((act_bf[w1] >> (u1 % SPAN_PLACES)) & (span)1)) return;
    size_t a0 = prev_wave[u0], a1 = v_wave[u1];
    f_out[f] = a0 < a1 ? a0 : a1;
}

#ifndef __NVPTX__
CARD_RUN(simplex_propagate_faces, SimplexOps)
const CardLane simplex_lanes[] = {
    {"simplex_propagate_faces", simplex_propagate_faces_lane},
    {NULL, NULL},
};
#endif
