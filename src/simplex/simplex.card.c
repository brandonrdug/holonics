/* simplex.card.c: NVPTX sm_89 and CPU stand-in kernels for the Dynamic Simplicial Wave-Digital Complex.
 *
 * Plain C23 compiled for both surfaces:
 *  - `simplex_propagate_faces`: one lane per 2-simplex sigma = (u0, u1 -> target) reads the dynamic topological
 *    bit-fields (prev_bf, act_bf) in parallel and outputs the coincidence wave min(prev_wave[u0], v_wave[u1]).
 *  - `simplex_scatter_ports`: one lane per boundary port p accumulates conserved conductance-weighted waves
 *    from all active canonical vertices directly on the card with zero atomic contention.
 */
#include "card/kernel.h"
#include "simplex/simplex.h"

KERNEL simplex_propagate_faces(SimplexOps o) {
    size_t f = thread_index();
    if (f >= o.n_faces) return;
    const span *prev_bf = (const span *)o.prev_bf;
    const span *act_bf = (const span *)o.act_bf;
    const size_t *prev_wave = (const size_t *)o.prev_wave;
    const size_t *v_wave = (const size_t *)o.v_wave;
    const size_t *f_u0 = (const size_t *)o.f_u0;
    const size_t *f_u1 = (const size_t *)o.f_u1;
    size_t *f_out = (size_t *)o.f_out;

    size_t u0 = f_u0[f], u1 = f_u1[f];
    size_t w0 = u0 / SPAN_PLACES, w1 = u1 / SPAN_PLACES;
    if (w0 >= o.bf_words || w1 >= o.bf_words) {
        f_out[f] = 0;
        return;
    }
    bool on0 = ((prev_bf[w0] >> (u0 % SPAN_PLACES)) & (span)1) != 0;
    bool on1 = ((act_bf[w1] >> (u1 % SPAN_PLACES)) & (span)1) != 0;
    if (!on0 || !on1) {
        f_out[f] = 0;
        return;
    }
    size_t a0 = prev_wave[u0], a1 = v_wave[u1];
    f_out[f] = a0 < a1 ? a0 : a1;
}

KERNEL simplex_scatter_ports(SimplexOps o) {
    size_t p = thread_index();
    if (p >= o.n_ports) return;
    const size_t *act = (const size_t *)o.act_list;
    const size_t *act_share = (const size_t *)o.act_share;
    const size_t *v_eoff = (const size_t *)o.v_eoff;
    const size_t *v_elen = (const size_t *)o.v_elen;
    const size_t *e_dst = (const size_t *)o.e_dst;
    const size_t *e_g = (const size_t *)o.e_g;
    size_t *drives = (size_t *)o.drives;

    size_t acc = 0;
    for (size_t i = 0; i < o.n_act; i++) {
        size_t take = act_share[i];
        if (!take) continue;
        size_t cv = act[i], off = v_eoff[cv], len = v_elen[cv];
        if (!len) continue;
        size_t tot_g = 0, gp = 0;
        for (size_t e = off; e < off + len; e++) {
            size_t g = e_g[e];
            tot_g += g;
            if (e_dst[e] == p) gp = g;
        }
        if (tot_g && gp) acc += (take * gp) / tot_g;
    }
    drives[p] = acc;
}

#ifndef __NVPTX__
CARD_RUN(simplex_propagate_faces, SimplexOps)
CARD_RUN(simplex_scatter_ports, SimplexOps)
const CardLane simplex_lanes[] = {
    {"simplex_propagate_faces", simplex_propagate_faces_lane},
    {"simplex_scatter_ports", simplex_scatter_ports_lane},
    {NULL, NULL},
};
#endif
