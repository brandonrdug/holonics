/* complex.card.c: GPU kernels for the Adaptive Port-Coupled Transport Complex (complex.h).
 *
 * Plain C23 compiled both to NVPTX sm_89 (`build/card/complex.ptx`) and for the CPU stand-in (`card=here`).
 * Uses the exact same sign-symmetric `Bipole` arithmetic from `group/group.h` on both media:
 *  - `complex_scatter`: one lane per (active_cell, port) or per active cell accumulates forward wave `W + M` scaled by
 *    firing amplitude `wave / U` into per-port bipolar drives.
 *  - `complex_return`: one lane per active cell sweeps its bilateral outgoing contacts in parallel, updating slow `W`
 *    via carried `work_rem`, updating fast Physarum `M` via conserved leak + co-activation dilation, and returning
 *    net defect + cancelled opposing mass (`frustration`) to the cell.
 *
 * No two lanes write the same edge or the same active cell output, so results are deterministic and order-free on any
 * hardware width.
 */
#include "card/kernel.h"
#include "complex/complex.h"

/* Forward wave scatter: lane `t` owns one (active_index, port) or one port sweeping all active cells.
 * One lane per boundary port `p` sums contributions from all `n_active` firing cells in deterministic active order,
 * avoiding any atomic contention and guaranteeing bit-identical results across CPU and GPU! */
KERNEL complex_scatter(ComplexOps o) {
    size_t p = thread_index();
    if (p >= o.n_ports) return;
    const size_t *out_off = (const size_t *)o.out_off;
    const size_t *out_len = (const size_t *)o.out_len;
    const size_t *edge_dst = (const size_t *)o.edge_dst;
    const size_t *wf = (const size_t *)o.edge_w_fore;
    const size_t *wb = (const size_t *)o.edge_w_back;
    const size_t *mf = (const size_t *)o.edge_m_fore;
    const size_t *mb = (const size_t *)o.edge_m_back;
    const size_t *ac = (const size_t *)o.active_cell;
    const size_t *aw = (const size_t *)o.active_wave;
    size_t *df = (size_t *)o.drive_fore;
    size_t *db = (size_t *)o.drive_back;

    Bipole acc = bipole_zero();
    for (size_t i = 0; i < o.n_active; i++) {
        size_t u = ac[i], wv = aw[i];
        if (!wv) continue;
        size_t off = out_off[u], len = out_len[u];
        for (size_t e = off; e < off + len; e++) {
            if (edge_dst[e] != p) continue;
            Bipole w = {wf[e], wb[e]};
            Bipole m = {mf[e], mb[e]};
            Bipole g = bipole_add(w, m, NULL);
            Bipole scaled = bipole_div_rem(bipole_mul(g, bipole_fore(wv)), o.port_flow, NULL);
            acc = bipole_add(acc, scaled, NULL);
            break;
        }
    }
    df[p] = acc.fore;
    db[p] = acc.back;
}

/* Reciprocal return wave & fast Physarum conductance update:
 * One lane per active cell `i` updates its own disjoint slice of outgoing edges [off, off + len) and writes its own
 * net returning defect + cancelled opposing mass (`frustration`) to `cell_ret_*[i]` and `cell_frust[i]`. */
KERNEL complex_return(ComplexOps o) {
    size_t i = thread_index();
    if (i >= o.n_active) return;
    const size_t *out_off = (const size_t *)o.out_off;
    const size_t *out_len = (const size_t *)o.out_len;
    const size_t *edge_dst = (const size_t *)o.edge_dst;
    size_t *wf = (size_t *)o.edge_w_fore;
    size_t *wb = (size_t *)o.edge_w_back;
    size_t *rf = (size_t *)o.edge_r_fore;
    size_t *rb = (size_t *)o.edge_r_back;
    size_t *mf = (size_t *)o.edge_m_fore;
    size_t *mb = (size_t *)o.edge_m_back;
    size_t *lrf = (size_t *)o.edge_lr_fore;
    size_t *lrb = (size_t *)o.edge_lr_back;
    const size_t *ac = (const size_t *)o.active_cell;
    const size_t *aw = (const size_t *)o.active_wave;
    const size_t *af = (const size_t *)o.active_fast;
    const size_t *ef = (const size_t *)o.defect_fore;
    const size_t *eb = (const size_t *)o.defect_back;
    size_t *crf = (size_t *)o.cell_ret_fore;
    size_t *crb = (size_t *)o.cell_ret_back;
    size_t *cfr = (size_t *)o.cell_frust;

    size_t u = ac[i], wv = aw[i];
    bool fast_ok = o.learn_fast && af[i] && o.fast_leak_den;
    size_t off = out_off[u], len = out_len[u];
    Bipole ret_sum = bipole_zero();
    size_t frust = 0;

    for (size_t e = off; e < off + len; e++) {
        size_t p = edge_dst[e];
        if (p >= o.n_ports) continue;

        /* 1. Reciprocal return wave along W (listening only, when defect != 0). */
        if (o.learn_slow) {
            Bipole d = {ef[p], eb[p]};
            if (d.fore || d.back) {
                Bipole w = {wf[e], wb[e]};
                /* Returning wave into cell u: W_e * defect_p / U */
                Bipole back_wave = bipole_div_rem(bipole_mul(w, d), o.port_flow, NULL);
                size_t cancelled = 0;
                ret_sum = bipole_add(ret_sum, back_wave, &cancelled);
                frust = bipole_add_checked(frust, cancelled, "cell frustration");

                /* Local deposition onto W_e: wave[u] * defect_p / work_div with carried work_rem */
                Bipole rem = {rf[e], rb[e]};
                Bipole prod = bipole_mul(bipole_fore(wv), d);
                Bipole dw = bipole_div_rem(prod, o.work_div, &rem);
                w = bipole_clamp(bipole_add(w, dw, NULL), o.w_cap);
                wf[e] = w.fore, wb[e] = w.back;
                rf[e] = rem.fore, rb[e] = rem.back;
            }
        }

        /* 2. Fast Physarum conductance M: conserved leak + co-activation dilation (BOTH listening & writing). */
        if (fast_ok) {
            Bipole m = {mf[e], mb[e]};
            Bipole lrem = {lrf[e], lrb[e]};
            if (m.fore || m.back) (void)bipole_leak(&m, 1, o.fast_leak_den, &lrem);
            if (o.target_port != NONE && p == o.target_port && o.fast_gain) {
                Bipole dil = bipole_div_rem(bipole_mul(bipole_fore(wv), bipole_fore(o.fast_gain)), o.port_flow, NULL);
                m = bipole_clamp(bipole_add(m, dil, NULL), o.m_cap);
            }
            mf[e] = m.fore, mb[e] = m.back;
            lrf[e] = lrem.fore, lrb[e] = lrem.back;
        }
    }

    crf[i] = ret_sum.fore;
    crb[i] = ret_sum.back;
    cfr[i] = frust;
}

#ifndef __NVPTX__
CARD_RUN(complex_scatter, ComplexOps)
CARD_RUN(complex_return, ComplexOps)
const CardLane complex_lanes[] = {
    {"complex_scatter", complex_scatter_lane},
    {"complex_return", complex_return_lane},
    {NULL, NULL},
};
#endif
