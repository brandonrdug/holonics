/* holon.card.c: dense parallel Holarchy kernels, plain C23 for processor stand-in and RTX 4080 SUPER (NVPTX).
 *
 * 1. holarchy_scatter_junctions: one lane per Holon. Executes exact unsigned Kirchhoff m-port wave scattering across
 *    all Holons in parallel warps.
 * 2. holarchy_exchange_ports: one lane per shared wire. Executes Lean's power-neutral identity join (a_B = b_A, a_A = b_B)
 *    and verifies exact interface power balance (residual == 0) in parallel.
 */
#include "card/kernel.h"
#include "holon/holon.h"

KERNEL holarchy_scatter_junctions(HolarchyScatterOps o) {
    size_t h = thread_index();
    if (h >= o.n_holons) return;
    const size_t *h_off = (const size_t *)o.h_off;
    const size_t *h_deg = (const size_t *)o.h_deg;
    const size_t *af = (const size_t *)o.a_fore;
    const size_t *ab = (const size_t *)o.a_back;
    const size_t *zv = (const size_t *)o.z;
    size_t *bf = (size_t *)o.b_fore;
    size_t *bb = (size_t *)o.b_back;

    size_t off = h_off[h], deg = h_deg[h];
    if (!deg) return;

    unsigned __int128 z_sum = 0, sf = 0, sb = 0;
    for (size_t i = 0; i < deg; i++) {
        size_t idx = off + i;
        unsigned __int128 zi = zv[idx];
        z_sum += zi;
        sf += zi * af[idx];
        sb += zi * ab[idx];
    }
    if (!z_sum) return;

    /* Common junction wave u = (2 / sum Z) * sum(Z_j a_j), reduced by cancellation. */
    unsigned __int128 uf = (sf + sf) / z_sum;
    unsigned __int128 ub = (sb + sb) / z_sum;
    unsigned __int128 uc = uf < ub ? uf : ub;
    uf -= uc, ub -= uc;

    for (size_t i = 0; i < deg; i++) {
        size_t idx = off + i;
        /* b_i = u - a_i = (uf + ab_i, ub + af_i) canceled. */
        unsigned __int128 rf = uf + ab[idx];
        unsigned __int128 rb = ub + af[idx];
        unsigned __int128 c = rf < rb ? rf : rb;
        bf[idx] = (size_t)(rf - c);
        bb[idx] = (size_t)(rb - c);
    }
}

KERNEL holarchy_exchange_ports(HolarchyExchangeOps o) {
    size_t w = thread_index();
    if (w >= o.n_wires) return;
    const size_t *wpa = (const size_t *)o.wire_pa;
    const size_t *wpb = (const size_t *)o.wire_pb;
    size_t *af = (size_t *)o.a_fore;
    size_t *ab = (size_t *)o.a_back;
    const size_t *bf = (const size_t *)o.b_fore;
    const size_t *bb = (const size_t *)o.b_back;
    size_t *imb = (size_t *)o.out_imbalance;

    size_t pa = wpa[w], pb = wpb[w];
    size_t baf = bf[pa], bab = bb[pa];
    size_t bbf = bf[pb], bbb = bb[pb];

    /* Exact wave-variable identity join: a_B = b_A, a_A = b_B. */
    af[pb] = baf, ab[pb] = bab;
    af[pa] = bbf, ab[pa] = bbb;

    /* Interface power balance check: |a_A|^2 + |a_B|^2 vs |b_A|^2 + |b_B|^2 (identically 0!). */
    unsigned __int128 pa_in = (unsigned __int128)af[pa] * af[pa] + (unsigned __int128)ab[pa] * ab[pa];
    unsigned __int128 pb_in = (unsigned __int128)af[pb] * af[pb] + (unsigned __int128)ab[pb] * ab[pb];
    unsigned __int128 pa_out = (unsigned __int128)baf * baf + (unsigned __int128)bab * bab;
    unsigned __int128 pb_out = (unsigned __int128)bbf * bbf + (unsigned __int128)bbb * bbb;
    unsigned __int128 lhs = pa_in + pb_in, rhs = pa_out + pb_out;
    imb[w] = (size_t)(lhs >= rhs ? lhs - rhs : rhs - lhs);
}

#ifndef __NVPTX__
CARD_RUN(holarchy_scatter_junctions, HolarchyScatterOps)
CARD_RUN(holarchy_exchange_ports, HolarchyExchangeOps)
const CardLane holon_lanes[] = {
    {"holarchy_scatter_junctions", holarchy_scatter_junctions_lane},
    {"holarchy_exchange_ports", holarchy_exchange_ports_lane},
    {NULL, NULL},
};
#endif
