/* wave.card.c: dense parallel wave kernels, plain C23 for both processor stand-in and RTX 4080 SUPER (NVPTX).
 *
 * 1. wave_cavity_heat_sweep: one lane per interior cavity mode k. Evaluates exact unsigned WavePair weighted L1 annihilation heat
 *    between a query wave vector (q_fore, q_back) and every interior mode simultaneously, supporting masked boundary holes (weight 0).
 * 2. wave_lag_resonance_sweep: one lane per lag P. Evaluates exact unsigned WavePair constructive (same) and destructive (opp) wave
 *    coherence across all lags simultaneously to self-discover manifold turning points without hardcoded periods.
 */
#include "card/kernel.h"
#include "wave/wave.h"

KERNEL wave_cavity_heat_sweep(WaveHeatOps o) {
    size_t k = thread_index();
    if (k >= o.n_modes) return;
    const size_t *mf = (const size_t *)o.mode_fore;
    const size_t *mb = (const size_t *)o.mode_back;
    const size_t *mc = (const size_t *)o.mode_count;
    const size_t *qf = (const size_t *)o.q_fore;
    const size_t *qb = (const size_t *)o.q_back;
    const size_t *wt = (const size_t *)o.weights;
    size_t *out = (size_t *)o.out_heat;

    size_t c = mc[k];
    if (!c) {
        out[k] = NONE;
        return;
    }
    size_t base = k * o.dim;
    unsigned __int128 acc = 0;
    for (size_t j = 0; j < o.dim; j++) {
        size_t w = wt ? wt[j] : (size_t)1;
        if (!w) continue;
        /* Normalized mode prototype: (mf/c, mb/c) canceled; query: (qf, qb).
         * Difference = (qf + mb/c) vs (qb + mf/c), computed without division loss via cross-multiply by c. */
        unsigned __int128 lhs = (unsigned __int128)qf[j] * c + mb[base + j];
        unsigned __int128 rhs = (unsigned __int128)qb[j] * c + mf[base + j];
        unsigned __int128 diff = lhs >= rhs ? lhs - rhs : rhs - lhs;
        acc += (diff * w) / c;
    }
    out[k] = acc > (unsigned __int128)NONE ? NONE : (size_t)acc;
}

KERNEL wave_lag_resonance_sweep(WaveLagOps o) {
    size_t lane = thread_index();
    if (lane >= o.max_lag) return;
    size_t lag = lane + 1;
    const size_t *uf = (const size_t *)o.u_fore;
    const size_t *ub = (const size_t *)o.u_back;
    size_t *same = (size_t *)o.out_same;
    size_t *opp = (size_t *)o.out_opp;

    unsigned __int128 s = 0, d = 0;
    for (size_t i = lag; i < o.n_samples; i++) {
        unsigned __int128 af = uf[i], ab = ub[i];
        unsigned __int128 bf = uf[i - lag], bb = ub[i - lag];
        s += af * bf + ab * bb;
        d += af * bb + ab * bf;
    }
    /* Scale down if needed only on overflow — normal sample windows fit cleanly in 64-bit, cap at NONE if exceeded. */
    same[lane] = s > (unsigned __int128)NONE ? NONE : (size_t)s;
    opp[lane] = d > (unsigned __int128)NONE ? NONE : (size_t)d;
}

#ifndef __NVPTX__
CARD_RUN(wave_cavity_heat_sweep, WaveHeatOps)
CARD_RUN(wave_lag_resonance_sweep, WaveLagOps)
const CardLane wave_lanes[] = {
    {"wave_cavity_heat_sweep", wave_cavity_heat_sweep_lane},
    {"wave_lag_resonance_sweep", wave_lag_resonance_sweep_lane},
    {NULL, NULL},
};
#endif
