/* field.card.c: batched Unified Morphodynamic Holon Field kernels, plain C23 for both media (field.h).
 *
 * Every kernel maps one independent lane per output activation or weight entry with double-buffered hidden relaxation and
 * deterministic b = 0..batch-1 integer reduction. Zero atomics, zero floats, zero RNG: CPU, card_here, and sm_89 PTX are
 * bit-for-bit identical.
 */
#include "card/kernel.h"
#include "field/field.h"

static inline int32_t *i32_at(size_t a) { return (int32_t *)a; }
static inline uint64_t *u64_at(size_t a) { return (uint64_t *)a; }

/* 1. Compute hidden drive in_h = b_h + W_xh * x + W_sh * s_prev, initialize h_out = sat_q12(in_h). Lanes = batch * dh. */
KERNEL field_drive_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.batch * (size_t)o.dh;
    if (lane >= total) return;
    uint32_t b = (uint32_t)(lane / o.dh);
    uint32_t j = (uint32_t)(lane % o.dh);

    const int32_t *x = i32_at(o.x) + (size_t)b * o.dx;
    const int32_t *w_xh = i32_at(o.w_xh) + (size_t)j * o.dx;
    int64_t acc = (int64_t)field_shr32(i32_at(o.b_h)[j], FIELD_W_EXTRA);

    int64_t dot_x = 0;
    for (uint32_t i = 0u; i < o.dx; i++) {
        int32_t xi = x[i];
        if (xi) dot_x += (int64_t)field_shr32(w_xh[i], FIELD_W_EXTRA) * (int64_t)xi;
    }
    acc += field_shr64(dot_x, FIELD_Q);

    if (o.flags & FIELD_FLAG_RECURRENCE) {
        const int32_t *sp = i32_at(o.s_prev) + (size_t)b * o.dh;
        const int32_t *w_sh = i32_at(o.w_sh) + (size_t)j * o.dh;
        int64_t dot_s = 0;
        for (uint32_t i = 0u; i < o.dh; i++) {
            int32_t si = sp[i];
            if (si) dot_s += (int64_t)field_shr32(w_sh[i], FIELD_W_EXTRA) * (int64_t)si;
        }
        acc += field_shr64(dot_s, FIELD_Q);
    }

    int32_t drive = field_sat_y(acc);
    i32_at(o.in_h)[lane] = drive;
    i32_at(o.h_out)[lane] = field_diode_q12(drive, j);
}

/* 2. Output port y = sat_y(b_y + W_hy * h_in + sign * nudge). Lanes = batch * dy. */
KERNEL field_y_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.batch * (size_t)o.dy;
    if (lane >= total) return;
    uint32_t b = (uint32_t)(lane / o.dy);
    uint32_t m = (uint32_t)(lane % o.dy);

    const int32_t *h = i32_at(o.h_in) + (size_t)b * o.dh;
    const int32_t *w_hy = i32_at(o.w_hy) + (size_t)m * o.dh;
    int64_t dot = 0;
    for (uint32_t j = 0u; j < o.dh; j++) {
        int32_t hj = h[j];
        if (hj) dot += (int64_t)field_shr32(w_hy[j], FIELD_W_EXTRA) * (int64_t)hj;
    }
    int64_t val = (int64_t)field_shr32(i32_at(o.b_y)[m], FIELD_W_EXTRA) + field_shr64(dot, FIELD_Q);
    if (o.sign != 0) val += (int64_t)o.sign * (int64_t)i32_at(o.nudge)[lane];
    i32_at(o.y)[lane] = field_sat_y(val);
}

/* 3. Passive hidden relaxation under exact Gibbs/MSE Equilibrium Propagation energy:
 *      F(h; beta) = E_free(h) - beta * g0^T (W_hy h + b_y)
 *    Free phase (sign == 0): pure passive bulk cavity (in_h + W_hh * h) — ZERO Hopfield logit latch!
 *    Nudged phase (sign == +/-1): adds bounded Solve boundary force +/- 2^{-beta_sh} W_hy^T * g0. Lanes = batch * dh. */
KERNEL field_h_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.batch * (size_t)o.dh;
    if (lane >= total) return;
    uint32_t b = (uint32_t)(lane / o.dh);
    uint32_t j = (uint32_t)(lane % o.dh);

    const int32_t *h = i32_at(o.h_in) + (size_t)b * o.dh;
    int64_t acc = (int64_t)i32_at(o.in_h)[lane];

    if (o.flags & FIELD_FLAG_LATERAL) {
        const int32_t *w_hh = i32_at(o.w_hh) + (size_t)j * o.dh;
        int64_t dot_l = 0;
        for (uint32_t i = 0u; i < o.dh; i++) {
            int32_t hi = h[i];
            if (hi) dot_l += (int64_t)field_shr32(w_hh[i], FIELD_W_EXTRA) * (int64_t)hi;
        }
        acc += field_shr64(dot_l, FIELD_Q);
    }

    if (o.sign != 0) {
        /* Downward Solve current: +/- 2^{-beta_sh (- fb_sh for MSE)} * sum_m W_hy[m, j] * g0[b, m]. */
        const int32_t *g0 = i32_at(o.nudge) + (size_t)b * o.dy;
        const int32_t *w_hy = i32_at(o.w_hy);
        int64_t dot_fb = 0;
        for (uint32_t m = 0u; m < o.dy; m++) {
            int32_t gm = g0[m];
            if (gm) dot_fb += (int64_t)field_shr32(w_hy[(size_t)m * o.dh + j], FIELD_W_EXTRA) * (int64_t)gm;
        }
        uint32_t sh = FIELD_Q + o.beta_sh + ((o.port == FIELD_PORT_MSE) ? o.fb_sh : 0u);
        acc += (int64_t)o.sign * field_shr64(dot_fb, sh);
    }

    int32_t target_h = field_diode_q12(acc, j);
    int32_t cur = h[j];
    int32_t next = (o.damp_sh == 0u) ? target_h : (cur + field_shr32(target_h - cur, o.damp_sh));
    i32_at(o.h_out)[lane] = field_diode_q12(next, j);
}

/* 4. Exact integer Gibbs / MSE port evaluation, Q16 log-loss, argmax prediction, and boundary force g0 in Q12. Lanes = batch. */
KERNEL field_nudge_k(FieldOps o) {
    size_t lane = thread_index();
    if (lane >= o.batch) return;
    uint32_t b = (uint32_t)lane;

    const int32_t *y0 = i32_at(o.y0) + (size_t)b * o.dy;
    int32_t *nudge = i32_at(o.nudge) + (size_t)b * o.dy;
    int32_t t = i32_at(o.target)[b];

    int32_t ymax = y0[0];
    uint32_t best = 0u;
    for (uint32_t m = 1u; m < o.dy; m++) {
        if (y0[m] > ymax) ymax = y0[m], best = m;
    }
    i32_at(o.pred)[b] = (int32_t)best;

    if (t < 0 || (uint32_t)t >= o.dy) {
        u64_at(o.loss_q16)[b] = 0u;
        for (uint32_t m = 0u; m < o.dy; m++) nudge[m] = 0;
        return;
    }

    uint64_t sum_w = 0u;
    uint32_t w_truth = 1u;
    for (uint32_t m = 0u; m < o.dy; m++) {
        uint32_t wm = field_exp2_q16(y0[m] - ymax);
        sum_w += wm;
        if (m == (uint32_t)t) w_truth = wm;
    }
    uint64_t l_sum = field_log2_q16(sum_w);
    uint64_t l_tr  = field_log2_q16(w_truth);
    u64_at(o.loss_q16)[b] = (l_sum > l_tr) ? (l_sum - l_tr) : 0u;

    if (o.port == FIELD_PORT_GIBBS) {
        for (uint32_t m = 0u; m < o.dy; m++) {
            uint32_t wm = field_exp2_q16(y0[m] - ymax);
            int32_t pm = (int32_t)(((uint64_t)wm * (uint64_t)FIELD_ONE) / sum_w);
            int32_t p_star = (m == (uint32_t)t) ? FIELD_ONE : 0;
            nudge[m] = p_star - pm; /* exact Q12 boundary force g0 in [-4096, +4096], sum_m g0[m] = 0 */
        }
    } else {
        for (uint32_t m = 0u; m < o.dy; m++) {
            int32_t y_star = (m == (uint32_t)t) ? FIELD_ONE : -FIELD_ONE;
            nudge[m] = field_sat_q12((int64_t)y_star - (int64_t)y0[m]);
        }
    }
}

/* 5. Advance multi-octave damped Cayley bulk state s_next = rho * C(theta) * s_prev + (1 - rho) * h0. Lanes = batch * (dh / 2). */
KERNEL field_state_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t n_pairs = o.dh >> 1;
    size_t total = (size_t)o.batch * (size_t)n_pairs;
    if (lane >= total) return;

    uint32_t b = (uint32_t)(lane / n_pairs);
    uint32_t k = (uint32_t)(lane % n_pairs);
    size_t base = (size_t)b * o.dh + (size_t)(k << 1);

    int32_t rho, c, s;
    field_cayley_params(k, n_pairs, &rho, &c, &s);

    const int32_t *sp = i32_at(o.s_prev) + base;
    const int32_t *h0 = i32_at(o.h0) + base;
    int32_t *sn = i32_at(o.s_next) + base;

    int32_t u = sp[0], v = sp[1];
    int32_t u_rot = (int32_t)field_shr64((int64_t)c * u - (int64_t)s * v, FIELD_Q);
    int32_t v_rot = (int32_t)field_shr64((int64_t)s * u + (int64_t)c * v, FIELD_Q);

    int32_t inject = FIELD_ONE - rho;
    sn[0] = field_sat_q12(field_shr64((int64_t)rho * u_rot + (int64_t)inject * h0[0], FIELD_Q));
    sn[1] = field_sat_q12(field_shr64((int64_t)rho * v_rot + (int64_t)inject * h0[1], FIELD_Q));
}

/* 6. Copy buffer src -> dst (used for snapshot h0/hp/hm, y0/yp/ym, s_next->s_prev). Lanes = count. */
KERNEL field_copy_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.batch * (size_t)o.dh; /* dh carries element width per batch row */
    if (lane >= total) return;
    i32_at(o.h_out)[lane] = i32_at(o.h_in)[lane];
}

/* 7. Deterministic batched Q20 deposit into W_xh: sum_{b} (hp[b,j] - hm[b,j]) * x[b,i]. Lanes = dh * dx. */
KERNEL field_dep_xh_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.dh * (size_t)o.dx;
    if (lane >= total) return;
    uint32_t j = (uint32_t)(lane / o.dx);
    uint32_t i = (uint32_t)(lane % o.dx);

    const int32_t *hp = i32_at(o.hp);
    const int32_t *hm = i32_at(o.hm);
    const int32_t *x  = i32_at(o.x);
    const int32_t *t  = i32_at(o.target);

    int64_t acc = 0;
    for (uint32_t b = 0u; b < o.batch; b++) {
        if (t[b] < 0) continue;
        int32_t xi = x[(size_t)b * o.dx + i];
        if (!xi) continue;
        int32_t dh = hp[(size_t)b * o.dh + j] - hm[(size_t)b * o.dh + j];
        if (dh) acc += (int64_t)dh * (int64_t)xi;
    }
    int32_t w = i32_at(o.w_xh)[lane];
    if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
    i32_at(o.w_xh)[lane] = field_sat_w((int64_t)w + field_shr64(acc, o.sh_xh));
}

/* 8. Deterministic batched Q20 deposit into W_sh: sum_{b} (hp[b,j] - hm[b,j]) * s_prev[b,i]. Lanes = dh * dh. */
KERNEL field_dep_sh_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.dh * (size_t)o.dh;
    if (lane >= total) return;
    uint32_t j = (uint32_t)(lane / o.dh);
    uint32_t i = (uint32_t)(lane % o.dh);

    const int32_t *hp = i32_at(o.hp);
    const int32_t *hm = i32_at(o.hm);
    const int32_t *sp = i32_at(o.s_prev);
    const int32_t *t  = i32_at(o.target);

    int64_t acc = 0;
    for (uint32_t b = 0u; b < o.batch; b++) {
        if (t[b] < 0) continue;
        int32_t si = sp[(size_t)b * o.dh + i];
        if (!si) continue;
        int32_t dh = hp[(size_t)b * o.dh + j] - hm[(size_t)b * o.dh + j];
        if (dh) acc += (int64_t)dh * (int64_t)si;
    }
    int32_t w = i32_at(o.w_sh)[lane];
    if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
    i32_at(o.w_sh)[lane] = field_sat_w_cap((int64_t)w + field_shr64(acc, o.sh_sh), o.w_rec_cap);
}

/* 9. Deterministic batched Q20 deposit into symmetric W_hh (zero diagonal): sum_{b} (hp[j]*hp[i] - hm[j]*hm[i]). Lanes = dh * dh. */
KERNEL field_dep_hh_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.dh * (size_t)o.dh;
    if (lane >= total) return;
    uint32_t j = (uint32_t)(lane / o.dh);
    uint32_t i = (uint32_t)(lane % o.dh);
    if (j == i) {
        i32_at(o.w_hh)[lane] = 0;
        return;
    }

    const int32_t *hp = i32_at(o.hp);
    const int32_t *hm = i32_at(o.hm);
    const int32_t *t  = i32_at(o.target);

    int64_t acc = 0;
    for (uint32_t b = 0u; b < o.batch; b++) {
        if (t[b] < 0) continue;
        size_t base = (size_t)b * o.dh;
        acc += (int64_t)hp[base + j] * (int64_t)hp[base + i] - (int64_t)hm[base + j] * (int64_t)hm[base + i];
    }
    int32_t w = i32_at(o.w_hh)[lane];
    if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
    i32_at(o.w_hh)[lane] = field_sat_w_cap((int64_t)w + field_shr64(acc, o.sh_hh), o.w_lat_cap);
}

/* 10. Exact Envelope-Theorem Q20 deposit into W_hy: sum_{b} g0[b,m] * ((hp[b,j] + hm[b,j]) / 2). Lanes = dy * dh. */
KERNEL field_dep_hy_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.dy * (size_t)o.dh;
    if (lane >= total) return;
    uint32_t m = (uint32_t)(lane / o.dh);
    uint32_t j = (uint32_t)(lane % o.dh);

    const int32_t *hp = i32_at(o.hp);
    const int32_t *hm = i32_at(o.hm);
    const int32_t *g0 = i32_at(o.nudge);
    const int32_t *t  = i32_at(o.target);

    int64_t acc = 0;
    for (uint32_t b = 0u; b < o.batch; b++) {
        if (t[b] < 0) continue;
        int32_t gm = g0[(size_t)b * o.dy + m];
        if (!gm) continue;
        size_t bh = (size_t)b * o.dh + j;
        int32_t h_mid = field_shr32(hp[bh] + hm[bh], 1u);
        if (h_mid) acc += (int64_t)gm * (int64_t)h_mid;
    }
    int32_t w = i32_at(o.w_hy)[lane];
    if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
    i32_at(o.w_hy)[lane] = field_sat_w((int64_t)w + field_shr64(acc, o.sh_hy));
}

/* 11. Deterministic batched Q20 deposit into biases b_h and b_y. Lanes = dh + dy. */
KERNEL field_dep_bias_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.dh + (size_t)o.dy;
    if (lane >= total) return;
    const int32_t *t = i32_at(o.target);

    if (lane < o.dh) {
        uint32_t j = (uint32_t)lane;
        const int32_t *hp = i32_at(o.hp);
        const int32_t *hm = i32_at(o.hm);
        int64_t acc = 0;
        for (uint32_t b = 0u; b < o.batch; b++) {
            if (t[b] < 0) continue;
            acc += (int64_t)(hp[(size_t)b * o.dh + j] - hm[(size_t)b * o.dh + j]);
        }
        int32_t w = i32_at(o.b_h)[j];
        i32_at(o.b_h)[j] = field_sat_w((int64_t)w + field_shr64(acc * FIELD_ONE, o.sh_xh));
    } else {
        uint32_t m = (uint32_t)(lane - o.dh);
        const int32_t *g0 = i32_at(o.nudge);
        int64_t acc = 0;
        for (uint32_t b = 0u; b < o.batch; b++) {
            if (t[b] < 0) continue;
            acc += (int64_t)g0[(size_t)b * o.dy + m];
        }
        int32_t w = i32_at(o.b_y)[m];
        i32_at(o.b_y)[m] = field_sat_w((int64_t)w + field_shr64(acc * FIELD_ONE, o.sh_hy + 1u));
    }
}

#ifndef __NVPTX__
CARD_RUN(field_drive_k, FieldOps)
CARD_RUN(field_y_k, FieldOps)
CARD_RUN(field_h_k, FieldOps)
CARD_RUN(field_nudge_k, FieldOps)
CARD_RUN(field_state_k, FieldOps)
CARD_RUN(field_copy_k, FieldOps)
CARD_RUN(field_dep_xh_k, FieldOps)
CARD_RUN(field_dep_sh_k, FieldOps)
CARD_RUN(field_dep_hh_k, FieldOps)
CARD_RUN(field_dep_hy_k, FieldOps)
CARD_RUN(field_dep_bias_k, FieldOps)

const CardLane field_lanes[] = {
    {"field_drive_k",    field_drive_k_lane},
    {"field_y_k",        field_y_k_lane},
    {"field_h_k",        field_h_k_lane},
    {"field_nudge_k",    field_nudge_k_lane},
    {"field_state_k",    field_state_k_lane},
    {"field_copy_k",     field_copy_k_lane},
    {"field_dep_xh_k",   field_dep_xh_k_lane},
    {"field_dep_sh_k",   field_dep_sh_k_lane},
    {"field_dep_hh_k",   field_dep_hh_k_lane},
    {"field_dep_hy_k",   field_dep_hy_k_lane},
    {"field_dep_bias_k", field_dep_bias_k_lane},
    {NULL, NULL},
};
#endif
