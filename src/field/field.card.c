/* field.card.c: 4x4 register-tiled, branchless, coalesced Unified Morphodynamic Holon Field kernels (field.h).
 *
 * Plain C23 compiled identically for host `card_here` AND `--target=nvptx64-nvidia-cuda -march=sm_89`.
 * Every 4x4 output-stationary tile computes 16 register FMAs from 8 coalesced Q12 loads with ZERO barriers, ZERO atomics,
 * and exact deterministic reduction order — guaranteeing bit-for-bit equality across CPU, card_here, ASan/UBSan, and sm_89!
 */
#include "card/kernel.h"
#include "field/field.h"

static inline int32_t *i32_at(size_t a) { return (int32_t *)a; }
static inline uint64_t *u64_at(size_t a) { return (uint64_t *)a; }

/* 1. 4x4 register-tiled hidden drive: in_h = b_h + W_xh * x + W_sh * s_prev, h_out = diode(in_h).
 *    Lanes = ((batch + 3) / 4) * ((dh + 3) / 4). */
KERNEL field_drive_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t tb = (o.batch + 3u) >> 2;
    uint32_t tj = (o.dh + 3u) >> 2;
    size_t total = (size_t)tb * (size_t)tj;
    if (lane >= total) return;

    uint32_t b0 = (uint32_t)(lane / tj) << 2;
    uint32_t j0 = (uint32_t)(lane % tj) << 2;
    const int32_t *x_base = i32_at(o.x);
    const int32_t *wx_base = i32_at(o.w_xh_q12);
    const int32_t *bh = i32_at(o.b_h_q12);
    int32_t *in_h = i32_at(o.in_h);
    int32_t *h_out = i32_at(o.h_out);
    uint32_t dx = o.dx, dh = o.dh;
    bool use_rec = (o.flags & FIELD_FLAG_RECURRENCE) != 0u;

    if (b0 + 3u < o.batch && j0 + 3u < dh) {
        const int32_t *x0 = x_base + (size_t)(b0 + 0u) * dx;
        const int32_t *x1 = x_base + (size_t)(b0 + 1u) * dx;
        const int32_t *x2 = x_base + (size_t)(b0 + 2u) * dx;
        const int32_t *x3 = x_base + (size_t)(b0 + 3u) * dx;
        const int32_t *w0 = wx_base + (size_t)(j0 + 0u) * dx;
        const int32_t *w1 = wx_base + (size_t)(j0 + 1u) * dx;
        const int32_t *w2 = wx_base + (size_t)(j0 + 2u) * dx;
        const int32_t *w3 = wx_base + (size_t)(j0 + 3u) * dx;

        int64_t a00 = 0, a01 = 0, a02 = 0, a03 = 0;
        int64_t a10 = 0, a11 = 0, a12 = 0, a13 = 0;
        int64_t a20 = 0, a21 = 0, a22 = 0, a23 = 0;
        int64_t a30 = 0, a31 = 0, a32 = 0, a33 = 0;
        for (uint32_t i = 0u; i < dx; i++) {
            int64_t vx0 = x0[i], vx1 = x1[i], vx2 = x2[i], vx3 = x3[i];
            int64_t vw0 = w0[i], vw1 = w1[i], vw2 = w2[i], vw3 = w3[i];
            a00 += vx0 * vw0; a01 += vx0 * vw1; a02 += vx0 * vw2; a03 += vx0 * vw3;
            a10 += vx1 * vw0; a11 += vx1 * vw1; a12 += vx1 * vw2; a13 += vx1 * vw3;
            a20 += vx2 * vw0; a21 += vx2 * vw1; a22 += vx2 * vw2; a23 += vx2 * vw3;
            a30 += vx3 * vw0; a31 += vx3 * vw1; a32 += vx3 * vw2; a33 += vx3 * vw3;
        }
        int64_t r00 = 0, r01 = 0, r02 = 0, r03 = 0;
        int64_t r10 = 0, r11 = 0, r12 = 0, r13 = 0;
        int64_t r20 = 0, r21 = 0, r22 = 0, r23 = 0;
        int64_t r30 = 0, r31 = 0, r32 = 0, r33 = 0;
        if (use_rec) {
            const int32_t *sp_base = i32_at(o.s_prev);
            const int32_t *ws_base = i32_at(o.w_sh_q12);
            const int32_t *s0 = sp_base + (size_t)(b0 + 0u) * dh;
            const int32_t *s1 = sp_base + (size_t)(b0 + 1u) * dh;
            const int32_t *s2 = sp_base + (size_t)(b0 + 2u) * dh;
            const int32_t *s3 = sp_base + (size_t)(b0 + 3u) * dh;
            const int32_t *sw0 = ws_base + (size_t)(j0 + 0u) * dh;
            const int32_t *sw1 = ws_base + (size_t)(j0 + 1u) * dh;
            const int32_t *sw2 = ws_base + (size_t)(j0 + 2u) * dh;
            const int32_t *sw3 = ws_base + (size_t)(j0 + 3u) * dh;
            for (uint32_t i = 0u; i < dh; i++) {
                int64_t vs0 = s0[i], vs1 = s1[i], vs2 = s2[i], vs3 = s3[i];
                int64_t vw0 = sw0[i], vw1 = sw1[i], vw2 = sw2[i], vw3 = sw3[i];
                r00 += vs0 * vw0; r01 += vs0 * vw1; r02 += vs0 * vw2; r03 += vs0 * vw3;
                r10 += vs1 * vw0; r11 += vs1 * vw1; r12 += vs1 * vw2; r13 += vs1 * vw3;
                r20 += vs2 * vw0; r21 += vs2 * vw1; r22 += vs2 * vw2; r23 += vs2 * vw3;
                r30 += vs3 * vw0; r31 += vs3 * vw1; r32 += vs3 * vw2; r33 += vs3 * vw3;
            }
        }
        int64_t bias[4] = { bh[j0 + 0u], bh[j0 + 1u], bh[j0 + 2u], bh[j0 + 3u] };
        int64_t A[4][4] = { {a00, a01, a02, a03}, {a10, a11, a12, a13}, {a20, a21, a22, a23}, {a30, a31, a32, a33} };
        int64_t R[4][4] = { {r00, r01, r02, r03}, {r10, r11, r12, r13}, {r20, r21, r22, r23}, {r30, r31, r32, r33} };
        for (uint32_t db = 0u; db < 4u; db++) {
            size_t row = (size_t)(b0 + db) * dh + j0;
            for (uint32_t dj = 0u; dj < 4u; dj++) {
                int64_t acc = bias[dj] + field_shr64(A[db][dj], FIELD_Q);
                if (use_rec) acc += field_shr64(R[db][dj], FIELD_Q);
                int32_t drv = field_sat_y(acc);
                in_h[row + dj] = drv;
                h_out[row + dj] = field_diode_q12(drv, j0 + dj);
            }
        }
        return;
    }

    /* Boundary tile fallback for non-multiple-of-4 batch or dh */
    for (uint32_t db = 0u; db < 4u && b0 + db < o.batch; db++) {
        uint32_t b = b0 + db;
        const int32_t *xb = x_base + (size_t)b * dx;
        const int32_t *sb = i32_at(o.s_prev) + (size_t)b * dh;
        for (uint32_t dj = 0u; dj < 4u && j0 + dj < dh; dj++) {
            uint32_t j = j0 + dj;
            const int32_t *wx = wx_base + (size_t)j * dx;
            int64_t dot_x = 0;
            for (uint32_t i = 0u; i < dx; i++) dot_x += (int64_t)wx[i] * (int64_t)xb[i];
            int64_t acc = (int64_t)bh[j] + field_shr64(dot_x, FIELD_Q);
            if (use_rec) {
                const int32_t *ws = i32_at(o.w_sh_q12) + (size_t)j * dh;
                int64_t dot_s = 0;
                for (uint32_t i = 0u; i < dh; i++) dot_s += (int64_t)ws[i] * (int64_t)sb[i];
                acc += field_shr64(dot_s, FIELD_Q);
            }
            size_t idx = (size_t)b * dh + j;
            int32_t drv = field_sat_y(acc);
            in_h[idx] = drv;
            h_out[idx] = field_diode_q12(drv, j);
        }
    }
}

/* 2. 4x4 register-tiled output readout: y = sat_y(b_y + W_hy * h_in). Lanes = ((batch + 3) / 4) * ((dy + 3) / 4). */
KERNEL field_y_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t tb = (o.batch + 3u) >> 2;
    uint32_t tm = (o.dy + 3u) >> 2;
    size_t total = (size_t)tb * (size_t)tm;
    if (lane >= total) return;

    uint32_t b0 = (uint32_t)(lane / tm) << 2;
    uint32_t m0 = (uint32_t)(lane % tm) << 2;
    const int32_t *h_base = i32_at(o.h_in);
    const int32_t *wy_base = i32_at(o.w_hy_q12);
    const int32_t *by = i32_at(o.b_y_q12);
    int32_t *y_out = i32_at(o.y);
    uint32_t dh = o.dh, dy = o.dy;

    if (b0 + 3u < o.batch && m0 + 3u < dy) {
        const int32_t *h0 = h_base + (size_t)(b0 + 0u) * dh;
        const int32_t *h1 = h_base + (size_t)(b0 + 1u) * dh;
        const int32_t *h2 = h_base + (size_t)(b0 + 2u) * dh;
        const int32_t *h3 = h_base + (size_t)(b0 + 3u) * dh;
        const int32_t *w0 = wy_base + (size_t)(m0 + 0u) * dh;
        const int32_t *w1 = wy_base + (size_t)(m0 + 1u) * dh;
        const int32_t *w2 = wy_base + (size_t)(m0 + 2u) * dh;
        const int32_t *w3 = wy_base + (size_t)(m0 + 3u) * dh;

        int64_t a00 = 0, a01 = 0, a02 = 0, a03 = 0;
        int64_t a10 = 0, a11 = 0, a12 = 0, a13 = 0;
        int64_t a20 = 0, a21 = 0, a22 = 0, a23 = 0;
        int64_t a30 = 0, a31 = 0, a32 = 0, a33 = 0;
        for (uint32_t j = 0u; j < dh; j++) {
            int64_t vh0 = h0[j], vh1 = h1[j], vh2 = h2[j], vh3 = h3[j];
            int64_t vw0 = w0[j], vw1 = w1[j], vw2 = w2[j], vw3 = w3[j];
            a00 += vh0 * vw0; a01 += vh0 * vw1; a02 += vh0 * vw2; a03 += vh0 * vw3;
            a10 += vh1 * vw0; a11 += vh1 * vw1; a12 += vh1 * vw2; a13 += vh1 * vw3;
            a20 += vh2 * vw0; a21 += vh2 * vw1; a22 += vh2 * vw2; a23 += vh2 * vw3;
            a30 += vh3 * vw0; a31 += vh3 * vw1; a32 += vh3 * vw2; a33 += vh3 * vw3;
        }
        int64_t bias[4] = { by[m0 + 0u], by[m0 + 1u], by[m0 + 2u], by[m0 + 3u] };
        int64_t A[4][4] = { {a00, a01, a02, a03}, {a10, a11, a12, a13}, {a20, a21, a22, a23}, {a30, a31, a32, a33} };
        for (uint32_t db = 0u; db < 4u; db++) {
            size_t row = (size_t)(b0 + db) * dy + m0;
            for (uint32_t dm = 0u; dm < 4u; dm++) {
                y_out[row + dm] = field_sat_y(bias[dm] + field_shr64(A[db][dm], FIELD_Q));
            }
        }
        return;
    }

    for (uint32_t db = 0u; db < 4u && b0 + db < o.batch; db++) {
        uint32_t b = b0 + db;
        const int32_t *hb = h_base + (size_t)b * dh;
        for (uint32_t dm = 0u; dm < 4u && m0 + dm < dy; dm++) {
            uint32_t m = m0 + dm;
            const int32_t *wy = wy_base + (size_t)m * dh;
            int64_t dot = 0;
            for (uint32_t j = 0u; j < dh; j++) dot += (int64_t)wy[j] * (int64_t)hb[j];
            y_out[(size_t)b * dy + m] = field_sat_y((int64_t)by[m] + field_shr64(dot, FIELD_Q));
        }
    }
}

/* 3. 4x4 register-tiled passive hidden relaxation (branchless, coalesced W_hy_t_q12!).
 *    Lanes = ((batch + 3) / 4) * ((dh + 3) / 4). */
KERNEL field_h_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t tb = (o.batch + 3u) >> 2;
    uint32_t tj = (o.dh + 3u) >> 2;
    size_t total = (size_t)tb * (size_t)tj;
    if (lane >= total) return;

    uint32_t b0 = (uint32_t)(lane / tj) << 2;
    uint32_t j0 = (uint32_t)(lane % tj) << 2;
    const int32_t *h_base = i32_at(o.h_in);
    const int32_t *ih_base = i32_at(o.in_h);
    int32_t *ho_base = i32_at(o.h_out);
    uint32_t dh = o.dh, dy = o.dy;
    bool use_lat = (o.flags & FIELD_FLAG_LATERAL) != 0u;
    uint32_t fb_tot_sh = FIELD_Q + o.beta_sh + ((o.port == FIELD_PORT_MSE) ? o.fb_sh : 0u);

    if (b0 + 3u < o.batch && j0 + 3u < dh) {
        int64_t l00 = 0, l01 = 0, l02 = 0, l03 = 0;
        int64_t l10 = 0, l11 = 0, l12 = 0, l13 = 0;
        int64_t l20 = 0, l21 = 0, l22 = 0, l23 = 0;
        int64_t l30 = 0, l31 = 0, l32 = 0, l33 = 0;
        if (use_lat) {
            const int32_t *wh_base = i32_at(o.w_hh_q12);
            const int32_t *h0 = h_base + (size_t)(b0 + 0u) * dh;
            const int32_t *h1 = h_base + (size_t)(b0 + 1u) * dh;
            const int32_t *h2 = h_base + (size_t)(b0 + 2u) * dh;
            const int32_t *h3 = h_base + (size_t)(b0 + 3u) * dh;
            const int32_t *w0 = wh_base + (size_t)(j0 + 0u) * dh;
            const int32_t *w1 = wh_base + (size_t)(j0 + 1u) * dh;
            const int32_t *w2 = wh_base + (size_t)(j0 + 2u) * dh;
            const int32_t *w3 = wh_base + (size_t)(j0 + 3u) * dh;
            for (uint32_t i = 0u; i < dh; i++) {
                int64_t vh0 = h0[i], vh1 = h1[i], vh2 = h2[i], vh3 = h3[i];
                int64_t vw0 = w0[i], vw1 = w1[i], vw2 = w2[i], vw3 = w3[i];
                l00 += vh0 * vw0; l01 += vh0 * vw1; l02 += vh0 * vw2; l03 += vh0 * vw3;
                l10 += vh1 * vw0; l11 += vh1 * vw1; l12 += vh1 * vw2; l13 += vh1 * vw3;
                l20 += vh2 * vw0; l21 += vh2 * vw1; l22 += vh2 * vw2; l23 += vh2 * vw3;
                l30 += vh3 * vw0; l31 += vh3 * vw1; l32 += vh3 * vw2; l33 += vh3 * vw3;
            }
        }
        int64_t f00 = 0, f01 = 0, f02 = 0, f03 = 0;
        int64_t f10 = 0, f11 = 0, f12 = 0, f13 = 0;
        int64_t f20 = 0, f21 = 0, f22 = 0, f23 = 0;
        int64_t f30 = 0, f31 = 0, f32 = 0, f33 = 0;
        if (o.sign != 0) {
            const int32_t *g_base = i32_at(o.nudge);
            const int32_t *wt_base = i32_at(o.w_hy_t_q12);
            const int32_t *g0 = g_base + (size_t)(b0 + 0u) * dy;
            const int32_t *g1 = g_base + (size_t)(b0 + 1u) * dy;
            const int32_t *g2 = g_base + (size_t)(b0 + 2u) * dy;
            const int32_t *g3 = g_base + (size_t)(b0 + 3u) * dy;
            const int32_t *wt0 = wt_base + (size_t)(j0 + 0u) * dy;
            const int32_t *wt1 = wt_base + (size_t)(j0 + 1u) * dy;
            const int32_t *wt2 = wt_base + (size_t)(j0 + 2u) * dy;
            const int32_t *wt3 = wt_base + (size_t)(j0 + 3u) * dy;
            for (uint32_t m = 0u; m < dy; m++) {
                int64_t vg0 = g0[m], vg1 = g1[m], vg2 = g2[m], vg3 = g3[m];
                int64_t vw0 = wt0[m], vw1 = wt1[m], vw2 = wt2[m], vw3 = wt3[m];
                f00 += vg0 * vw0; f01 += vg0 * vw1; f02 += vg0 * vw2; f03 += vg0 * vw3;
                f10 += vg1 * vw0; f11 += vg1 * vw1; f12 += vg1 * vw2; f13 += vg1 * vw3;
                f20 += vg2 * vw0; f21 += vg2 * vw1; f22 += vg2 * vw2; f23 += vg2 * vw3;
                f30 += vg3 * vw0; f31 += vg3 * vw1; f32 += vg3 * vw2; f33 += vg3 * vw3;
            }
        }
        int64_t L[4][4] = { {l00, l01, l02, l03}, {l10, l11, l12, l13}, {l20, l21, l22, l23}, {l30, l31, l32, l33} };
        int64_t F[4][4] = { {f00, f01, f02, f03}, {f10, f11, f12, f13}, {f20, f21, f22, f23}, {f30, f31, f32, f33} };
        for (uint32_t db = 0u; db < 4u; db++) {
            size_t row = (size_t)(b0 + db) * dh + j0;
            for (uint32_t dj = 0u; dj < 4u; dj++) {
                int64_t acc = (int64_t)ih_base[row + dj];
                if (use_lat) acc += field_shr64(L[db][dj], FIELD_Q);
                if (o.sign != 0) acc += (int64_t)o.sign * field_shr64(F[db][dj], fb_tot_sh);
                int32_t target_h = field_diode_q12(acc, j0 + dj);
                int32_t cur = h_base[row + dj];
                int32_t nxt = (o.damp_sh == 0u) ? target_h : (cur + field_shr32(target_h - cur, o.damp_sh));
                ho_base[row + dj] = field_diode_q12(nxt, j0 + dj);
            }
        }
        return;
    }

    for (uint32_t db = 0u; db < 4u && b0 + db < o.batch; db++) {
        uint32_t b = b0 + db;
        const int32_t *hb = h_base + (size_t)b * dh;
        const int32_t *gb = i32_at(o.nudge) + (size_t)b * dy;
        for (uint32_t dj = 0u; dj < 4u && j0 + dj < dh; dj++) {
            uint32_t j = j0 + dj;
            size_t idx = (size_t)b * dh + j;
            int64_t acc = (int64_t)ih_base[idx];
            if (use_lat) {
                const int32_t *wl = i32_at(o.w_hh_q12) + (size_t)j * dh;
                int64_t dot_l = 0;
                for (uint32_t i = 0u; i < dh; i++) dot_l += (int64_t)wl[i] * (int64_t)hb[i];
                acc += field_shr64(dot_l, FIELD_Q);
            }
            if (o.sign != 0) {
                const int32_t *wt = i32_at(o.w_hy_t_q12) + (size_t)j * dy;
                int64_t dot_fb = 0;
                for (uint32_t m = 0u; m < dy; m++) dot_fb += (int64_t)wt[m] * (int64_t)gb[m];
                acc += (int64_t)o.sign * field_shr64(dot_fb, fb_tot_sh);
            }
            int32_t target_h = field_diode_q12(acc, j);
            int32_t cur = hb[j];
            int32_t nxt = (o.damp_sh == 0u) ? target_h : (cur + field_shr32(target_h - cur, o.damp_sh));
            ho_base[idx] = field_diode_q12(nxt, j);
        }
    }
}

/* 4. Exact integer Gibbs / MSE port evaluation, Q16 log-loss, argmax prediction, and boundary force g0. Lanes = batch. */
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
            nudge[m] = p_star - pm;
        }
    } else {
        for (uint32_t m = 0u; m < o.dy; m++) {
            int32_t y_star = (m == (uint32_t)t) ? FIELD_ONE : -FIELD_ONE;
            nudge[m] = field_sat_q12((int64_t)y_star - (int64_t)y0[m]);
        }
    }
}

/* 5. Prepare masked contrastive differences dh_diff = (t>=0 ? hp - hm : 0) and h_mid = (t>=0 ? (hp+hm)/2 : 0). Lanes = batch * dh. */
KERNEL field_diff_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.batch * (size_t)o.dh;
    if (lane >= total) return;
    uint32_t b = (uint32_t)(lane / o.dh);
    if (i32_at(o.target)[b] < 0) {
        i32_at(o.dh_diff)[lane] = 0;
        i32_at(o.h_mid)[lane] = 0;
    } else {
        int32_t p = i32_at(o.hp)[lane], m = i32_at(o.hm)[lane];
        i32_at(o.dh_diff)[lane] = p - m;
        i32_at(o.h_mid)[lane]   = field_shr32(p + m, 1u);
    }
}

/* 6. Strictly local Reflected Junction Solve Wave across W_sh^T (Milestone B1, O(1) memory, zero BPTT!):
 *    delta_prev[b, k] = mask_prev[b, k] * (1 - rho_k) * (W_sh^T * dh_diff)[b, k] >> (Q + 1).
 *    4x4 register-tiled over (batch, dh). Lanes = ((batch + 3) / 4) * ((dh + 3) / 4). */
KERNEL field_reflect_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t tb = (o.batch + 3u) >> 2;
    uint32_t tk = (o.dh + 3u) >> 2;
    size_t total = (size_t)tb * (size_t)tk;
    if (lane >= total) return;

    uint32_t b0 = (uint32_t)(lane / tk) << 2;
    uint32_t k0 = (uint32_t)(lane % tk) << 2;
    uint32_t dh = o.dh;
    uint32_t n_pairs = dh >> 1;
    const int32_t *dh_base = i32_at(o.dh_diff);
    const int32_t *wt_base = i32_at(o.w_sh_t_q12);
    const int32_t *mp_base = i32_at(o.mask_prev);
    const int32_t *hp_flag = i32_at(o.has_prev);
    int32_t *dp_out = i32_at(o.delta_prev);

    if (b0 + 3u < o.batch && k0 + 3u < dh) {
        const int32_t *d0 = dh_base + (size_t)(b0 + 0u) * dh;
        const int32_t *d1 = dh_base + (size_t)(b0 + 1u) * dh;
        const int32_t *d2 = dh_base + (size_t)(b0 + 2u) * dh;
        const int32_t *d3 = dh_base + (size_t)(b0 + 3u) * dh;
        const int32_t *w0 = wt_base + (size_t)(k0 + 0u) * dh;
        const int32_t *w1 = wt_base + (size_t)(k0 + 1u) * dh;
        const int32_t *w2 = wt_base + (size_t)(k0 + 2u) * dh;
        const int32_t *w3 = wt_base + (size_t)(k0 + 3u) * dh;

        int64_t a00 = 0, a01 = 0, a02 = 0, a03 = 0;
        int64_t a10 = 0, a11 = 0, a12 = 0, a13 = 0;
        int64_t a20 = 0, a21 = 0, a22 = 0, a23 = 0;
        int64_t a30 = 0, a31 = 0, a32 = 0, a33 = 0;
        for (uint32_t j = 0u; j < dh; j++) {
            int64_t vd0 = d0[j], vd1 = d1[j], vd2 = d2[j], vd3 = d3[j];
            int64_t vw0 = w0[j], vw1 = w1[j], vw2 = w2[j], vw3 = w3[j];
            a00 += vd0 * vw0; a01 += vd0 * vw1; a02 += vd0 * vw2; a03 += vd0 * vw3;
            a10 += vd1 * vw0; a11 += vd1 * vw1; a12 += vd1 * vw2; a13 += vd1 * vw3;
            a20 += vd2 * vw0; a21 += vd2 * vw1; a22 += vd2 * vw2; a23 += vd2 * vw3;
            a30 += vd3 * vw0; a31 += vd3 * vw1; a32 += vd3 * vw2; a33 += vd3 * vw3;
        }
        int32_t inj[4];
        for (uint32_t dk = 0u; dk < 4u; dk++) {
            int32_t rho, c, s;
            field_cayley_params((k0 + dk) >> 1, n_pairs, &rho, &c, &s);
            inj[dk] = FIELD_ONE - rho;
        }
        int64_t A[4][4] = { {a00, a01, a02, a03}, {a10, a11, a12, a13}, {a20, a21, a22, a23}, {a30, a31, a32, a33} };
        for (uint32_t db = 0u; db < 4u; db++) {
            size_t row = (size_t)(b0 + db) * dh + k0;
            int32_t en = hp_flag[b0 + db];
            for (uint32_t dk = 0u; dk < 4u; dk++) {
                if (!en || !mp_base[row + dk]) {
                    dp_out[row + dk] = 0;
                } else {
                    int64_t v = field_shr64(A[db][dk], FIELD_Q);
                    dp_out[row + dk] = field_sat_q12(field_shr64(v * (int64_t)inj[dk], FIELD_Q));
                }
            }
        }
        return;
    }

    for (uint32_t db = 0u; db < 4u && b0 + db < o.batch; db++) {
        uint32_t b = b0 + db;
        const int32_t *db_row = dh_base + (size_t)b * dh;
        int32_t en = hp_flag[b];
        for (uint32_t dk = 0u; dk < 4u && k0 + dk < dh; dk++) {
            uint32_t k = k0 + dk;
            size_t idx = (size_t)b * dh + k;
            if (!en || !mp_base[idx]) { dp_out[idx] = 0; continue; }
            const int32_t *wt = wt_base + (size_t)k * dh;
            int64_t dot = 0;
            for (uint32_t j = 0u; j < dh; j++) dot += (int64_t)wt[j] * (int64_t)db_row[j];
            int32_t rho, c, s;
            field_cayley_params(k >> 1, n_pairs, &rho, &c, &s);
            int64_t v = field_shr64(dot, FIELD_Q);
            dp_out[idx] = field_sat_q12(field_shr64(v * (int64_t)(FIELD_ONE - rho), FIELD_Q));
        }
    }
}

/* 7. Advance multi-octave damped Cayley bulk state & save previous slice (s_prev2, mask_prev, has_prev). Lanes = batch * (dh/2). */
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

    if (o.flags & FIELD_FLAG_ELIGIBILITY) {
        i32_at(o.s_prev2)[base]      = sp[0];
        i32_at(o.s_prev2)[base + 1u] = sp[1];
        i32_at(o.mask_prev)[base]      = field_diode_active(h0[0], (k << 1));
        i32_at(o.mask_prev)[base + 1u] = field_diode_active(h0[1], (k << 1) + 1u);
        if (k == 0u) i32_at(o.has_prev)[b] = 1;
    }

    int32_t u = sp[0], v = sp[1];
    int32_t u_rot = (int32_t)field_shr64((int64_t)c * u - (int64_t)s * v, FIELD_Q);
    int32_t v_rot = (int32_t)field_shr64((int64_t)s * u + (int64_t)c * v, FIELD_Q);

    int32_t inject = FIELD_ONE - rho;
    sn[0] = field_sat_q12(field_shr64((int64_t)rho * u_rot + (int64_t)inject * h0[0], FIELD_Q));
    sn[1] = field_sat_q12(field_shr64((int64_t)rho * v_rot + (int64_t)inject * h0[1], FIELD_Q));
}

/* 8. Copy buffer src -> dst (dh carries element width per batch row). Lanes = batch * dh. */
KERNEL field_copy_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.batch * (size_t)o.dh;
    if (lane >= total) return;
    i32_at(o.h_out)[lane] = i32_at(o.h_in)[lane];
}

/* 9. 4x4 register-tiled Q20 deposit into W_xh (+ reflected eligibility deposit on x_prev) + Q12 mirror write.
 *    Lanes = ((dh + 3) / 4) * ((dx + 3) / 4). */
KERNEL field_dep_xh_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t tj = (o.dh + 3u) >> 2;
    uint32_t ti = (o.dx + 3u) >> 2;
    size_t total = (size_t)tj * (size_t)ti;
    if (lane >= total) return;

    uint32_t j0 = (uint32_t)(lane / ti) << 2;
    uint32_t i0 = (uint32_t)(lane % ti) << 2;
    uint32_t dh = o.dh, dx = o.dx, B = o.batch;
    const int32_t *dh_base = i32_at(o.dh_diff);
    const int32_t *x_base  = i32_at(o.x);
    int32_t *w_q20 = i32_at(o.w_xh);
    int32_t *w_q12 = i32_at(o.w_xh_q12);
    bool do_elig = (o.use_elig != 0u);

    if (j0 + 3u < dh && i0 + 3u < dx) {
        int64_t a00 = 0, a01 = 0, a02 = 0, a03 = 0;
        int64_t a10 = 0, a11 = 0, a12 = 0, a13 = 0;
        int64_t a20 = 0, a21 = 0, a22 = 0, a23 = 0;
        int64_t a30 = 0, a31 = 0, a32 = 0, a33 = 0;
        for (uint32_t b = 0u; b < B; b++) {
            const int32_t *db = dh_base + (size_t)b * dh + j0;
            const int32_t *xb = x_base  + (size_t)b * dx + i0;
            int64_t d0 = db[0], d1 = db[1], d2 = db[2], d3 = db[3];
            int64_t x0 = xb[0], x1 = xb[1], x2 = xb[2], x3 = xb[3];
            a00 += d0 * x0; a01 += d0 * x1; a02 += d0 * x2; a03 += d0 * x3;
            a10 += d1 * x0; a11 += d1 * x1; a12 += d1 * x2; a13 += d1 * x3;
            a20 += d2 * x0; a21 += d2 * x1; a22 += d2 * x2; a23 += d2 * x3;
            a30 += d3 * x0; a31 += d3 * x1; a32 += d3 * x2; a33 += d3 * x3;
        }
        if (do_elig) {
            const int32_t *dp_base = i32_at(o.delta_prev);
            const int32_t *xp_base = i32_at(o.x_prev);
            for (uint32_t b = 0u; b < B; b++) {
                const int32_t *db = dp_base + (size_t)b * dh + j0;
                const int32_t *xb = xp_base + (size_t)b * dx + i0;
                int64_t d0 = db[0], d1 = db[1], d2 = db[2], d3 = db[3];
                int64_t x0 = xb[0], x1 = xb[1], x2 = xb[2], x3 = xb[3];
                a00 += d0 * x0; a01 += d0 * x1; a02 += d0 * x2; a03 += d0 * x3;
                a10 += d1 * x0; a11 += d1 * x1; a12 += d1 * x2; a13 += d1 * x3;
                a20 += d2 * x0; a21 += d2 * x1; a22 += d2 * x2; a23 += d2 * x3;
                a30 += d3 * x0; a31 += d3 * x1; a32 += d3 * x2; a33 += d3 * x3;
            }
        }
        int64_t A[4][4] = { {a00, a01, a02, a03}, {a10, a11, a12, a13}, {a20, a21, a22, a23}, {a30, a31, a32, a33} };
        for (uint32_t dj = 0u; dj < 4u; dj++) {
            size_t row = (size_t)(j0 + dj) * dx + i0;
            for (uint32_t di = 0u; di < 4u; di++) {
                int32_t w = w_q20[row + di];
                if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
                int32_t nw = field_sat_w((int64_t)w + field_shr64(A[dj][di], o.sh_xh));
                w_q20[row + di] = nw;
                w_q12[row + di] = field_shr32(nw, FIELD_W_EXTRA);
            }
        }
        return;
    }

    for (uint32_t dj = 0u; dj < 4u && j0 + dj < dh; dj++) {
        uint32_t j = j0 + dj;
        for (uint32_t di = 0u; di < 4u && i0 + di < dx; di++) {
            uint32_t i = i0 + di;
            int64_t acc = 0;
            for (uint32_t b = 0u; b < B; b++)
                acc += (int64_t)dh_base[(size_t)b * dh + j] * (int64_t)x_base[(size_t)b * dx + i];
            if (do_elig) {
                const int32_t *dp = i32_at(o.delta_prev);
                const int32_t *xp = i32_at(o.x_prev);
                for (uint32_t b = 0u; b < B; b++)
                    acc += (int64_t)dp[(size_t)b * dh + j] * (int64_t)xp[(size_t)b * dx + i];
            }
            size_t idx = (size_t)j * dx + i;
            int32_t w = w_q20[idx];
            if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
            int32_t nw = field_sat_w((int64_t)w + field_shr64(acc, o.sh_xh));
            w_q20[idx] = nw;
            w_q12[idx] = field_shr32(nw, FIELD_W_EXTRA);
        }
    }
}

/* 10. 4x4 register-tiled Q20 deposit into W_sh (+ reflected eligibility deposit on s_prev2) + Q12 mirror & transpose.
 *     Lanes = ((dh + 3) / 4) * ((dh + 3) / 4). */
KERNEL field_dep_sh_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t tj = (o.dh + 3u) >> 2;
    size_t total = (size_t)tj * (size_t)tj;
    if (lane >= total) return;

    uint32_t j0 = (uint32_t)(lane / tj) << 2;
    uint32_t i0 = (uint32_t)(lane % tj) << 2;
    uint32_t dh = o.dh, B = o.batch;
    const int32_t *dh_base = i32_at(o.dh_diff);
    const int32_t *sp_base = i32_at(o.s_prev);
    int32_t *w_q20   = i32_at(o.w_sh);
    int32_t *w_q12   = i32_at(o.w_sh_q12);
    int32_t *wt_q12  = i32_at(o.w_sh_t_q12);
    bool do_elig = (o.use_elig != 0u);

    if (j0 + 3u < dh && i0 + 3u < dh) {
        int64_t a00 = 0, a01 = 0, a02 = 0, a03 = 0;
        int64_t a10 = 0, a11 = 0, a12 = 0, a13 = 0;
        int64_t a20 = 0, a21 = 0, a22 = 0, a23 = 0;
        int64_t a30 = 0, a31 = 0, a32 = 0, a33 = 0;
        for (uint32_t b = 0u; b < B; b++) {
            const int32_t *db = dh_base + (size_t)b * dh + j0;
            const int32_t *sb = sp_base + (size_t)b * dh + i0;
            int64_t d0 = db[0], d1 = db[1], d2 = db[2], d3 = db[3];
            int64_t s0 = sb[0], s1 = sb[1], s2 = sb[2], s3 = sb[3];
            a00 += d0 * s0; a01 += d0 * s1; a02 += d0 * s2; a03 += d0 * s3;
            a10 += d1 * s0; a11 += d1 * s1; a12 += d1 * s2; a13 += d1 * s3;
            a20 += d2 * s0; a21 += d2 * s1; a22 += d2 * s2; a23 += d2 * s3;
            a30 += d3 * s0; a31 += d3 * s1; a32 += d3 * s2; a33 += d3 * s3;
        }
        if (do_elig) {
            const int32_t *dp_base = i32_at(o.delta_prev);
            const int32_t *s2_base = i32_at(o.s_prev2);
            for (uint32_t b = 0u; b < B; b++) {
                const int32_t *db = dp_base + (size_t)b * dh + j0;
                const int32_t *sb = s2_base + (size_t)b * dh + i0;
                int64_t d0 = db[0], d1 = db[1], d2 = db[2], d3 = db[3];
                int64_t s0 = sb[0], s1 = sb[1], s2 = sb[2], s3 = sb[3];
                a00 += d0 * s0; a01 += d0 * s1; a02 += d0 * s2; a03 += d0 * s3;
                a10 += d1 * s0; a11 += d1 * s1; a12 += d1 * s2; a13 += d1 * s3;
                a20 += d2 * s0; a21 += d2 * s1; a22 += d2 * s2; a23 += d2 * s3;
                a30 += d3 * s0; a31 += d3 * s1; a32 += d3 * s2; a33 += d3 * s3;
            }
        }
        int64_t A[4][4] = { {a00, a01, a02, a03}, {a10, a11, a12, a13}, {a20, a21, a22, a23}, {a30, a31, a32, a33} };
        for (uint32_t dj = 0u; dj < 4u; dj++) {
            uint32_t j = j0 + dj;
            for (uint32_t di = 0u; di < 4u; di++) {
                uint32_t i = i0 + di;
                size_t idx = (size_t)j * dh + i;
                int32_t w = w_q20[idx];
                if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
                int32_t nw = field_sat_w_cap((int64_t)w + field_shr64(A[dj][di], o.sh_sh), o.w_rec_cap);
                int32_t q12 = field_shr32(nw, FIELD_W_EXTRA);
                w_q20[idx] = nw;
                w_q12[idx] = q12;
                wt_q12[(size_t)i * dh + j] = q12;
            }
        }
        return;
    }

    for (uint32_t dj = 0u; dj < 4u && j0 + dj < dh; dj++) {
        uint32_t j = j0 + dj;
        for (uint32_t di = 0u; di < 4u && i0 + di < dh; di++) {
            uint32_t i = i0 + di;
            int64_t acc = 0;
            for (uint32_t b = 0u; b < B; b++)
                acc += (int64_t)dh_base[(size_t)b * dh + j] * (int64_t)sp_base[(size_t)b * dh + i];
            if (do_elig) {
                const int32_t *dp = i32_at(o.delta_prev);
                const int32_t *s2 = i32_at(o.s_prev2);
                for (uint32_t b = 0u; b < B; b++)
                    acc += (int64_t)dp[(size_t)b * dh + j] * (int64_t)s2[(size_t)b * dh + i];
            }
            size_t idx = (size_t)j * dh + i;
            int32_t w = w_q20[idx];
            if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
            int32_t nw = field_sat_w_cap((int64_t)w + field_shr64(acc, o.sh_sh), o.w_rec_cap);
            int32_t q12 = field_shr32(nw, FIELD_W_EXTRA);
            w_q20[idx] = nw;
            w_q12[idx] = q12;
            wt_q12[(size_t)i * dh + j] = q12;
        }
    }
}

/* 11. 4x4 register-tiled Q20 deposit into symmetric W_hh (zero diagonal) + Q12 mirror write.
 *     Uses exact identity hp[j]*hp[i] - hm[j]*hm[i] = dh_diff[j]*h_mid[i] + h_mid[j]*dh_diff[i] (or exact hp*hp-hm*hm).
 *     Lanes = ((dh + 3) / 4) * ((dh + 3) / 4). */
KERNEL field_dep_hh_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t tj = (o.dh + 3u) >> 2;
    size_t total = (size_t)tj * (size_t)tj;
    if (lane >= total) return;

    uint32_t j0 = (uint32_t)(lane / tj) << 2;
    uint32_t i0 = (uint32_t)(lane % tj) << 2;
    uint32_t dh = o.dh, B = o.batch;
    const int32_t *hp_base = i32_at(o.hp);
    const int32_t *hm_base = i32_at(o.hm);
    const int32_t *t = i32_at(o.target);
    int32_t *w_q20 = i32_at(o.w_hh);
    int32_t *w_q12 = i32_at(o.w_hh_q12);

    if (j0 + 3u < dh && i0 + 3u < dh) {
        int64_t a00 = 0, a01 = 0, a02 = 0, a03 = 0;
        int64_t a10 = 0, a11 = 0, a12 = 0, a13 = 0;
        int64_t a20 = 0, a21 = 0, a22 = 0, a23 = 0;
        int64_t a30 = 0, a31 = 0, a32 = 0, a33 = 0;
        for (uint32_t b = 0u; b < B; b++) {
            if (t[b] < 0) continue;
            size_t base = (size_t)b * dh;
            const int32_t *pj = hp_base + base + j0, *pi = hp_base + base + i0;
            const int32_t *mj = hm_base + base + j0, *mi = hm_base + base + i0;
            int64_t pj0 = pj[0], pj1 = pj[1], pj2 = pj[2], pj3 = pj[3];
            int64_t pi0 = pi[0], pi1 = pi[1], pi2 = pi[2], pi3 = pi[3];
            int64_t mj0 = mj[0], mj1 = mj[1], mj2 = mj[2], mj3 = mj[3];
            int64_t mi0 = mi[0], mi1 = mi[1], mi2 = mi[2], mi3 = mi[3];
            a00 += pj0 * pi0 - mj0 * mi0; a01 += pj0 * pi1 - mj0 * mi1; a02 += pj0 * pi2 - mj0 * mi2; a03 += pj0 * pi3 - mj0 * mi3;
            a10 += pj1 * pi0 - mj1 * mi0; a11 += pj1 * pi1 - mj1 * mi1; a12 += pj1 * pi2 - mj1 * mi2; a13 += pj1 * pi3 - mj1 * mi3;
            a20 += pj2 * pi0 - mj2 * mi0; a21 += pj2 * pi1 - mj2 * mi1; a22 += pj2 * pi2 - mj2 * mi2; a23 += pj2 * pi3 - mj2 * mi3;
            a30 += pj3 * pi0 - mj3 * mi0; a31 += pj3 * pi1 - mj3 * mi1; a32 += pj3 * pi2 - mj3 * mi2; a33 += pj3 * pi3 - mj3 * mi3;
        }
        int64_t A[4][4] = { {a00, a01, a02, a03}, {a10, a11, a12, a13}, {a20, a21, a22, a23}, {a30, a31, a32, a33} };
        for (uint32_t dj = 0u; dj < 4u; dj++) {
            uint32_t j = j0 + dj;
            size_t row = (size_t)j * dh + i0;
            for (uint32_t di = 0u; di < 4u; di++) {
                uint32_t i = i0 + di;
                if (j == i) { w_q20[row + di] = 0; w_q12[row + di] = 0; continue; }
                int32_t w = w_q20[row + di];
                if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
                int32_t nw = field_sat_w_cap((int64_t)w + field_shr64(A[dj][di], o.sh_hh), o.w_lat_cap);
                w_q20[row + di] = nw;
                w_q12[row + di] = field_shr32(nw, FIELD_W_EXTRA);
            }
        }
        return;
    }

    for (uint32_t dj = 0u; dj < 4u && j0 + dj < dh; dj++) {
        uint32_t j = j0 + dj;
        for (uint32_t di = 0u; di < 4u && i0 + di < dh; di++) {
            uint32_t i = i0 + di;
            size_t idx = (size_t)j * dh + i;
            if (j == i) { w_q20[idx] = 0; w_q12[idx] = 0; continue; }
            int64_t acc = 0;
            for (uint32_t b = 0u; b < B; b++) {
                if (t[b] < 0) continue;
                size_t base = (size_t)b * dh;
                acc += (int64_t)hp_base[base + j] * (int64_t)hp_base[base + i] -
                       (int64_t)hm_base[base + j] * (int64_t)hm_base[base + i];
            }
            int32_t w = w_q20[idx];
            if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
            int32_t nw = field_sat_w_cap((int64_t)w + field_shr64(acc, o.sh_hh), o.w_lat_cap);
            w_q20[idx] = nw;
            w_q12[idx] = field_shr32(nw, FIELD_W_EXTRA);
        }
    }
}

/* 12. 4x4 register-tiled Q20 deposit into W_hy + Q12 mirror & coalesced transpose W_hy_t_q12.
 *     Lanes = ((dy + 3) / 4) * ((dh + 3) / 4). */
KERNEL field_dep_hy_k(FieldOps o) {
    size_t lane = thread_index();
    uint32_t tm = (o.dy + 3u) >> 2;
    uint32_t tj = (o.dh + 3u) >> 2;
    size_t total = (size_t)tm * (size_t)tj;
    if (lane >= total) return;

    uint32_t m0 = (uint32_t)(lane / tj) << 2;
    uint32_t j0 = (uint32_t)(lane % tj) << 2;
    uint32_t dy = o.dy, dh = o.dh, B = o.batch;
    const int32_t *g_base  = i32_at(o.nudge);
    const int32_t *hm_base = i32_at(o.h_mid);
    int32_t *w_q20  = i32_at(o.w_hy);
    int32_t *w_q12  = i32_at(o.w_hy_q12);
    int32_t *wt_q12 = i32_at(o.w_hy_t_q12);

    if (m0 + 3u < dy && j0 + 3u < dh) {
        int64_t a00 = 0, a01 = 0, a02 = 0, a03 = 0;
        int64_t a10 = 0, a11 = 0, a12 = 0, a13 = 0;
        int64_t a20 = 0, a21 = 0, a22 = 0, a23 = 0;
        int64_t a30 = 0, a31 = 0, a32 = 0, a33 = 0;
        for (uint32_t b = 0u; b < B; b++) {
            const int32_t *gb = g_base  + (size_t)b * dy + m0;
            const int32_t *hb = hm_base + (size_t)b * dh + j0;
            int64_t g0 = gb[0], g1 = gb[1], g2 = gb[2], g3 = gb[3];
            int64_t h0 = hb[0], h1 = hb[1], h2 = hb[2], h3 = hb[3];
            a00 += g0 * h0; a01 += g0 * h1; a02 += g0 * h2; a03 += g0 * h3;
            a10 += g1 * h0; a11 += g1 * h1; a12 += g1 * h2; a13 += g1 * h3;
            a20 += g2 * h0; a21 += g2 * h1; a22 += g2 * h2; a23 += g2 * h3;
            a30 += g3 * h0; a31 += g3 * h1; a32 += g3 * h2; a33 += g3 * h3;
        }
        int64_t A[4][4] = { {a00, a01, a02, a03}, {a10, a11, a12, a13}, {a20, a21, a22, a23}, {a30, a31, a32, a33} };
        for (uint32_t dm = 0u; dm < 4u; dm++) {
            uint32_t m = m0 + dm;
            for (uint32_t dj = 0u; dj < 4u; dj++) {
                uint32_t j = j0 + dj;
                size_t idx = (size_t)m * dh + j;
                int32_t w = w_q20[idx];
                if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
                int32_t nw = field_sat_w((int64_t)w + field_shr64(A[dm][dj], o.sh_hy));
                int32_t q12 = field_shr32(nw, FIELD_W_EXTRA);
                w_q20[idx] = nw;
                w_q12[idx] = q12;
                wt_q12[(size_t)j * dy + m] = q12;
            }
        }
        return;
    }

    for (uint32_t dm = 0u; dm < 4u && m0 + dm < dy; dm++) {
        uint32_t m = m0 + dm;
        for (uint32_t dj = 0u; dj < 4u && j0 + dj < dh; dj++) {
            uint32_t j = j0 + dj;
            int64_t acc = 0;
            for (uint32_t b = 0u; b < B; b++)
                acc += (int64_t)g_base[(size_t)b * dy + m] * (int64_t)hm_base[(size_t)b * dh + j];
            size_t idx = (size_t)m * dh + j;
            int32_t w = w_q20[idx];
            if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
            int32_t nw = field_sat_w((int64_t)w + field_shr64(acc, o.sh_hy));
            int32_t q12 = field_shr32(nw, FIELD_W_EXTRA);
            w_q20[idx] = nw;
            w_q12[idx] = q12;
            wt_q12[(size_t)j * dy + m] = q12;
        }
    }
}

/* 13. Deterministic batched Q20 deposit into biases b_h (+ delta_prev) and b_y + Q12 mirror write. Lanes = dh + dy. */
KERNEL field_dep_bias_k(FieldOps o) {
    size_t lane = thread_index();
    size_t total = (size_t)o.dh + (size_t)o.dy;
    if (lane >= total) return;

    if (lane < o.dh) {
        uint32_t j = (uint32_t)lane;
        const int32_t *dh_base = i32_at(o.dh_diff);
        int64_t acc = 0;
        for (uint32_t b = 0u; b < o.batch; b++) acc += (int64_t)dh_base[(size_t)b * o.dh + j];
        if (o.use_elig) {
            const int32_t *dp = i32_at(o.delta_prev);
            for (uint32_t b = 0u; b < o.batch; b++) acc += (int64_t)dp[(size_t)b * o.dh + j];
        }
        int32_t w = i32_at(o.b_h)[j];
        if (o.decay_sh) w -= field_shr32(w, o.decay_sh);
        /* Gentle threshold bias (>> 3 slower than W_xh, capped at +/-0.5 Q12) so diode ports learn AND/carry thresholds without dying. */
        int32_t nw = field_sat_w_cap((int64_t)w + field_shr64(acc * FIELD_ONE, o.sh_xh + 3u), FIELD_W_ONE >> 1);
        i32_at(o.b_h)[j] = nw;
        i32_at(o.b_h_q12)[j] = field_shr32(nw, FIELD_W_EXTRA);
    } else {
        uint32_t m = (uint32_t)(lane - o.dh);
        const int32_t *g0 = i32_at(o.nudge);
        int64_t acc = 0;
        for (uint32_t b = 0u; b < o.batch; b++) acc += (int64_t)g0[(size_t)b * o.dy + m];
        int32_t w = i32_at(o.b_y)[m];
        int32_t nw = field_sat_w((int64_t)w + field_shr64(acc * FIELD_ONE, o.sh_hy + 1u));
        i32_at(o.b_y)[m] = nw;
        i32_at(o.b_y_q12)[m] = field_shr32(nw, FIELD_W_EXTRA);
    }
}

#ifndef __NVPTX__
CARD_RUN(field_drive_k, FieldOps)
CARD_RUN(field_y_k, FieldOps)
CARD_RUN(field_h_k, FieldOps)
CARD_RUN(field_nudge_k, FieldOps)
CARD_RUN(field_diff_k, FieldOps)
CARD_RUN(field_reflect_k, FieldOps)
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
    {"field_diff_k",     field_diff_k_lane},
    {"field_reflect_k",  field_reflect_k_lane},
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
