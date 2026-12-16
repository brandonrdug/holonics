/* field.c: Unified Morphodynamic Holon Field host orchestration, CPU parity path, anatomy, and membranes (field.h). */
#include "field/field.h"

#include <stdlib.h>
#include <string.h>

/* ---- deterministic prime-field symmetry breaking (zero RNG, sign-symmetric) ------------------------------------------------ */

static int32_t det_weight_q20(uint32_t row, uint32_t col, uint32_t salt, uint32_t amp_q12) {
    /* Pure bijective integer Weyl/prime mixing modulo 65521 mapped symmetrically to [-amp_q12, +amp_q12] in Q20. */
    uint64_t z = ((uint64_t)(row + 1u) * 2654435761ull) ^ ((uint64_t)(col + 1u) * 2246822519ull) ^ ((uint64_t)salt * 3266489917ull);
    z ^= z >> 33;
    z *= 0xff51afd7ed558ccdull;
    z ^= z >> 33;
    int32_t r = (int32_t)(z % 65521u) - 32760; /* exact symmetric [-32760, +32760] */
    int64_t v = (int64_t)r * (int64_t)amp_q12;
    int32_t q12 = (int32_t)(v / 32760);
    return q12 * (1 << FIELD_W_EXTRA);
}

static uint32_t auto_fb_shift(uint32_t dy, FieldPort port) {
    if (port == FIELD_PORT_GIBBS) {
        if (dy > 256u) return 4u;
        if (dy > 16u)  return 3u;
        return 2u;
    }
    if (dy > 128u) return 5u;
    if (dy > 32u)  return 4u;
    if (dy > 12u)  return 3u;
    return 2u;
}

static uint32_t floor_log2_u32(uint32_t x) {
    if (x <= 1u) return 0u;
    return 31u - (uint32_t)__builtin_clz(x);
}

static uint64_t isqrt_u64(uint64_t x) {
    if (x == 0u) return 0u;
    uint64_t r = 0u;
    uint64_t bit = 1ull << 62;
    while (bit > x) bit >>= 2;
    while (bit != 0u) {
        if (x >= r + bit) {
            x -= r + bit;
            r = (r >> 1) + bit;
        } else {
            r >>= 1;
        }
        bit >>= 2;
    }
    return r;
}

void field_config_default(FieldConfig *cfg, uint32_t dx, uint32_t dh, uint32_t dy, uint32_t batch) {
    memset(cfg, 0, sizeof *cfg);
    cfg->dx       = dx;
    cfg->dh       = dh;
    cfg->dy       = dy;
    cfg->batch    = batch ? batch : 1u;
    cfg->port     = FIELD_PORT_GIBBS;
    cfg->flags    = FIELD_FLAG_LATERAL;
    cfg->k_free   = 4u;
    cfg->k_nudge  = 4u;
    cfg->fb_sh    = 0u; /* auto */
    cfg->damp_sh  = 1u;
    cfg->beta_sh  = 2u; /* beta = 1/4 in Q12 */
    cfg->sh_w     = 8u;
    cfg->decay_sh = 0u;
    cfg->init_amp = 0u; /* 0 = auto Xavier-matched integer scale 2048/sqrt(fan_in) */
}

void field_init(Field *f, const FieldConfig *cfg) {
    memset(f, 0, sizeof *f);
    f->cfg = *cfg;
    if (f->cfg.batch == 0u) f->cfg.batch = 1u;
    if (f->cfg.k_free == 0u) f->cfg.k_free = 1u;
    if (f->cfg.k_nudge == 0u) f->cfg.k_nudge = 1u;

    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy, B = f->cfg.batch;
    f->fb_sh = f->cfg.fb_sh ? f->cfg.fb_sh : auto_fb_shift(dy, f->cfg.port);

    /* Impedance-matched learning shifts for exact Gibbs/MSE Equilibrium Propagation:
     *   - Mini-batch SNR scales as sqrt(B) -> b_sh = floor(log2(B)/2).
     *   - hp - hm carries factor 2 * 2^{-beta_sh} (= 2^{1 - beta_sh}, plus 2^{-fb_sh} for MSE),
     *     so sh_xh = sh_hy - (beta_sh - 1) (- fb_sh for MSE) exactly matches -dL/dW_xh to -dL/dW_hy! */
    uint32_t b_sh = floor_log2_u32(B) >> 1;
    uint32_t base = f->cfg.sh_w + b_sh;
    uint32_t comp = (f->cfg.beta_sh > 1u) ? (f->cfg.beta_sh - 1u) : 0u;
    if (f->cfg.port == FIELD_PORT_MSE) comp += f->fb_sh;
    f->sh_hy = base;
    f->sh_xh = (base > comp) ? (base - comp) : 1u;
    f->sh_sh = f->sh_xh;
    f->sh_hh = f->sh_xh + 2u;
    f->sh_b  = f->sh_xh;

    /* Strict spectral-radius passivity caps (guarantee ||W_hh||_2 < 1 Banach contraction at any width dh). */
    uint32_t sh_sqrt = (uint32_t)isqrt_u64(dh);
    if (sh_sqrt < 1u) sh_sqrt = 1u;
    f->w_lat_cap = (int32_t)(FIELD_W_ONE / (sh_sqrt * 2u)); /* max |W_hh| ~ 0.5 / sqrt(dh) -> ||W_hh||_2 < 1 */
    f->w_rec_cap = (int32_t)((FIELD_W_ONE * 2u) / sh_sqrt); /* max |W_sh| ~ 2.0 / sqrt(dh) */

    f->w_xh = nought((size_t)dh * dx, sizeof *f->w_xh);
    f->w_sh = nought((size_t)dh * dh, sizeof *f->w_sh);
    f->w_hh = nought((size_t)dh * dh, sizeof *f->w_hh);
    f->w_hy = nought((size_t)dy * dh, sizeof *f->w_hy);
    f->b_h  = nought(dh, sizeof *f->b_h);
    f->b_y  = nought(dy, sizeof *f->b_y);

    /* Pure-integer Xavier passive amplitude: 2048 / sqrt(fan_in) keeps standing wave in linear sweet spot for any width. */
    uint32_t sx = (uint32_t)isqrt_u64(dx); if (sx < 1u) sx = 1u;
    uint32_t sh = (uint32_t)isqrt_u64(dh); if (sh < 1u) sh = 1u;
    uint32_t sy = (uint32_t)isqrt_u64(dh + dy); if (sy < 1u) sy = 1u;
    uint32_t amp_xh = f->cfg.init_amp ? f->cfg.init_amp : (2048u / sx);
    uint32_t amp_hy = f->cfg.init_amp ? f->cfg.init_amp : (2048u / sy);
    uint32_t amp_sh = f->cfg.init_amp ? (f->cfg.init_amp / 2u) : (1024u / sh);
    uint32_t amp_hh = 512u / sh;
    if (amp_xh < 64u) amp_xh = 64u;
    if (amp_hy < 64u) amp_hy = 64u;
    if (amp_sh < 32u) amp_sh = 32u;
    if (amp_hh < 16u) amp_hh = 16u;

    for (uint32_t j = 0u; j < dh; j++) {
        for (uint32_t i = 0u; i < dx; i++)
            f->w_xh[(size_t)j * dx + i] = det_weight_q20(j, i, 1u, amp_xh);
        if (f->cfg.flags & FIELD_FLAG_RECURRENCE) {
            for (uint32_t i = 0u; i < dh; i++)
                f->w_sh[(size_t)j * dh + i] = det_weight_q20(j, i, 2u, amp_sh);
        }
        if (f->cfg.flags & FIELD_FLAG_LATERAL) {
            for (uint32_t k = j + 1u; k < dh; k++) {
                int32_t w = det_weight_q20(j, k, 4u, amp_hh);
                f->w_hh[(size_t)j * dh + k] = w;
                f->w_hh[(size_t)k * dh + j] = w;
            }
        }
    }
    for (uint32_t m = 0u; m < dy; m++) {
        for (uint32_t j = 0u; j < dh; j++)
            f->w_hy[(size_t)m * dh + j] = det_weight_q20(m, j, 3u, amp_hy);
    }

    size_t bh = (size_t)B * dh;
    size_t by = (size_t)B * dy;
    f->s_prev   = nought(bh, sizeof *f->s_prev);
    f->s_next   = nought(bh, sizeof *f->s_next);
    f->in_h     = nought(bh, sizeof *f->in_h);
    f->h_a      = nought(bh, sizeof *f->h_a);
    f->h_b      = nought(bh, sizeof *f->h_b);
    f->h0       = nought(bh, sizeof *f->h0);
    f->hp       = nought(bh, sizeof *f->hp);
    f->hm       = nought(bh, sizeof *f->hm);
    f->y        = nought(by, sizeof *f->y);
    f->y0       = nought(by, sizeof *f->y0);
    f->yp       = nought(by, sizeof *f->yp);
    f->ym       = nought(by, sizeof *f->ym);
    f->nudge    = nought(by, sizeof *f->nudge);
    f->loss_q16 = nought(B, sizeof *f->loss_q16);
    f->pred     = nought(B, sizeof *f->pred);

    f->mode_energy = nought(dh, sizeof *f->mode_energy);
}

static void free_card_buffers(Field *f) {
    if (!f->card) return;
    Card *c = f->card;
    if (f->d_x) card_free(c, f->d_x);
    if (f->d_s_prev) card_free(c, f->d_s_prev);
    if (f->d_s_next) card_free(c, f->d_s_next);
    if (f->d_in_h) card_free(c, f->d_in_h);
    if (f->d_h_a) card_free(c, f->d_h_a);
    if (f->d_h_b) card_free(c, f->d_h_b);
    if (f->d_h0) card_free(c, f->d_h0);
    if (f->d_hp) card_free(c, f->d_hp);
    if (f->d_hm) card_free(c, f->d_hm);
    if (f->d_y) card_free(c, f->d_y);
    if (f->d_y0) card_free(c, f->d_y0);
    if (f->d_yp) card_free(c, f->d_yp);
    if (f->d_ym) card_free(c, f->d_ym);
    if (f->d_nudge) card_free(c, f->d_nudge);
    if (f->d_target) card_free(c, f->d_target);
    if (f->d_loss_q16) card_free(c, f->d_loss_q16);
    if (f->d_pred) card_free(c, f->d_pred);
    if (f->d_w_xh) card_free(c, f->d_w_xh);
    if (f->d_w_sh) card_free(c, f->d_w_sh);
    if (f->d_w_hh) card_free(c, f->d_w_hh);
    if (f->d_w_hy) card_free(c, f->d_w_hy);
    if (f->d_b_h) card_free(c, f->d_b_h);
    if (f->d_b_y) card_free(c, f->d_b_y);
    if (f->h_stage_x) card_unhost(c, f->h_stage_x);
    if (f->h_stage_t) card_unhost(c, f->h_stage_t);
    if (f->h_stage_loss) card_unhost(c, f->h_stage_loss);
    if (f->h_stage_pred) card_unhost(c, f->h_stage_pred);
    if (f->d_chunk_x) card_free(c, f->d_chunk_x);
    if (f->d_chunk_t) card_free(c, f->d_chunk_t);
    if (f->d_chunk_loss) card_free(c, f->d_chunk_loss);
    if (f->d_chunk_pred) card_free(c, f->d_chunk_pred);
    f->card = NULL;
    f->d_chunk_x = f->d_chunk_t = f->d_chunk_loss = f->d_chunk_pred = 0u;
    f->stage_steps = 0u;
}

void field_free(Field *f) {
    free_card_buffers(f);
    free(f->w_xh); free(f->w_sh); free(f->w_hh); free(f->w_hy);
    free(f->b_h);  free(f->b_y);
    free(f->s_prev); free(f->s_next); free(f->in_h);
    free(f->h_a); free(f->h_b); free(f->h0); free(f->hp); free(f->hm);
    free(f->y); free(f->y0); free(f->yp); free(f->ym); free(f->nudge);
    free(f->loss_q16); free(f->pred);
    free(f->mode_energy);
    memset(f, 0, sizeof *f);
}

void field_reset_state(Field *f) {
    size_t bh = (size_t)f->cfg.batch * f->cfg.dh;
    memset(f->s_prev, 0, bh * sizeof *f->s_prev);
    memset(f->s_next, 0, bh * sizeof *f->s_next);
    if (f->card) {
        card_put(f->card, f->d_s_prev, f->s_prev, bh * sizeof *f->s_prev);
        card_put(f->card, f->d_s_next, f->s_next, bh * sizeof *f->s_next);
    }
}

void field_reset_stream(Field *f, uint32_t b) {
    if (b >= f->cfg.batch) return;
    size_t off = (size_t)b * f->cfg.dh;
    memset(f->s_prev + off, 0, f->cfg.dh * sizeof *f->s_prev);
    if (f->card) {
        card_put(f->card, f->d_s_prev + off * sizeof *f->s_prev, f->s_prev + off, f->cfg.dh * sizeof *f->s_prev);
    }
}

void field_reset_anatomy(Field *f) {
    memset(f->mode_energy, 0, f->cfg.dh * sizeof *f->mode_energy);
    f->anat_samples = 0u;
    f->anat_sat_cnt = 0u;
    f->anat_refl_sum = 0u;
    f->anat_dh_sum = 0u;
    f->anat_rec_drive = 0u;
    f->anat_dir_drive = 0u;
}

void field_bind_card(Field *f, Card *c) {
    if (f->card) {
        field_sync_to_host(f);
        free_card_buffers(f);
    }
    if (!c) return;
    f->card = c;
    card_load(c, "field", field_lanes);

    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy, B = f->cfg.batch;
    size_t bx = (size_t)B * dx;
    size_t bh = (size_t)B * dh;
    size_t by = (size_t)B * dy;

    f->d_x        = card_alloc(c, bx * sizeof(int32_t));
    f->d_s_prev   = card_alloc(c, bh * sizeof(int32_t));
    f->d_s_next   = card_alloc(c, bh * sizeof(int32_t));
    f->d_in_h     = card_alloc(c, bh * sizeof(int32_t));
    f->d_h_a      = card_alloc(c, bh * sizeof(int32_t));
    f->d_h_b      = card_alloc(c, bh * sizeof(int32_t));
    f->d_h0       = card_alloc(c, bh * sizeof(int32_t));
    f->d_hp       = card_alloc(c, bh * sizeof(int32_t));
    f->d_hm       = card_alloc(c, bh * sizeof(int32_t));
    f->d_y        = card_alloc(c, by * sizeof(int32_t));
    f->d_y0       = card_alloc(c, by * sizeof(int32_t));
    f->d_yp       = card_alloc(c, by * sizeof(int32_t));
    f->d_ym       = card_alloc(c, by * sizeof(int32_t));
    f->d_nudge    = card_alloc(c, by * sizeof(int32_t));
    f->d_target   = card_alloc(c, (size_t)B * sizeof(int32_t));
    f->d_loss_q16 = card_alloc(c, (size_t)B * sizeof(uint64_t));
    f->d_pred     = card_alloc(c, (size_t)B * sizeof(int32_t));

    f->d_w_xh     = card_alloc(c, (size_t)dh * dx * sizeof(int32_t));
    f->d_w_sh     = card_alloc(c, (size_t)dh * dh * sizeof(int32_t));
    f->d_w_hh     = card_alloc(c, (size_t)dh * dh * sizeof(int32_t));
    f->d_w_hy     = card_alloc(c, (size_t)dy * dh * sizeof(int32_t));
    f->d_b_h      = card_alloc(c, (size_t)dh * sizeof(int32_t));
    f->d_b_y      = card_alloc(c, (size_t)dy * sizeof(int32_t));

    field_sync_to_card(f);
}

void field_sync_to_card(Field *f) {
    if (!f->card) return;
    Card *c = f->card;
    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy, B = f->cfg.batch;
    card_put(c, f->d_w_xh, f->w_xh, (size_t)dh * dx * sizeof(int32_t));
    card_put(c, f->d_w_sh, f->w_sh, (size_t)dh * dh * sizeof(int32_t));
    card_put(c, f->d_w_hh, f->w_hh, (size_t)dh * dh * sizeof(int32_t));
    card_put(c, f->d_w_hy, f->w_hy, (size_t)dy * dh * sizeof(int32_t));
    card_put(c, f->d_b_h,  f->b_h,  (size_t)dh * sizeof(int32_t));
    card_put(c, f->d_b_y,  f->b_y,  (size_t)dy * sizeof(int32_t));
    card_put(c, f->d_s_prev, f->s_prev, (size_t)B * dh * sizeof(int32_t));
    f->card_dirty_weights = false;
}

void field_sync_to_host(Field *f) {
    if (!f->card) return;
    Card *c = f->card;
    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy, B = f->cfg.batch;
    card_get(c, f->w_xh, f->d_w_xh, (size_t)dh * dx * sizeof(int32_t));
    card_get(c, f->w_sh, f->d_w_sh, (size_t)dh * dh * sizeof(int32_t));
    card_get(c, f->w_hh, f->d_w_hh, (size_t)dh * dh * sizeof(int32_t));
    card_get(c, f->w_hy, f->d_w_hy, (size_t)dy * dh * sizeof(int32_t));
    card_get(c, f->b_h,  f->d_b_h,  (size_t)dh * sizeof(int32_t));
    card_get(c, f->b_y,  f->d_b_y,  (size_t)dy * sizeof(int32_t));
    card_get(c, f->s_prev, f->d_s_prev, (size_t)B * dh * sizeof(int32_t));
    card_get(c, f->y0,   f->d_y0,   (size_t)B * dy * sizeof(int32_t));
    card_get(c, f->h0,   f->d_h0,   (size_t)B * dh * sizeof(int32_t));
    f->card_dirty_weights = false;
}

/* ---- exact CPU kernel equivalents (guaranteed bit-for-bit identical to field.card.c) --------------------------------------- */

static void cpu_drive(const Field *f, const int32_t *x, int32_t *in_h, int32_t *h_out, bool record_anat, Field *anat_f) {
    uint32_t B = f->cfg.batch, dx = f->cfg.dx, dh = f->cfg.dh;
    bool use_rec = (f->cfg.flags & FIELD_FLAG_RECURRENCE) != 0u;
    for (uint32_t b = 0u; b < B; b++) {
        const int32_t *xb = x + (size_t)b * dx;
        const int32_t *sb = f->s_prev + (size_t)b * dh;
        int32_t *ih = in_h + (size_t)b * dh;
        int32_t *ho = h_out + (size_t)b * dh;
        for (uint32_t j = 0u; j < dh; j++) {
            const int32_t *wx = f->w_xh + (size_t)j * dx;
            int64_t dot_x = 0;
            for (uint32_t i = 0u; i < dx; i++) {
                int32_t xi = xb[i];
                if (xi) dot_x += (int64_t)field_shr32(wx[i], FIELD_W_EXTRA) * (int64_t)xi;
            }
            int64_t dir = field_shr64(dot_x, FIELD_Q);
            int64_t rec = 0;
            if (use_rec) {
                const int32_t *ws = f->w_sh + (size_t)j * dh;
                int64_t dot_s = 0;
                for (uint32_t i = 0u; i < dh; i++) {
                    int32_t si = sb[i];
                    if (si) dot_s += (int64_t)field_shr32(ws[i], FIELD_W_EXTRA) * (int64_t)si;
                }
                rec = field_shr64(dot_s, FIELD_Q);
            }
            if (record_anat && anat_f) {
                anat_f->anat_dir_drive += (uint64_t)(dir < 0 ? -dir : dir);
                anat_f->anat_rec_drive += (uint64_t)(rec < 0 ? -rec : rec);
            }
            int32_t drive = field_sat_y((int64_t)field_shr32(f->b_h[j], FIELD_W_EXTRA) + dir + rec);
            ih[j] = drive;
            ho[j] = field_diode_q12(drive, j);
        }
    }
}

static void cpu_y(const Field *f, const int32_t *h_in, const int32_t *nudge, int32_t sign, int32_t *y_out) {
    uint32_t B = f->cfg.batch, dh = f->cfg.dh, dy = f->cfg.dy;
    for (uint32_t b = 0u; b < B; b++) {
        const int32_t *hb = h_in + (size_t)b * dh;
        int32_t *yo = y_out + (size_t)b * dy;
        const int32_t *nb = nudge + (size_t)b * dy;
        for (uint32_t m = 0u; m < dy; m++) {
            const int32_t *wy = f->w_hy + (size_t)m * dh;
            int64_t dot = 0;
            for (uint32_t j = 0u; j < dh; j++) {
                int32_t hj = hb[j];
                if (hj) dot += (int64_t)field_shr32(wy[j], FIELD_W_EXTRA) * (int64_t)hj;
            }
            int64_t val = (int64_t)field_shr32(f->b_y[m], FIELD_W_EXTRA) + field_shr64(dot, FIELD_Q);
            if (sign != 0) val += (int64_t)sign * (int64_t)nb[m];
            yo[m] = field_sat_y(val);
        }
    }
}

static void cpu_h(const Field *f, const int32_t *in_h, const int32_t *h_in, const int32_t *g0, int32_t sign, int32_t *h_out) {
    uint32_t B = f->cfg.batch, dh = f->cfg.dh, dy = f->cfg.dy;
    bool use_lat = (f->cfg.flags & FIELD_FLAG_LATERAL) != 0u;
    uint32_t damp_sh = f->cfg.damp_sh;
    uint32_t fb_sh = f->fb_sh;
    uint32_t sh = FIELD_Q + f->cfg.beta_sh + ((f->cfg.port == FIELD_PORT_MSE) ? fb_sh : 0u);
    for (uint32_t b = 0u; b < B; b++) {
        const int32_t *hb = h_in + (size_t)b * dh;
        const int32_t *ih = in_h + (size_t)b * dh;
        const int32_t *gb = g0 + (size_t)b * dy;
        int32_t *ho = h_out + (size_t)b * dh;
        for (uint32_t j = 0u; j < dh; j++) {
            int64_t acc = (int64_t)ih[j];
            if (use_lat) {
                const int32_t *wl = f->w_hh + (size_t)j * dh;
                int64_t dot_l = 0;
                for (uint32_t i = 0u; i < dh; i++) {
                    int32_t hi = hb[i];
                    if (hi) dot_l += (int64_t)field_shr32(wl[i], FIELD_W_EXTRA) * (int64_t)hi;
                }
                acc += field_shr64(dot_l, FIELD_Q);
            }
            if (sign != 0) {
                int64_t dot_fb = 0;
                for (uint32_t m = 0u; m < dy; m++) {
                    int32_t gm = gb[m];
                    if (gm) dot_fb += (int64_t)field_shr32(f->w_hy[(size_t)m * dh + j], FIELD_W_EXTRA) * (int64_t)gm;
                }
                acc += (int64_t)sign * field_shr64(dot_fb, sh);
            }
            int32_t target_h = field_diode_q12(acc, j);
            int32_t cur = hb[j];
            int32_t next = (damp_sh == 0u) ? target_h : (cur + field_shr32(target_h - cur, damp_sh));
            ho[j] = field_diode_q12(next, j);
        }
    }
}

static FieldStepStats cpu_nudge(Field *f, const int32_t *targets, bool record_anat) {
    uint32_t B = f->cfg.batch, dy = f->cfg.dy;
    FieldStepStats st = {0, 0, 0};
    for (uint32_t b = 0u; b < B; b++) {
        const int32_t *y0 = f->y0 + (size_t)b * dy;
        int32_t *nudge = f->nudge + (size_t)b * dy;
        int32_t t = targets ? targets[b] : -1;

        int32_t ymax = y0[0];
        uint32_t best = 0u;
        for (uint32_t m = 1u; m < dy; m++) {
            if (y0[m] > ymax) ymax = y0[m], best = m;
        }
        f->pred[b] = (int32_t)best;

        if (t < 0 || (uint32_t)t >= dy) {
            f->loss_q16[b] = 0u;
            memset(nudge, 0, dy * sizeof *nudge);
            continue;
        }
        st.valid++;
        if (best == (uint32_t)t) st.hits++;

        uint64_t sum_w = 0u;
        uint32_t w_truth = 1u;
        for (uint32_t m = 0u; m < dy; m++) {
            uint32_t wm = field_exp2_q16(y0[m] - ymax);
            sum_w += wm;
            if (m == (uint32_t)t) w_truth = wm;
        }
        uint64_t l_sum = field_log2_q16(sum_w);
        uint64_t l_tr  = field_log2_q16(w_truth);
        uint64_t loss = (l_sum > l_tr) ? (l_sum - l_tr) : 0u;
        f->loss_q16[b] = loss;
        st.total_loss_q16 += loss;

        uint64_t l1_err = 0u;
        if (f->cfg.port == FIELD_PORT_GIBBS) {
            for (uint32_t m = 0u; m < dy; m++) {
                uint32_t wm = field_exp2_q16(y0[m] - ymax);
                int32_t pm = (int32_t)(((uint64_t)wm * (uint64_t)FIELD_ONE) / sum_w);
                int32_t p_star = (m == (uint32_t)t) ? FIELD_ONE : 0;
                int32_t diff = p_star - pm;
                nudge[m] = diff;
                l1_err += (uint64_t)(diff < 0 ? -diff : diff);
            }
        } else {
            for (uint32_t m = 0u; m < dy; m++) {
                int32_t y_star = (m == (uint32_t)t) ? FIELD_ONE : -FIELD_ONE;
                nudge[m] = field_sat_q12((int64_t)y_star - (int64_t)y0[m]);
                uint32_t wm = field_exp2_q16(y0[m] - ymax);
                int32_t pm = (int32_t)(((uint64_t)wm * (uint64_t)FIELD_ONE) / sum_w);
                int32_t p_star = (m == (uint32_t)t) ? FIELD_ONE : 0;
                int32_t pdiff = p_star - pm;
                l1_err += (uint64_t)(pdiff < 0 ? -pdiff : pdiff);
            }
        }
        if (record_anat) f->anat_refl_sum += l1_err;
    }
    return st;
}

static void cpu_advance_state(Field *f) {
    uint32_t B = f->cfg.batch, dh = f->cfg.dh;
    uint32_t n_pairs = dh >> 1;
    for (uint32_t b = 0u; b < B; b++) {
        for (uint32_t k = 0u; k < n_pairs; k++) {
            size_t base = (size_t)b * dh + (size_t)(k << 1);
            int32_t rho, c, s;
            field_cayley_params(k, n_pairs, &rho, &c, &s);
            int32_t u = f->s_prev[base], v = f->s_prev[base + 1u];
            int32_t u_rot = (int32_t)field_shr64((int64_t)c * u - (int64_t)s * v, FIELD_Q);
            int32_t v_rot = (int32_t)field_shr64((int64_t)s * u + (int64_t)c * v, FIELD_Q);
            int32_t inject = FIELD_ONE - rho;
            f->s_next[base]      = field_sat_q12(field_shr64((int64_t)rho * u_rot + (int64_t)inject * f->h0[base], FIELD_Q));
            f->s_next[base + 1u] = field_sat_q12(field_shr64((int64_t)rho * v_rot + (int64_t)inject * f->h0[base + 1u], FIELD_Q));
        }
    }
    memcpy(f->s_prev, f->s_next, (size_t)B * dh * sizeof *f->s_prev);
}

static void cpu_deposit(Field *f, const int32_t *x, const int32_t *targets) {
    uint32_t B = f->cfg.batch, dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy;
    uint32_t decay_sh = f->cfg.decay_sh;
    bool use_rec = (f->cfg.flags & FIELD_FLAG_RECURRENCE) != 0u;
    bool use_lat = (f->cfg.flags & FIELD_FLAG_LATERAL) != 0u;

    /* W_xh */
    for (uint32_t j = 0u; j < dh; j++) {
        for (uint32_t i = 0u; i < dx; i++) {
            int64_t acc = 0;
            for (uint32_t b = 0u; b < B; b++) {
                if (targets[b] < 0) continue;
                int32_t xi = x[(size_t)b * dx + i];
                if (!xi) continue;
                int32_t d = f->hp[(size_t)b * dh + j] - f->hm[(size_t)b * dh + j];
                if (d) acc += (int64_t)d * (int64_t)xi;
            }
            size_t idx = (size_t)j * dx + i;
            int32_t w = f->w_xh[idx];
            if (decay_sh) w -= field_shr32(w, decay_sh);
            f->w_xh[idx] = field_sat_w((int64_t)w + field_shr64(acc, f->sh_xh));
        }
    }
    /* W_sh */
    if (use_rec) {
        for (uint32_t j = 0u; j < dh; j++) {
            for (uint32_t i = 0u; i < dh; i++) {
                int64_t acc = 0;
                for (uint32_t b = 0u; b < B; b++) {
                    if (targets[b] < 0) continue;
                    int32_t si = f->s_prev[(size_t)b * dh + i];
                    if (!si) continue;
                    int32_t d = f->hp[(size_t)b * dh + j] - f->hm[(size_t)b * dh + j];
                    if (d) acc += (int64_t)d * (int64_t)si;
                }
                size_t idx = (size_t)j * dh + i;
                int32_t w = f->w_sh[idx];
                if (decay_sh) w -= field_shr32(w, decay_sh);
                f->w_sh[idx] = field_sat_w_cap((int64_t)w + field_shr64(acc, f->sh_sh), f->w_rec_cap);
            }
        }
    }
    /* W_hh */
    if (use_lat) {
        for (uint32_t j = 0u; j < dh; j++) {
            for (uint32_t i = 0u; i < dh; i++) {
                size_t idx = (size_t)j * dh + i;
                if (j == i) { f->w_hh[idx] = 0; continue; }
                int64_t acc = 0;
                for (uint32_t b = 0u; b < B; b++) {
                    if (targets[b] < 0) continue;
                    size_t base = (size_t)b * dh;
                    acc += (int64_t)f->hp[base + j] * (int64_t)f->hp[base + i] -
                           (int64_t)f->hm[base + j] * (int64_t)f->hm[base + i];
                }
                int32_t w = f->w_hh[idx];
                if (decay_sh) w -= field_shr32(w, decay_sh);
                f->w_hh[idx] = field_sat_w_cap((int64_t)w + field_shr64(acc, f->sh_hh), f->w_lat_cap);
            }
        }
    }
    /* W_hy: exact Envelope-Theorem deposit g0 * ((hp + hm) / 2) */
    for (uint32_t m = 0u; m < dy; m++) {
        for (uint32_t j = 0u; j < dh; j++) {
            int64_t acc = 0;
            for (uint32_t b = 0u; b < B; b++) {
                if (targets[b] < 0) continue;
                int32_t gm = f->nudge[(size_t)b * dy + m];
                if (!gm) continue;
                size_t bh = (size_t)b * dh + j;
                int32_t h_mid = field_shr32(f->hp[bh] + f->hm[bh], 1u);
                if (h_mid) acc += (int64_t)gm * (int64_t)h_mid;
            }
            size_t idx = (size_t)m * dh + j;
            int32_t w = f->w_hy[idx];
            if (decay_sh) w -= field_shr32(w, decay_sh);
            f->w_hy[idx] = field_sat_w((int64_t)w + field_shr64(acc, f->sh_hy));
        }
    }
    /* b_h, b_y */
    for (uint32_t j = 0u; j < dh; j++) {
        int64_t acc = 0;
        for (uint32_t b = 0u; b < B; b++) {
            if (targets[b] < 0) continue;
            acc += (int64_t)(f->hp[(size_t)b * dh + j] - f->hm[(size_t)b * dh + j]);
        }
        f->b_h[j] = field_sat_w((int64_t)f->b_h[j] + field_shr64(acc * FIELD_ONE, f->sh_xh));
    }
    for (uint32_t m = 0u; m < dy; m++) {
        int64_t acc = 0;
        for (uint32_t b = 0u; b < B; b++) {
            if (targets[b] < 0) continue;
            acc += (int64_t)f->nudge[(size_t)b * dy + m];
        }
        f->b_y[m] = field_sat_w((int64_t)f->b_y[m] + field_shr64(acc * FIELD_ONE, f->sh_hy + 1u));
    }
}

/* ---- card launch helper (enqueues one full free + optional contrastive learning step onto `Card *`) ------------------------ */

static FieldOps base_ops(const Field *f) {
    FieldOps o;
    memset(&o, 0, sizeof o);
    o.batch    = f->cfg.batch;
    o.dx       = f->cfg.dx;
    o.dh       = f->cfg.dh;
    o.dy       = f->cfg.dy;
    o.fb_sh    = f->fb_sh;
    o.damp_sh  = f->cfg.damp_sh;
    o.beta_sh  = f->cfg.beta_sh;
    o.sh_xh    = f->sh_xh;
    o.sh_sh    = f->sh_sh;
    o.sh_hh    = f->sh_hh;
    o.sh_hy    = f->sh_hy;
    o.sh_b     = f->sh_b;
    o.decay_sh  = f->cfg.decay_sh;
    o.w_lat_cap = f->w_lat_cap;
    o.w_rec_cap = f->w_rec_cap;
    o.port      = (uint32_t)f->cfg.port;
    o.flags    = f->cfg.flags;
    o.x        = f->d_x;
    o.s_prev   = f->d_s_prev;
    o.s_next   = f->d_s_next;
    o.in_h     = f->d_in_h;
    o.h0       = f->d_h0;
    o.hp       = f->d_hp;
    o.hm       = f->d_hm;
    o.y        = f->d_y;
    o.y0       = f->d_y0;
    o.yp       = f->d_yp;
    o.ym       = f->d_ym;
    o.nudge    = f->d_nudge;
    o.target   = f->d_target;
    o.loss_q16 = f->d_loss_q16;
    o.pred     = f->d_pred;
    o.w_xh     = f->d_w_xh;
    o.w_sh     = f->d_w_sh;
    o.w_hh     = f->d_w_hh;
    o.w_hy     = f->d_w_hy;
    o.b_h      = f->d_b_h;
    o.b_y      = f->d_b_y;
    return o;
}

static void launch_op(Card *c, const char *name, size_t lanes, FieldOps *o) {
    void *args[1] = { o };
    card_run(c, name, lanes, args);
}

static void card_enqueue_step(Field *f, size_t d_x_step, size_t d_t_step, size_t d_loss_step, size_t d_pred_step,
                              bool learn, bool advance_state) {
    Card *c = f->card;
    uint32_t B = f->cfg.batch, dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy;
    size_t bh = (size_t)B * dh;
    size_t by = (size_t)B * dy;

    FieldOps o = base_ops(f);
    o.x        = d_x_step;
    o.target   = d_t_step;
    o.loss_q16 = d_loss_step;
    o.pred     = d_pred_step;

    /* Free phase: drive -> K_free passive lateral cavity steps (sign=0, ZERO Hopfield latch!) -> single readout y0 */
    o.h_out = f->d_h_a;
    launch_op(c, "field_drive_k", bh, &o);

    size_t cur_h = f->d_h_a, alt_h = f->d_h_b;
    o.sign = 0;
    if (f->cfg.flags & FIELD_FLAG_LATERAL) {
        for (uint32_t k = 0u; k < f->cfg.k_free; k++) {
            o.h_in = cur_h; o.h_out = alt_h;
            launch_op(c, "field_h_k", bh, &o);
            size_t tmp = cur_h; cur_h = alt_h; alt_h = tmp;
        }
    }

    /* Snapshot h0 and evaluate output port y0 once */
    {
        FieldOps cp = o;
        cp.h_in = cur_h; cp.h_out = f->d_h0; cp.dh = dh;
        launch_op(c, "field_copy_k", bh, &cp);
    }
    o.h_in = f->d_h0; o.y = f->d_y0; o.sign = 0;
    launch_op(c, "field_y_k", by, &o);

    /* Compute exact integer Gibbs/MSE boundary force g0, Q16 loss, and prediction */
    launch_op(c, "field_nudge_k", B, &o);

    if (learn) {
        /* +beta phase starting from h0 under bounded downward Solve current +beta * W_hy^T * g0 */
        {
            FieldOps cp = o;
            cp.h_in = f->d_h0; cp.h_out = f->d_h_a; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }
        cur_h = f->d_h_a; alt_h = f->d_h_b;
        o.sign = 1;
        for (uint32_t k = 0u; k < f->cfg.k_nudge; k++) {
            o.h_in = cur_h; o.h_out = alt_h;
            launch_op(c, "field_h_k", bh, &o);
            size_t tmp = cur_h; cur_h = alt_h; alt_h = tmp;
        }
        {
            FieldOps cp = o;
            cp.h_in = cur_h; cp.h_out = f->d_hp; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }

        /* -beta phase starting from h0 under bounded downward Solve current -beta * W_hy^T * g0 */
        {
            FieldOps cp = o;
            cp.h_in = f->d_h0; cp.h_out = f->d_h_a; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }
        cur_h = f->d_h_a; alt_h = f->d_h_b;
        o.sign = -1;
        for (uint32_t k = 0u; k < f->cfg.k_nudge; k++) {
            o.h_in = cur_h; o.h_out = alt_h;
            launch_op(c, "field_h_k", bh, &o);
            size_t tmp = cur_h; cur_h = alt_h; alt_h = tmp;
        }
        {
            FieldOps cp = o;
            cp.h_in = cur_h; cp.h_out = f->d_hm; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }

        /* Deterministic local Q20 Contrastive Port-Scattering deposits */
        launch_op(c, "field_dep_xh_k", (size_t)dh * dx, &o);
        if (f->cfg.flags & FIELD_FLAG_RECURRENCE)
            launch_op(c, "field_dep_sh_k", (size_t)dh * dh, &o);
        if (f->cfg.flags & FIELD_FLAG_LATERAL)
            launch_op(c, "field_dep_hh_k", (size_t)dh * dh, &o);
        launch_op(c, "field_dep_hy_k", (size_t)dy * dh, &o);
        launch_op(c, "field_dep_bias_k", (size_t)dh + (size_t)dy, &o);
        f->card_dirty_weights = true;
    }

    if (advance_state && (f->cfg.flags & FIELD_FLAG_RECURRENCE)) {
        launch_op(c, "field_state_k", (size_t)B * (dh >> 1), &o);
        FieldOps cp = o;
        cp.h_in = f->d_s_next; cp.h_out = f->d_s_prev; cp.dh = dh;
        launch_op(c, "field_copy_k", bh, &cp);
    }
}

/* ---- public single-step and multi-step execution --------------------------------------------------------------------------- */

static void record_cpu_hidden_anat(Field *f, bool has_nudge) {
    uint32_t B = f->cfg.batch, dh = f->cfg.dh;
    for (uint32_t b = 0u; b < B; b++) {
        f->anat_samples++;
        const int32_t *h0 = f->h0 + (size_t)b * dh;
        const int32_t *hp = f->hp + (size_t)b * dh;
        const int32_t *hm = f->hm + (size_t)b * dh;
        for (uint32_t j = 0u; j < dh; j++) {
            int64_t v = h0[j];
            f->mode_energy[j] += (uint64_t)(v * v);
            if (v >= FIELD_ONE || v <= -FIELD_ONE) f->anat_sat_cnt++;
            if (has_nudge) {
                int64_t d = (int64_t)hp[j] - (int64_t)hm[j];
                f->anat_dh_sum += (uint64_t)(d < 0 ? -d : d);
            }
        }
    }
}

static FieldStepStats run_step_cpu(Field *f, const int32_t *x, const int32_t *targets, bool learn, bool advance_state) {
    uint32_t B = f->cfg.batch, dh = f->cfg.dh;
    size_t bh = (size_t)B * dh;

    cpu_drive(f, x, f->in_h, f->h_a, true, f);
    int32_t *cur = f->h_a, *alt = f->h_b;
    if (f->cfg.flags & FIELD_FLAG_LATERAL) {
        for (uint32_t k = 0u; k < f->cfg.k_free; k++) {
            cpu_h(f, f->in_h, cur, f->nudge, 0, alt);
            int32_t *tmp = cur; cur = alt; alt = tmp;
        }
    }
    memcpy(f->h0, cur, bh * sizeof *cur);
    cpu_y(f, f->h0, f->nudge, 0, f->y0);

    FieldStepStats st = cpu_nudge(f, targets, true);

    if (learn && targets) {
        /* +beta */
        memcpy(f->h_a, f->h0, bh * sizeof *f->h0);
        cur = f->h_a; alt = f->h_b;
        for (uint32_t k = 0u; k < f->cfg.k_nudge; k++) {
            cpu_h(f, f->in_h, cur, f->nudge, 1, alt);
            int32_t *tmp = cur; cur = alt; alt = tmp;
        }
        memcpy(f->hp, cur, bh * sizeof *cur);

        /* -beta */
        memcpy(f->h_a, f->h0, bh * sizeof *f->h0);
        cur = f->h_a; alt = f->h_b;
        for (uint32_t k = 0u; k < f->cfg.k_nudge; k++) {
            cpu_h(f, f->in_h, cur, f->nudge, -1, alt);
            int32_t *tmp = cur; cur = alt; alt = tmp;
        }
        memcpy(f->hm, cur, bh * sizeof *cur);

        record_cpu_hidden_anat(f, true);
        cpu_deposit(f, x, targets);
    } else {
        record_cpu_hidden_anat(f, false);
    }

    if (advance_state && (f->cfg.flags & FIELD_FLAG_RECURRENCE)) {
        cpu_advance_state(f);
    }
    return st;
}

static FieldStepStats run_step_card(Field *f, const int32_t *x, const int32_t *targets, bool learn, bool advance_state) {
    Card *c = f->card;
    uint32_t B = f->cfg.batch, dx = f->cfg.dx;
    int32_t *t_buf = NULL;
    if (!targets) {
        t_buf = nought(B, sizeof *t_buf);
        for (uint32_t b = 0u; b < B; b++) t_buf[b] = -1;
    }
    card_put(c, f->d_x, x, (size_t)B * dx * sizeof(int32_t));
    card_put(c, f->d_target, targets ? targets : t_buf, (size_t)B * sizeof(int32_t));

    card_enqueue_step(f, f->d_x, f->d_target, f->d_loss_q16, f->d_pred, learn && targets != NULL, advance_state);
    card_wait(c);

    card_get(c, f->loss_q16, f->d_loss_q16, (size_t)B * sizeof(uint64_t));
    card_get(c, f->pred, f->d_pred, (size_t)B * sizeof(int32_t));
    card_get(c, f->y0, f->d_y0, (size_t)B * f->cfg.dy * sizeof(int32_t));

    FieldStepStats st = {0, 0, 0};
    for (uint32_t b = 0u; b < B; b++) {
        int32_t t = targets ? targets[b] : -1;
        if (t >= 0 && (uint32_t)t < f->cfg.dy) {
            st.valid++;
            st.total_loss_q16 += f->loss_q16[b];
            if (f->pred[b] == t) st.hits++;
        }
    }
    free(t_buf);
    return st;
}

FieldStepStats field_eval_batch(Field *f, const int32_t *x, const int32_t *targets, bool advance_state) {
    if (!f->card) return run_step_cpu(f, x, targets, false, advance_state);
    return run_step_card(f, x, targets, false, advance_state);
}

FieldStepStats field_learn_batch(Field *f, const int32_t *x, const int32_t *targets, bool advance_state) {
    if (!f->card) return run_step_cpu(f, x, targets, true, advance_state);
    return run_step_card(f, x, targets, true, advance_state);
}

static FieldStepStats run_chunk(Field *f, const int32_t *x_seq, const int32_t *t_seq, uint32_t steps,
                                bool learn, bool advance_state) {
    FieldStepStats total = {0, 0, 0};
    if (steps == 0u) return total;
    uint32_t B = f->cfg.batch, dx = f->cfg.dx;
    size_t bx = (size_t)B * dx;

    if (!f->card) {
        for (uint32_t s = 0u; s < steps; s++) {
            FieldStepStats st = run_step_cpu(f, x_seq + (size_t)s * bx, t_seq + (size_t)s * B, learn, advance_state);
            total.total_loss_q16 += st.total_loss_q16;
            total.hits  += st.hits;
            total.valid += st.valid;
        }
        return total;
    }

    /* High-throughput zero-alloc GPU chunk streaming: upload entire T-step chunk once, enqueue all T steps back-to-back, single sync! */
    Card *c = f->card;
    size_t x_bytes = (size_t)steps * bx * sizeof(int32_t);
    size_t t_bytes = (size_t)steps * B * sizeof(int32_t);
    size_t l_bytes = (size_t)steps * B * sizeof(uint64_t);
    size_t p_bytes = (size_t)steps * B * sizeof(int32_t);

    if (steps > f->stage_steps) {
        if (f->h_stage_x) card_unhost(c, f->h_stage_x);
        if (f->h_stage_t) card_unhost(c, f->h_stage_t);
        if (f->h_stage_loss) card_unhost(c, f->h_stage_loss);
        if (f->h_stage_pred) card_unhost(c, f->h_stage_pred);
        if (f->d_chunk_x) card_free(c, f->d_chunk_x);
        if (f->d_chunk_t) card_free(c, f->d_chunk_t);
        if (f->d_chunk_loss) card_free(c, f->d_chunk_loss);
        if (f->d_chunk_pred) card_free(c, f->d_chunk_pred);
        f->h_stage_x    = card_host(c, x_bytes);
        f->h_stage_t    = card_host(c, t_bytes);
        f->h_stage_loss = card_host(c, l_bytes);
        f->h_stage_pred = card_host(c, p_bytes);
        f->d_chunk_x    = card_alloc(c, x_bytes);
        f->d_chunk_t    = card_alloc(c, t_bytes);
        f->d_chunk_loss = card_alloc(c, l_bytes);
        f->d_chunk_pred = card_alloc(c, p_bytes);
        f->stage_steps  = steps;
    }

    memcpy(f->h_stage_x, x_seq, x_bytes);
    memcpy(f->h_stage_t, t_seq, t_bytes);
    card_send(c, f->d_chunk_x, f->h_stage_x, x_bytes);
    card_send(c, f->d_chunk_t, f->h_stage_t, t_bytes);

    for (uint32_t s = 0u; s < steps; s++) {
        size_t dx_off = f->d_chunk_x + (size_t)s * bx * sizeof(int32_t);
        size_t dt_off = f->d_chunk_t + (size_t)s * B * sizeof(int32_t);
        size_t dl_off = f->d_chunk_loss + (size_t)s * B * sizeof(uint64_t);
        size_t dp_off = f->d_chunk_pred + (size_t)s * B * sizeof(int32_t);
        card_enqueue_step(f, dx_off, dt_off, dl_off, dp_off, learn, advance_state);
    }

    card_fetch(c, f->h_stage_loss, f->d_chunk_loss, l_bytes);
    card_fetch(c, f->h_stage_pred, f->d_chunk_pred, p_bytes);
    card_wait(c);

    for (size_t k = 0u; k < (size_t)steps * B; k++) {
        int32_t t = t_seq[k];
        if (t >= 0 && (uint32_t)t < f->cfg.dy) {
            total.valid++;
            total.total_loss_q16 += f->h_stage_loss[k];
            if (f->h_stage_pred[k] == t) total.hits++;
        }
    }
    return total;
}

FieldStepStats field_learn_chunk(Field *f, const int32_t *x_seq, const int32_t *t_seq, uint32_t steps, bool advance_state) {
    return run_chunk(f, x_seq, t_seq, steps, true, advance_state);
}

FieldStepStats field_eval_chunk(Field *f, const int32_t *x_seq, const int32_t *t_seq, uint32_t steps, bool advance_state) {
    return run_chunk(f, x_seq, t_seq, steps, false, advance_state);
}

/* ---- physical dissection / circuit anatomy --------------------------------------------------------------------------------- */

static int cmp_u64_desc(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x < y) ? 1 : (x > y) ? -1 : 0;
}

static uint64_t rms_w_q12(const int32_t *w, size_t n) {
    if (!n) return 0u;
    uint64_t sum = 0u;
    for (size_t i = 0u; i < n; i++) {
        int64_t v = field_shr32(w[i], FIELD_W_EXTRA);
        sum += (uint64_t)(v * v);
    }
    return isqrt_u64(sum / n);
}

void field_dissect(Field *f, FieldAnatomy *out) {
    memset(out, 0, sizeof *out);
    if (f->card && f->card_dirty_weights) field_sync_to_host(f);

    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy;
    out->samples      = f->anat_samples;
    out->w_xh_rms_q12 = rms_w_q12(f->w_xh, (size_t)dh * dx);
    out->w_sh_rms_q12 = rms_w_q12(f->w_sh, (size_t)dh * dh);
    out->w_hh_rms_q12 = rms_w_q12(f->w_hh, (size_t)dh * dh);
    out->w_hy_rms_q12 = rms_w_q12(f->w_hy, (size_t)dy * dh);

    uint64_t *sorted = nought(dh, sizeof *sorted);
    uint64_t tot_e = 0u;
    for (uint32_t j = 0u; j < dh; j++) {
        sorted[j] = f->mode_energy[j];
        tot_e += sorted[j];
    }
    qsort(sorted, dh, sizeof *sorted, cmp_u64_desc);

    if (tot_e > 0u) {
        uint64_t s8 = 0u, s16 = 0u, s32 = 0u;
        uint64_t mean_e = tot_e / dh;
        uint64_t thresh = mean_e / 1000u;
        for (uint32_t j = 0u; j < dh; j++) {
            if (j < 8u) s8 += sorted[j];
            if (j < 16u) s16 += sorted[j];
            if (j < 32u) s32 += sorted[j];
            if (sorted[j] > thresh) out->active_modes++;
        }
        out->top8_permille  = (s8 * 1000u) / tot_e;
        out->top16_permille = (s16 * 1000u) / tot_e;
        out->top32_permille = (s32 * 1000u) / tot_e;
    }
    free(sorted);

    if (f->anat_samples > 0u) {
        uint64_t total_act = f->anat_samples * dh;
        out->sat_permille = (f->anat_sat_cnt * 1000u) / total_act;
        /* l1 error in [0, 2*FIELD_ONE] per sample -> permille = sum * 1000 / (samples * 2 * FIELD_ONE) */
        out->refl_permille = (f->anat_refl_sum * 1000u) / (f->anat_samples * (2u * FIELD_ONE));
        out->dh_mean_q12   = f->anat_dh_sum / total_act;
    }
    uint64_t tot_drv = f->anat_rec_drive + f->anat_dir_drive;
    if (tot_drv > 0u) out->rec_share_permille = (f->anat_rec_drive * 1000u) / tot_drv;
}

/* ---- Gibbs mouth & Two-Wall Born Bridge (T=1 ANS carried remainder, zero RNG) ---------------------------------------------- */

uint64_t field_gibbs_weights(const int32_t *logits, uint32_t dy, uint32_t *w_out) {
    int32_t ymax = logits[0];
    for (uint32_t m = 1u; m < dy; m++)
        if (logits[m] > ymax) ymax = logits[m];
    uint64_t sum = 0u;
    for (uint32_t m = 0u; m < dy; m++) {
        uint32_t w = field_exp2_q16(logits[m] - ymax);
        if (w_out) w_out[m] = w;
        sum += w;
    }
    return sum;
}

/* Exact carried-remainder ANS-style mouth at T=1: divides carried remainder by total Gibbs weight, updates carry to exact residue. */
static uint32_t ans_pick_from_weights(const uint32_t *w, uint32_t dy, uint64_t sum, uint64_t *carry) {
    if (sum == 0u) return 0u;
    /* Deterministic Weyl step in the carried remainder (coprime stride so carry sweeps all residues evenly without RNG). */
    uint64_t x = (*carry * 2862933555777941757ull) + 3037000493ull;
    uint64_t r = x % sum;
    uint64_t acc = 0u;
    uint32_t pick = dy - 1u;
    for (uint32_t m = 0u; m < dy; m++) {
        if (r < acc + w[m]) {
            pick = m;
            /* Preserve exact residue inside chosen symbol's interval (ANS carry law). */
            *carry = ((x / sum) * (uint64_t)w[m] + (r - acc)) ^ ((uint64_t)(m + 1u) * 11400714819323198485ull);
            break;
        }
        acc += w[m];
    }
    return pick;
}

uint32_t field_mouth_pick(const int32_t *logits, uint32_t dy, uint64_t *carry) {
    uint32_t *w = nought(dy, sizeof *w);
    uint64_t sum = field_gibbs_weights(logits, dy, w);
    uint32_t pick = ans_pick_from_weights(w, dy, sum, carry);
    free(w);
    return pick;
}

uint32_t field_bridge_pick(const int32_t *fwd_logits, const int32_t *bwd_logits, uint32_t dy, uint64_t *carry) {
    int32_t *sum_l = nought(dy, sizeof *sum_l);
    for (uint32_t m = 0u; m < dy; m++) {
        /* Log-additive Born Bridge: exp2(fwd + bwd) == psi_ret * psi_adv at T=1. */
        sum_l[m] = field_sat_y((int64_t)fwd_logits[m] + (int64_t)bwd_logits[m]);
    }
    uint32_t pick = field_mouth_pick(sum_l, dy, carry);
    free(sum_l);
    return pick;
}

/* ---- Universal deterministic membrane encoders ----------------------------------------------------------------------------- */

void field_encode_symbol(int32_t *dst, uint32_t dx, uint32_t sym, uint32_t slot_salt, int32_t amp) {
    /* Sparse balanced signed projection: activates k = clamp(dx/16, 4, 12) deterministic receptor ports (+amp / -amp). */
    uint32_t k = dx / 16u;
    if (k < 4u) k = 4u;
    if (k > 12u) k = 12u;
    if (k > dx) k = dx;
    uint64_t h = ((uint64_t)(sym + 1u) * 11400714819323198485ull) ^ ((uint64_t)(slot_salt + 1u) * 2862933555777941757ull);
    for (uint32_t t = 0u; t < k; t++) {
        h ^= h >> 30;
        h *= 0xbf58476d1ce4e5b9ull;
        h ^= h >> 27;
        h *= 0x94d049bb133111ebull;
        h ^= h >> 31;
        uint32_t idx = (uint32_t)(h % dx);
        int32_t sgn = (t & 1u) ? -amp : amp; /* exact zero-sum balanced polarity! */
        dst[idx] = field_sat_q12((int64_t)dst[idx] + sgn);
    }
}

void field_encode_dense(int32_t *dst, uint32_t dx, uint32_t sym, uint32_t slot_salt, int32_t amp) {
    /* Full-rank deterministic +/-amp Walsh/prime-phase vector for lossless bilinear binding (a (x) b). */
    for (uint32_t i = 0u; i < dx; i++) {
        uint64_t h = ((uint64_t)(sym + 1u) * 11400714819323198485ull) ^
                     ((uint64_t)(slot_salt + 1u) * 2862933555777941757ull) ^
                     ((uint64_t)(i + 1u) * 3266489917ull);
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ull; h ^= h >> 27;
        dst[i] = (h & 1u) ? amp : -amp;
    }
}

void field_bilinear_bind(int32_t *dst, const int32_t *a, const int32_t *b, uint32_t len) {
    for (uint32_t i = 0u; i < len; i++) {
        dst[i] = field_sat_q12(field_shr64((int64_t)a[i] * (int64_t)b[i], FIELD_Q));
    }
}

/* Pure-integer rational Cayley Cochlea filterbank for 8kHz raw PCM audio (zero floats, zero FFT). */
void field_cayley_cochlea(const int16_t *pcm, size_t n_samples, int32_t *feat_out, uint32_t n_bands, uint32_t n_bins) {
    /* 16 rational damped resonators spanning 180 Hz .. 3500 Hz at 8 kHz (a = r*cos(w), b = r*sin(w) in Q12, strictly passive). */
    static const int32_t co_a[16] = {3892, 3862, 3816, 3748, 3648, 3506, 3306, 3030, 2660, 2178, 1574, 846, 14, -894, -1816, -2676};
    static const int32_t co_b[16] = {548,  726,  956,  1204, 1476, 1784, 2124, 2496, 2888, 3264, 3592, 3838, 3930, 3828, 3488, 2876};
    if (n_bands > 16u) n_bands = 16u;
    size_t out_n = (size_t)n_bins * n_bands;
    memset(feat_out, 0, out_n * sizeof *feat_out);
    if (n_samples == 0u || n_bins == 0u || n_bands == 0u) return;

    int32_t u[16] = {0}, v[16] = {0};
    uint64_t *band_e = nought(out_n, sizeof *band_e);
    uint64_t *bin_n  = nought(n_bins, sizeof *bin_n);

    for (size_t i = 0u; i < n_samples; i++) {
        int32_t x = (int32_t)pcm[i] / 8; /* normalize 16-bit PCM into Q12 range */
        uint32_t bin = (uint32_t)((i * n_bins) / n_samples);
        if (bin >= n_bins) bin = n_bins - 1u;
        bin_n[bin]++;
        for (uint32_t k = 0u; k < n_bands; k++) {
            int32_t un = (int32_t)field_shr64((int64_t)co_a[k] * u[k] - (int64_t)co_b[k] * v[k], FIELD_Q) + field_shr32(x, 3u);
            int32_t vn = (int32_t)field_shr64((int64_t)co_b[k] * u[k] + (int64_t)co_a[k] * v[k], FIELD_Q);
            u[k] = field_sat_y(un);
            v[k] = field_sat_y(vn);
            uint64_t mag = (uint64_t)(u[k] < 0 ? -u[k] : u[k]) + (uint64_t)(v[k] < 0 ? -v[k] : v[k]);
            band_e[(size_t)bin * n_bands + k] += mag;
        }
    }

    /* Log-compress each bin's mean band amplitude and normalize per utterance (speaker-gain invariant!). */
    uint64_t sum_log = 0u;
    int32_t *tmp = nought(out_n, sizeof *tmp);
    for (uint32_t b = 0u; b < n_bins; b++) {
        uint64_t cnt = bin_n[b] ? bin_n[b] : 1u;
        for (uint32_t k = 0u; k < n_bands; k++) {
            uint64_t avg = band_e[(size_t)b * n_bands + k] / cnt;
            uint64_t lg = field_log2_q16(avg + 1u);
            int32_t q12 = (int32_t)(lg >> 8); /* Q8 bits -> Q12 scale */
            tmp[(size_t)b * n_bands + k] = q12;
            sum_log += (uint64_t)q12;
        }
    }
    int32_t mean = (int32_t)(sum_log / out_n);
    uint64_t mad = 0u;
    for (size_t i = 0u; i < out_n; i++) {
        int32_t d = tmp[i] - mean;
        mad += (uint64_t)(d < 0 ? -d : d);
    }
    int32_t scale = (int32_t)(mad / out_n);
    if (scale < 16) scale = 16;
    for (size_t i = 0u; i < out_n; i++) {
        feat_out[i] = field_sat_q12(((int64_t)(tmp[i] - mean) * (FIELD_ONE / 2)) / scale);
    }

    free(tmp);
    free(band_e);
    free(bin_n);
}
