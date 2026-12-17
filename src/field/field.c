/* field.c: Unified Morphodynamic Holon Field host orchestration, CPU parity path, anatomy, membranes, and FieldStack (field.h). */
#include "field/field.h"

#include <stdlib.h>
#include <string.h>

/* ---- deterministic prime-field symmetry breaking (zero RNG, sign-symmetric) ------------------------------------------------ */

static int32_t det_weight_q20(uint32_t row, uint32_t col, uint32_t salt, uint32_t amp_q12) {
    uint64_t z = ((uint64_t)(row + 1u) * 2654435761ull) ^ ((uint64_t)(col + 1u) * 2246822519ull) ^ ((uint64_t)salt * 3266489917ull);
    z ^= z >> 33;
    z *= 0xff51afd7ed558ccdull;
    z ^= z >> 33;
    int32_t r = (int32_t)(z % 65521u) - 32760;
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
        if (x >= r + bit) { x -= r + bit; r = (r >> 1) + bit; }
        else r >>= 1;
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
    cfg->fb_sh    = 0u;
    cfg->damp_sh  = 1u;
    cfg->beta_sh  = 2u;
    cfg->sh_w     = 8u;
    cfg->decay_sh = 0u;
    cfg->init_amp = 0u;
}

void field_refresh_mirrors(Field *f) {
    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy;
    for (size_t i = 0u; i < (size_t)dh * dx; i++) f->w_xh_q12[i] = field_shr32(f->w_xh[i], FIELD_W_EXTRA);
    for (uint32_t j = 0u; j < dh; j++) {
        f->b_h_q12[j] = field_shr32(f->b_h[j], FIELD_W_EXTRA);
        for (uint32_t i = 0u; i < dh; i++) {
            int32_t q_sh = field_shr32(f->w_sh[(size_t)j * dh + i], FIELD_W_EXTRA);
            f->w_sh_q12[(size_t)j * dh + i]   = q_sh;
            f->w_sh_t_q12[(size_t)i * dh + j] = q_sh;
            f->w_hh_q12[(size_t)j * dh + i]   = field_shr32(f->w_hh[(size_t)j * dh + i], FIELD_W_EXTRA);
        }
    }
    for (uint32_t m = 0u; m < dy; m++) {
        f->b_y_q12[m] = field_shr32(f->b_y[m], FIELD_W_EXTRA);
        for (uint32_t j = 0u; j < dh; j++) {
            int32_t q_hy = field_shr32(f->w_hy[(size_t)m * dh + j], FIELD_W_EXTRA);
            f->w_hy_q12[(size_t)m * dh + j]   = q_hy;
            f->w_hy_t_q12[(size_t)j * dy + m] = q_hy;
        }
    }
}

void field_init(Field *f, const FieldConfig *cfg) {
    memset(f, 0, sizeof *f);
    f->cfg = *cfg;
    if (f->cfg.batch == 0u) f->cfg.batch = 1u;
    if (f->cfg.k_free == 0u) f->cfg.k_free = 1u;
    if (f->cfg.k_nudge == 0u) f->cfg.k_nudge = 1u;

    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy, B = f->cfg.batch;
    f->fb_sh = f->cfg.fb_sh ? f->cfg.fb_sh : auto_fb_shift(dy, f->cfg.port);

    uint32_t b_sh = floor_log2_u32(B) >> 1;
    uint32_t base = f->cfg.sh_w + b_sh;
    uint32_t comp = (f->cfg.beta_sh > 1u) ? (f->cfg.beta_sh - 1u) : 0u;
    if (f->cfg.port == FIELD_PORT_MSE) comp += f->fb_sh;
    f->sh_hy = base;
    f->sh_xh = (base > comp) ? (base - comp) : 1u;
    f->sh_sh = f->sh_xh;
    f->sh_hh = f->sh_xh + 2u;
    f->sh_b  = f->sh_xh;

    uint32_t sh_sqrt = (uint32_t)isqrt_u64(dh);
    if (sh_sqrt < 1u) sh_sqrt = 1u;
    f->w_lat_cap = (int32_t)(FIELD_W_ONE / (sh_sqrt * 2u));
    f->w_rec_cap = (int32_t)((FIELD_W_ONE * 2u) / sh_sqrt);

    f->w_xh       = nought((size_t)dh * dx, sizeof *f->w_xh);
    f->w_sh       = nought((size_t)dh * dh, sizeof *f->w_sh);
    f->w_hh       = nought((size_t)dh * dh, sizeof *f->w_hh);
    f->w_hy       = nought((size_t)dy * dh, sizeof *f->w_hy);
    f->b_h        = nought(dh, sizeof *f->b_h);
    f->b_y        = nought(dy, sizeof *f->b_y);
    f->w_xh_q12   = nought((size_t)dh * dx, sizeof *f->w_xh_q12);
    f->w_sh_q12   = nought((size_t)dh * dh, sizeof *f->w_sh_q12);
    f->w_sh_t_q12 = nought((size_t)dh * dh, sizeof *f->w_sh_t_q12);
    f->w_hh_q12   = nought((size_t)dh * dh, sizeof *f->w_hh_q12);
    f->w_hy_q12   = nought((size_t)dy * dh, sizeof *f->w_hy_q12);
    f->w_hy_t_q12 = nought((size_t)dh * dy, sizeof *f->w_hy_t_q12);
    f->b_h_q12    = nought(dh, sizeof *f->b_h_q12);
    f->b_y_q12    = nought(dy, sizeof *f->b_y_q12);

    uint32_t sx = (uint32_t)isqrt_u64(dx); if (sx < 1u) sx = 1u;
    uint32_t sy = (uint32_t)isqrt_u64(dh + dy); if (sy < 1u) sy = 1u;
    uint32_t amp_xh = f->cfg.init_amp ? f->cfg.init_amp : (2048u / sx);
    uint32_t amp_hy = f->cfg.init_amp ? f->cfg.init_amp : (2048u / sy);
    uint32_t amp_sh = f->cfg.init_amp ? (f->cfg.init_amp / 2u) : (1024u / sh_sqrt);
    uint32_t amp_hh = 512u / sh_sqrt;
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
    field_refresh_mirrors(f);

    size_t bx = (size_t)B * dx;
    size_t bh = (size_t)B * dh;
    size_t by = (size_t)B * dy;
    f->x_prev     = nought(bx, sizeof *f->x_prev);
    f->s_prev     = nought(bh, sizeof *f->s_prev);
    f->s_prev2    = nought(bh, sizeof *f->s_prev2);
    f->s_next     = nought(bh, sizeof *f->s_next);
    f->mask_prev  = nought(bh, sizeof *f->mask_prev);
    f->has_prev   = nought(B,  sizeof *f->has_prev);
    f->in_h       = nought(bh, sizeof *f->in_h);
    f->h_a        = nought(bh, sizeof *f->h_a);
    f->h_b        = nought(bh, sizeof *f->h_b);
    f->h0         = nought(bh, sizeof *f->h0);
    f->hp         = nought(bh, sizeof *f->hp);
    f->hm         = nought(bh, sizeof *f->hm);
    f->dh_diff    = nought(bh, sizeof *f->dh_diff);
    f->h_mid      = nought(bh, sizeof *f->h_mid);
    f->delta_prev = nought(bh, sizeof *f->delta_prev);
    f->y          = nought(by, sizeof *f->y);
    f->y0         = nought(by, sizeof *f->y0);
    f->nudge      = nought(by, sizeof *f->nudge);
    f->loss_q16   = nought(B,  sizeof *f->loss_q16);
    f->pred       = nought(B,  sizeof *f->pred);
    f->mode_energy = nought(dh, sizeof *f->mode_energy);
}

static void free_card_buffers(Field *f) {
    if (!f->card) return;
    Card *c = f->card;
    if (f->d_x) card_free(c, f->d_x);
    if (f->d_x_prev) card_free(c, f->d_x_prev);
    if (f->d_s_prev) card_free(c, f->d_s_prev);
    if (f->d_s_prev2) card_free(c, f->d_s_prev2);
    if (f->d_s_next) card_free(c, f->d_s_next);
    if (f->d_mask_prev) card_free(c, f->d_mask_prev);
    if (f->d_has_prev) card_free(c, f->d_has_prev);
    if (f->d_in_h) card_free(c, f->d_in_h);
    if (f->d_h_a) card_free(c, f->d_h_a);
    if (f->d_h_b) card_free(c, f->d_h_b);
    if (f->d_h0) card_free(c, f->d_h0);
    if (f->d_hp) card_free(c, f->d_hp);
    if (f->d_hm) card_free(c, f->d_hm);
    if (f->d_dh_diff) card_free(c, f->d_dh_diff);
    if (f->d_h_mid) card_free(c, f->d_h_mid);
    if (f->d_delta_prev) card_free(c, f->d_delta_prev);
    if (f->d_y) card_free(c, f->d_y);
    if (f->d_y0) card_free(c, f->d_y0);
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
    if (f->d_w_xh_q12) card_free(c, f->d_w_xh_q12);
    if (f->d_w_sh_q12) card_free(c, f->d_w_sh_q12);
    if (f->d_w_sh_t_q12) card_free(c, f->d_w_sh_t_q12);
    if (f->d_w_hh_q12) card_free(c, f->d_w_hh_q12);
    if (f->d_w_hy_q12) card_free(c, f->d_w_hy_q12);
    if (f->d_w_hy_t_q12) card_free(c, f->d_w_hy_t_q12);
    if (f->d_b_h_q12) card_free(c, f->d_b_h_q12);
    if (f->d_b_y_q12) card_free(c, f->d_b_y_q12);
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
    free(f->w_xh); free(f->w_sh); free(f->w_hh); free(f->w_hy); free(f->b_h); free(f->b_y);
    free(f->w_xh_q12); free(f->w_sh_q12); free(f->w_sh_t_q12); free(f->w_hh_q12);
    free(f->w_hy_q12); free(f->w_hy_t_q12); free(f->b_h_q12); free(f->b_y_q12);
    free(f->x_prev); free(f->s_prev); free(f->s_prev2); free(f->s_next); free(f->mask_prev); free(f->has_prev);
    free(f->in_h); free(f->h_a); free(f->h_b); free(f->h0); free(f->hp); free(f->hm);
    free(f->dh_diff); free(f->h_mid); free(f->delta_prev);
    free(f->y); free(f->y0); free(f->nudge); free(f->loss_q16); free(f->pred);
    free(f->mode_energy);
    memset(f, 0, sizeof *f);
}

void field_reset_state(Field *f) {
    uint32_t B = f->cfg.batch, dx = f->cfg.dx, dh = f->cfg.dh;
    size_t bx = (size_t)B * dx, bh = (size_t)B * dh;
    memset(f->x_prev, 0, bx * sizeof *f->x_prev);
    memset(f->s_prev, 0, bh * sizeof *f->s_prev);
    memset(f->s_prev2, 0, bh * sizeof *f->s_prev2);
    memset(f->s_next, 0, bh * sizeof *f->s_next);
    memset(f->mask_prev, 0, bh * sizeof *f->mask_prev);
    memset(f->has_prev, 0, (size_t)B * sizeof *f->has_prev);
    if (f->card) {
        card_put(f->card, f->d_x_prev,    f->x_prev,    bx * sizeof *f->x_prev);
        card_put(f->card, f->d_s_prev,    f->s_prev,    bh * sizeof *f->s_prev);
        card_put(f->card, f->d_s_prev2,   f->s_prev2,   bh * sizeof *f->s_prev2);
        card_put(f->card, f->d_s_next,    f->s_next,    bh * sizeof *f->s_next);
        card_put(f->card, f->d_mask_prev, f->mask_prev, bh * sizeof *f->mask_prev);
        card_put(f->card, f->d_has_prev,  f->has_prev,  (size_t)B * sizeof *f->has_prev);
    }
}

void field_reset_stream(Field *f, uint32_t b) {
    if (b >= f->cfg.batch) return;
    size_t off_h = (size_t)b * f->cfg.dh;
    size_t off_x = (size_t)b * f->cfg.dx;
    memset(f->x_prev + off_x, 0, f->cfg.dx * sizeof *f->x_prev);
    memset(f->s_prev + off_h, 0, f->cfg.dh * sizeof *f->s_prev);
    memset(f->s_prev2 + off_h, 0, f->cfg.dh * sizeof *f->s_prev2);
    memset(f->mask_prev + off_h, 0, f->cfg.dh * sizeof *f->mask_prev);
    f->has_prev[b] = 0;
    if (f->card) {
        card_put(f->card, f->d_x_prev + off_x * sizeof(int32_t), f->x_prev + off_x, f->cfg.dx * sizeof(int32_t));
        card_put(f->card, f->d_s_prev + off_h * sizeof(int32_t), f->s_prev + off_h, f->cfg.dh * sizeof(int32_t));
        card_put(f->card, f->d_s_prev2 + off_h * sizeof(int32_t), f->s_prev2 + off_h, f->cfg.dh * sizeof(int32_t));
        card_put(f->card, f->d_mask_prev + off_h * sizeof(int32_t), f->mask_prev + off_h, f->cfg.dh * sizeof(int32_t));
        card_put(f->card, f->d_has_prev + (size_t)b * sizeof(int32_t), &f->has_prev[b], sizeof(int32_t));
    }
}

void field_reset_anatomy(Field *f) {
    memset(f->mode_energy, 0, f->cfg.dh * sizeof *f->mode_energy);
    f->anat_samples = f->anat_sat_cnt = f->anat_refl_sum = f->anat_dh_sum = f->anat_rec_drive = f->anat_dir_drive = 0u;
}

void field_bind_card(Field *f, Card *c) {
    if (f->card) { field_sync_to_host(f); free_card_buffers(f); }
    if (!c) return;
    f->card = c;
    card_load(c, "field", field_lanes);

    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy, B = f->cfg.batch;
    size_t bx = (size_t)B * dx, bh = (size_t)B * dh, by = (size_t)B * dy;

    f->d_x          = card_alloc(c, bx * sizeof(int32_t));
    f->d_x_prev     = card_alloc(c, bx * sizeof(int32_t));
    f->d_s_prev     = card_alloc(c, bh * sizeof(int32_t));
    f->d_s_prev2    = card_alloc(c, bh * sizeof(int32_t));
    f->d_s_next     = card_alloc(c, bh * sizeof(int32_t));
    f->d_mask_prev  = card_alloc(c, bh * sizeof(int32_t));
    f->d_has_prev   = card_alloc(c, (size_t)B * sizeof(int32_t));
    f->d_in_h       = card_alloc(c, bh * sizeof(int32_t));
    f->d_h_a        = card_alloc(c, bh * sizeof(int32_t));
    f->d_h_b        = card_alloc(c, bh * sizeof(int32_t));
    f->d_h0         = card_alloc(c, bh * sizeof(int32_t));
    f->d_hp         = card_alloc(c, bh * sizeof(int32_t));
    f->d_hm         = card_alloc(c, bh * sizeof(int32_t));
    f->d_dh_diff    = card_alloc(c, bh * sizeof(int32_t));
    f->d_h_mid      = card_alloc(c, bh * sizeof(int32_t));
    f->d_delta_prev = card_alloc(c, bh * sizeof(int32_t));
    f->d_y          = card_alloc(c, by * sizeof(int32_t));
    f->d_y0         = card_alloc(c, by * sizeof(int32_t));
    f->d_nudge      = card_alloc(c, by * sizeof(int32_t));
    f->d_target     = card_alloc(c, (size_t)B * sizeof(int32_t));
    f->d_loss_q16   = card_alloc(c, (size_t)B * sizeof(uint64_t));
    f->d_pred       = card_alloc(c, (size_t)B * sizeof(int32_t));

    f->d_w_xh       = card_alloc(c, (size_t)dh * dx * sizeof(int32_t));
    f->d_w_sh       = card_alloc(c, (size_t)dh * dh * sizeof(int32_t));
    f->d_w_hh       = card_alloc(c, (size_t)dh * dh * sizeof(int32_t));
    f->d_w_hy       = card_alloc(c, (size_t)dy * dh * sizeof(int32_t));
    f->d_b_h        = card_alloc(c, (size_t)dh * sizeof(int32_t));
    f->d_b_y        = card_alloc(c, (size_t)dy * sizeof(int32_t));

    f->d_w_xh_q12   = card_alloc(c, (size_t)dh * dx * sizeof(int32_t));
    f->d_w_sh_q12   = card_alloc(c, (size_t)dh * dh * sizeof(int32_t));
    f->d_w_sh_t_q12 = card_alloc(c, (size_t)dh * dh * sizeof(int32_t));
    f->d_w_hh_q12   = card_alloc(c, (size_t)dh * dh * sizeof(int32_t));
    f->d_w_hy_q12   = card_alloc(c, (size_t)dy * dh * sizeof(int32_t));
    f->d_w_hy_t_q12 = card_alloc(c, (size_t)dh * dy * sizeof(int32_t));
    f->d_b_h_q12    = card_alloc(c, (size_t)dh * sizeof(int32_t));
    f->d_b_y_q12    = card_alloc(c, (size_t)dy * sizeof(int32_t));

    field_sync_to_card(f);
}

void field_sync_to_card(Field *f) {
    if (!f->card) return;
    field_refresh_mirrors(f);
    Card *c = f->card;
    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy, B = f->cfg.batch;
    size_t bx = (size_t)B * dx, bh = (size_t)B * dh;
    card_put(c, f->d_w_xh,       f->w_xh,       (size_t)dh * dx * sizeof(int32_t));
    card_put(c, f->d_w_sh,       f->w_sh,       (size_t)dh * dh * sizeof(int32_t));
    card_put(c, f->d_w_hh,       f->w_hh,       (size_t)dh * dh * sizeof(int32_t));
    card_put(c, f->d_w_hy,       f->w_hy,       (size_t)dy * dh * sizeof(int32_t));
    card_put(c, f->d_b_h,        f->b_h,        (size_t)dh * sizeof(int32_t));
    card_put(c, f->d_b_y,        f->b_y,        (size_t)dy * sizeof(int32_t));
    card_put(c, f->d_w_xh_q12,   f->w_xh_q12,   (size_t)dh * dx * sizeof(int32_t));
    card_put(c, f->d_w_sh_q12,   f->w_sh_q12,   (size_t)dh * dh * sizeof(int32_t));
    card_put(c, f->d_w_sh_t_q12, f->w_sh_t_q12, (size_t)dh * dh * sizeof(int32_t));
    card_put(c, f->d_w_hh_q12,   f->w_hh_q12,   (size_t)dh * dh * sizeof(int32_t));
    card_put(c, f->d_w_hy_q12,   f->w_hy_q12,   (size_t)dy * dh * sizeof(int32_t));
    card_put(c, f->d_w_hy_t_q12, f->w_hy_t_q12, (size_t)dh * dy * sizeof(int32_t));
    card_put(c, f->d_b_h_q12,    f->b_h_q12,    (size_t)dh * sizeof(int32_t));
    card_put(c, f->d_b_y_q12,    f->b_y_q12,    (size_t)dy * sizeof(int32_t));
    card_put(c, f->d_x_prev,     f->x_prev,     bx * sizeof(int32_t));
    card_put(c, f->d_s_prev,     f->s_prev,     bh * sizeof(int32_t));
    card_put(c, f->d_s_prev2,    f->s_prev2,    bh * sizeof(int32_t));
    card_put(c, f->d_mask_prev,  f->mask_prev,  bh * sizeof(int32_t));
    card_put(c, f->d_has_prev,   f->has_prev,   (size_t)B * sizeof(int32_t));
    f->card_dirty_weights = false;
}

void field_sync_to_host(Field *f) {
    if (!f->card) return;
    Card *c = f->card;
    uint32_t dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy, B = f->cfg.batch;
    size_t bx = (size_t)B * dx, bh = (size_t)B * dh;
    card_get(c, f->w_xh,      f->d_w_xh,      (size_t)dh * dx * sizeof(int32_t));
    card_get(c, f->w_sh,      f->d_w_sh,      (size_t)dh * dh * sizeof(int32_t));
    card_get(c, f->w_hh,      f->d_w_hh,      (size_t)dh * dh * sizeof(int32_t));
    card_get(c, f->w_hy,      f->d_w_hy,      (size_t)dy * dh * sizeof(int32_t));
    card_get(c, f->b_h,       f->d_b_h,       (size_t)dh * sizeof(int32_t));
    card_get(c, f->b_y,       f->d_b_y,       (size_t)dy * sizeof(int32_t));
    card_get(c, f->x_prev,    f->d_x_prev,    bx * sizeof(int32_t));
    card_get(c, f->s_prev,    f->d_s_prev,    bh * sizeof(int32_t));
    card_get(c, f->s_prev2,   f->d_s_prev2,   bh * sizeof(int32_t));
    card_get(c, f->mask_prev, f->d_mask_prev, bh * sizeof(int32_t));
    card_get(c, f->has_prev,  f->d_has_prev,  (size_t)B * sizeof(int32_t));
    card_get(c, f->y0,        f->d_y0,        (size_t)B * dy * sizeof(int32_t));
    card_get(c, f->h0,        f->d_h0,        bh * sizeof(int32_t));
    field_refresh_mirrors(f);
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
            const int32_t *wx = f->w_xh_q12 + (size_t)j * dx;
            int64_t dot_x = 0;
            for (uint32_t i = 0u; i < dx; i++) dot_x += (int64_t)wx[i] * (int64_t)xb[i];
            int64_t dir = field_shr64(dot_x, FIELD_Q);
            int64_t rec = 0;
            if (use_rec) {
                const int32_t *ws = f->w_sh_q12 + (size_t)j * dh;
                int64_t dot_s = 0;
                for (uint32_t i = 0u; i < dh; i++) dot_s += (int64_t)ws[i] * (int64_t)sb[i];
                rec = field_shr64(dot_s, FIELD_Q);
            }
            if (record_anat && anat_f) {
                anat_f->anat_dir_drive += (uint64_t)(dir < 0 ? -dir : dir);
                anat_f->anat_rec_drive += (uint64_t)(rec < 0 ? -rec : rec);
            }
            int32_t drive = field_sat_y((int64_t)f->b_h_q12[j] + dir + rec);
            ih[j] = drive;
            ho[j] = field_diode_q12(drive, j);
        }
    }
}

static void cpu_y(const Field *f, const int32_t *h_in, int32_t *y_out) {
    uint32_t B = f->cfg.batch, dh = f->cfg.dh, dy = f->cfg.dy;
    for (uint32_t b = 0u; b < B; b++) {
        const int32_t *hb = h_in + (size_t)b * dh;
        int32_t *yo = y_out + (size_t)b * dy;
        for (uint32_t m = 0u; m < dy; m++) {
            const int32_t *wy = f->w_hy_q12 + (size_t)m * dh;
            int64_t dot = 0;
            for (uint32_t j = 0u; j < dh; j++) dot += (int64_t)wy[j] * (int64_t)hb[j];
            yo[m] = field_sat_y((int64_t)f->b_y_q12[m] + field_shr64(dot, FIELD_Q));
        }
    }
}

static void cpu_h(const Field *f, const int32_t *in_h, const int32_t *h_in, const int32_t *g0, int32_t sign, int32_t *h_out) {
    uint32_t B = f->cfg.batch, dh = f->cfg.dh, dy = f->cfg.dy;
    bool use_lat = (f->cfg.flags & FIELD_FLAG_LATERAL) != 0u;
    uint32_t damp_sh = f->cfg.damp_sh;
    uint32_t sh = FIELD_Q + f->cfg.beta_sh + ((f->cfg.port == FIELD_PORT_MSE) ? f->fb_sh : 0u);
    for (uint32_t b = 0u; b < B; b++) {
        const int32_t *hb = h_in + (size_t)b * dh;
        const int32_t *ih = in_h + (size_t)b * dh;
        const int32_t *gb = g0 + (size_t)b * dy;
        int32_t *ho = h_out + (size_t)b * dh;
        for (uint32_t j = 0u; j < dh; j++) {
            int64_t acc = (int64_t)ih[j];
            if (use_lat) {
                const int32_t *wl = f->w_hh_q12 + (size_t)j * dh;
                int64_t dot_l = 0;
                for (uint32_t i = 0u; i < dh; i++) dot_l += (int64_t)wl[i] * (int64_t)hb[i];
                acc += field_shr64(dot_l, FIELD_Q);
            }
            if (sign != 0) {
                const int32_t *wt = f->w_hy_t_q12 + (size_t)j * dy;
                int64_t dot_fb = 0;
                for (uint32_t m = 0u; m < dy; m++) dot_fb += (int64_t)wt[m] * (int64_t)gb[m];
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
        for (uint32_t m = 1u; m < dy; m++)
            if (y0[m] > ymax) ymax = y0[m], best = m;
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

static void cpu_diff_and_reflect(Field *f, const int32_t *targets, bool do_elig) {
    uint32_t B = f->cfg.batch, dh = f->cfg.dh;
    for (uint32_t b = 0u; b < B; b++) {
        size_t base = (size_t)b * dh;
        if (targets[b] < 0) {
            memset(f->dh_diff + base, 0, dh * sizeof *f->dh_diff);
            memset(f->h_mid + base, 0, dh * sizeof *f->h_mid);
        } else {
            for (uint32_t j = 0u; j < dh; j++) {
                f->dh_diff[base + j] = f->hp[base + j] - f->hm[base + j];
                f->h_mid[base + j]   = field_shr32(f->hp[base + j] + f->hm[base + j], 1u);
            }
        }
    }
    if (!do_elig) return;
    uint32_t n_pairs = dh >> 1;
    for (uint32_t b = 0u; b < B; b++) {
        size_t base = (size_t)b * dh;
        if (!f->has_prev[b]) {
            memset(f->delta_prev + base, 0, dh * sizeof *f->delta_prev);
            continue;
        }
        const int32_t *db_row = f->dh_diff + base;
        for (uint32_t k = 0u; k < dh; k++) {
            if (!f->mask_prev[base + k]) { f->delta_prev[base + k] = 0; continue; }
            const int32_t *wt = f->w_sh_t_q12 + (size_t)k * dh;
            int64_t dot = 0;
            for (uint32_t j = 0u; j < dh; j++) dot += (int64_t)wt[j] * (int64_t)db_row[j];
            int32_t rho, c, s;
            field_cayley_params(k >> 1, n_pairs, &rho, &c, &s);
            int64_t v = field_shr64(dot, FIELD_Q);
            f->delta_prev[base + k] = field_sat_q12(field_shr64(v * (int64_t)(FIELD_ONE - rho), FIELD_Q));
        }
    }
}

static void cpu_advance_state(Field *f, const int32_t *x) {
    uint32_t B = f->cfg.batch, dx = f->cfg.dx, dh = f->cfg.dh;
    uint32_t n_pairs = dh >> 1;
    bool use_elig = (f->cfg.flags & FIELD_FLAG_ELIGIBILITY) != 0u;
    for (uint32_t b = 0u; b < B; b++) {
        if (use_elig) f->has_prev[b] = 1;
        for (uint32_t k = 0u; k < n_pairs; k++) {
            size_t base = (size_t)b * dh + (size_t)(k << 1);
            int32_t rho, c, s;
            field_cayley_params(k, n_pairs, &rho, &c, &s);
            int32_t u = f->s_prev[base], v = f->s_prev[base + 1u];
            if (use_elig) {
                f->s_prev2[base]      = u;
                f->s_prev2[base + 1u] = v;
                f->mask_prev[base]      = field_diode_active(f->h0[base], (k << 1));
                f->mask_prev[base + 1u] = field_diode_active(f->h0[base + 1u], (k << 1) + 1u);
            }
            int32_t u_rot = (int32_t)field_shr64((int64_t)c * u - (int64_t)s * v, FIELD_Q);
            int32_t v_rot = (int32_t)field_shr64((int64_t)s * u + (int64_t)c * v, FIELD_Q);
            int32_t inject = FIELD_ONE - rho;
            f->s_next[base]      = field_sat_q12(field_shr64((int64_t)rho * u_rot + (int64_t)inject * f->h0[base], FIELD_Q));
            f->s_next[base + 1u] = field_sat_q12(field_shr64((int64_t)rho * v_rot + (int64_t)inject * f->h0[base + 1u], FIELD_Q));
        }
    }
    memcpy(f->s_prev, f->s_next, (size_t)B * dh * sizeof *f->s_prev);
    if (use_elig) memcpy(f->x_prev, x, (size_t)B * dx * sizeof *f->x_prev);
}

static void cpu_deposit(Field *f, const int32_t *x, const int32_t *targets, bool do_elig) {
    uint32_t B = f->cfg.batch, dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy;
    uint32_t decay_sh = f->cfg.decay_sh;
    bool use_rec = (f->cfg.flags & FIELD_FLAG_RECURRENCE) != 0u;
    bool use_lat = (f->cfg.flags & FIELD_FLAG_LATERAL) != 0u;

    /* W_xh */
    for (uint32_t j = 0u; j < dh; j++) {
        for (uint32_t i = 0u; i < dx; i++) {
            int64_t acc = 0;
            for (uint32_t b = 0u; b < B; b++)
                acc += (int64_t)f->dh_diff[(size_t)b * dh + j] * (int64_t)x[(size_t)b * dx + i];
            if (do_elig) {
                for (uint32_t b = 0u; b < B; b++)
                    acc += (int64_t)f->delta_prev[(size_t)b * dh + j] * (int64_t)f->x_prev[(size_t)b * dx + i];
            }
            size_t idx = (size_t)j * dx + i;
            int32_t w = f->w_xh[idx];
            if (decay_sh) w -= field_shr32(w, decay_sh);
            int32_t nw = field_sat_w((int64_t)w + field_shr64(acc, f->sh_xh));
            f->w_xh[idx] = nw;
            f->w_xh_q12[idx] = field_shr32(nw, FIELD_W_EXTRA);
        }
    }
    /* W_sh */
    if (use_rec) {
        for (uint32_t j = 0u; j < dh; j++) {
            for (uint32_t i = 0u; i < dh; i++) {
                int64_t acc = 0;
                for (uint32_t b = 0u; b < B; b++)
                    acc += (int64_t)f->dh_diff[(size_t)b * dh + j] * (int64_t)f->s_prev[(size_t)b * dh + i];
                if (do_elig) {
                    for (uint32_t b = 0u; b < B; b++)
                        acc += (int64_t)f->delta_prev[(size_t)b * dh + j] * (int64_t)f->s_prev2[(size_t)b * dh + i];
                }
                size_t idx = (size_t)j * dh + i;
                int32_t w = f->w_sh[idx];
                if (decay_sh) w -= field_shr32(w, decay_sh);
                int32_t nw = field_sat_w_cap((int64_t)w + field_shr64(acc, f->sh_sh), f->w_rec_cap);
                int32_t q12 = field_shr32(nw, FIELD_W_EXTRA);
                f->w_sh[idx] = nw;
                f->w_sh_q12[idx] = q12;
                f->w_sh_t_q12[(size_t)i * dh + j] = q12;
            }
        }
    }
    /* W_hh */
    if (use_lat) {
        for (uint32_t j = 0u; j < dh; j++) {
            for (uint32_t i = 0u; i < dh; i++) {
                size_t idx = (size_t)j * dh + i;
                if (j == i) { f->w_hh[idx] = 0; f->w_hh_q12[idx] = 0; continue; }
                int64_t acc = 0;
                for (uint32_t b = 0u; b < B; b++) {
                    if (targets[b] < 0) continue;
                    size_t base = (size_t)b * dh;
                    acc += (int64_t)f->hp[base + j] * (int64_t)f->hp[base + i] -
                           (int64_t)f->hm[base + j] * (int64_t)f->hm[base + i];
                }
                int32_t w = f->w_hh[idx];
                if (decay_sh) w -= field_shr32(w, decay_sh);
                int32_t nw = field_sat_w_cap((int64_t)w + field_shr64(acc, f->sh_hh), f->w_lat_cap);
                f->w_hh[idx] = nw;
                f->w_hh_q12[idx] = field_shr32(nw, FIELD_W_EXTRA);
            }
        }
    }
    /* W_hy */
    for (uint32_t m = 0u; m < dy; m++) {
        for (uint32_t j = 0u; j < dh; j++) {
            int64_t acc = 0;
            for (uint32_t b = 0u; b < B; b++)
                acc += (int64_t)f->nudge[(size_t)b * dy + m] * (int64_t)f->h_mid[(size_t)b * dh + j];
            size_t idx = (size_t)m * dh + j;
            int32_t w = f->w_hy[idx];
            if (decay_sh) w -= field_shr32(w, decay_sh);
            int32_t nw = field_sat_w((int64_t)w + field_shr64(acc, f->sh_hy));
            int32_t q12 = field_shr32(nw, FIELD_W_EXTRA);
            f->w_hy[idx] = nw;
            f->w_hy_q12[idx] = q12;
            f->w_hy_t_q12[(size_t)j * dy + m] = q12;
        }
    }
    /* b_h, b_y */
    for (uint32_t j = 0u; j < dh; j++) {
        int64_t acc = 0;
        for (uint32_t b = 0u; b < B; b++) acc += (int64_t)f->dh_diff[(size_t)b * dh + j];
        if (do_elig) {
            for (uint32_t b = 0u; b < B; b++) acc += (int64_t)f->delta_prev[(size_t)b * dh + j];
        }
        int32_t w = f->b_h[j];
        if (decay_sh) w -= field_shr32(w, decay_sh);
        int32_t nw = field_sat_w_cap((int64_t)w + field_shr64(acc * FIELD_ONE, f->sh_xh + 3u), FIELD_W_ONE >> 1);
        f->b_h[j] = nw;
        f->b_h_q12[j] = field_shr32(nw, FIELD_W_EXTRA);
    }
    for (uint32_t m = 0u; m < dy; m++) {
        int64_t acc = 0;
        for (uint32_t b = 0u; b < B; b++) acc += (int64_t)f->nudge[(size_t)b * dy + m];
        int32_t nw = field_sat_w((int64_t)f->b_y[m] + field_shr64(acc * FIELD_ONE, f->sh_hy + 1u));
        f->b_y[m] = nw;
        f->b_y_q12[m] = field_shr32(nw, FIELD_W_EXTRA);
    }
}

/* ---- card launch helper ---------------------------------------------------------------------------------------------------- */

static FieldOps base_ops(const Field *f) {
    FieldOps o;
    memset(&o, 0, sizeof o);
    o.batch      = f->cfg.batch;
    o.dx         = f->cfg.dx;
    o.dh         = f->cfg.dh;
    o.dy         = f->cfg.dy;
    o.fb_sh      = f->fb_sh;
    o.damp_sh    = f->cfg.damp_sh;
    o.beta_sh    = f->cfg.beta_sh;
    o.sh_xh      = f->sh_xh;
    o.sh_sh      = f->sh_sh;
    o.sh_hh      = f->sh_hh;
    o.sh_hy      = f->sh_hy;
    o.sh_b       = f->sh_b;
    o.decay_sh   = f->cfg.decay_sh;
    o.w_lat_cap  = f->w_lat_cap;
    o.w_rec_cap  = f->w_rec_cap;
    o.port       = (uint32_t)f->cfg.port;
    o.flags      = f->cfg.flags;
    o.x          = f->d_x;
    o.x_prev     = f->d_x_prev;
    o.s_prev     = f->d_s_prev;
    o.s_prev2    = f->d_s_prev2;
    o.s_next     = f->d_s_next;
    o.mask_prev  = f->d_mask_prev;
    o.has_prev   = f->d_has_prev;
    o.in_h       = f->d_in_h;
    o.h0         = f->d_h0;
    o.hp         = f->d_hp;
    o.hm         = f->d_hm;
    o.dh_diff    = f->d_dh_diff;
    o.h_mid      = f->d_h_mid;
    o.delta_prev = f->d_delta_prev;
    o.y          = f->d_y;
    o.y0         = f->d_y0;
    o.nudge      = f->d_nudge;
    o.target     = f->d_target;
    o.loss_q16   = f->d_loss_q16;
    o.pred       = f->d_pred;
    o.w_xh       = f->d_w_xh;
    o.w_sh       = f->d_w_sh;
    o.w_hh       = f->d_w_hh;
    o.w_hy       = f->d_w_hy;
    o.b_h        = f->d_b_h;
    o.b_y        = f->d_b_y;
    o.w_xh_q12   = f->d_w_xh_q12;
    o.w_sh_q12   = f->d_w_sh_q12;
    o.w_sh_t_q12 = f->d_w_sh_t_q12;
    o.w_hh_q12   = f->d_w_hh_q12;
    o.w_hy_q12   = f->d_w_hy_q12;
    o.w_hy_t_q12 = f->d_w_hy_t_q12;
    o.b_h_q12    = f->d_b_h_q12;
    o.b_y_q12    = f->d_b_y_q12;
    return o;
}

static void launch_op(Card *c, const char *name, size_t lanes, FieldOps *o) {
    void *args[1] = { o };
    card_run(c, name, lanes, args);
}

static size_t tile4_lanes(uint32_t r, uint32_t c) {
    return (size_t)((r + 3u) >> 2) * (size_t)((c + 3u) >> 2);
}

static void card_enqueue_step(Field *f, size_t d_x_step, size_t d_t_step, size_t d_loss_step, size_t d_pred_step,
                              bool learn, bool advance_state) {
    Card *c = f->card;
    uint32_t B = f->cfg.batch, dx = f->cfg.dx, dh = f->cfg.dh, dy = f->cfg.dy;
    size_t bh = (size_t)B * dh;
    size_t t_bh = tile4_lanes(B, dh);
    size_t t_by = tile4_lanes(B, dy);
    bool do_elig = ((f->cfg.flags & (FIELD_FLAG_RECURRENCE | FIELD_FLAG_ELIGIBILITY)) ==
                    (FIELD_FLAG_RECURRENCE | FIELD_FLAG_ELIGIBILITY));

    FieldOps o = base_ops(f);
    o.x        = d_x_step;
    o.target   = d_t_step;
    o.loss_q16 = d_loss_step;
    o.pred     = d_pred_step;
    o.use_elig = do_elig ? 1u : 0u;

    /* Free phase: drive -> K_free passive lateral steps -> single readout y0 */
    o.h_out = f->d_h_a;
    launch_op(c, "field_drive_k", t_bh, &o);

    size_t cur_h = f->d_h_a, alt_h = f->d_h_b;
    o.sign = 0;
    if (f->cfg.flags & FIELD_FLAG_LATERAL) {
        for (uint32_t k = 0u; k < f->cfg.k_free; k++) {
            o.h_in = cur_h; o.h_out = alt_h;
            launch_op(c, "field_h_k", t_bh, &o);
            size_t tmp = cur_h; cur_h = alt_h; alt_h = tmp;
        }
    }

    {
        FieldOps cp = o;
        cp.h_in = cur_h; cp.h_out = f->d_h0; cp.dh = dh;
        launch_op(c, "field_copy_k", bh, &cp);
    }
    o.h_in = f->d_h0; o.y = f->d_y0; o.sign = 0;
    launch_op(c, "field_y_k", t_by, &o);

    launch_op(c, "field_nudge_k", B, &o);

    if (learn) {
        /* +beta */
        {
            FieldOps cp = o;
            cp.h_in = f->d_h0; cp.h_out = f->d_h_a; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }
        cur_h = f->d_h_a; alt_h = f->d_h_b;
        o.sign = 1;
        for (uint32_t k = 0u; k < f->cfg.k_nudge; k++) {
            o.h_in = cur_h; o.h_out = alt_h;
            launch_op(c, "field_h_k", t_bh, &o);
            size_t tmp = cur_h; cur_h = alt_h; alt_h = tmp;
        }
        {
            FieldOps cp = o;
            cp.h_in = cur_h; cp.h_out = f->d_hp; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }

        /* -beta */
        {
            FieldOps cp = o;
            cp.h_in = f->d_h0; cp.h_out = f->d_h_a; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }
        cur_h = f->d_h_a; alt_h = f->d_h_b;
        o.sign = -1;
        for (uint32_t k = 0u; k < f->cfg.k_nudge; k++) {
            o.h_in = cur_h; o.h_out = alt_h;
            launch_op(c, "field_h_k", t_bh, &o);
            size_t tmp = cur_h; cur_h = alt_h; alt_h = tmp;
        }
        {
            FieldOps cp = o;
            cp.h_in = cur_h; cp.h_out = f->d_hm; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }

        /* Prepare masked dh_diff & h_mid, optional reflected eligibility wave across W_sh^T */
        launch_op(c, "field_diff_k", bh, &o);
        if (do_elig) launch_op(c, "field_reflect_k", t_bh, &o);

        /* 4x4 register-tiled deterministic local Q20 deposits + Q12 mirrors */
        launch_op(c, "field_dep_xh_k", tile4_lanes(dh, dx), &o);
        if (f->cfg.flags & FIELD_FLAG_RECURRENCE)
            launch_op(c, "field_dep_sh_k", tile4_lanes(dh, dh), &o);
        if (f->cfg.flags & FIELD_FLAG_LATERAL)
            launch_op(c, "field_dep_hh_k", tile4_lanes(dh, dh), &o);
        launch_op(c, "field_dep_hy_k", tile4_lanes(dy, dh), &o);
        launch_op(c, "field_dep_bias_k", (size_t)dh + (size_t)dy, &o);
        f->card_dirty_weights = true;
    }

    if (advance_state && (f->cfg.flags & FIELD_FLAG_RECURRENCE)) {
        launch_op(c, "field_state_k", (size_t)B * (dh >> 1), &o);
        {
            FieldOps cp = o;
            cp.h_in = f->d_s_next; cp.h_out = f->d_s_prev; cp.dh = dh;
            launch_op(c, "field_copy_k", bh, &cp);
        }
        if (do_elig) {
            FieldOps cp = o;
            cp.h_in = d_x_step; cp.h_out = f->d_x_prev; cp.dh = dx;
            launch_op(c, "field_copy_k", (size_t)B * dx, &cp);
        }
    }
}

/* ---- public execution ------------------------------------------------------------------------------------------------------ */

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
    bool do_elig = ((f->cfg.flags & (FIELD_FLAG_RECURRENCE | FIELD_FLAG_ELIGIBILITY)) ==
                    (FIELD_FLAG_RECURRENCE | FIELD_FLAG_ELIGIBILITY));

    cpu_drive(f, x, f->in_h, f->h_a, true, f);
    int32_t *cur = f->h_a, *alt = f->h_b;
    if (f->cfg.flags & FIELD_FLAG_LATERAL) {
        for (uint32_t k = 0u; k < f->cfg.k_free; k++) {
            cpu_h(f, f->in_h, cur, f->nudge, 0, alt);
            int32_t *tmp = cur; cur = alt; alt = tmp;
        }
    }
    memcpy(f->h0, cur, bh * sizeof *cur);
    cpu_y(f, f->h0, f->y0);

    FieldStepStats st = cpu_nudge(f, targets, true);

    if (learn && targets) {
        memcpy(f->h_a, f->h0, bh * sizeof *f->h0);
        cur = f->h_a; alt = f->h_b;
        for (uint32_t k = 0u; k < f->cfg.k_nudge; k++) {
            cpu_h(f, f->in_h, cur, f->nudge, 1, alt);
            int32_t *tmp = cur; cur = alt; alt = tmp;
        }
        memcpy(f->hp, cur, bh * sizeof *cur);

        memcpy(f->h_a, f->h0, bh * sizeof *f->h0);
        cur = f->h_a; alt = f->h_b;
        for (uint32_t k = 0u; k < f->cfg.k_nudge; k++) {
            cpu_h(f, f->in_h, cur, f->nudge, -1, alt);
            int32_t *tmp = cur; cur = alt; alt = tmp;
        }
        memcpy(f->hm, cur, bh * sizeof *cur);

        record_cpu_hidden_anat(f, true);
        cpu_diff_and_reflect(f, targets, do_elig);
        cpu_deposit(f, x, targets, do_elig);
    } else {
        record_cpu_hidden_anat(f, false);
    }

    if (advance_state && (f->cfg.flags & FIELD_FLAG_RECURRENCE)) {
        cpu_advance_state(f, x);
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
    card_get(c, f->h0, f->d_h0, (size_t)B * f->cfg.dh * sizeof(int32_t));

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
    for (uint32_t j = 0u; j < dh; j++) { sorted[j] = f->mode_energy[j]; tot_e += sorted[j]; }
    qsort(sorted, dh, sizeof *sorted, cmp_u64_desc);

    if (tot_e > 0u) {
        uint64_t s8 = 0u, s16 = 0u, s32 = 0u;
        uint64_t thresh = (tot_e / dh) / 1000u;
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
        out->sat_permille  = (f->anat_sat_cnt * 1000u) / total_act;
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

static uint32_t ans_pick_from_weights(const uint32_t *w, uint32_t dy, uint64_t sum, uint64_t *carry) {
    if (sum == 0u) return 0u;
    uint64_t x = (*carry * 2862933555777941757ull) + 3037000493ull;
    uint64_t r = x % sum;
    uint64_t acc = 0u;
    uint32_t pick = dy - 1u;
    for (uint32_t m = 0u; m < dy; m++) {
        if (r < acc + w[m]) {
            pick = m;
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
    for (uint32_t m = 0u; m < dy; m++)
        sum_l[m] = field_sat_y((int64_t)fwd_logits[m] + (int64_t)bwd_logits[m]);
    uint32_t pick = field_mouth_pick(sum_l, dy, carry);
    free(sum_l);
    return pick;
}

/* ---- Universal deterministic membrane encoders ----------------------------------------------------------------------------- */

void field_encode_symbol(int32_t *dst, uint32_t dx, uint32_t sym, uint32_t slot_salt, int32_t amp) {
    uint32_t k = dx / 16u;
    if (k < 4u) k = 4u;
    if (k > 12u) k = 12u;
    if (k > dx) k = dx;
    uint64_t h = ((uint64_t)(sym + 1u) * 11400714819323198485ull) ^ ((uint64_t)(slot_salt + 1u) * 2862933555777941757ull);
    for (uint32_t t = 0u; t < k; t++) {
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ull;
        h ^= h >> 27; h *= 0x94d049bb133111ebull;
        h ^= h >> 31;
        uint32_t idx = (uint32_t)(h % dx);
        int32_t sgn = (t & 1u) ? -amp : amp;
        dst[idx] = field_sat_q12((int64_t)dst[idx] + sgn);
    }
}

void field_encode_dense(int32_t *dst, uint32_t dx, uint32_t sym, uint32_t slot_salt, int32_t amp) {
    for (uint32_t i = 0u; i < dx; i++) {
        uint64_t h = ((uint64_t)(sym + 1u) * 11400714819323198485ull) ^
                     ((uint64_t)(slot_salt + 1u) * 2862933555777941757ull) ^
                     ((uint64_t)(i + 1u) * 3266489917ull);
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ull; h ^= h >> 27;
        dst[i] = (h & 1u) ? amp : -amp;
    }
}

void field_bilinear_bind(int32_t *dst, const int32_t *a, const int32_t *b, uint32_t len) {
    for (uint32_t i = 0u; i < len; i++)
        dst[i] = field_sat_q12(field_shr64((int64_t)a[i] * (int64_t)b[i], FIELD_Q));
}

void field_cayley_cochlea(const int16_t *pcm, size_t n_samples, int32_t *feat_out, uint32_t n_bands, uint32_t n_bins) {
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
        int32_t x = (int32_t)pcm[i] / 8;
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

    uint64_t sum_log = 0u;
    int32_t *tmp = nought(out_n, sizeof *tmp);
    for (uint32_t b = 0u; b < n_bins; b++) {
        uint64_t cnt = bin_n[b] ? bin_n[b] : 1u;
        for (uint32_t k = 0u; k < n_bands; k++) {
            uint64_t avg = band_e[(size_t)b * n_bands + k] / cnt;
            int32_t q12 = (int32_t)(field_log2_q16(avg + 1u) >> 8);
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
    for (size_t i = 0u; i < out_n; i++)
        feat_out[i] = field_sat_q12(((int64_t)(tmp[i] - mean) * (FIELD_ONE / 2)) / scale);

    free(tmp); free(band_e); free(bin_n);
}

/* ---- Stacked 2-Level Bidirectional Holarchy (`FieldStack`: Solve et Coagula across timescales) ----------------------------- */

void field_stack_init(FieldStack *st, uint32_t dx_mem, uint32_t dh0, uint32_t dh1, uint32_t dy,
                      uint32_t d_top, uint32_t stride, uint32_t batch, uint32_t flags, uint32_t sh_w, uint32_t decay_sh) {
    memset(st, 0, sizeof *st);
    if (d_top > dh1) d_top = dh1;
    if (stride == 0u) stride = 1u;
    uint32_t d_coag = dh0 / 2u; /* bottom-up Coagula reads slow octaves (upper half of L0 bulk state) */
    if (d_coag < 16u) d_coag = dh0;

    st->dx_mem = dx_mem;
    st->d_top  = d_top;
    st->d_coag = d_coag;
    st->stride = stride;

    FieldConfig c0, c1;
    field_config_default(&c0, dx_mem + d_top, dh0, dy, batch);
    c0.port = FIELD_PORT_GIBBS;
    c0.flags = flags;
    c0.k_free = 3u; c0.k_nudge = 3u;
    c0.sh_w = sh_w; c0.decay_sh = decay_sh;
    field_init(&st->l0, &c0);

    field_config_default(&c1, d_coag, dh1, dy, batch);
    c1.port = FIELD_PORT_GIBBS;
    c1.flags = flags;
    c1.k_free = 3u; c1.k_nudge = 3u;
    c1.sh_w = sh_w; c1.decay_sh = decay_sh;
    field_init(&st->l1, &c1);

    st->l0_x_buf = nought((size_t)batch * (dx_mem + d_top), sizeof *st->l0_x_buf);
    st->l1_x_buf = nought((size_t)batch * d_coag, sizeof *st->l1_x_buf);
    st->l1_top   = nought((size_t)batch * d_top, sizeof *st->l1_top);
    st->y_comb   = nought((size_t)batch * dy, sizeof *st->y_comb);
}

void field_stack_free(FieldStack *st) {
    field_free(&st->l0);
    field_free(&st->l1);
    free(st->l0_x_buf);
    free(st->l1_x_buf);
    free(st->l1_top);
    free(st->y_comb);
    memset(st, 0, sizeof *st);
}

void field_stack_bind_card(FieldStack *st, Card *c) {
    field_bind_card(&st->l0, c);
    field_bind_card(&st->l1, c);
}

void field_stack_reset(FieldStack *st) {
    field_reset_state(&st->l0);
    field_reset_state(&st->l1);
    st->tick = 0u;
    memset(st->l1_top, 0, (size_t)st->l0.cfg.batch * st->d_top * sizeof *st->l1_top);
    memset(st->y_comb, 0, (size_t)st->l0.cfg.batch * st->l0.cfg.dy * sizeof *st->y_comb);
    memset(st->l1.y0, 0, (size_t)st->l1.cfg.batch * st->l1.cfg.dy * sizeof *st->l1.y0);
}

void field_stack_sync_to_host(FieldStack *st) {
    field_sync_to_host(&st->l0);
    field_sync_to_host(&st->l1);
}

FieldStepStats field_stack_step(FieldStack *st, const int32_t *x_mem, const int32_t *targets,
                                const int32_t *coarse_targets, bool learn) {
    uint32_t B = st->l0.cfg.batch;
    uint32_t dx0 = st->dx_mem + st->d_top;

    /* 1. Assemble L0 input = [external membrane x_mem | top-down Solve wall from L1] */
    for (uint32_t b = 0u; b < B; b++) {
        int32_t *dst = st->l0_x_buf + (size_t)b * dx0;
        memcpy(dst, x_mem + (size_t)b * st->dx_mem, st->dx_mem * sizeof *dst);
        memcpy(dst + st->dx_mem, st->l1_top + (size_t)b * st->d_top, st->d_top * sizeof *dst);
    }

    /* 2. Step fast fine-grained cavity L0 */
    FieldStepStats s0 = learn ? field_learn_batch(&st->l0, st->l0_x_buf, targets, true)
                              : field_eval_batch(&st->l0, st->l0_x_buf, targets, true);

    /* 3. Every `stride` ticks, coagulate L0's slow bulk octaves into L1 and refresh L1's top-down Solve wall */
    st->tick++;
    if ((st->tick % st->stride) == 0u) {
        if (st->l0.card) {
            card_get(st->l0.card, st->l0.s_prev, st->l0.d_s_prev, (size_t)B * st->l0.cfg.dh * sizeof(int32_t));
        }
        uint32_t off = st->l0.cfg.dh - st->d_coag;
        for (uint32_t b = 0u; b < B; b++) {
            memcpy(st->l1_x_buf + (size_t)b * st->d_coag,
                   st->l0.s_prev + (size_t)b * st->l0.cfg.dh + off,
                   st->d_coag * sizeof *st->l1_x_buf);
        }
        const int32_t *ct = coarse_targets ? coarse_targets : targets;
        if (learn) field_learn_batch(&st->l1, st->l1_x_buf, ct, true);
        else       field_eval_batch(&st->l1, st->l1_x_buf, ct, true);

        /* Smooth passive EMA top-down wall (>> 2 attenuated so L1 guides without drowning L0's sensory membrane) */
        for (uint32_t b = 0u; b < B; b++) {
            const int32_t *h1 = st->l1.h0 + (size_t)b * st->l1.cfg.dh;
            int32_t *top = st->l1_top + (size_t)b * st->d_top;
            for (uint32_t k = 0u; k < st->d_top; k++) {
                int32_t target = field_shr32(h1[k], 2u);
                top[k] = field_shr32(top[k] + target, 1u);
            }
        }
    }
    /* Combine fine L0 logits with prior-subtracted slow-timescale L1 log-ratio tilt:
     *   y_comb[m] = L0.y0[m] + ((L1.y0[m] - L1.b_y_q12[m]) >> 3)
     * Subtracting L1's resting prior b_y prevents unigram double-counting (exact Bayes log(P1(m|s1)/P1(m))). */
    uint32_t dy = st->l0.cfg.dy;
    for (uint32_t b = 0u; b < B; b++) {
        size_t base = (size_t)b * dy;
        for (uint32_t m = 0u; m < dy; m++) {
            int32_t tilt = st->l1.y0[base + m] - st->l1.b_y_q12[m];
            st->y_comb[base + m] = field_sat_y((int64_t)st->l0.y0[base + m] + (int64_t)field_shr32(tilt, 3u));
        }
    }
    return s0;
}

FieldStepStats field_stack_chunk(FieldStack *st, const int32_t *x_mem_seq, const int32_t *t_seq,
                                 const int32_t *coarse_t_seq, uint32_t steps, bool learn) {
    FieldStepStats tot = {0, 0, 0};
    if (steps == 0u) return tot;
    uint32_t B = st->l0.cfg.batch;
    uint32_t dx_mem = st->dx_mem, d_top = st->d_top, dx0 = dx_mem + d_top;
    uint32_t K = st->stride;
    int32_t *x0_block = nought((size_t)K * B * dx0, sizeof *x0_block);

    uint32_t s = 0u;
    while (s < steps) {
        /* How many fine steps until the next L1 coarse tick */
        uint32_t rem_to_l1 = K - (st->tick % K);
        uint32_t take = steps - s;
        if (take > rem_to_l1) take = rem_to_l1;

        for (uint32_t k = 0u; k < take; k++) {
            for (uint32_t b = 0u; b < B; b++) {
                int32_t *dst = x0_block + ((size_t)k * B + b) * dx0;
                memcpy(dst, x_mem_seq + ((size_t)(s + k) * B + b) * dx_mem, dx_mem * sizeof *dst);
                memcpy(dst + dx_mem, st->l1_top + (size_t)b * d_top, d_top * sizeof *dst);
            }
        }
        FieldStepStats st0 = learn ? field_learn_chunk(&st->l0, x0_block, t_seq + (size_t)s * B, take, true)
                                   : field_eval_chunk(&st->l0, x0_block, t_seq + (size_t)s * B, take, true);
        tot.total_loss_q16 += st0.total_loss_q16;
        tot.hits  += st0.hits;
        tot.valid += st0.valid;
        st->tick += take;
        s += take;

        if ((st->tick % K) == 0u) {
            if (st->l0.card) {
                card_get(st->l0.card, st->l0.s_prev, st->l0.d_s_prev, (size_t)B * st->l0.cfg.dh * sizeof(int32_t));
            }
            uint32_t off = st->l0.cfg.dh - st->d_coag;
            for (uint32_t b = 0u; b < B; b++) {
                memcpy(st->l1_x_buf + (size_t)b * st->d_coag,
                       st->l0.s_prev + (size_t)b * st->l0.cfg.dh + off,
                       st->d_coag * sizeof *st->l1_x_buf);
            }
            const int32_t *ct = coarse_t_seq ? (coarse_t_seq + (size_t)(s - 1u) * B) : (t_seq + (size_t)(s - 1u) * B);
            if (learn) field_learn_batch(&st->l1, st->l1_x_buf, ct, true);
            else       field_eval_batch(&st->l1, st->l1_x_buf, ct, true);
            for (uint32_t b = 0u; b < B; b++) {
                const int32_t *h1 = st->l1.h0 + (size_t)b * st->l1.cfg.dh;
                int32_t *top = st->l1_top + (size_t)b * d_top;
                for (uint32_t k = 0u; k < d_top; k++) {
                    int32_t target = field_shr32(h1[k], 2u);
                    top[k] = field_shr32(top[k] + target, 1u);
                }
            }
        }
    }
    free(x0_block);
    return tot;
}
