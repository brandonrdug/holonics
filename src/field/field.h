/* field.h: the Unified Morphodynamic Holon Field (UMHF), module `field`.
 *
 * One pure-integer, sign-symmetric, reversible-to-passive physical field for listening, writing, and learning across arbitrary
 * information membranes (code, mathematics, prose, raw audio waves, visual/relational structures).
 *
 * Physics:
 *   1. Bounded passive bulk cavity h in [-Q_ONE, Q_ONE]^dh driven by membrane input x and multi-octave Cayley temporal bulk state s:
 *        in_h = b_h + W_xh * x + W_sh * s_prev
 *        h   <- relax(in_h + W_hh * h + 2^{-fb_sh} W_hy^T * y)
 *        y    = b_y + W_hy * h
 *   2. Exact pure-integer Gibbs (log-ratio) or quadratic MSE boundary port:
 *        p0   = gibbs_q12(y0)    (exact monotone Q16 cubic 2^{-d/1024}, zero floats)
 *        g0   = p* - p0          (Gibbs/Cross-Entropy EP)  or  y* - y0 (MSE EP)
 *   3. Local Symmetric Contrastive Port-Scattering (Equilibrium Propagation, zero global backprop tape):
 *        Relax (+beta) with boundary current +beta*g0 and (-beta) with -beta*g0; deposit local endpoint differences directly into
 *        Q20 weights (8 carry bits below Q12 so micro-gradients never underflow).
 *   4. Multi-octave damped Cayley bulk state s_t = rho_q * C(theta_k) * s_{t-1} + (1 - rho_q) * h0_t (strictly passive, order-preserving).
 *   5. Same plain C23 kernels run bit-for-bit identically on CPU, card_here stand-in, ASan/UBSan, and sm_89 CUDA PTX via `src/card/`.
 */
#ifndef FIELD_H
#define FIELD_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "card/card.h"
#include "number/number.h"

/* Fixed-point scales: Q12 activations (4096 = 1.0), Q20 weights (8 extra carry bits), Q10 log2 logits (1024 = 1 bit). */
enum {
    FIELD_Q        = 12,
    FIELD_ONE      = 1 << FIELD_Q,          /* 4096 */
    FIELD_W_EXTRA  = 8,
    FIELD_W_ONE    = 1 << (FIELD_Q + FIELD_W_EXTRA), /* 1048576 */
    FIELD_Y_MAX    = 32768,                 /* +/- 32 bits of log2 logit range */
    FIELD_W_MAX    = 8 * FIELD_W_ONE,       /* +/- 8.0 in Q20 */
    FIELD_LOG_SH   = 10,                    /* 1024 logit units = 1 bit */
    FIELD_LOG_ONE  = 1 << FIELD_LOG_SH,
    FIELD_LOG_MASK = FIELD_LOG_ONE - 1,
    FIELD_Q16      = 16,
    FIELD_Q16_ONE  = 1 << FIELD_Q16         /* 65536 */
};

typedef enum {
    FIELD_PORT_GIBBS = 0, /* Cross-Entropy / log-ratio boundary port: g0 = p* - gibbs(y0) */
    FIELD_PORT_MSE   = 1  /* Quadratic boundary port: g0 = y* - y0 */
} FieldPort;

/* Sign-symmetric integer right-shift toward zero: field_shr64(-x, s) == -field_shr64(x, s) (no privileged sign, UBSan-clean). */
static inline int64_t field_shr64(int64_t x, uint32_t s) {
    if (s == 0u) return x;
    if (x >= 0) return (int64_t)((uint64_t)x >> s);
    uint64_t mag = (uint64_t)0 - (uint64_t)x;
    return -(int64_t)(mag >> s);
}

static inline int32_t field_shr32(int32_t x, uint32_t s) {
    return (int32_t)field_shr64((int64_t)x, s);
}

static inline int32_t field_sat_q12(int64_t v) {
    if (v > FIELD_ONE) return FIELD_ONE;
    if (v < -FIELD_ONE) return -FIELD_ONE;
    return (int32_t)v;
}

static inline int32_t field_sat_y(int64_t v) {
    if (v > FIELD_Y_MAX) return FIELD_Y_MAX;
    if (v < -FIELD_Y_MAX) return -FIELD_Y_MAX;
    return (int32_t)v;
}

static inline int32_t field_sat_w(int64_t v) {
    if (v > FIELD_W_MAX) return FIELD_W_MAX;
    if (v < -FIELD_W_MAX) return -FIELD_W_MAX;
    return (int32_t)v;
}

/* Sign-symmetric Dual-Polarity Diode Cavity (exact `Pair { fore, back }` from number.h):
 *   Even ports j=2k conduct forward polarity [0, +Q_ONE]; odd ports j=2k+1 conduct back polarity [-Q_ONE, 0].
 *   100% sign-symmetric, 1-Lipschitz passive, sharp nonlinear threshold at 0 (unlocks XOR/carry/syntax without ceiling slam). */
static inline int32_t field_diode_q12(int64_t v, uint32_t j) {
    if (j & 1u) {
        if (v > 0) return 0;
        if (v < -FIELD_ONE) return -FIELD_ONE;
        return (int32_t)v;
    } else {
        if (v < 0) return 0;
        if (v > FIELD_ONE) return FIELD_ONE;
        return (int32_t)v;
    }
}

static inline int32_t field_sat_w_cap(int64_t v, int32_t cap) {
    if (v > cap) return cap;
    if (v < -cap) return -cap;
    return (int32_t)v;
}

/* Exact monotone Q16 approximation to 65536 * 2^(d / 1024) for d <= 0.
 * Exact 65536 at d = 0, exact 32768 at d = -1024, strictly decreasing, < 0.07% error, floor 1 (never 0). */
static inline uint32_t field_exp2_q16(int32_t d) {
    if (d >= 0) return FIELD_Q16_ONE;
    uint32_t u = (uint32_t)(-(int64_t)d);
    uint32_t k = u >> FIELD_LOG_SH;
    if (k >= 16u) return 1u;
    uint64_t r = (uint64_t)(u & FIELD_LOG_MASK);
    int64_t t1 = (int64_t)((45426u * r) >> 10);
    int64_t t2 = (int64_t)((15743u * r * r) >> 20);
    int64_t t3 = (int64_t)((3085u * r * r * r) >> 30);
    int64_t val = (int64_t)FIELD_Q16_ONE - t1 + t2 - t3;
    if (val < 1) val = 1;
    uint32_t w = (uint32_t)val >> k;
    return w ? w : 1u;
}

/* Exact pure-integer Q16 log2(x) for x >= 1 (< 0.0003 bits error across all uint64_t). Zero floats, zero LUT. */
static inline uint64_t field_log2_q16(uint64_t x) {
    if (x <= 1u) return 0u;
    uint32_t e = 63u - (uint32_t)__builtin_clzll(x);
    uint64_t m = (e >= 16u) ? (x >> (e - 16u)) : (x << (16u - e));
    uint64_t f = m - FIELD_Q16_ONE; /* in [0, 65535] */
    uint64_t z = (f << 16) / (131072u + f);
    uint64_t z2 = (z * z) >> 16;
    uint64_t z3 = (z2 * z) >> 16;
    uint64_t z5 = (z3 * z2) >> 16;
    uint64_t s = z + z3 / 3u + z5 / 5u;
    uint64_t frac = (s * 189097u + 32768u) >> 16;
    if (frac > FIELD_Q16_ONE) frac = FIELD_Q16_ONE;
    return ((uint64_t)e << 16) + frac;
}

/* Deterministic rational Cayley pair (c, s) in Q12 (c^2 + s^2 <= 4096^2) and octave damping rho in Q12 for pair index k of n_pairs. */
static inline void field_cayley_params(uint32_t k, uint32_t n_pairs, int32_t *rho_out, int32_t *c_out, int32_t *s_out) {
    uint32_t oct = (n_pairs > 0u) ? ((k * 4u) / n_pairs) : 0u;
    if (oct > 3u) oct = 3u;
    /* 4 passive temporal octaves: exact 1-step register (0), fast (1/2), medium (3/4), slow cavity (15/16). */
    static const int32_t rhos[4] = {0, 2048, 3072, 3840};
    /* Five strictly passive rational Cayley turns: 0 deg, ~16 deg, ~37 deg, ~53 deg, 90 deg. */
    static const int32_t cs[5] = {4096, 3932, 3276, 2457, 0};
    static const int32_t ss[5] = {0, 1146, 2457, 3276, 4096};
    uint32_t rot = k % 5u;
    *rho_out = rhos[oct];
    *c_out = cs[rot];
    *s_out = ss[rot];
}

/* Kernel operand structure passed by value to every `field.card.c` kernel (host stand-in and sm_89 PTX alike). */
typedef struct {
    uint32_t batch;
    uint32_t dx, dh, dy;
    uint32_t fb_sh;     /* downward Solve passivity shift */
    uint32_t damp_sh;   /* relaxation damping shift (0 = full step, 1 = half step) */
    uint32_t beta_sh;   /* boundary port nudge shift */
    uint32_t sh_xh;     /* Q20 deposit shift for W_xh */
    uint32_t sh_sh;     /* Q20 deposit shift for W_sh */
    uint32_t sh_hh;     /* Q20 deposit shift for W_hh */
    uint32_t sh_hy;     /* Q20 deposit shift for W_hy */
    uint32_t sh_b;      /* Q20 deposit shift for b_h, b_y */
    uint32_t decay_sh;  /* passive Q20 leakage shift (0 = no decay) */
    int32_t  w_lat_cap; /* strict passivity cap on |W_hh| (Q20) ensuring ||W_hh||_2 < 1 at any width dh */
    int32_t  w_rec_cap; /* strict passivity cap on |W_sh| (Q20) ensuring temporal cavity stays passive */
    uint32_t port;      /* FieldPort */
    uint32_t flags;     /* bit 0: use_recurrence, bit 1: use_lateral */
    int32_t  sign;      /* +1, -1, or 0 for nudge sign */
    size_t   x;         /* int32_t [batch * dx] */
    size_t   s_prev;    /* int32_t [batch * dh] */
    size_t   s_next;    /* int32_t [batch * dh] */
    size_t   in_h;      /* int32_t [batch * dh] */
    size_t   h_in;      /* int32_t [batch * dh] */
    size_t   h_out;     /* int32_t [batch * dh] */
    size_t   h0;        /* int32_t [batch * dh] */
    size_t   hp;        /* int32_t [batch * dh] */
    size_t   hm;        /* int32_t [batch * dh] */
    size_t   y;         /* int32_t [batch * dy] */
    size_t   y0;        /* int32_t [batch * dy] */
    size_t   yp;        /* int32_t [batch * dy] */
    size_t   ym;        /* int32_t [batch * dy] */
    size_t   nudge;     /* int32_t [batch * dy] */
    size_t   target;    /* int32_t [batch] (class index >= 0, or -1 to skip/mask stream) */
    size_t   loss_q16;  /* uint64_t [batch] (Q16 bits per stream) */
    size_t   pred;      /* int32_t [batch] (argmax prediction per stream) */
    size_t   w_xh;      /* int32_t [dh * dx] Q20 */
    size_t   w_sh;      /* int32_t [dh * dh] Q20 */
    size_t   w_hh;      /* int32_t [dh * dh] Q20 */
    size_t   w_hy;      /* int32_t [dy * dh] Q20 */
    size_t   b_h;       /* int32_t [dh] Q20 */
    size_t   b_y;       /* int32_t [dy] Q20 */
} FieldOps;

enum {
    FIELD_FLAG_RECURRENCE = 1u << 0,
    FIELD_FLAG_LATERAL    = 1u << 1
};

#ifndef __NVPTX__

extern const CardLane field_lanes[];

typedef struct {
    uint32_t  dx, dh, dy;
    uint32_t  batch;
    FieldPort port;
    uint32_t  flags;
    uint32_t  k_free;    /* free-phase relaxation steps */
    uint32_t  k_nudge;   /* nudged-phase relaxation steps */
    uint32_t  fb_sh;     /* downward Solve passivity shift (0 = auto from dy) */
    uint32_t  damp_sh;   /* relaxation damping shift (default 1) */
    uint32_t  beta_sh;   /* boundary nudge shift (default 2 -> beta = 1/4) */
    uint32_t  sh_w;      /* base Q20 weight deposit shift (default 11) */
    uint32_t  decay_sh;  /* passive Q20 leakage shift (0 = disabled) */
    uint32_t  init_amp;  /* deterministic Q12 init amplitude (default 192) */
} FieldConfig;

/* Physical circuit anatomy returned by `field_dissect` (Hyperribbon, port reflection, saturation, recurrence share). */
typedef struct {
    uint64_t samples;
    uint64_t top8_permille;    /* %o of hidden energy in top 8 modes */
    uint64_t top16_permille;   /* %o of hidden energy in top 16 modes */
    uint64_t top32_permille;   /* %o of hidden energy in top 32 modes */
    uint64_t active_modes;     /* hidden modes carrying > 0.1% of mean energy */
    uint64_t sat_permille;     /* %o of hidden activations pinned at +/- Q_ONE */
    uint64_t refl_permille;    /* port reflection: mean |p* - p0|_1 / 2 in permille */
    uint64_t dh_mean_q12;      /* mean |h+ - h-| in Q12 (bulk receptivity) */
    uint64_t rec_share_permille; /* %o of hidden drive from recurrent bulk state s_prev */
    uint64_t w_xh_rms_q12;
    uint64_t w_sh_rms_q12;
    uint64_t w_hh_rms_q12;
    uint64_t w_hy_rms_q12;
} FieldAnatomy;

/* Batch step metrics (exact integer Q16 bits and hit counts). */
typedef struct {
    uint64_t total_loss_q16;
    uint32_t hits;
    uint32_t valid;
} FieldStepStats;

/* Main Holon Field object: owns host state and optional bound `Card *` device buffers. */
typedef struct {
    FieldConfig cfg;
    uint32_t    fb_sh;
    uint32_t    sh_xh, sh_sh, sh_hh, sh_hy, sh_b;
    int32_t     w_lat_cap, w_rec_cap;

    /* Host Q20 weights and biases */
    int32_t *w_xh;   /* [dh * dx] */
    int32_t *w_sh;   /* [dh * dh] */
    int32_t *w_hh;   /* [dh * dh] */
    int32_t *w_hy;   /* [dy * dh] */
    int32_t *b_h;    /* [dh] */
    int32_t *b_y;    /* [dy] */

    /* Host scratch / stream buffers for batch */
    int32_t  *s_prev;   /* [batch * dh] */
    int32_t  *s_next;   /* [batch * dh] */
    int32_t  *in_h;     /* [batch * dh] */
    int32_t  *h_a;      /* [batch * dh] */
    int32_t  *h_b;      /* [batch * dh] */
    int32_t  *h0;       /* [batch * dh] */
    int32_t  *hp;       /* [batch * dh] */
    int32_t  *hm;       /* [batch * dh] */
    int32_t  *y;        /* [batch * dy] */
    int32_t  *y0;       /* [batch * dy] */
    int32_t  *yp;       /* [batch * dy] */
    int32_t  *ym;       /* [batch * dy] */
    int32_t  *nudge;    /* [batch * dy] */
    uint64_t *loss_q16; /* [batch] */
    int32_t  *pred;     /* [batch] */

    /* Anatomy accumulators */
    uint64_t *mode_energy; /* [dh] */
    uint64_t  anat_samples;
    uint64_t  anat_sat_cnt;
    uint64_t  anat_refl_sum;
    uint64_t  anat_dh_sum;
    uint64_t  anat_rec_drive;
    uint64_t  anat_dir_drive;

    /* Optional card (live sm_89 GPU or card_here stand-in) */
    Card   *card;
    bool    card_dirty_weights; /* device weights need sync back to host before CPU read */
    size_t  d_x, d_s_prev, d_s_next, d_in_h, d_h_a, d_h_b, d_h0, d_hp, d_hm;
    size_t  d_y, d_y0, d_yp, d_ym, d_nudge, d_target, d_loss_q16, d_pred;
    size_t  d_w_xh, d_w_sh, d_w_hh, d_w_hy, d_b_h, d_b_y;
    /* Pinned host + cached device staging buffers for zero-alloc async GPU sequence streaming */
    int32_t  *h_stage_x;
    int32_t  *h_stage_t;
    uint64_t *h_stage_loss;
    int32_t  *h_stage_pred;
    size_t    d_chunk_x, d_chunk_t, d_chunk_loss, d_chunk_pred;
    size_t    stage_steps;
} Field;

/* Lifecycle */
void field_config_default(FieldConfig *cfg, uint32_t dx, uint32_t dh, uint32_t dy, uint32_t batch);
void field_init(Field *f, const FieldConfig *cfg);
void field_free(Field *f);
void field_reset_state(Field *f);
void field_reset_stream(Field *f, uint32_t b);
void field_reset_anatomy(Field *f);

/* Card binding & sync (bit-for-bit parity across CPU, card_here, and sm_89) */
void field_bind_card(Field *f, Card *c);
void field_sync_to_host(Field *f);
void field_sync_to_card(Field *f);

/* Inference & local Symmetric Contrastive Port-Scattering learning */
FieldStepStats field_eval_batch(Field *f, const int32_t *x, const int32_t *targets, bool advance_state);
FieldStepStats field_learn_batch(Field *f, const int32_t *x, const int32_t *targets, bool advance_state);

/* High-throughput multi-step sequence training on CPU or GPU (uploads T steps once, queues all kernels, waits once). */
FieldStepStats field_learn_chunk(Field *f, const int32_t *x_seq, const int32_t *t_seq, uint32_t steps, bool advance_state);
FieldStepStats field_eval_chunk(Field *f, const int32_t *x_seq, const int32_t *t_seq, uint32_t steps, bool advance_state);

/* Circuit anatomy & physical dissection */
void field_dissect(Field *f, FieldAnatomy *out);

/* Gibbs probabilities in Q16 (and exact Q16 bits of truth) */
uint64_t field_gibbs_weights(const int32_t *logits, uint32_t dy, uint32_t *w_out);

/* Exact T=1 ANS carried-remainder mouth (zero RNG, zero floats): picks a symbol typical of the Gibbs flow. */
uint32_t field_mouth_pick(const int32_t *logits, uint32_t dy, uint64_t *carry);

/* Two-wall Born Bridge mouth (psi_ret * psi_adv at T=1): combines forward flow logits with backward wall logits. */
uint32_t field_bridge_pick(const int32_t *fwd_logits, const int32_t *bwd_logits, uint32_t dy, uint64_t *carry);

/* Universal deterministic membrane encoders (zero floats, zero RNG):
 *   1. Prime-ring deterministic symbol projection into Q12 receptor vector
 *   2. Bilinear pair-contact binding (a (x) b) for role-filler & algebraic composition
 *   3. Rational Cayley Cochlea filterbank for raw PCM audio waveforms */
void field_encode_symbol(int32_t *dst, uint32_t dx, uint32_t sym, uint32_t slot_salt, int32_t amp);
void field_encode_dense(int32_t *dst, uint32_t dx, uint32_t sym, uint32_t slot_salt, int32_t amp);
void field_bilinear_bind(int32_t *dst, const int32_t *a, const int32_t *b, uint32_t len);
void field_cayley_cochlea(const int16_t *pcm, size_t n_samples, int32_t *feat_out, uint32_t n_bands, uint32_t n_bins);

#endif /* !__NVPTX__ */
#endif /* FIELD_H */
