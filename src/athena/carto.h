/* carto.h: Non-averaging morphodynamic cartography (Stage 34 v2; BoundaryDuality + ChartSubmodularity + Susceptibility).
 * Exact integer stratified bit-mobility waveforms, standing-wave phase-lock MI,
 * 12 live organ sub-stages (decomposing FiberedResonance A1/A2/B1/B2/C/LIVE + Born readout),
 * 66-pair port-delta opposition & alignment, law-of-total-variance Q16 Fisher susceptibility I_t,
 * AdaptiveBandwidthCascade compute-saving ratio, and 3-chart frustration witnesses.
 * Zero floats, zero signed types, zero bare literals > 1, zero mutation of learner state. */
#ifndef ATHENA_CARTO_H
#define ATHENA_CARTO_H

#include "holarchy/holarchy.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

enum {
    CARTO_LAMINAR = 0,          /* f > W / 2 (< 1 bit): ballistic laminar flow */
    CARTO_STRUCTURAL,           /* W / 16 < f <= W / 2 (1..4 bits): structural routing */
    CARTO_COMMIT_FORK,          /* f <= W / 16 (>= 4 bits): high-surprise commit fork */
    CARTO_REGIMES
};

enum {
    CARTO_PHASE_REST = 0,       /* start of passage or immediately after a rest symbol */
    CARTO_PHASE_SEP,            /* immediately after a non-rest separator */
    CARTO_PHASE_WORD,           /* interior of an open word run */
    CARTO_PHASE_OTHER,          /* other / free symbols */
    CARTO_PHASES
};

enum {
    CARTO_RUN_BINS = 1 << (1 + 1 + 1) /* dyadic length bins: 1, 2-3, 4-7, 8-15, 16-31, 32-63, 64-127, 128+ */
};

enum {
    CARTO_ORG_L1_LENT = 0,      /* L1 passage lendings (m->lent !claims) */
    CARTO_ORG_REGISTERS,        /* Registers binder share/tilt */
    CARTO_ORG_STEPS_OPENS,      /* Counters, Steps, Rings, Gate knowers */
    CARTO_ORG_CLASS,            /* Upper class voice ("class") */
    CARTO_ORG_RES_A1,           /* FiberedResonance Stage A.1 (upper L1/L2/L3 + episode) */
    CARTO_ORG_RES_A2,           /* FiberedResonance Stage A.2 (submodular quotient fallback) */
    CARTO_ORG_RES_B1,           /* FiberedResonance Stage B.1 (lubricated byte-0 sheet tilt) */
    CARTO_ORG_RES_B2,           /* FiberedResonance Stage B.2 (harmonic Doob h-transform) */
    CARTO_ORG_RES_C,            /* FiberedResonance Stage C (closing boundary quotient) */
    CARTO_ORG_RES_LIVE,         /* FiberedResonance Stage D (pointed Live / coarse Live) */
    CARTO_ORG_DEPART_GUARD,     /* resolve(): BRIDGE_OUT -> DEPART -> ENTRY -> GUARD */
    CARTO_ORG_BORN,             /* resolve(): GUARD -> BORN (opt-in beta=2 diagnostic; 0 under BoundaryDuality) */
    CARTO_ORGANS
};

enum {
    CARTO_ORG_PRE_RESOLVE = CARTO_ORG_RES_A1,
    CARTO_PAIRS = (CARTO_ORGANS * (CARTO_ORGANS - 1)) >> 1
};

/* Stratified bit-mobility waveform (never averages across regimes). */
typedef struct {
    size_t steps[CARTO_REGIMES];
    size_t zero_flow[CARTO_REGIMES];
    size_t flow_bits_q16[CARTO_REGIMES];
    size_t arc_bits_q16[CARTO_REGIMES];
    size_t lam_run[CARTO_RUN_BINS];
    size_t fork_gap[CARTO_RUN_BINS];
    size_t phase_regime[CARTO_PHASES][CARTO_REGIMES];
    size_t ans_pushes[CARTO_REGIMES];
    size_t ans_pops[CARTO_REGIMES];
    size_t cur_lam_run;
    size_t cur_fork_gap;
    bool have_fork;
} CartoMobility;

/* 12 live organ currents, realized truth lift, 66-pair port-delta opposition,
 * law-of-total-variance Q16 susceptibility I_t, and 3-chart frustration witnesses. */
typedef struct {
    size_t steps;
    size_t truth_steps;
    size_t active_steps[CARTO_ORGANS];
    size_t loud_hi[CARTO_ORGANS];       /* cumulative port-delta TV in units of W (2^32) */
    size_t loud_lo[CARTO_ORGANS];       /* remainder < W */
    size_t peak_loud[CARTO_ORGANS];     /* peak single-step port-delta TV in cells [0..W] */
    size_t loud_reg_hi[CARTO_ORGANS][CARTO_REGIMES];
    size_t loud_reg_lo[CARTO_ORGANS][CARTO_REGIMES];
    size_t help_steps[CARTO_ORGANS];    /* steps where organ increased mass on truth y */
    size_t harm_steps[CARTO_ORGANS];    /* steps where organ decreased mass on truth y */
    size_t help_bits_q16[CARTO_ORGANS]; /* exact Q16 bits saved on truth y */
    size_t harm_bits_q16[CARTO_ORGANS]; /* exact Q16 bits lost on truth y */
    size_t pair_coact[CARTO_PAIRS];     /* steps both organs had nonzero port delta */
    size_t pair_opp_hi[CARTO_PAIRS];    /* exact port-delta opposition (units of W + rem) */
    size_t pair_opp_lo[CARTO_PAIRS];
    size_t pair_align_hi[CARTO_PAIRS];  /* exact constructive port-delta alignment (W + rem) */
    size_t pair_align_lo[CARTO_PAIRS];
    size_t warp_tv_hi, warp_tv_lo;      /* total mouth warp TV(flow, final_drive) */
    size_t warp_help_steps, warp_harm_steps;
    size_t warp_help_q16, warp_harm_q16;
    size_t simplex_sum_mismatch;        /* simplex mass-conservation check: must always remain 0 */
    size_t legacy_dur_rel_steps;        /* must remain 0 in unified BoundaryDuality mode */
    /* Exact Q16 susceptibility & Law-of-Total-Variance (ZetaConstitutiveBounds + AdaptiveBandwidthCascade). */
    size_t mu_sum_q16;                  /* sum_t mu_t (Q16 bits) */
    size_t mu_sq_sum_q16;               /* sum_t (mu_t^2 >> 16) (Q16 bits^2) */
    size_t within_I_sum_q16;            /* sum_t I_t (Q16 bits^2) */
    size_t sqrt_I_sum_q8;               /* sum_t isqrt(I_t) (Q8 bits; for adaptive compute-saving ratio) */
    size_t realized_h_sum_q16;          /* sum_t h(y_t) (Q16 bits) */
    size_t realized_h_sq_sum_q16;       /* sum_t (h(y_t)^2 >> 16) (Q16 bits^2) */
    /* Exact 3-chart frustration witnesses (ChartSubmodularity.three_lines_frustration_witness). */
    size_t frust3_steps;                /* steps with >= 1 frustrated organ triple (<v_a,v_b>,<v_b,v_c>,<v_c,v_a> < 0) */
    size_t frust3_triples;              /* total frustrated triples across steps */
    /* Epoch 2 CARTO_FUN: loop-closure rate d ln Z / dt & live ANS stack telemetry. */
    size_t closure_gain_q16;            /* cumulative positive surprise drop (closure gain) in Q16 bits */
    size_t closure_loss_q16;            /* cumulative surprise rise in Q16 bits */
    size_t ans_push_live;               /* live ANS stack word pushes during passage */
    size_t ans_pop_live;                /* live ANS stack word pops during passage */
    /* Phase v4.D CARTO_BASIN streaming telemetry. */
    size_t macro_switches;
    size_t poison_events;
    size_t beam_escape_ok;
    size_t interf_pos_q16;
    size_t interf_neg_q16;
    size_t interf_cancel_ports;
    size_t millman_heat_q16;
    size_t millman_deposits;
    size_t turn_gamma_sum_q16;
} CartoComma;

/* Compact serializable summary suitable for shared-memory panel worker aggregation. */
typedef struct {
    CartoMobility mob;
    CartoComma comma;
} CartoSummary;

/* Live observer attached to a Holarchy during clamp/say stepping. */
typedef struct {
    CartoSummary sum;
    const Holarchy *h;
    size_t cap;
    size_t n_ports;
    size_t wave;
    bool captured;
    size_t *stage_buf[SIMPLEX_STAGES];
    size_t *org_pre[CARTO_ORGANS];
    size_t *org_post[CARTO_ORGANS];
    bool org_active[CARTO_ORGANS];
    size_t last_n_places;
    bool have_places;
    size_t last_h_q16;
    bool have_h;
    size_t last_macro_sw, last_poison_ev, last_interf_pos, last_interf_neg, last_cancel;
} Carto;

const char *carto_organ_name(size_t organ);
const char *carto_regime_name(size_t regime);
const char *carto_phase_name(size_t phase);
size_t carto_pair_index(size_t a, size_t b);

void carto_init(Carto *c);
void carto_free(Carto *c);
void carto_attach(Carto *c, Holarchy *h);
void carto_detach(Carto *c, Holarchy *h);
void carto_begin_passage(Carto *c, const Holarchy *h);

/* Record a clamped/free step's truth symbol y (or NONE if unlabelled) after holarchy_clamp/holarchy_say. */
void carto_step_truth(Carto *c, const Holarchy *h, size_t y, size_t prev_phase);

/* Zero-extra-PCIe bulk hearing mobility update directly from Level-0 host outcome flow. */
void carto_hear_bulk(CartoMobility *m, size_t flow, size_t wave, size_t phase);
void carto_flush_runs(CartoMobility *m);

/* Exact integer standing-wave phase-lock mutual information I(Phase; Regime) in Q16 bits. */
size_t carto_phase_mi_q16(const CartoMobility *m);

/* Structural phase of a symbol for bulk hearing telemetry (never hardcodes CARTO_PHASE_OTHER). */
size_t carto_sym_phase(const Holarchy *h, size_t sym);

/* Associative exact merge of two worker summaries (dst += src). */
void carto_merge(CartoSummary *dst, const CartoSummary *src);

/* Write exact non-averaged TSV summary block for a domain label (or "ALL"). */
void carto_write_tsv(const CartoSummary *s, FILE *out, const char *label);

#endif
