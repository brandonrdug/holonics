/* carto.h: Non-averaging morphodynamic cartography (Stage 19.A; docs/WHOLE_MACHINE_BLUEPRINT.md).
 * Exact integer stratified bit-mobility waveforms, standing-wave phase-lock MI,
 * 12-organ Kirchhoff current/loudness & realized help/harm lift, and 66-pair
 * current-opposition friction & constructive alignment tensors. Zero floats,
 * zero mutation of learner state, zero overhead when unattached. */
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
    CARTO_ORG_CAUSAL,           /* CausalFaces priced/told share */
    CARTO_ORG_REGISTERS,        /* Registers binder share/tilt */
    CARTO_ORG_STEPS_OPENS,      /* Counters, Steps, Rings, Gate knowers */
    CARTO_ORG_CLASS,            /* Upper class voice ("class") */
    CARTO_ORG_DURATIONS,        /* resolve(): FLOW -> DURATIONS */
    CARTO_ORG_RELEASE,          /* resolve(): DURATIONS -> RELEASE */
    CARTO_ORG_REGION,           /* resolve(): RELEASE -> REGION (Locale crossing) */
    CARTO_ORG_LOCAL_FUTURE,     /* resolve(): REGION -> LOCAL -> FUTURE */
    CARTO_ORG_BRIDGE_ORD,       /* FaceBridge ordered face channel */
    CARTO_ORG_BRIDGE_STR,       /* FaceBridge stretch face channel */
    CARTO_ORG_DEPART_GUARD,     /* resolve(): BRIDGE_OUT -> DEPART -> ENTRY -> GUARD */
    CARTO_ORGANS
};

enum {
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

/* 12-organ Kirchhoff current, loudness, realized truth lift, and 66-pair friction/alignment tensor. */
typedef struct {
    size_t steps;
    size_t truth_steps;
    size_t active_steps[CARTO_ORGANS];
    size_t loud_hi[CARTO_ORGANS];       /* cumulative loudness in units of W (2^32) */
    size_t loud_lo[CARTO_ORGANS];       /* remainder < W */
    size_t peak_loud[CARTO_ORGANS];     /* peak single-step Kirchhoff loudness in cells [0..W] */
    size_t loud_reg_hi[CARTO_ORGANS][CARTO_REGIMES];
    size_t loud_reg_lo[CARTO_ORGANS][CARTO_REGIMES];
    size_t help_steps[CARTO_ORGANS];    /* steps where organ increased mass on truth y */
    size_t harm_steps[CARTO_ORGANS];    /* steps where organ decreased mass on truth y */
    size_t help_bits_q16[CARTO_ORGANS]; /* exact Q16 bits saved on truth y */
    size_t harm_bits_q16[CARTO_ORGANS]; /* exact Q16 bits lost on truth y */
    size_t pair_coact[CARTO_PAIRS];     /* steps both organs had nonzero current */
    size_t pair_fric_hi[CARTO_PAIRS];   /* exact current-opposition friction F_ab (in units of W + rem) */
    size_t pair_fric_lo[CARTO_PAIRS];
    size_t pair_align_hi[CARTO_PAIRS];  /* exact constructive alignment A_ab (in units of W + rem) */
    size_t pair_align_lo[CARTO_PAIRS];
    size_t warp_tv_hi, warp_tv_lo;      /* total mouth warp TV(flow, final_drive) */
    size_t warp_help_steps, warp_harm_steps;
    size_t warp_help_q16, warp_harm_q16;
    size_t kirchhoff_mismatch;          /* sanity counter: must always remain 0 */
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

/* Associative exact merge of two worker summaries (dst += src). */
void carto_merge(CartoSummary *dst, const CartoSummary *src);

/* Write exact non-averaged TSV summary block for a domain label (or "ALL"). */
void carto_write_tsv(const CartoSummary *s, FILE *out, const char *label);

#endif
