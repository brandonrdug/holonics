/* resonance.h: Modality-agnostic Fibered Lubricity + Grand Canonical Cross-Partial Resonance
 * with unified typed RelFrame (Phase v4.C).
 *
 * Implements the unified two-equation law formally verified in
 * HolonicsResearch.HNN.FiberedResonance (zero floats, zero exp/log, zero bare literals > 1,
 * exact conservation of W = 2^32, exact IIA coarse-graining invariance, identical calibrated
 * beta=1 wave across clamping and writing, and uniform across all modalities):
 *
 *   1. Lubricated Macroscopic Sheet Transport (slow slip plane over Hold sheets, unit clock):
 *        mu_tilde(b) = (1 - eps) mu(b) + eps w_prior(b),   eps = 1 / tau_sheet
 *        P_0^(t)(p)  = sum_b mu_tilde(b) P_b^base(p)       (Dirichlet-shrunk toward P_glob)
 *        mu_{t+1}(b) = mu_tilde(b) P_b(u_t) / M_t(u_t)
 *
 *   2. Calibrated Multi-Scale Doob-Telescope Pool + Orthogonal Grand Canonical Resonance:
 *        P_mix(p)    ~ w_low Q_exact(p) + w_up Q_upper_prefix(p) + w_q Q_coset(p)
 *        P_coupled(p)~ P_mix(p) * (P_0^(t)(p)   / P_glob_first(p))    (at unit start)
 *                               * (Q_close(p)   / P_sep(p))           (mid-unit CUT_SEP ports only)
 *                               * (Q_contact(p) / P_glob(p))          (orthogonal Fibered Live contact)
 *
 *   3. Unified Typed Relational Binding (RelFrame):
 *        Typed slots + chiral directed edges (FWD | REV | TEMP | BIND) delivering an 8x (3-bit)
 *        chiral role margin across t=1..63, replacing recency-only ResSlot and dead Binder stubs. */
#ifndef HOLARCHY_RESONANCE_H
#define HOLARCHY_RESONANCE_H

#include "holarchy/runs.h"
#include "hold/hold.h"
#include "simplex/simplex.h"
#include "transport/transport.h"

struct Holarchy;

typedef struct { size_t open_key, close_unit, hits, total; } ResOpPair;

enum : size_t {
    REL_PAR_FWD   = 0,
    REL_PAR_REV   = 1,
    REL_PAR_TEMP  = 1 << 1,
    REL_PAR_BIND  = (1 << 1) | 1,
    REL_MAX_EDGES = SPAN_PLACES       /* 64 */
};

typedef struct {
    size_t slot_id;
    size_t unit;
    size_t tax_facet;
    size_t scope_depth;
    size_t scope_id;
    size_t origin_pos;
    size_t last_pos;
    size_t hits;
    size_t arg_ord;
    bool is_temp;
    bool alive;
} RelSlot;

typedef struct {
    size_t src_slot;
    size_t dst_slot;
    size_t src_id;
    size_t dst_id;
    size_t rel_unit;
    size_t rel_facet;
    size_t hand_parity; /* REL_PAR_FWD | REL_PAR_REV | REL_PAR_TEMP | REL_PAR_BIND */
    size_t arg_ord;
    size_t scope_id;
    size_t origin_pos;
    bool alive;
} RelEdge;

typedef struct {
    RelSlot *slots;
    RelEdge edges[REL_MAX_EDGES];
    size_t n_slots, slots_cap;
    size_t n_edges;
    size_t next_slot_id;
    size_t clock;
    size_t clause_arg_ord;
    size_t clause_last_slot;
    size_t clause_rel_unit;
    size_t clause_rel_facet;
    bool clause_bind_pending;
    size_t units_seen;
    /* Co-wired inline observables */
    size_t obs_edges_born;
    size_t obs_role_queries;
    size_t obs_role_hits;
    size_t obs_role_disambig;
    size_t obs_chiral_asym;
    size_t obs_scope_exports;
} RelFrame;

/* Exact ContinuationEvidence [L(H), U(H)] + WithdrawalRadius multi-place diagonal per operator. */
typedef struct {
    Evidence ev;
    size_t lower_hits, upper_hits, missed, diag, last_place, place_hits;
} ResOpEv;

/* H.0216 exact Gaussian-rational Z[i] amplitude (zero signed types!). */
typedef unsigned __int128 ResWide;
typedef struct { ResWide mag; bool neg; } ResGS;
typedef struct { ResGS re, im; } ResGComp;
typedef struct { const size_t *q; size_t k; ResGComp u; } ResPhaseChart;

/* Millman meet confusion heat across 7 organ pairs (cooled ONLY by real deposits). */
enum : size_t { MILL_L0_UPPER = 0, MILL_L0_COSET, MILL_L0_SCOPE, MILL_L0_SHAPE, MILL_MACRO_PIN, MILL_CLOSE_PIN, MILL_ARCH_MEMBRANE, MILL_PAIRS };
typedef struct {
    size_t heat_q16;
    size_t heat_peak_q16;
    size_t dwell_steps;
    size_t deposits;
} ResMillman;

typedef struct {
    bool enabled, built, prompt_anchored, live_ready, target_dirty;
    bool last_up_active, last_has_ord, last_has_str, up_cached, anchor_last_valid;
    bool ablate_lv2, ablate_lv3, ablate_basin, ablate_coset, ablate_scope, ablate_slots; /* runtime-only ablations (not serialized) */
    bool ablate_phase, ablate_turn_damp, ablate_smith_j; /* Phase v4.D runtime-only ablations (not serialized) */
    bool cut_sr_open_trig;        /* runtime CutSR state from ShapeEngine (not serialized) */
    size_t cut_sr_echo_damp_q16;  /* Q16 contact-echo multiplier on CUT_OPEN_TRIG (0 = un-damped) */
    bool smith_have;              /* runtime SmithState mirror from PinStack (not serialized) */
    size_t smith_tpow_q16, smith_spiral_out_streak, smith_open_pins;

    /* Equation 1: Lubricated Macroscopic Sheet Transport & Two-Scale Macro Basins */
    size_t n_sheets, n_ports, n_units, n_cosets, eps_den, n_macro, n_macro_u, idle_unit;
    size_t *w_prior, *mu_unit, *mu_live, *mu_prompt;
    size_t *p_sheet_first, *p_glob_sym, *p_glob_first;
    size_t *p_coset_first, *p_coset_prior, *p_coset_glob_first;
    bool *coset_port_seen, *macro_port_abs;
    size_t *basin_of, *w_macro_prior, *mu_macro, *mu_macro_prompt, *p_macro_first;
    size_t *macro_u_row, *macro_log_q16, *macro_lik_tmp;
    unsigned short *macro_lik;
    Phrase phrase;

    /* Equation 2: Age-0 + Prefix-Conditioned 3-Channel Doob-Telescope Cache */
    size_t *up_ord_unit, *up_ord_cells, up_ord_n, up_ord_cap, up_ord_tot;
    size_t *up_str_unit, *up_str_cells, up_str_n, up_str_cap, up_str_tot;
    size_t up_w_low, up_w_ord, up_w_str, *last_low_p, *last_ord_p, *last_str_p, last_up_np;

    /* Equation 2 Chart 4: Fibered Live Pointed Levy-Area Contact */
    Live live;
    size_t *coarse_ops, n_coarse_ops, coarse_ops_cap, live_places, live_k;
    size_t live_coincide, live_rest, live_first_ent, live_trained_eps, op_lm_th;
    ResOpEv *coarse_ev;
    ResOpPair *op_unit_map, *op_coset_map, *op_close_map;
    size_t n_op_unit, n_op_coset, n_op_close;
    size_t *ep_units, ep_len, ep_cap, *rel_pool, rel_pool_n, rel_pool_cap, *rel_off, n_rel_eps, rel_off_cap;
    size_t target_unit, close_unit, trail_rest_sym, target_cert_q16, emp_obs, emp_sw;

    /* Telemetry, Closed-Mode Macro Pins & Runtime Chords/Anchors + Unified RelFrame */
    size_t *pin_macro, pin_macro_n, pin_macro_cap, poison_run, poison_events;
    size_t interf_pos_q16, interf_neg_q16, cancel_ports;
    ResMillman millman[MILL_PAIRS];
    size_t gamma_turn_q16, last_h_meet_q16;
    size_t *prev_mu_macro, *prev_dv_mag, prev_macro_n;
    bool *prev_dv_neg;
    size_t flock_steps, flock_jsd_sum_q16, l_tpow_min_q16, steps_applied, contact_hits, upper_hits;
    size_t sheet_switches, last_sheet, reset_gen;
    size_t anchors[SPAN_PLACES >> 1], anchor_cnt[SPAN_PLACES >> 1], anchor_next[SPAN_PLACES >> 1];
    size_t n_anchors, anchor_last_idx;
    RelFrame frame;

    /* Runtime-only reusable scratch buffers (0 alloc/free per byte in resonance_apply). */
    size_t sc_np_cap, sc_sp_cap, sc_up_cap, sc_vec_cap, sc_qcos_cap, sc_sw_cap;
    size_t *sc_p_base, *sc_cons, *sc_env, *sc_cand, *sc_p0, *sc_pm, *sc_qc, *sc_qcos, *sc_cf_p;
    void *sc_cw_buf, *sc_acc, *sc_p0_w, *sc_cw, *sc_vec_mt, *sc_cf_w, *sc_sw;
    size_t *sc_csp, *sc_tsp, *sc_ord_k, *sc_str_k, *sc_vec_mu, *sc_lik, *sc_anc_mu;
} FiberedResonance;

void resonance_init(FiberedResonance *r);
void resonance_free(FiberedResonance *r);
void resonance_invalidate(FiberedResonance *r);
void resonance_reset(FiberedResonance *r);

void resonance_rebuild(struct Holarchy *h);
void resonance_ensure(struct Holarchy *h);

void resonance_observe_sym(struct Holarchy *h, size_t sym);
void resonance_observe_unit(struct Holarchy *h, size_t unit, bool from_say);

/* ScopeTable -> RelFrame promotion / retirement hook on balanced scope close C_l. */
size_t rel_frame_close_scope(RelFrame *rf, size_t closed_scope_id, size_t parent_scope_id,
                             size_t parent_depth, size_t *retired_out, size_t *export_kind_out);
void rel_frame_bind_temp(RelFrame *rf, size_t unit, size_t tax_facet, size_t scope_depth,
                         size_t scope_id, bool is_temp, bool count_obs);
void rel_frame_seed_unit(struct Holarchy *h, size_t unit, size_t cid, bool count_obs);
void rel_frame_free(RelFrame *rf);
void rel_frame_copy(RelFrame *dst, const RelFrame *src);
void rel_frame_reset_live(RelFrame *rf);

void resonance_apply(void *self, const Simplex *s, size_t *drive);
bool adelic_couple_faces(struct Holarchy *h, const Simplex *s, ResWide *gc_w, const size_t *p_base,
                         const size_t *p_glob, const size_t *cons, size_t np, size_t W);
void resonance_io(Io *io, struct Holarchy *h);
size_t resonance_withdrawal_radius(size_t F, size_t f, size_t N, size_t V, size_t D);
size_t resonance_vocation_compromise(size_t k1, size_t k2, size_t a1, size_t a2);
size_t res_turn_damp_compromise(size_t k_cur, size_t k_pin, size_t a_cur, size_t a_pin,
                                size_t h_meet_q16, size_t gamma_turn_q16, bool ablate_turn_damp);
void res_phase_encode(size_t q, size_t W, size_t *a_out, size_t *r_out);
ResWide res_phase_superpose(const ResPhaseChart *charts, size_t G, size_t np, size_t W,
                            ResWide *out_w, size_t *cancel_out, size_t *pos_q16_out,
                            size_t *neg_q16_out, bool clamp_anti);
size_t res_millman_meet_q16(const size_t *a, const size_t *b, size_t n, size_t W);
void res_millman_observe(FiberedResonance *r, size_t pair_id, size_t h_meet_q16);
void resonance_record_deposit(struct Holarchy *h, size_t pair_id);
void resonance_set_smith(FiberedResonance *r, size_t tpow_q16, size_t spiral_out_streak, size_t open_pins);
bool resonance_op_certified(const FiberedResonance *r, size_t op);
bool resonance_pair_certified(const FiberedResonance *r, size_t open_u, size_t close_u);
size_t resonance_macro_prompt_support(const FiberedResonance *r, size_t unit, size_t wave);
size_t resonance_stem_unit(const struct Holarchy *h, size_t u, size_t *trail_out);

#endif
