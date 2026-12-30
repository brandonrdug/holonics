/* resonance.h: Modality-agnostic Fibered Lubricity + Grand Canonical Cross-Partial Resonance.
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
 */
#ifndef HOLARCHY_RESONANCE_H
#define HOLARCHY_RESONANCE_H

#include "holarchy/runs.h"
#include "hold/hold.h"
#include "simplex/simplex.h"
#include "transport/transport.h"

struct Holarchy;

typedef struct {
    size_t open_key;
    size_t close_unit;
    size_t hits;
    size_t total;
} ResOpPair;

/* Exact ContinuationEvidence [L(H), U(H)] + WithdrawalRadius multi-place diagonal per operator. */
typedef struct {
    Evidence ev;
    size_t lower_hits;
    size_t upper_hits;
    size_t missed;
    size_t diag;
    size_t last_place;
    size_t place_hits;
} ResOpEv;

typedef struct {
    size_t seq[CHAR_BIT];
    size_t len, pos, weight, level;
} ResChord;

typedef struct {
    bool enabled;
    bool built;

    /* Equation 1: Lubricated Macroscopic Sheet Transport (unit clock, Dirichlet-shrunk) */
    size_t n_sheets;          /* B = h->hold.n_cls (or 1 when unsplit) */
    size_t n_ports;           /* cached lv[0].m.n_ports */
    size_t n_units;           /* cached lv[0].n_units */
    size_t n_cosets;          /* cached h->cosets.n_cosets */
    size_t eps_den;           /* critical lubricity denominator tau_sheet (eps = 1 / eps_den) */
    size_t *w_prior;          /* [B] stationary sheet prior, sums to W */
    size_t *mu_unit;          /* [B] conserved sheet wave at last closed unit, sums to W */
    size_t *mu_live;          /* [B] mirror of mu_unit (maintained for telemetry parity) */
    size_t *mu_prompt;        /* [B] prompt-anchored sheet basin (anti-self-poisoning during say) */
    size_t *p_sheet_sym;      /* [B * n_ports] per-sheet interior symbol base (Dirichlet-shrunk) */
    size_t *p_sheet_first;    /* [B * n_ports] per-sheet unit-start symbol base (Dirichlet-shrunk) */
    size_t *p_sheet_coset;    /* [B * n_cosets] per-sheet coset base for unseen-unit carry */
    size_t *p_glob_sym;       /* [n_ports] global stationary symbol ground P_bar_sym */
    size_t *p_glob_first;     /* [n_ports] global stationary unit-start ground P_bar_first */
    size_t *p_glob_coset;     /* [n_cosets] global stationary coset ground */

    /* Two-Scale Macroscopic Sheet Coagulation (Solve et Coagula: dynamic M = O(sqrt(B)) basins) */
    size_t n_macro;           /* dynamic coagulated macroscopic basins (0 if uncoagulated) */
    size_t *basin_of;         /* [B] fine shard b -> macro basin m */
    size_t *w_macro_prior;    /* [M] stationary macro basin prior, sums to W */
    size_t *mu_macro;         /* [M] slow macroscopic basin wave, sums to W */
    size_t *mu_macro_prompt;  /* [M] prompt-anchored macro basin (anti-self-poisoning during say) */
    bool prompt_anchored;
    size_t *p_macro_first;    /* [M * n_ports] coagulated macro unit-start base */
    size_t *macro_u_row;      /* [n_units] dense row index (0..n_macro_u-1, or NONE if neutral) */
    unsigned short *macro_lik;/* [n_macro_u * M] Q11 bilateral (presence+absence) normalized L_m(u) */
    size_t n_macro_u;
    size_t *macro_log_q16;    /* [M] precomputed chart_log2_ratio self-information bits (0 bignums/byte) */
    size_t *macro_lik_tmp;    /* [M] reusable scratch for dynamic M (zero fixed stack cap) */
    Phrase phrase;            /* Stage 35: Impedance role-compatible structural phrase buffer */

    /* Compatibility stub: unified with h->coset_m (always empty; kept for external readers). */
    Simplex quot_m;
    size_t idle_unit;         /* statistically dominant neutral/idle unit (NONE if none) */
    bool quot_ready;

    /* Equation 2 Chart 2b: Age-0 + Prefix-Conditioned 3-Channel Doob-Telescope Cache */
    size_t *up_ord_unit;      /* cached top-K ordered face candidates from lv[1]/lv[2] */
    size_t *up_ord_cells;
    size_t up_ord_n, up_ord_cap, up_ord_tot;
    size_t *up_str_unit;      /* cached top-K recent-stretch candidates from lv[1] (echo-guarded) */
    size_t *up_str_cells;
    size_t up_str_n, up_str_cap, up_str_tot;
    size_t up_w_low, up_w_ord, up_w_str; /* exact per-word 3-channel Bayesian evidence (sum == W) */
    size_t *last_low_p;       /* previous step Q_low probability per port */
    size_t *last_ord_p;       /* previous step Q_ord probability per port */
    size_t *last_str_p;       /* previous step Q_str probability per port */
    size_t last_up_np;
    bool last_up_active;
    bool last_has_ord;
    bool last_has_str;
    bool up_cached;           /* true once mid-unit post-sep upper cache is populated */

    /* Equation 2 Chart 4: Single compact Fibered Live Pointed Levy-Area Contact (src/transport/live.c) */
    Live live;                /* post-operator entity return receptor (fine cosets) */
    size_t *coarse_ops;       /* distinct closing-operator unit IDs certified via Mode-1 audit */
    ResOpEv *coarse_ev;       /* [L(H), U(H)] + WithdrawalRadius multi-place evidence per coarse_ops[i] */
    size_t n_coarse_ops, coarse_ops_cap;
    size_t live_places;       /* number of distinct Hold places scanned during build_live */
    size_t live_k;            /* coset count K captured when Live was built */
    size_t live_coincide;     /* landmark ID for recurrence coincidence */
    size_t live_rest;         /* landmark ID for episode/clause rest boundary */
    size_t live_first_ent;    /* first non-landmark candidate entity/operator slot ID */
    size_t live_trained_eps;  /* episodes trained into Live */
    size_t op_lm_th;          /* learned scale-invariant operator landmark threshold (min_op_cnt / 2) */
    ResOpPair *op_unit_map;   /* observed (open_unit -> dominant close_unit) pairs */
    size_t n_op_unit;
    ResOpPair *op_coset_map;  /* observed (open_coset -> dominant close_unit) pairs */
    size_t n_op_coset;
    ResOpPair *op_close_map;  /* observed (close_op -> dominant post-return boundary sep) pairs */
    size_t n_op_close;
    size_t *ep_units;         /* ephemeral current prompt/reply unit episode buffer */
    size_t ep_len, ep_cap;
    size_t *rel_pool;         /* persisted L0-unit relational exemplars (survives Hold rolling window) */
    size_t rel_pool_n, rel_pool_cap;
    size_t *rel_off;          /* [n_rel_eps + 1] offsets into rel_pool */
    size_t n_rel_eps, rel_off_cap;
    size_t target_unit;       /* active Fibered Live / Crossing pointed target unit (NONE if none) */
    size_t close_unit;        /* active Fibered Live excursion closer unit (NONE if none) */
    size_t target_cert_q16;   /* GenerativeFlock certainty stiffness in [0, 2^16] */
    bool live_ready;
    bool target_dirty;        /* lazy recompute flag: avoids running live_trace during bulk hearing */
    size_t emp_obs, emp_sw;   /* live empirical scattering observations & wall switches */

    /* Read-only telemetry & Epoch 2 Flock / closed-mode pin integration */
    bool use_coset_m;         /* Epoch 2: unify quot_m with h->coset_m (zero duplicate quotient Simplex) */
    size_t *pin_macro;        /* [M] non-decaying closed-mode harmonic pin amplitudes across intervening bytes */
    size_t pin_macro_n;
    size_t pin_macro_cap;
    size_t poison_run;        /* consecutive low-support content units before releasing pin_macro */
    size_t flock_steps;       /* steps resolved via L18 precision-weighted Pythagorean Flock consensus */
    size_t flock_jsd_sum_q16; /* cumulative Flock mutual-loss JSD_pi(p) in Q16 bits */
    size_t l_tpow_min_q16;    /* minimum inter-level impedance power transmission Tpow (Q16) */
    size_t steps_applied;
    size_t contact_hits;
    size_t upper_hits;
    size_t sheet_switches;
    size_t last_sheet;
    size_t reset_gen;

    /* Epoch 3.4 runtime-only (NOT serialized in athena-state-f): aligned L3->L0 chords & >128-unit anchors */
    ResChord chords[CHAR_BIT];
    size_t n_chords;
    size_t chord_last_ep_len;
    size_t chord_last_unit;
    size_t chord_hits;
    size_t anchors[SPAN_PLACES >> 1];
    size_t anchor_cnt[SPAN_PLACES >> 1];
    size_t anchor_next[SPAN_PLACES >> 1];
    size_t n_anchors;
    size_t anchor_last_idx;
    bool anchor_last_valid;

    /* Runtime-only ablation flags (NOT serialized in holon-state-1). */
    bool ablate_lv2, ablate_lv3, ablate_basin;

    /* Runtime-only reusable scratch buffers (0 alloc/free per byte in resonance_apply). */
    size_t sc_np_cap, sc_sp_cap, sc_up_cap, sc_vec_cap;
    size_t *sc_p_base, *sc_cons, *sc_env, *sc_cand, *sc_p0, *sc_pm, *sc_qc;
    void *sc_cw_buf, *sc_acc, *sc_p0_w, *sc_cw;
    size_t *sc_csp, *sc_tsp, *sc_ord_k, *sc_str_k;
    void *sc_vec_mt;
    size_t *sc_vec_mu, *sc_lik, *sc_anc_mu;
} FiberedResonance;

void resonance_init(FiberedResonance *r);
void resonance_free(FiberedResonance *r);
void resonance_invalidate(FiberedResonance *r);
void resonance_reset(FiberedResonance *r);

void resonance_rebuild(struct Holarchy *h);
void resonance_ensure(struct Holarchy *h);

void resonance_observe_sym(struct Holarchy *h, size_t sym);
void resonance_observe_unit(struct Holarchy *h, size_t unit, bool from_say);

void resonance_apply(void *self, const Simplex *s, size_t *drive);
size_t resonance_propose_units(struct Holarchy *h, size_t pending_u, bool sep_only,
                               size_t *out_u, size_t *out_w, size_t cap);
void resonance_io(Io *io, struct Holarchy *h);
size_t resonance_withdrawal_radius(size_t F, size_t f, size_t N, size_t V, size_t D);
size_t resonance_vocation_compromise(size_t k1, size_t k2, size_t a1, size_t a2);
bool resonance_op_certified(const FiberedResonance *r, size_t op);
bool resonance_pair_certified(const FiberedResonance *r, size_t open_u, size_t close_u);
size_t resonance_macro_prompt_support(const FiberedResonance *r, size_t unit, size_t wave);

#endif
