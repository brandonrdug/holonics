/* geom_audit.h: Zero-float, exact-integer geometric & diffusion microscope (Stage 34).
 *
 * Instantiates six proved Lean 4 mathematical families directly over live/saved Athena states
 * and unit-testable synthetic complexes (zero floats, zero signed types, zero bare literals > 1):
 *   G1. Discrete Hodge-Stokes Split (HodgeReceiver, HodgeTime, DiscreteHodge, FaceCurrents, Dirac)
 *   G2. Schur / Dirichlet-to-Neumann Elimination (Objects/Membrane, DtNTubeTower)
 *   G3. Oriented Face Chirality, Kunneth 4-Cycle Rank & 3-Way Interaction I_3 (FacesOnCycles, ChartSubmodularity)
 *   G4. Empirical Renewal Zeta, Two-Term Curvature & Collatz-Wielandt Pole Bracket (Zeta, ReturnScales, ZetaConstitutiveBounds)
 *   G5. Adelic Ultrametric Depth Shells, Carry Cocycle, Farey Clock-Lock & Reduced-Count PlaceLedger
 *   G6. Background-Contour Omission Log-Odds, Inflection-Driven Scattering & Empirical tau_scat
 */
#ifndef ATHENA_GEOM_AUDIT_H
#define ATHENA_GEOM_AUDIT_H

#include "athena/athena.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

enum {
    GEOM_MAX_V = 1 << (1 + 1 + 1 + 1 + 1),      /* 32: tractable mesoscopic complex ceiling */
    GEOM_MAX_DEPTH = 1 << (1 + 1 + 1 + 1),      /* 16: ultrametric depth shells */
    GEOM_TRACE_N = 1 << (1 + 1 + 1),            /* 8: exact integer transfer-matrix traces tr(M^n) */
    GEOM_MAX_LV = 1 << (1 + 1 + 1)              /* 8: hierarchy levels for constitutive profile */
};

/* G1: Discrete Hodge-Stokes decomposition on directed transition complex (V, E, F). */
typedef struct {
    size_t n_v, n_e, n_f, components;
    size_t rank_d0, rank_d1, betti_1;
    size_t div_energy_q16;         /* ||d0^T J||^2 / ||J||^2 (Q16): open boundary leakage */
    size_t total_energy_hi;        /* raw scaled ||J||^2 (high word) */
    size_t exact_grad_share_q16;   /* ||J_grad||^2 / ||J||^2 (Q16): reversible exact carrier */
    size_t coexact_curl_share_q16; /* ||J_curl||^2 / ||J||^2 (Q16): contractible local production */
    size_t harmonic_share_q16;     /* ||J_harm||^2 / ||J||^2 (Q16): Betti-1 interior memory loops */
    size_t sym_share_q16;          /* ||J + J^T||^2 / (||S||^2 + ||A||^2) (Q16) */
    size_t anti_share_q16;         /* ||J - J^T||^2 / (||S||^2 + ||A||^2) (Q16) */
    size_t orth_grad_curl_q16;     /* |<J_grad, J_curl>| / ||J||^2 (Q16, target 0) */
    size_t orth_grad_harm_q16;     /* |<J_grad, J_harm>| / ||J||^2 (Q16, target 0) */
    size_t orth_curl_harm_q16;     /* |<J_curl, J_harm>| / ||J||^2 (Q16, target 0) */
    size_t n_tri_cycles;           /* bidirectional 3-cycles tested */
    size_t reversibility_breaks;   /* 3-cycles with T_ij*T_jk*T_ki != T_ik*T_kj*T_ji */
    size_t max_cycle_affinity_q16; /* max |lg16(fwd) - lg16(rev)| in Q16 bits */
} GeomHodge;

/* G2: Exact Schur / Dirichlet-to-Neumann boundary reduction (Objects/Membrane, DtNTubeTower). */
typedef struct {
    size_t n_total, n_boundary, n_interior, neck_rank;
    size_t max_row_sum_err_q16;    /* max_i |sum_j Lambda_ij| (target 0) */
    size_t max_sym_err_q16;        /* max_{ij} |Lambda_ij - Lambda_ji| (target 0) */
    size_t energy_full_q16;        /* u^T L u for harmonic extension u */
    size_t energy_dtn_q16;         /* u_b^T Lambda_DN u_b */
    size_t energy_err_q16;         /* |energy_full - energy_dtn| (target 0) */
    size_t eff_cond_q16;           /* mean diagonal boundary conductance */
} GeomDtN;

/* G3: Oriented face chirality, Kunneth 4-cycle interaction rank & 3-way cumulant I_3. */
typedef struct {
    size_t triples_total;
    size_t chirality_q16;          /* sum |n(u,v,w)-n(u,w,v)| / sum (n+n') in Q16 */
    size_t squares_total;
    size_t squares_nonzero;
    size_t mean_abs_square_q16;    /* mean |G(x,y)-G(x',y)-G(x,y')+G(x',y')| */
    size_t kunneth_rank;           /* exact F_{2^61-1} rank of doubly-centered cross(G) */
    size_t i3_mag_q16;             /* |I_3(X;Y;Z)| in Q16 bits */
    bool i3_neg;                   /* true => 3-way synergy/frustration (I_3 < 0) */
} GeomFaceKunneth;

/* G4: Empirical renewal zeta, two-term renewal_curvature & Collatz-Wielandt pole bracket. */
typedef struct {
    size_t n_states, returns_completed, returns_open;
    size_t survival_K_q16;         /* K = completed / (completed + open) in Q16 */
    size_t mean_tau_q16;           /* E[tau] in Q16 ticks */
    size_t var_tau_q16;            /* Var(tau) in Q16 ticks^2 */
    size_t curv_within_q16;        /* K/(1-K) * Var(tau) in Q16 */
    size_t curv_repeat_q16;        /* K/(1-K)^2 * E[tau]^2 in Q16 */
    size_t renewal_resid_q16;      /* normalized L1 residual |V_t - (F*V)_t| / sum V_t */
    size_t trace_n[GEOM_TRACE_N];  /* exact tr(M^n) for n = 1..8 (saturated cleanly if huge) */
    size_t char_c1_mag, char_c2_mag;
    bool char_c1_neg, char_c2_neg; /* Newton det(I - T M) = 1 + c1 T + c2 T^2 + ... */
    size_t beta_lo_q4, beta_hi_q4; /* Collatz-Wielandt pole bracket [beta_-, beta_+] (Q4 bits^-1) */
    size_t peak_heat_cap_q16;      /* max_beta beta^2 I(beta) */
    size_t peak_heat_beta_q4;      /* argmax beta in Q4 */
    size_t freeze_wall_ratio_q16;  /* empirical I / freeze_wall_cap in Q16 */
} GeomZeta;

/* G5: Adelic ultrametric depth shells, carry cocycle, Farey clock-lock & reduced-count PlaceLedger. */
typedef struct {
    size_t n_depths;
    size_t shell_verts[GEOM_MAX_DEPTH];
    size_t shell_edges[GEOM_MAX_DEPTH];
    size_t shell_mass[GEOM_MAX_DEPTH];
    size_t shell_pool_loss_q16[GEOM_MAX_DEPTH]; /* depth-stratified pooling loss H_d (ReturnScales.hidden) */
    size_t coset_depth_max;
    size_t coset_sim_triples, coset_sim_violations;
    size_t farey_p, farey_q, farey_unimod_det;  /* lv0/lv1 clock convergent (exact |p*q'-q*p'|==1) */
    size_t carry_events, carry_laps, carry_noncoboundary_cert;
    size_t place_pairs;
    size_t mean_arch_lg_q16, mean_fin_lg_q16;   /* reduced natural transition odds c_ij/c_ji only! */
} GeomAdelic;

/* G6: Background-contour omission log-odds, inflection scattering & empirical constitutive impedance. */
typedef struct {
    size_t n_sheets_audited;
    size_t present_lift_q16;       /* mean L_+ foreground lift per sheet (Q16 bits) */
    size_t omission_odds_q16;      /* mean L_0 absence-contour log-odds from cl->absent (Q16 bits) */
    size_t n_levels;
    size_t speed_q16[GEOM_MAX_LV];
    size_t perm_q16[GEOM_MAX_LV];
    size_t induct_q16[GEOM_MAX_LV];
    size_t impedance_q16[GEOM_MAX_LV];
    size_t power_trans_q16[GEOM_MAX_LV];
    /* Passage-level streaming contour vs inflection scattering (filled by geom_audit_passage). */
    size_t p_steps, p_contour_steps, p_inflect_steps;
    size_t p_omission_events, p_omission_bits_q16;
    size_t p_mean_slip_q16, p_slip_over_eps;
    size_t p_scat_infl_offdiag_q16, p_scat_cont_offdiag_q16;
    size_t p_emp_tau_scat;         /* empirical median post-inflection relaxation length */
    size_t p_within_I_q16, p_between_var_mu_q16, p_realized_var_h_q16, p_adaptive_save_pm;
} GeomContour;

/* G7 (Epoch 2): Multi-radix Normality, Cut-Current Defect & Signed 3-Way Synergy I_3 (NormalPhases, WindowTest). */
typedef struct {
    size_t n_bytes;
    size_t byte_h1_q16;                   /* 1-byte marginal entropy H_1 in Q16 bits (max 8 * 2^16) */
    size_t cut_defect_q16;                /* max normalized cut-current |N*C(aw)-C(a)C'(w)|/N^2 in Q16 */
    size_t bit_h1_q16[GEOM_TRACE_N];      /* per-bit-plane H_1 in Q16 bits (8 bit-planes) */
    size_t lag_mi_q16[GEOM_TRACE_N];      /* lag-tau mutual information for tau in {1,2,4,8,16,32,64,128} */
    size_t nib_i3_12_mag_q16;             /* |I_3(nib_t; nib_{t+1}; nib_{t+2})| in Q16 bits */
    bool nib_i3_12_neg;                   /* true => synergistic (I_3 < 0) */
    size_t nib_i3_24_mag_q16;             /* |I_3(nib_t; nib_{t+2}; nib_{t+4})| in Q16 bits */
    bool nib_i3_24_neg;
    size_t lonib_i3_12_mag_q16;           /* low-nibble 3-way |I_3| in Q16 bits */
    bool lonib_i3_12_neg;
} GeomNormal;

/* G8 (Epoch 2): Counterfactual Prompt-Swap Persistence d_TV(tau) across 8 dyadic taps {0,1,3,7,15,31,63,127}. */
typedef struct {
    size_t n_taps;
    size_t taps[GEOM_TRACE_N];
    size_t raw_tv_q16[GEOM_TRACE_N];      /* bare L0 Simplex d_TV(tau) in Q16 */
    size_t res_tv_q16[GEOM_TRACE_N];      /* full Holarchy + Resonance d_TV(tau) in Q16 */
} GeomPersist;

/* G9 (Epoch 2): Return-Period Entropy & Rational Mode-Locking Diagnostics. */
typedef struct {
    size_t n_units;
    size_t returns_total;
    size_t ret_h_q16;                     /* return-lag Shannon entropy H(tau) in Q16 bits */
    size_t lock_le4_q16;                  /* fraction of returns with lag <= 4 in Q16 */
    size_t dom_lag1, dom_lag2;            /* two dominant return lags */
    size_t dom_p, dom_q;                  /* Farey convergent of dom_lag1 / dom_lag2 */
} GeomLock;

/* G10 (Epoch 3.2): Partition-Entropy Chart Metric, Finite Flag Meet-Pairing & Sorted Quorum (PartitionFlagMetric.lean). */
typedef struct {
    size_t n_obs, h_f_q16, h_g_q16, h_fg_q16, chart_defect_q16, var_info_q16;
    size_t flag_pair_rk, quorum_half_rk;
    bool is_chart;
} GeomPartFlag;
/* G11 (Epoch 3.2): Local-Global Place Height Split & Liouville Coincidence Conservation (LiouvillePlaceConservation.lean). */
typedef struct {
    size_t n_places, height_tot_q16, sum_loc_q16, hid_q16, hid_share_pm;
    size_t liouville_pairs, liouville_cert_eq, liouville_max_exc_q16;
} GeomLiouville;
/* G12 (Phase v4.D): Live Gaussian-rational Smith Chart (SmithChart.lean). */
typedef struct {
    size_t gre_mag_pm, gim_mag_pm;
    bool gre_neg, gim_neg;
    size_t tpow_pm, vswr_q8, rho_q16;
    size_t winding_pos, winding_neg;
    size_t halt_dist_q16, spiral_contract_pm, cross_basin_tpow_pm;
    size_t open_pole_gap_q16, renewal_peak_gamma_q16;
    size_t skew_redirects, lift_w, lift_s;
} GeomSmith;

/* G13 (Phase v4.D): Port-Hamiltonian Onsager gap, PartitionedHodgeEnergy & ScopeTable Max-Principle. */
typedef struct {
    size_t onsager_gap_q16;
    size_t max_edge_artanh_q16;
    size_t cut_div_q16;
    size_t cut_cross_a_mag, cut_cross_b_mag;
    bool cut_cross_a_neg, cut_cross_b_neg;
    size_t max_princ_ratio_q16;
    size_t n_edges_checked;
} GeomHodgeEnergy;

/* G14 (Phase v4.D): Symplectic beam diversity, rank loss, cycle orbit, lift vs face returns & Cayley norm. */
typedef struct {
    size_t beam_distinct[1 << (1 << 1)];
    size_t m61_rank_loss;
    size_t orbit_transient, orbit_period;
    size_t symp_area_ratio_q16;
    size_t face_returns, lift_returns;
    size_t biorth_defects, biorth_total;
    size_t skew_ratio_q16;
    size_t cayley_norm_err_q16;
} GeomSymp;

/* G15 (Phase v4.D): Analytic resonance chi^2, divergence & Ye GDF sensitivity. */
typedef struct {
    size_t base_chi2_q16, res_chi2_q16, div_res_q16, gdf_ratio_pm;
    size_t steps_eval;
} GeomAnalyticRes;

/* G16 (Phase v4.D): Basin dyadic perturbation slope, FLI, saddle dwell & leaf/core ratio. */
typedef struct {
    size_t eps_fp_q16[1 << (1 << 1)];
    size_t eps_ff_q16[1 << (1 << 1)];
    size_t slope_hat_q16[1 << (1 << 1)];
    bool slope_neg[1 << (1 << 1)];
    size_t fli_max_q16;
    size_t saddle_dwell_max;
    size_t leaf_core_ratio_q16;
} GeomBasin;

/* G17 (Phase v4.D): Live Info-Chemistry & Platonic spectral gap (Fiedler lambda_2). */
typedef struct {
    size_t coset_leaves, coset_coll, coset_metamers, coset_purity_pm, coset_cknna_pm;
    size_t rel_edges, rel_disambig, scope_portals, scope_splits, quot_tpow_pm;
    size_t millman_heat_max_q16, millman_deposits_tot, shape_canon, shape_sq_def_q16;
    size_t interf_cancel_ports, interf_pos_q16, interf_neg_q16, turn_gamma_q16;
    size_t fiedler_l2_q16, platonic_v;
} GeomInfoChem;

typedef struct {
    GeomHodge hodge_macro;
    GeomHodge hodge_coset;
    GeomHodge hodge_sparse;
    GeomHodge hodge_op[1 << (1 << 1)];
    size_t n_hodge_op;
    GeomDtN dtn_sheets;
    GeomFaceKunneth face_macro;
    GeomFaceKunneth face_coset;
    GeomZeta zeta_macro;
    GeomZeta zeta_coset;
    GeomAdelic adelic;
    GeomContour contour;
    GeomNormal normal;
    GeomPersist persist;
    GeomLock lock;
    GeomPartFlag part_flag;
    GeomLiouville liouville;
    GeomSmith smith;
    GeomHodgeEnergy hodge_energy;
    GeomSymp symp;
    GeomAnalyticRes analytic_res;
    GeomBasin basin;
    GeomInfoChem info_chem;
} GeomReport;

/* Unit-testable zero-float primitives (locked against Lean 4 theorems in face_read.c). */
void geom_hodge_analyze(size_t n_v, const size_t *T, bool fill_triangles, GeomHodge *out);
void geom_hodge_commuting(size_t n_v, const size_t *row_off, const size_t *col_idx, const size_t *val, GeomHodge *out);
void geom_hodge_operator(const Simplex *s, size_t max_v, GeomHodge *out);
void geom_dtn_analyze(size_t n_v, const size_t *W_sym, size_t n_b, const size_t *u_b_q16, GeomDtN *out);
void geom_kunneth_matrix(size_t rows, size_t cols, const size_t *G_q16, GeomFaceKunneth *out);
void geom_zeta_returns(const size_t *F_hist, const size_t *V_hist, size_t max_lag, size_t open_cnt, GeomZeta *out);
void geom_zeta_matrix(size_t d, const size_t *M, GeomZeta *out);
void geom_farey_convergent(size_t num, size_t den, size_t max_q, size_t *p_out, size_t *q_out, size_t *det_out);

/* Full read-only checkpoint & passage geometric audit over any saved/live Athena state. */
void geom_audit_state(const Athena *a, GeomReport *out);
void geom_audit_passage(Athena *a, const unsigned char *prompt, size_t plen,
                        const unsigned char *cont, size_t clen, GeomReport *rep);
void geom_audit_normal(const unsigned char *buf, size_t n, GeomNormal *out);
void geom_audit_persist(Athena *a, const unsigned char *pr_a, size_t la,
                        const unsigned char *pr_b, size_t lb,
                        const unsigned char *neutral, size_t ln, GeomPersist *out);
void geom_audit_lock(const size_t *units, size_t n, GeomLock *out);
void geom_partition_flag_analyze(size_t nf, size_t ng, const size_t *f_seq, const size_t *g_seq, size_t n, GeomPartFlag *out);
void geom_liouville_analyze(size_t n_x, size_t n_p, const size_t *T, const GeomPartFlag *pf, GeomLiouville *out);
void geom_audit_write_tsv(const GeomReport *r, FILE *out, const char *label);

#endif
