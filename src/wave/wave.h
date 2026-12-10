/* wave.h: the unified multi-scale wave-digital simplicial medium (docs/WAVE_MEDIUM.md).
 *
 * One integer, sign-symmetric, RNG-free law for discrete port streams (text), continuous temporal wave fields (audio), and framed
 * spatial wave fields (images). Every bipolar wave quantity is an unsigned opposing pair (WavePair); annihilation of opposing halves
 * produces exact heat. Manifold periods and mode counts grow dynamically from the stream's own wave coherence and annihilation heat.
 * Dense interior cavity heat sweeps and multi-lag resonance sweeps run identically on the processor and the card (wave.card.c).
 */
#ifndef WAVE_H
#define WAVE_H

#include "card/card.h"
#include "number/number.h"
#include "simplex/simplex.h"

#include <stdbool.h>
#include <stddef.h>

/* ---- Opposing-flux wave algebra (zero privileged sign) ------------------------------------------------------------------- */

typedef struct {
    size_t fore, back;
} WavePair;

static inline WavePair wp_zero(void) { return (WavePair){0, 0}; }
static inline WavePair wp_fore(size_t m) { return (WavePair){m, 0}; }
static inline WavePair wp_back(size_t m) { return (WavePair){0, m}; }
static inline WavePair wp_flip(WavePair a) { return (WavePair){a.back, a.fore}; }

static inline WavePair wp_cancel(WavePair a, size_t *heat) {
    size_t c = a.fore < a.back ? a.fore : a.back;
    if (heat) *heat += c + c;
    return (WavePair){a.fore - c, a.back - c};
}

static inline WavePair wp_add(WavePair a, WavePair b, size_t *heat) {
    return wp_cancel((WavePair){a.fore + b.fore, a.back + b.back}, heat);
}

static inline WavePair wp_sub(WavePair a, WavePair b, size_t *heat) {
    return wp_add(a, wp_flip(b), heat);
}

static inline size_t wp_mag(WavePair a) {
    return a.fore >= a.back ? a.fore - a.back : a.back - a.fore;
}

static inline size_t wp_dist(WavePair a, WavePair b) {
    WavePair d = wp_sub(a, b, NULL);
    return d.fore + d.back;
}

static inline WavePair wp_mul_div(WavePair a, WavePair b, size_t den) {
    a = wp_cancel(a, NULL), b = wp_cancel(b, NULL);
    if (!den) return wp_zero();
    unsigned __int128 af = a.fore, ab = a.back, bf = b.fore, bb = b.back;
    unsigned __int128 f = af * bf + ab * bb;
    unsigned __int128 bk = af * bb + ab * bf;
    if (f >= bk) return (WavePair){(size_t)((f - bk) / den), 0};
    return (WavePair){0, (size_t)((bk - f) / den)};
}

static inline WavePair wp_scale_div(WavePair a, size_t num, size_t den) {
    a = wp_cancel(a, NULL);
    if (!den) return wp_zero();
    return (WavePair){(size_t)(((unsigned __int128)a.fore * num) / den),
                      (size_t)(((unsigned __int128)a.back * num) / den)};
}

static inline size_t wave_isqrt(unsigned __int128 n) {
    if (!n) return 0;
    unsigned __int128 x = n, y = (x + 1) >> 1;
    while (y < x) x = y, y = (x + n / x) >> 1;
    return (size_t)x;
}

/* ---- Card kernel operands (wave.c and wave.card.c) ----------------------------------------------------------------------- */

typedef struct {
    size_t n_modes, dim;
    size_t mode_fore, mode_back, mode_count; /* [n_modes * dim], [n_modes * dim], [n_modes] */
    size_t q_fore, q_back, weights;          /* [dim], [dim], [dim] (weight 0 masks a hole cell) */
    size_t out_heat;                         /* [n_modes] */
} WaveHeatOps;

typedef struct {
    size_t n_samples, max_lag;
    size_t u_fore, u_back;                   /* [n_samples] centered wave displacements */
    size_t out_same, out_opp;                /* [max_lag] lag = lane + 1 */
} WaveLagOps;

extern const CardLane wave_lanes[];

/* ---- Manifold geometry self-discovered from wave coherence --------------------------------------------------------------- */

typedef enum {
    WAVE_MANIFOLD_PORT = 0,       /* low displacement coherence: discrete boundary ports (text) */
    WAVE_MANIFOLD_CONTINUOUS = 1, /* smooth 1D temporal wave manifold (audio / timeseries) */
    WAVE_MANIFOLD_FRAMED          /* sharp turning-point lattice (P_row, P_frame): 2D/helical field (images) */
} WaveManifoldKind;

typedef struct {
    WaveManifoldKind kind;
    size_t v_lo, v_hi, mid;       /* observed stream bounds and equilibrium */
    size_t corr1_unit;            /* lag-1 coherence in [0..unit] */
    size_t p_row, p_frame;        /* discovered turning points (0 if none) */
    size_t unit;                  /* wave fixed-point unit Q = 1 << (CHAR_BIT + CHAR_BIT/2) */
} WaveManifold;

/* ---- Shared Interior Resonant Cavity (dense wave-mode bank + directed 1st/2nd waveguides) -------------------------------- */

typedef struct {
    size_t dst, count;
} WaveEdge;

typedef struct {
    size_t key0, key1;            /* (NONE, k1) for 1st-order; (k0, k1) for 2nd-order */
    size_t next_k1;               /* intrusive list of transitions sharing key1 (O(in-degree) lookup, zero hashing) */
    size_t edge_off, edge_len, edge_cap;
    Owed *owed;                   /* sigma-delta position per outgoing waveguide */
    size_t owed_cap;
} WaveTrans;

typedef struct {
    size_t dim, unit;
    size_t n_modes, mode_cap;
    size_t *m_fore, *m_back;      /* [mode_cap * dim] accumulated mode wave sums */
    size_t *m_count;              /* [mode_cap] absorption counts */
    size_t *mode_trans_head;      /* [mode_cap] intrusive head of transitions keyed by key1 */
    size_t *heat_buf;             /* [mode_cap] scratch heat output */

    WaveTrans *trans;             /* dynamically grown directed mode transition tables */
    size_t n_trans, trans_cap;
    WaveEdge *edges;
    size_t n_edges, edge_cap;
    size_t prev2, prev1;

    Card *card;                   /* optional GPU / card stand-in */
    bool card_full_dirty;
    size_t dirty_mode;            /* single modified mode row for O(D) incremental GPU sync (NONE if clean) */
    size_t d_mode_cap, d_dim_cap;
    size_t d_m_fore, d_m_back, d_m_count;
    size_t d_q_fore, d_q_back, d_weights, d_heat;
    size_t *q_f_buf, *q_b_buf, *q_w_buf; /* persistent host staging buffers (zero malloc per scan) */
} WaveCavity;

void wave_cavity_init(WaveCavity *c, size_t dim, size_t unit, Card *card);
void wave_cavity_free(WaveCavity *c);

/* Evaluate weighted L1 annihilation heat across all modes (on card if attached, else host). */
void wave_cavity_scan(WaveCavity *c, const WavePair *q, const size_t *weights, size_t *out_heat);

/* Absorb wave vector q: merge into minimum-heat mode if heat <= stress_thresh, else birth a new mode.
 * Records directed 1st/2nd-order transitions. Returns resonant/born mode index. */
size_t wave_cavity_absorb(WaveCavity *c, const WavePair *q, const size_t *weights, size_t stress_thresh, size_t *out_heat);

/* Read normalized wave profile of mode k into dst[0..dim-1]. */
void wave_cavity_profile(const WaveCavity *c, size_t k, WavePair *dst);

/* Deterministic sigma-delta step along learned 2nd/1st-order directed waveguides. */
size_t wave_cavity_step_free(WaveCavity *c, size_t k0, size_t k1);

/* ---- Bidirectional Time-Reversal Mirror + Simplicial Port Cavity (discrete streams / text) ------------------------------- */

typedef struct {
    size_t key, w;
} WaveSparse;

typedef struct {
    WaveSparse *in_e;
    size_t in_len, in_cap, in_tot;
    WaveSparse *out_e;
    size_t out_len, out_cap, out_tot;
} WavePortMode;

typedef struct {
    size_t unit;
    size_t n_ports, port_cap;
    size_t *port_sym, *port_v, *port_cnt;
    Owed *port_owed;
    size_t *sym_to_port, sym_map_cap; /* O(1) direct symbol->port map for compact symbols (zero hashing) */

    size_t n_v, v_cap;
    size_t *v_depth;
    WaveSparse **v_next;
    size_t *v_next_len, *v_next_cap, *v_tot;

    size_t n_faces, face_cap;
    size_t *f_u0, *f_u1, *f_tgt, *f_next_u0;
    size_t *v_u0_head;

    size_t *act, act_len, act_cap;
    size_t *nxt, nxt_len, nxt_cap;

    WavePortMode *modes;
    size_t n_modes, mode_cap;
    /* Reverse/forward sparse mode incidence lists: key = mode k, w = immutable slot index in out_e/in_e (O(1) lookup) */
    WaveSparse **sym_modes;
    size_t *sym_m_len, *sym_m_cap;
    WaveSparse **v_modes;
    size_t *v_m_len, *v_m_cap;

    size_t *flow_local, *flow_cav, *flow_comb, flow_cap;
    /* Generation-stamped sparse active-mode & active-port scratch: O(|touched|) even at 50k+ Scale-1 ports! */
    size_t *m_ex, *m_rev, *m_stamp, *m_touched, m_buf_cap, stamp_gen;
    size_t *p_stamp, *p_touched, p_gen;
    size_t total_heat;
} WavePortCavity;

void wave_port_init(WavePortCavity *p, size_t unit);
void wave_port_free(WavePortCavity *p);
void wave_port_reset(WavePortCavity *p);
size_t wave_port_ensure(WavePortCavity *p, size_t sym);

/* One unified step on discrete ports: world_sym != NONE listens & remodels by time-reversal collision;
 * world_sym == NONE leaves boundary free and writes deterministically by sigma-delta dealing. */
size_t wave_port_step(WavePortCavity *p, size_t world_sym, bool learn);

/* Two-phase free-boundary writing hooks so higher Holons can interfere constructively/destructively on p->flow_comb
 * before deterministic sigma-delta dealing and simplicial vertex advancement. */
void wave_port_prepare_flow(WavePortCavity *p);
size_t wave_port_commit_free(WavePortCavity *p);

/* Read current interior cavity port flux (pure wave-interference flow across ports). */
void wave_port_cavity_flow(WavePortCavity *p);

/* Two-sided gap repair: given left prefix and right suffix around an erased symbol/span,
 * finds the port maximizing constructive collision between forward wave and time-reversed right wave. */
size_t wave_port_repair_one(WavePortCavity *p, const size_t *left, size_t n_left, const size_t *right, size_t n_right);

/* ---- Fast Passive Wave Operators (Kelly-Lochbaum, Glottal Turning, Coprime Turbulence, 2D TLM + Parametron) -------------- */

/* Self-discover stream manifold geometry using wave_lag_resonance_sweep (on card if attached). */
WaveManifold wave_discover_manifold(const size_t *x, size_t n, size_t unit, Card *card);

/* Exact unsigned WavePair Schur-Levinson PARCOR reflection coefficients k[0..order-1], |k_m| < unit. */
void wave_schur_parcor(const WavePair *seg, size_t n, size_t order, size_t unit, WavePair *k_out);

/* Passive Kelly-Lochbaum analysis step on one sample; returns residual forward wave and updates b_state[0..order-1]. */
WavePair wave_kl_analyze_one(WavePair x, const WavePair *k, size_t order, size_t unit, WavePair *b_state);

/* Passive Kelly-Lochbaum synthesis step on one excitation sample; strictly BIBO-passive since |k_m| < unit. */
WavePair wave_kl_synth_one(WavePair exc, const WavePair *k, size_t order, size_t unit, WavePair *b_state);

/* Exact zero-DC smooth Rosenberg-derivative glottal wave on a Turning ring (0 <= phase < period). */
WavePair wave_glottal_pulse(size_t phase, size_t period, size_t unit);

/* Deterministic broadband unvoiced turbulence from dynamically generated coprime prime Turning rings (zero RNG). */
typedef struct {
    size_t n_rings;
    size_t *moduli, *strides, *at;
} WaveCoprimeBank;

void wave_coprime_init(WaveCoprimeBank *b, size_t n_rings, size_t min_prime);
void wave_coprime_free(WaveCoprimeBank *b);
WavePair wave_coprime_step(WaveCoprimeBank *b, size_t unit);

/* 2D renormalization restriction pi (stride x stride average), Huygens-TLM upsampling, and 2:1 parametric bistable lock. */
void wave_coarsen_2d(const size_t *frame, size_t w, size_t h, size_t stride, WavePair *coarse_out);
void wave_tlm_upsample_lock(const WavePair *coarse, size_t cw, size_t ch, size_t w, size_t h, size_t stride,
                            size_t peak, size_t lock_passes, size_t *out);

/* ---- Unified Top-Level Wave Medium (zero modality flags!) ---------------------------------------------------------------- */

typedef struct {
    size_t unit;
    Card *card;
    WaveManifold manifold;
    bool discovered;

    /* Shared cavities */
    WaveCavity cavity;      /* used by continuous & framed manifolds */
    WavePortCavity ports;   /* used by discrete port manifold */

    /* Continuous manifold state (audio / temporal wave) */
    size_t kl_order, packet_len, stress_thresh;
    size_t seed_k0, seed_k1;
    WavePair *kl_b;
    size_t total_packets, total_heat;

    /* Framed manifold state (2D/helical wave) */
    size_t coarse_stride, cw, ch;
} WaveMedium;

void wave_init(WaveMedium *m, Card *card);
void wave_free(WaveMedium *m);

/* Ingest any raw unsigned stream x[0..n-1]: self-discovers manifold, builds interior cavity & waveguides. */
void wave_ingest(WaveMedium *m, const size_t *x, size_t n);

/* Generate open-loop continuation of length n_out into out[0..n_out-1] (boundary free, zero learning). */
void wave_generate(WaveMedium *m, size_t *out, size_t n_out);

/* Two-sided 2D hole repair on an unseen framed sample using card-accelerated rim-weighted cavity scan + 2D TLM stitching. */
void wave_repair_frame_hole(WaveMedium *m, const size_t *frame, size_t r0, size_t r1, size_t c0, size_t c1, size_t *out);

/* Map raw continuous waveform x[0..n-1] onto settled vocal-tract cavity modes (on card if attached) and packet RMS energies. */
size_t wave_map_continuous_modes(WaveMedium *m, const size_t *x, size_t n, size_t *out_modes, size_t *out_rms);

/* Smoothly synthesize continuous waveform out[0..n_out-1] by slewing the passive Kelly-Lochbaum vocal tract along modes[0..n_seq-1]. */
void wave_synth_mode_seq(const WaveMedium *m, const size_t *modes, size_t n_seq, size_t *out, size_t n_out);

#endif
