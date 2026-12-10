/* holon.h: executable Cayley wave-scattering Holon, flat CSR Holarchy, biological receptors (rods, cones, antennae),
 * exact Pythagorean torsion, unsupervised operator-neck / carry-borrow wave logic, torsion-pair scope tracking, and
 * 2-level hierarchical speech/sequence Holarchy (docs/HOLARCHY_ARCHITECTURE.md).
 *
 * Pure unsigned C23 + NVPTX (zero floats, zero RNG/hashes, zero signed types, zero hardcoded task alphabets or sizes).
 */
#ifndef HOLON_H
#define HOLON_H

#include "card/card.h"
#include "number/number.h"
#include "simplex/simplex.h"
#include "wave/wave.h"

#include <stdbool.h>
#include <stddef.h>

/* ---- 1. Cayley Wave-Scattering Holon (Ports sigma, rho, pi, alpha) & Exact Torsion --------------------------------------- */

typedef struct {
    WavePair a, b; /* incoming wave a, outgoing wave b */
    size_t z;      /* port characteristic impedance (> 0) */
} HolonPort;

typedef struct {
    WavePair q, p; /* conjugate potential strain q, momentum flux p */
    Turning ring;  /* local phase lift (at, period d, winding turns) */
} HolonStorage;

typedef struct {
    size_t n_sigma, n_rho, n_pi, n_alpha;
    HolonStorage *sigma; /* storage cells */
    WavePair *rho;       /* resistive / annihilating contacts */
    HolonPort *pi;       /* external boundary wave ports */
    WavePair *alpha;     /* active / parametric pump ports */
    size_t heat;         /* exact physical annihilation heat */
} Holon;

void holon_init(Holon *h, size_t n_sigma, size_t n_rho, size_t n_pi, size_t n_alpha);
void holon_free(Holon *h);

/* Exact unsigned m-port Kirchhoff wave scattering: b_i = (2 / sum Z_j) * sum(Z_j a_j) - a_i. */
void holon_scatter_kirchhoff(HolonPort *ports, size_t n, size_t *heat);

/* Exact integer Pythagorean / Cayley torsion rotation on conjugate 2-plane (q1, q2) by twist (n / d).
 * Strictly Euclidean norm-preserving (q1'^2 + q2'^2 <= q1^2 + q2^2), zero floats, zero Euler blowup. */
void holon_torsion_step(WavePair *q1, WavePair *q2, size_t twist_n, size_t twist_d);

/* ---- 2. Universal Biological Receptors (Rods & Cones / Metamers) --------------------------------------------------------- */

typedef struct {
    size_t env, slow_env, prev_env;
    size_t fade_shift, slow_shift;
    size_t landmarks;
} HolonRod;

void holon_rod_init(HolonRod *r);
/* Feed unsigned broadband wave magnitude; returns true when a macro-envelope onset/transition landmark fires. */
bool holon_rod_step(HolonRod *r, size_t mag);

/* Scale-invariant cone metamer distance: cross-multiplied L1 distance between two unsigned channel profiles.
 * Zero iff profiles share identical channel ratios (elements of ker pi_cone). */
size_t holon_cone_metamer_dist(const size_t *c1, const size_t *c2, size_t n_ch);

/* ---- 3. Flat Composable CSR Holarchy + RTX 4080 SUPER Kernels (holon.card.c) --------------------------------------------- */

typedef struct {
    size_t h_a, p_a;
    size_t h_b, p_b;
} HolarchyWire;

typedef struct {
    size_t n_wires;
    size_t wire_pa, wire_pb; /* flat port indices in [0..total_ports) */
    size_t a_fore, a_back;   /* [total_ports] incoming wave ports */
    size_t b_fore, b_back;   /* [total_ports] outgoing wave ports */
    size_t out_imbalance;    /* [n_wires] exact interface power residual (always 0 on identity join) */
} HolarchyExchangeOps;

typedef struct {
    size_t n_holons;
    size_t h_off, h_deg;     /* [n_holons] port slice offset & degree */
    size_t a_fore, a_back;   /* [total_ports] incoming waves */
    size_t b_fore, b_back;   /* [total_ports] outgoing waves written by kernel */
    size_t z;                /* [total_ports] port impedances */
} HolarchyScatterOps;

extern const CardLane holon_lanes[];

typedef struct {
    size_t n_holons, holon_cap;
    size_t *h_off, *h_deg;
    size_t total_ports, port_cap;
    size_t *a_fore, *a_back;
    size_t *b_fore, *b_back;
    size_t *z;
    bool *wired;             /* true if external port is interior-wired (sharedFace_silent) */

    size_t n_wires, wire_cap;
    size_t *wire_pa, *wire_pb;
    size_t *imbalance_buf;

    Card *card;
    bool card_dirty;
    size_t d_port_cap, d_wire_cap, d_holon_cap;
    size_t d_h_off, d_h_deg;
    size_t d_a_fore, d_a_back, d_b_fore, d_b_back, d_z;
    size_t d_wire_pa, d_wire_pb, d_imbalance;
} Holarchy;

void holarchy_init(Holarchy *H, Card *card);
void holarchy_free(Holarchy *H);

/* Add a Holon with `n_ports` external wave ports of uniform initial impedance `z0`; returns holon index. */
size_t holarchy_add_holon(Holarchy *H, size_t n_ports, size_t z0);

/* Wire shared external ports (h_a, p_a) <-> (h_b, p_b) via Lean's power-neutral identity join (a_B = b_A, a_A = b_B). */
void holarchy_wire(Holarchy *H, size_t h_a, size_t p_a, size_t h_b, size_t p_b);

/* Count remaining unpaired external ports (composite Holon's exposed boundary pi). */
size_t holarchy_exposed_ports(const Holarchy *H);

/* Execute one full Holarchy step: parallel Kirchhoff scattering across all Holons + parallel port exchange across all wires.
 * Returns sum of interface power residuals across all wires (identically 0 for lawful identity join). */
size_t holarchy_step(Holarchy *H);

/* ---- 4. Unsupervised Operator-Neck, Carry-Borrow Wave & Torsion-Scope Logic Holon ---------------------------------------- */

typedef struct {
    size_t open_sym, close_sym;
    size_t max_depth, count, zero_hits;
} HolonTorsionPair;

typedef struct {
    size_t op, a, b, cin;
    size_t out_sym, out_cnt;
    size_t emit0, emit1;
} HolonJunctionRule;

typedef struct {
    size_t sym, count;
} HolonSymVote;

typedef struct {
    size_t fold_sym;
    size_t fwd_hit, fwd_tot;
    size_t rev_hit, rev_tot;
} HolonUnaryAntenna;

typedef struct {
    size_t op_sym;
    size_t neutral_sym;
    size_t carry_head_sym;
    HolonSymVote *neutral_votes;
    size_t nv_len, nv_cap;
    HolonSymVote *head_votes;
    size_t hv_len, hv_cap;
} HolonOpMeta;

typedef struct {
    /* Unsupervised alphabet & bigram statistics (dynamically grown, zero fixed ASCII size!) */
    size_t n_syms, sym_cap;
    size_t *syms, *sym_cnt;
    bool *is_neck;
    size_t *bg_src, *bg_dst, *bg_cnt;
    size_t n_bg, bg_cap;

    /* Unsupervised torsion (bracket/scope) pairs */
    HolonTorsionPair *torsion;
    size_t n_torsion, torsion_cap;

    /* Unary steerable antennae (forward vs dihedral reflection per fold neck) */
    HolonUnaryAntenna *unary;
    size_t n_unary, unary_cap;

    /* Valence-3 right-aligned collision & carry/borrow attribution rules */
    HolonOpMeta *ops;
    size_t n_ops, op_cap;
    HolonJunctionRule *base_rules;
    size_t n_base, base_cap;
    HolonJunctionRule *carry_rules;
    size_t n_carry, carry_cap;
    HolonJunctionRule *emit_rules;
    size_t n_emit, emit_cap;
} HolonLogic;

void holon_logic_init(HolonLogic *L);
void holon_logic_free(HolonLogic *L);

/* Unsupervised discovery of Neck/Pivot symbols and conjugate Torsion pairs from raw symbol stream. */
void holon_logic_discover(HolonLogic *L, const size_t *stream, size_t n);

/* Learn cross-neck forward/dihedral antennae and valence-3 bidirectional carry/borrow wave rules from raw stream. */
void holon_logic_learn(HolonLogic *L, const size_t *stream, size_t n, size_t rec_sep);

/* Infer output span for unary record `A [fold] ?` (returns written length). */
size_t holon_logic_infer_unary(const HolonLogic *L, const size_t *a, size_t na, size_t fold, size_t *out, size_t out_cap);

/* Infer output span for binary record `A [op] B [fold] ?` via right-to-left carry/borrow wave sweep (returns written length). */
size_t holon_logic_infer_binary(const HolonLogic *L, const size_t *a, size_t na, size_t op,
                                const size_t *b, size_t nb, size_t *out, size_t out_cap);

/* ---- 5. Live Scoped Wormhole Binding & Torsion-Pair Boundary Gate (HolonScope) ------------------------------------------- */

typedef struct {
    size_t *syms;
    size_t len, cap;
    size_t indent, step_born;
} HolonScopeEntry;

typedef struct {
    const HolonLogic *logic;
    size_t sep_sym, rec_sym; /* highest-frequency separator (auto-discovered) & record separator */
    bool *is_delim;          /* [logic->n_syms] unsupervised boundary-operator symbols (touch sep/rec >= 3/8 of sides) */
    size_t *wind;            /* [logic->n_torsion] live winding depth per discovered torsion pair */
    size_t total_wind;
    bool at_line_start;
    size_t line_indent, step_count;

    size_t *cur_tok;
    size_t cur_len, cur_cap;
    size_t *prev_tok;
    size_t prev_len, prev_cap;

    HolonScopeEntry *entries;
    size_t n_entries, entry_cap;
    size_t blocked_closers, wormhole_hits;
} HolonScope;

void holon_scope_init(HolonScope *sc, const HolonLogic *L, size_t rec_sym);
void holon_scope_free(HolonScope *sc);
void holon_scope_reset(HolonScope *sc);

/* Observe one symbol: updates torsion winding, geometric indent scope unwinding, and neck-preceding wormhole bindings. */
void holon_scope_step(HolonScope *sc, size_t sym);

/* Free-boundary code writing step coupling WavePortCavity + destructive torsion gate + constructive wormhole boost. */
size_t holon_scope_write_step(WavePortCavity *pc, HolonScope *sc);

/* ---- 6. Two-Level Speech/Sequence Holarchy (Holon 0: Vocal Tract <-> Holon 1: Rod-Landmark Syllable Holon) --------------- */

typedef struct {
    WaveMedium fast;       /* Holon 0: passive Kelly-Lochbaum + vocal-tract cavity */
    WavePortCavity slow;   /* Holon 1: deep multi-step coincidence + time-reversal syllable sequence cavity */
    HolonRod rod;          /* Rod envelope receptor detecting syllable/pause landmarks */
    size_t *mode_seq;      /* recorded mode trajectory for Holon 1 training */
    size_t seq_len, seq_cap;
    size_t seed_len;
    size_t *seed_modes;    /* initial voiced syllable modes to seed open-loop Holon 1 trajectory */
} HolonSpeech2;

void holon_speech2_init(HolonSpeech2 *S, Card *card);
void holon_speech2_free(HolonSpeech2 *S);
void holon_speech2_ingest(HolonSpeech2 *S, const size_t *x, size_t n);
void holon_speech2_generate(HolonSpeech2 *S, size_t *out, size_t n_out);

/* ---- 7. Three-Holon Cross-Modal Audio <-> Text Proper-Time Holarchy (HolonCrossModal) ------------------------------------ */

typedef struct {
    WavePortCavity text;   /* Holon A: clean character/word simplicial wave cavity */
    HolonSpeech2 audio;    /* Holon B: 2-level single-speaker vocal-tract + syllable Holarchy (card-accelerated) */

    /* Holon C: Bidirectional cross-modal conductance bridge aligning Holon A vertices <-> Holon B audio modes
     * via the utterance's own cumulative active acoustic energy E_cum(t) (proper-time clock, zero forced aligner!). */
    WaveSparse **t2a;      /* [t2a_vcap] sparse (audio_mode, weight) list per Holon A vertex */
    size_t *t2a_len, *t2a_cap_e, *t2a_tot;
    size_t t2a_vcap;

    size_t total_active_pkts, total_text_chars;
    size_t pause_mode, pause_rms;
} HolonCrossModal;

void holon_cross_init(HolonCrossModal *C, Card *card);
void holon_cross_free(HolonCrossModal *C);

/* Pass 1: settle single-speaker vocal-tract cavity across raw audio utterances (runs on card if attached). */
void holon_cross_feed_audio(HolonCrossModal *C, const size_t *pcm, size_t n_pcm);

/* Pass 2: couple paired (audio, transcript) utterance through cumulative active energy proper-time clock. */
void holon_cross_pair(HolonCrossModal *C, const size_t *pcm, size_t n_pcm, const size_t *txt, size_t n_txt);

/* Evaluate held-out cross-modal resonance between an unseen audio waveform and candidate transcript (zero learning). */
size_t holon_cross_resonance_score(HolonCrossModal *C, const size_t *pcm, size_t n_pcm, const size_t *txt, size_t n_txt);

/* Generate text-steered open-loop speech: Holon A writes coherent words (optionally from prompt), Holon C steers
 * Holon B's vocal-tract transitions constructively, and passive Kelly-Lochbaum synthesizes smooth audio.
 * Returns number of characters written into out_txt. */
size_t holon_cross_generate(HolonCrossModal *C, const size_t *prompt, size_t n_prompt,
                            size_t *out_txt, size_t max_txt, size_t *out_pcm, size_t n_out_pcm);

#endif
