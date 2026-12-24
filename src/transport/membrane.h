/* Cross-modal information diffusion membrane (Phase 12.B).
 *
 * Unifies continuous/grid sensory trajectories (2D rasters, spoken spectrograms,
 * multi-turn speech utterances) with discrete symbolic units (words, captions,
 * transcripts) through three pure-integer, zero-RNG, modality-agnostic laws:
 *  1. Gauge-invariant Contact Prototype Lattice: projects every sensory turn via
 *     multiscale ordered contacts (contrast + dyadic Levy areas) into a bounded
 *     set of discrete sensory units s_t in {0..M-1} separated by sensory grade;
 *  2. Temporal Sensory Diffusion: feeds [s_1, ..., s_K, END] directly into a
 *     variable-order Simplex medium for sequence prediction & generation;
 *  3. Bidirectional Ordered-Episode Membrane: pairs multi-turn episode signatures
 *     Psi(Phi) = (pooled sum, antisymmetric temporal order moment) and prototype
 *     sequences bidirectionally with multi-word symbolic passages. */
#ifndef TRANSPORT_MEMBRANE_H
#define TRANSPORT_MEMBRANE_H

#include "simplex/simplex.h"
#include "transport/transport.h"

typedef struct {
    size_t sym_id;
    size_t ep_cnt;
    size_t grade_mask;
    size_t *proto_cnt;
    size_t proto_cap;
    Ratio *cov_sum;
    word *cov_unit;
    bool cov_dirty;
} MembraneWord;

typedef struct {
    Chart chart;
    size_t feat_w;      /* gauge-invariant width: contrast + multiscale Levy areas */
    size_t ep_w;        /* ordered episode width: 2 * feat_w (pooled + antisymmetric order) */
    size_t kinds;
    size_t max_protos;
    size_t max_words;
    size_t admit_thr;   /* integer cosine admission floor in [0, CONTACT_ONE] */

    /* Contact Prototype Lattice */
    size_t n_protos, protos_cap;
    Ratio *proto_sum;   /* n_protos * feat_w */
    word *proto_unit;   /* n_protos * feat_w */
    size_t *proto_cnt;
    size_t *proto_ep_cnt;
    size_t *proto_grade;
    Ratio *proto_gram;  /* max_protos * max_protos cached pairwise contact Gram matrix */

    /* Temporal Sensory Sequence Medium (ports 0..max_protos-1, plus end_sym) */
    Simplex seq;
    size_t end_sym;

    /* Cross-Modal Episode Membrane (per-sensory-grade background centering) */
    size_t episodes;
    size_t *grade_ep;   /* (kinds + 1): episode count per sensory grade */
    Ratio *grade_bg;    /* (kinds + 1) * ep_w: per-grade episode contact sum */
    MembraneWord *words;
    size_t n_words, words_cap;
    size_t *word_slot;  /* direct map sym_id -> slot (NONE if absent) */
    size_t word_slot_cap;
} Membrane;

void membrane_init(Membrane *m, Chart chart, size_t kinds, size_t max_protos, size_t max_words);
void membrane_free(Membrane *m);

/* Gauge-invariant contact feature projection (contrast + dyadic Levy areas) and distinct-level grade. */
void membrane_frame(const Membrane *m, const size_t *turn, word *out_feat, size_t *grade_out);

/* Route a sensory turn into its gauge-invariant discrete prototype ID (0..n_protos-1). */
size_t membrane_route(Membrane *m, const size_t *turn, word *out_feat, bool learn);

/* Ordered episode signature Psi(Phi) = (pooled sum, antisymmetric order moment), width m->ep_w. */
void membrane_episode_encode(const Membrane *m, const word *turn_feats, size_t n_turns, word *out_ep);

/* Observe a paired multi-turn sensory episode and multi-word symbolic passage.
 * `turns` is n_turns * (chart.times * chart.channels) sensory symbols; `words` is n_words symbol IDs. */
void membrane_hear_episode(Membrane *m, const size_t *turns, size_t n_turns,
                           const size_t *words, size_t n_words);

/* Score a candidate symbolic unit against an unseen sensory episode (exact integer Ratio).
 * Optional `turn_feats` (n_turns * feat_w) enables tropical max-turn peak contact localization. */
Ratio membrane_score_word(Membrane *m, const word *ep_feat, const size_t *protos,
                          size_t n_turns, size_t word_sym);
Ratio membrane_score_episode(Membrane *m, const word *turn_feats, const word *ep_feat,
                             const size_t *protos, size_t n_turns, size_t word_sym);

/* Sensory -> Symbolic multiplicative odds tilt (neutral = 1 << HOLD_FRACTION, bounded, zero-veto safe). */
void membrane_tilt_words(Membrane *m, const word *ep_feat, const size_t *protos, size_t n_turns,
                         const size_t *cand_syms, size_t n_cand, size_t *tilt_out);

/* Symbolic -> Sensory prototype weights given a multi-word text prompt (nonnegative integer weights). */
void membrane_tilt_protos(Membrane *m, const size_t *words, size_t n_words, size_t *proto_tilt_out);

/* Read-only temporal sensory diffusion cost (millibits per turn) on an unseen multi-turn sensory sequence. */
size_t membrane_seq_cost_mb(Membrane *m, const size_t *turns, size_t n_turns, size_t *unigram_mb_out);

#endif
