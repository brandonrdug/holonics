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
#include "transport/alignment.h"
#include "transport/cohort.h"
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

    /* Exact deterministic byte-span lexicon (sym_id <-> token bytes) */
    unsigned char *lex_buf;
    size_t lex_buf_len, lex_buf_cap;
    size_t *lex_off, *lex_len, lex_n, lex_cap;
    size_t *lex_ht, lex_ht_cap;

    /* Live streaming episode bridge (synchronized with Rings turns & stream symbols) */
    size_t max_turns;
    word *ep_feats;
    size_t *ep_protos, ep_len, ep_cap, ep_grade, ep_gmask;
    bool ep_collecting, ep_expect_words, ep_saw_tok;
    size_t ep_blank_eol;
    unsigned char tok[1 << (1 + 1 + 1 + 1 + 1)];
    size_t tok_len;
    size_t *ep_words, ep_n_words, ep_words_cap;
    unsigned char pre_line[1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)];
    size_t pre_line_len;
    size_t *pend_proto, pend_head, pend_tail, pend_cap;
    size_t *fig_proto, fig_proto_cap;

    /* Read-only live query state (populated when learn == false, cleared on rest) */
    word *q_feats;
    size_t *q_protos, q_len, q_cap, q_grade, q_gmask;
    size_t *q_words, q_n_words, q_words_cap;
    unsigned char q_tok[1 << (1 + 1 + 1 + 1 + 1)];
    size_t q_tok_len;

    /* Non-owning learned boundary callbacks (Stage 21.B: strips hardcoded ASCII when attached). */
    bool (*is_sep)(const void *ctx, size_t sym);
    bool (*is_rest)(const void *ctx, size_t sym);
    const void *bound_ctx;

    /* Stage 35: Live non-stationary Cohorts (cohort.c + comparison.c) & cross-clock Alignment (alignment.c + relation.c). */
    Cohorts cohorts;
    bool cohorts_on;
    Verdict q_cohort;
    Alignment align;
    bool align_on;
    size_t align_dim;
    Ratio align_lag;
    Relation align_rel;
    bool align_sealed;
    ApproxMap align_approx;
    size_t *ep_first_turn;
    unsigned char *coh_turns;
    size_t *coh_labels, coh_n, coh_cap;
    size_t *aln_pairs, aln_n, aln_cap;

    /* Stage 36: Live GPU transport.card.c attachment + stationary-frame contour suppression. */
    Card *card;
    Comparisons gpu_cmp;
    bool gpu_cmp_on;
    Verdict q_gpu_cmp;
    size_t cont_proto, cont_run, cont_mean, cont_mad, cont_trans;
    size_t cont_skips, cont_absences;
} Membrane;

void membrane_init(Membrane *m, Chart chart, size_t kinds, size_t max_protos, size_t max_words);
void membrane_attach_card(Membrane *m, Card *card);
void membrane_gram_refresh(Membrane *m);
void membrane_free(Membrane *m);
void membrane_compact(Membrane *m, size_t max_seq_v);
void membrane_io(Io *io, Membrane *m);

/* Exact deterministic token interning (zero collisions, zero magic constants). */
size_t membrane_intern(Membrane *m, const unsigned char *bytes, size_t len, bool create);
const unsigned char *membrane_spell(const Membrane *m, size_t sym_id, size_t *len_out);

/* Live unified stream hooks (called by Rings / Athena during both hearing and reading). */
void membrane_stream_turn(Membrane *m, const size_t *turn, size_t n, size_t period, size_t kinds, bool learn);
void membrane_stream_fig(Membrane *m, size_t fig);
void membrane_stream_sym(Membrane *m, size_t sym, bool learn);
void membrane_stream_rest(Membrane *m);

/* Live cross-modal query & generation helpers (read-only). */
size_t membrane_query_words(Membrane *m, size_t *sym_ids_out, Ratio *scores_out, size_t max_k);
bool membrane_figure_tilt(Membrane *m, const size_t *words, size_t n_words, size_t n_fig, size_t *fig_tilt_out);
bool membrane_query_figure_tilt(Membrane *m, size_t n_fig, size_t *fig_tilt_out);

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

/* Export prototype co-occurrence for a spelled symbolic unit (feeds CosetAtlas modal_bits). */
size_t membrane_word_modal(const Membrane *m, const unsigned char *bytes, size_t len,
                           size_t *proto_out, size_t *cnt_out, size_t cap, size_t *ep_cnt_out);

#endif
