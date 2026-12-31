/* coset.h: Multi-Facet Transverse Functional Equivalence Atlas v4 (Phase v4.C).
 *
 * Discovers stratified functional equivalence classes (cosets) and metamer phase
 * distributions over Level-0 units strictly from invariant conduct and crossing features:
 *   1. Tier-1 Hard Structural Stratification by pure-conduct CF_STRUCT_MASK (zero ASCII),
 *      mathematically guaranteeing collision_cnt == 0 across structural role boundaries.
 *   2. 2-bit signed PMI bit-planes (neutral / repulsive PMI<-1b / weak+ / strong+ PMI>=+1b)
 *      across 4 exact directional anchor offsets (L_-2, L_-1, R_+1, R_+2..3);
 *   3. 6 return-period bands (<=1, <=4, <=16, <=64, >64, plus burstiness E[g^2] > 2*E[g]^2);
 *   4. Exact integer 3-way frame synergy I_3(L; u; R) < 0 triples;
 *   5. Cross-modal Membrane prototypes + MembraneWord.grade_mask bits;
 *   6. Pass-2 confinement / metamer separation storing sparse (phase_cid, phase_w) modes;
 *   7. Inline co-wired CosetObs (purity, collisions, metamers, synergy, repulsion, mKNN, CKNNA, roles).
 *
 * Zero floats, zero RNG, zero hashes, zero ASCII, zero bare literals > 1, zero signed/fixed types. */
#ifndef HOLD_COSET_H
#define HOLD_COSET_H

#include "hold/hold.h"
#include "planes/planes.h"

enum : size_t {
    COSET_TWO        = 1 << 1,
    COSET_THREE      = COSET_TWO | 1,
    COSET_FOUR       = 1 << COSET_TWO,
    COSET_FIVE       = COSET_FOUR | 1,
    COSET_SIX        = COSET_THREE << 1,
    COSET_DIR_OFFS   = COSET_FOUR,    /* L_-2, L_-1, R_+1, R_+2..3 */
    COSET_REC_BANDS  = COSET_SIX,     /* <=1, <=4, <=16, <=64, >64, burstiness */
    COSET_CF_BITS    = COSET_FIVE,    /* CONVERGES, DIVERGES, CLOSED_MASS, LR_LEFT, LR_RIGHT */
    COSET_GRADE_BITS = CHAR_BIT,      /* sensory MembraneWord.grade_mask width */
    COSET_ROLE_CAP   = CHAR_BIT | COSET_THREE /* 11 canonical structural role buckets */
};

/* Pure-conduct structural header flags (zero ASCII). */
enum : size_t {
    CF_CUT_SEP      = (size_t)1 << 0,
    CF_CUT_REST     = (size_t)1 << 1,
    CF_SPACE        = (size_t)1 << COSET_TWO,
    CF_BRACKET_OPEN = (size_t)1 << COSET_THREE,
    CF_BRACKET_CLOS = (size_t)1 << COSET_FOUR,
    CF_CONVERGES    = (size_t)1 << COSET_FIVE,
    CF_DIVERGES     = (size_t)1 << COSET_SIX,
    CF_CLOSED_MASS  = (size_t)1 << (CHAR_BIT - 1),
    CF_LR_LEFT      = (size_t)1 << CHAR_BIT,
    CF_LR_RIGHT     = (size_t)1 << (CHAR_BIT + 1),
    CF_SHAPE_OP     = (size_t)1 << (CHAR_BIT + COSET_TWO),
    CF_STRUCT_MASK  = CF_CUT_SEP | CF_CUT_REST | CF_SPACE | CF_BRACKET_OPEN |
                      CF_BRACKET_CLOS | CF_SHAPE_OP
};

typedef struct {
    size_t bit_idx;   /* feature bit tested at internal node (NONE = leaf) */
    size_t left;      /* child for bit == 0 */
    size_t right;     /* child for bit == 1 */
    size_t coset_id;  /* leaf coset index (0 .. n_cosets - 1), NONE for internal */
} CosetNode;

/* Optional external cross-modal co-occurrence + grade_mask feed (unit -> sensory prototypes). */
typedef struct {
    size_t n_protos;
    size_t episodes;
    const size_t *proto_ep_cnt;
    const Ratio *proto_gram;
    size_t proto_gram_stride;
    size_t proto_one;
    size_t (*unit_modal)(const void *ctx, size_t unit, size_t *proto_out, size_t *cnt_out,
                         size_t cap, size_t *ep_cnt_out, size_t *grade_mask_out);
    size_t (*unit_spell)(const void *ctx, size_t unit, size_t *out, size_t cap);
    const void *ctx;
} CosetModalFeed;

/* Optional pure-conduct structural header feed (zero ASCII). */
typedef struct {
    size_t (*unit_cf)(const void *ctx, size_t unit);
    const void *ctx;
} CosetConductFeed;

/* Inline co-wired live observables computed directly inside coset_build(). */
typedef struct {
    size_t purity_q16;        /* mass-weighted stratum & dominant-feature purity (Q16) */
    size_t collision_cnt;     /* mismatched CF_STRUCT_MASK units sharing a leaf (guaranteed 0) */
    size_t metamer_witnesses; /* recurring units split across >=2 leaves (>=1/8 mass, >=1 bit) */
    size_t synergy_i3_cnt;    /* exact integer 3-way frame synergy I_3(L;u;R) witnesses */
    size_t repulse_bits_cnt;  /* active repulsive bits (PMI < -1 bit, E >= 2) */
    size_t mknn_q16;          /* mutual k-NN overlap between symbolic & sensory kernels (Q16) */
    size_t cknna_q16;         /* exact integer centered kernel alignment over mutual k-NN (Q16) */
    size_t role_buckets;      /* distinct occupied canonical role buckets (0..11) */
} CosetObs;

typedef struct {
    size_t n_units;        /* domain size of unit_coset[], unit_cf[], anchor_of[] */
    size_t space_unit;     /* space separator unit skipped for word-level flanks (NONE = none) */
    size_t n_anchors;      /* dynamically derived hub anchor count */
    size_t n_dir_feats;    /* COSET_DIR_OFFS * n_anchors (each has 2 bits: pos, str/repulse) */
    size_t n_syn_feats;    /* active exact I_3(L;u;R) frame-triple feature count */
    size_t n_modal;        /* cross-modal prototype feature count */
    size_t n_grade_bits;   /* cross-modal grade_mask feature bits (0 when no modal feed) */
    size_t feat_bits;      /* 2*n_dir_feats + COSET_REC_BANDS + COSET_CF_BITS + n_syn_feats + n_modal + n_grade_bits */
    size_t feat_words;     /* ceil(feat_bits / SPAN_PLACES) */
    size_t n_strata;       /* Tier-1 structural strata count */
    size_t n_cosets;       /* total MDL leaf count across all strata */
    size_t n_nodes;        /* tree node count */
    size_t total_obs;      /* non-space token observations indexed */
    size_t surplus_q16;    /* exact total Q16 MDL bits saved across all splits */
    size_t generation;     /* incremented on every rebuild */
    size_t next_tag;       /* monotonic lineage counter for stable external coset identity */

    size_t *strat_key;     /* [n_strata] sorted CF_STRUCT_MASK values */
    size_t *strat_root;    /* [n_strata] root node index in tree[] */
    size_t *anchor_unit;   /* [n_anchors] Level-0 unit id of each anchor */
    size_t *anchor_of;     /* [n_units] anchor index (0..n_anchors-1) or NONE */
    size_t *unit_cf;       /* [n_units] pure-conduct CF_* flags per unit */
    size_t *unit_coset;    /* [n_units] committed immutable coset index (0..n_cosets-1) or NONE */
    size_t *coset_cf;      /* [n_cosets] Tier-1 CF_STRUCT_MASK stratum key per leaf */
    size_t *coset_tag;     /* [n_cosets] stable lineage ID preserved across rebuilds */
    size_t *coset_members; /* [n_cosets] distinct unit count per coset */
    size_t *coset_obs;     /* [n_cosets] token occurrence mass per coset */

    /* Exact leaf positive/strong feature counts [n_cosets * feat_bits] and repulsive counts
     * [n_cosets * n_dir_feats] for zero-shot online posterior classification. */
    size_t *leaf_feat_cnt;
    size_t *leaf_rep_cnt;

    /* Pass-2 metamer phase distributions (sparse CSR over [0..n_units]). */
    bool *is_metamer;      /* [n_units] true if unit splits >= 2 confined phase modes */
    size_t *phase_off;     /* [n_units + 1] offsets into phase_cid[] / phase_w[] */
    size_t *phase_cid;     /* [phase_n] leaf coset id */
    size_t *phase_w;       /* [phase_n] Q16 phase mass weights summing to 1 << HOLD_FRACTION */
    size_t phase_n;

    /* Per-coset top emission profile (unit_id, count sorted descending by count). */
    size_t *emit_off;      /* [n_cosets + 1] offsets into emit_unit / emit_cnt */
    size_t *emit_unit;     /* [emit_n] Level-0 unit ids */
    size_t *emit_cnt;      /* [emit_n] unit occurrence counts */
    size_t emit_n;

    CosetNode *tree;       /* [n_nodes] deterministic Tier-2 MDL decision forest */
    CosetObs obs;          /* co-wired inline observables */
} CosetAtlas;

void coset_init(CosetAtlas *a);
void coset_free(CosetAtlas *a);

/* Rebuild the multi-facet stratified CosetAtlas v4 from committed Hold sequences + optional
 * cross-modal and pure-conduct structural feeds. Zero mutation of Hold; returns n_cosets. */
size_t coset_build_v4(CosetAtlas *a, const Hold *hold, size_t n_units, size_t space_unit,
                      const CosetModalFeed *modal, const CosetConductFeed *conduct);
size_t coset_build(CosetAtlas *a, const Hold *hold, size_t n_units, size_t space_unit,
                   const CosetModalFeed *modal);

/* Snapshot-safe O(1) lookups. */
size_t coset_of(const CosetAtlas *a, size_t unit);
size_t coset_tag_of(const CosetAtlas *a, size_t cid);
size_t coset_cf_of(const CosetAtlas *a, size_t unit);

/* True when every member of coset `cid` is repulsed (PMI < -1b, E >= 2) by a recent left anchor
 * and zero members have positive association with that anchor feature. */
bool coset_port_repulsive(const CosetAtlas *a, size_t cid,
                          const size_t *left_ctx, size_t n_left);

/* Deterministic zero-shot online coset assignment from live bilateral non-space context flanks. */
size_t coset_assign_online(const CosetAtlas *a, const size_t *left_ctx, size_t n_left,
                           const size_t *right_ctx, size_t n_right,
                           const size_t *modal_protos, size_t n_mp);

/* Phase-aware online assignment for metamers using sparse (phase_cid, phase_w) distributions. */
size_t coset_assign_phase_online(const CosetAtlas *a, size_t unit,
                                 const size_t *left_ctx, size_t n_left,
                                 const size_t *right_ctx, size_t n_right,
                                 const size_t *modal_protos, size_t n_mp);

/* Exact binary persistence ("coset3": zero floats, zero endian/layout drift). */
void coset_io(Io *io, CosetAtlas *a);

#endif
