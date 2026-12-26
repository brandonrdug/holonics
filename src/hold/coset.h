/* coset.h: Orthogonal Transverse Functional Equivalence Atlas (Stage 21.A).
 *
 * Discovers functional equivalence classes (cosets) over Level-0 units strictly from their
 * invariant crossing fingerprints:
 *   1. Bilateral anchor-window flanks (PMI > 0 over left [-2,-1] and right [+1,+3] non-space anchors);
 *   2. Return-period recurrence signature (short <= 4, medium <= 16, long <= 64 unit bands);
 *   3. Optional cross-modal sensory co-occurrence (Membrane prototype PMI > 0).
 *
 * Zero hand-set anchor, coset, or depth caps: anchor width scales dynamically as
 * hold_places(N) * hold_places(V), and the MDL divisive tree splits a coset only when exact
 * Q16 hold_lg bilateral-flank MDL gain exceeds split coding cost (> 0).
 * Provides deterministic zero-shot online coset assignment for unseen synonyms, verbs, and identifiers.
 * Zero floats, zero RNG, zero hashes, zero bare literals > 1, zero signed or fixed-width types. */
#ifndef HOLD_COSET_H
#define HOLD_COSET_H

#include "hold/hold.h"
#include "planes/planes.h"

enum {
    COSET_REC_BITS = 1 + 1 + 1 /* short (<=4), mid (<=16), long (<=64) return-period bands */
};

typedef struct {
    size_t bit_idx;   /* feature bit tested at internal node (NONE = leaf) */
    size_t left;      /* child for bit == 0 */
    size_t right;     /* child for bit == 1 */
    size_t coset_id;  /* leaf coset index (0 .. n_cosets - 1), NONE for internal */
} CosetNode;

/* Optional external cross-modal co-occurrence feed (unit -> sensory prototype ids). */
typedef struct {
    size_t n_protos;
    size_t episodes;
    const size_t *proto_ep_cnt;
    size_t (*unit_modal)(const void *ctx, size_t unit, size_t *proto_out, size_t *cnt_out, size_t cap, size_t *ep_cnt_out);
    const void *ctx;
} CosetModalFeed;

typedef struct {
    size_t n_units;        /* domain size of unit_coset[] and anchor_of[] */
    size_t space_unit;     /* space separator unit skipped for word-level flanks (NONE = none) */
    size_t n_anchors;      /* dynamically derived anchor count (zero hand-set cap) */
    size_t n_modal;        /* cross-modal prototype feature count */
    size_t feat_bits;      /* 2 * n_anchors + COSET_REC_BITS + n_modal */
    size_t feat_words;     /* ceil(feat_bits / SPAN_PLACES) */
    size_t n_cosets;       /* dynamically derived MDL leaf count */
    size_t n_nodes;        /* tree node count */
    size_t total_obs;      /* non-space token observations indexed */
    size_t surplus_q16;    /* exact total Q16 MDL bits saved across all splits */
    size_t generation;     /* incremented on every rebuild */
    size_t next_tag;       /* monotonic lineage counter for stable external coset identity across rebuilds */

    size_t *anchor_unit;   /* [n_anchors] Level-0 unit id of each anchor */
    size_t *anchor_of;     /* [n_units] anchor index (0..n_anchors-1) or NONE */
    size_t *unit_coset;    /* [n_units] committed immutable coset index (0..n_cosets-1) or NONE */
    size_t *coset_tag;     /* [n_cosets] stable lineage ID preserved across rebuilds by max-mass overlap */
    size_t *coset_members; /* [n_cosets] distinct unit count per coset */
    size_t *coset_obs;     /* [n_cosets] token occurrence mass per coset */

    /* Exact leaf feature counts [n_cosets * feat_bits] for zero-shot online posterior classification. */
    size_t *leaf_feat_cnt;

    /* Per-coset top emission profile (compact unit_id, count pairs sorted descending by count)
     * for fast O(k) wave-conserving simplex_lend_escape projection. */
    size_t *emit_off;      /* [n_cosets + 1] offsets into emit_unit / emit_cnt */
    size_t *emit_unit;     /* [emit_n] Level-0 unit ids */
    size_t *emit_cnt;      /* [emit_n] unit occurrence counts */
    size_t emit_n;

    CosetNode *tree;       /* [n_nodes] deterministic MDL decision tree */
} CosetAtlas;

void coset_init(CosetAtlas *a);
void coset_free(CosetAtlas *a);

/* Rebuild the transverse CosetAtlas from committed Hold sequences + optional cross-modal feed.
 * Zero mutation of Hold; returns the number of MDL-admitted functional cosets. */
size_t coset_build(CosetAtlas *a, const Hold *hold, size_t n_units, size_t space_unit,
                   const CosetModalFeed *modal);

/* Snapshot-safe O(1) lookup for committed unit coset index [0, n_cosets) (NONE if unseen or empty). */
size_t coset_of(const CosetAtlas *a, size_t unit);

/* Snapshot-safe O(1) stable lineage ID for coset index `cid` (preserved across rebuilds). */
size_t coset_tag_of(const CosetAtlas *a, size_t cid);

/* Deterministic zero-shot online coset assignment from live bilateral non-space context flanks
 * (left_ctx[0..n_left-1] immediately preceding, right_ctx[0..n_right-1] immediately following)
 * and optional sensory prototype ids. Returns best coset id in [0, n_cosets) or NONE if
 * no anchor/modal evidence matches. */
size_t coset_assign_online(const CosetAtlas *a, const size_t *left_ctx, size_t n_left,
                           const size_t *right_ctx, size_t n_right,
                           const size_t *modal_protos, size_t n_mp);

/* Exact binary persistence (zero floats, zero endian/layout drift). */
void coset_io(Io *io, CosetAtlas *a);

#endif
