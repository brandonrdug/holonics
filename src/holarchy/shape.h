/* shape.h: Unified 3-Layer Functional-Shape & Interpreter Engine (Holonics v4 Phase B1).
 *
 * Replaces src/holarchy/joint.{h,c} with one zero-ASCII, codec-invariant engine:
 *   Layer 1: Multi-codec BoundaryCodec + CutSR state machine + phi_fix canonicalizer (codec.h).
 *   Layer 2: Shared AlphaChart (cyclic Z/B, (Z/2)^k, Rings CRT, arbitrary-width positional carry
 *            solved over F_{2^61-1}) + ShapeLaw (linear/inv, mul/div/mod, Cayley/perm, DAG/def,
 *            deduplicated BitPlaneLaw) + ShapeEquiv canonical merger & 4-corner wiggle.
 *   Layer 3: Evidence-calibrated cut_SR-aware wave fusion (Tube Bayes odds, zero brute vetoes)
 *            with co-wired inline observables (ShapeID_match, square-defect grokking, Smith mod-p
 *            rank + minor gcd, cut_SR counters, wiggles, causal hits/tries & NLL gain).
 *
 * Zero IEEE floats, zero signed types, zero fixed-width words, zero bare literals > 1,
 * zero unary 1+1+1 dials, zero ASCII hardcodes. */
#ifndef HOLARCHY_SHAPE_H
#define HOLARCHY_SHAPE_H

#include "athena/codec.h"
#include "holarchy/holarchy.h"
#include "ring/ring.h"

struct ShapeBody;
struct ShapeSnapBody;

typedef enum : size_t {
    SHAPE_NONE = 0,
    SHAPE_RING_LINEAR = 1,
    SHAPE_RING_MUL = 1 << 1,
    SHAPE_CAYLEY_PERM = (1 << 1) | 1,
    SHAPE_DAG = 1 << (1 << 1),
    SHAPE_BITPLANE = (1 << (1 << 1)) | 1
} ShapeKind;

/* Pluggable slot bridge: binds to FiberedResonance ResSlot today, RelFrame in Phase v4.C. */
typedef struct {
    void *ctx;
    size_t (*slot_count)(const void *ctx);
    bool (*slot_get)(const void *ctx, size_t idx, size_t *unit_out, size_t *cid_out, size_t *depth_out);
    void (*slot_bind)(void *ctx, size_t unit, size_t cid, size_t depth);
} ResSlotBridge;

typedef struct {
    size_t n_codecs_bound;
    size_t n_canon_laws;
    size_t n_equiv_probes;
    size_t n_merged_pairs;
    size_t shape_id_match_q16;
    size_t sq_total;
    size_t sq_nonzero;
    size_t sq_defect_q16;
    bool grok_closed;
    size_t smith_rank_p[(1 << 1) | 1]; /* exact ranks over F_2, F_3, F_5 */
    size_t smith_minor_gcd;
    size_t cut_open_hit;
    size_t cut_open_try;
    size_t cut_echo_hit;
    size_t cut_echo_try;
    size_t cut_trig_hit;
    size_t cut_trig_try;
    size_t cut_false_echo;
    size_t wiggles_separated;
    size_t causal_nll_gain_q16;
} ShapeTelemetry;

typedef struct ShapeEngine {
    Holarchy *h;
    const Rings *rings;
    ResSlotBridge slots;
    size_t kinds;
    size_t heard;
    size_t frames;
    size_t laws_perm;
    size_t laws_alu;
    size_t laws_action;
    size_t laws_tmpl;
    size_t laws_mul;
    size_t laws_dag;
    size_t hits;
    size_t tries, line_hint;
    bool enabled;
    bool settled;
    bool ablate_shape; /* runtime-only ablation flag (not serialized) */
    ShapeTelemetry tel;
    struct ShapeBody *body;
} ShapeEngine;

typedef struct ShapeSnap {
    struct ShapeSnapBody *body;
} ShapeSnap;

void shape_init(ShapeEngine *se, Holarchy *h, size_t kinds);
void shape_free(ShapeEngine *se);
void shape_reset(ShapeEngine *se);
void shape_reset_place(ShapeEngine *se, size_t place);
void shape_weigh(ShapeEngine *se);
void shape_compact(ShapeEngine *se);
void shape_set_lane_binary(ShapeEngine *se, const bool *lane_binary, size_t n_places);
void shape_observe_binary(ShapeEngine *se, const unsigned char *buf, size_t len);
void shape_observe_spans(ShapeEngine *se, const unsigned char *buf, const PortCodecSpans *cs);
bool shape_byte_is_cue(const ShapeEngine *se, size_t sym);
size_t shape_primary_rec_sep(const ShapeEngine *se);
size_t shape_primary_tok_sep(const ShapeEngine *se);
Knower shape_knower(ShapeEngine *se);
void shape_codec_io(Io *io, ShapeEngine *se);
void shape_io(Io *io, ShapeEngine *se);

void shape_snap_take(const ShapeEngine *se, ShapeSnap *snap);
void shape_snap_restore(ShapeEngine *se, const ShapeSnap *snap);
void shape_snap_free(ShapeSnap *snap);

#endif
