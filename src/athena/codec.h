/* codec.h: Zero-ASCII PortCodec, multi-codec BoundaryCodec, CutSR, and phi_fix canonicalizer.
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#ifndef ATHENA_CODEC_H
#define ATHENA_CODEC_H
#include "number/number.h"
#include "planes/planes.h"
#include "simplex/simplex.h"
#include <stdbool.h>
#include <stddef.h>

typedef enum : size_t { CODEC_SYMBOLIC = 0, CODEC_SENSORY = 1, CODEC_BINARY = 1 << 1, CODEC_KINDS = (1 << 1) | 1 } CodecKind;
typedef struct { size_t start, len; CodecKind kind; size_t w_star, delta_star, deg_q16; bool is_otp, arch_face; } CodecSpan;
typedef struct { size_t first, kinds; bool sight; } PortCodecConfig;
typedef struct { CodecSpan *span; size_t n, cap, sensory_bytes, binary_bytes, symbolic_bytes; } PortCodecSpans;

struct ShapeEngine;
void port_codec_spans_free(PortCodecSpans *cs);
void port_codec_segment(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg, PortCodecSpans *out);
void port_codec_segment_tower(const unsigned char *buf, size_t bulk, const PortCodecConfig *cfg,
                              const PlanesTowerReport *tower, PortCodecSpans *out);
void shape_observe_tower(struct ShapeEngine *se, const PlanesTowerReport *tower, const unsigned char *buf, size_t len);
static inline bool port_codec_is_sensory_byte(size_t sym, const PortCodecConfig *cfg) {
    return cfg && cfg->sight && cfg->kinds && (sym - cfg->first < cfg->kinds);
}
bool port_codec_lane_has_structure(const unsigned char *buf, size_t len);
unsigned char *port_codec_pack_non_sensory(const unsigned char *buf, const PortCodecSpans *cs, size_t *len_out);

enum : size_t {
    BC_MAX_CODECS = (size_t)CHAR_BIT << (1 << 1), BC_MAX_TRIG = CHAR_BIT, BC_MAX_ARG_SEP = CHAR_BIT,
    BC_MAX_SPAN = CHAR_BIT << 1, BC_MAX_ARGS = CHAR_BIT, BC_MAX_FRAMES = CHAR_BIT << 1,
    BC_MASK_W = ((size_t)1 << CHAR_BIT) / SPAN_PLACES
};
typedef enum : size_t {
    CUT_IDLE = 0, CUT_STIM = 1, CUT_INCOMPLETE = 1 << 1, CUT_OPEN_TRIG = (1 << 1) | 1,
    CUT_RESP = 1 << (1 << 1), CUT_CLOSED = (1 << (1 << 1)) | 1
} CutSRState;
typedef enum : size_t {
    FIX_NONE = 0, FIX_INFIX = 1, FIX_PREFIX = 1 << 1, FIX_POSTFIX = (1 << 1) | 1,
    FIX_REGISTER = 1 << (1 << 1), FIX_PAIRED_LINE = (1 << (1 << 1)) | 1, FIX_DEF_BLOCK = ((1 << 1) | 1) << 1
} FixityKind;
typedef struct { size_t off, len; } BcSpan;
typedef struct { size_t bytes[BC_MAX_SPAN], len, open_hits, total_hits; bool paired_line, is_echo; span req_mask[BC_MASK_W]; } TriggerSpan;
typedef struct {
    size_t id, rec_sep, tok_sep, arg_sep[BC_MAX_ARG_SEP], n_arg_sep, bind_sym, open_br, close_br, turn_sym, pipe_sep, step_sep;
    TriggerSpan trig[BC_MAX_TRIG];
    size_t n_trig, n_records, pair_left_h_q16, pair_cond_h_q16, n_op_syms, n_arg_syms;
    FixityKind fixity;
    bool settled, has_paired_line, is_op_sym[(size_t)1 << CHAR_BIT], is_arg_sym[(size_t)1 << CHAR_BIT];
    span trig_mask[BC_MASK_W], inc_mask[BC_MASK_W], paired_mask[BC_MASK_W];
} CodecEntry;
typedef struct { CutSRState state; size_t codec_id, trig_idx, trig_end; bool open_is_paired; Tube open_ev, echo_ev; } CutSRMachine;
typedef struct {
    BcSpan op, args[BC_MAX_ARGS], out_keys[BC_MAX_ARGS], outs[BC_MAX_ARGS], out_reg;
    size_t n_args, n_outs, arg_frame[BC_MAX_ARGS], depth, parent, codec_id, trig_idx, trig_pos, resp_off;
    FixityKind fixity;
    bool open_trig;
} CallFrame;
typedef struct { CallFrame frame[BC_MAX_FRAMES]; size_t n_frames, root; CutSRState cut_state; } CallForest;
typedef struct {
    CodecEntry codec[BC_MAX_CODECS];
    size_t n_codecs, primary_rec_sep, primary_tok_sep, total_records;
    bool byte_is_cue[(size_t)1 << CHAR_BIT];
    span all_mask[BC_MASK_W];
    bool any_paired, has_wide_cue;
    CutSRMachine cut;
} BoundaryCodec;

void boundary_codec_init(BoundaryCodec *bc);
void boundary_codec_rebuild_masks(BoundaryCodec *bc);
void boundary_codec_reset_cut(BoundaryCodec *bc);
bool boundary_codec_is_cue(const BoundaryCodec *bc, size_t sym);
size_t boundary_codec_register(BoundaryCodec *bc, size_t rec_sep, size_t tok_sep, size_t bind_sym,
                               size_t open_br, size_t close_br, const size_t *trig_bytes, size_t trig_len,
                               bool paired_line, FixityKind fixity);
void boundary_codec_discover(BoundaryCodec *bc, const size_t *const *recs, const size_t *lens, size_t n_recs,
                             size_t rec_sep, size_t tok_sep, size_t bind_sym, const bool *is_open_br,
                             const bool *is_close_br, size_t K);
void boundary_codec_discover_paired(BoundaryCodec *bc, const size_t *const *prevs, const size_t *plens,
                                    const size_t *const *recs, const size_t *lens, size_t n_pairs,
                                    size_t rec_sep, size_t tok_sep, const bool *is_open_br,
                                    const bool *is_close_br, size_t K);
CutSRState cut_sr_classify(const BoundaryCodec *bc, const size_t *prev_buf, size_t prev_len,
                           const size_t *buf, size_t len, size_t *codec_out, size_t *trig_out,
                           size_t *trig_pos_out, size_t *resp_off_out);
CutSRState cut_sr_classify_masked(const BoundaryCodec *bc, const size_t *prev_buf, size_t prev_len,
                                  const span *prev_mask, const size_t *buf, size_t len,
                                  const span *sym_mask, size_t *codec_out, size_t *trig_out,
                                  size_t *trig_pos_out, size_t *resp_off_out);
void cut_sr_record_outcome(CutSRMachine *cm, bool was_open_trig, bool answered_not_echo);
size_t cut_sr_echo_damp_q16(const CutSRMachine *cm);
bool boundary_codec_parse_fixity(const BoundaryCodec *bc, const size_t *prev_buf, size_t prev_len,
                                 const size_t *buf, size_t len, size_t codec_hint, CallForest *out);
bool boundary_codec_parse_def(const CodecEntry *ce, const size_t *p2, size_t p2l, const size_t *p1, size_t p1l,
                              BcSpan *fn_out, BcSpan prm[1 << 1], CallForest *body_out);
void boundary_codec_io(Io *io, BoundaryCodec *bc);
#endif
