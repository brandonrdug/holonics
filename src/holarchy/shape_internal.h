/* shape_internal.h: Private layout shared by shape_chart.c, shape_law.c, shape_engine.c.
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#ifndef HOLARCHY_SHAPE_INTERNAL_H
#define HOLARCHY_SHAPE_INTERNAL_H
#include "holarchy/actions.h"
#include "holarchy/prerequisites.h"
#include "holarchy/shape.h"
#include "planes/planes.h"
#include "ring/field61.h"
#include "transport/relation.h"
#include <limits.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

enum : size_t {
    SH_TWO = 1 << 1, SH_THREE = SH_TWO | 1, SH_FOUR = SH_TWO << 1, SH_FIVE = SH_FOUR | 1,
    SH_SIX = SH_THREE << 1, SH_EIGHT = CHAR_BIT, SH_TEN = SH_EIGHT | SH_TWO, SH_SIXTEEN = SH_EIGHT << 1,
    SH_BYTE = UCHAR_MAX + 1, SH_REC_CAP = (size_t)1 << (HOLD_FRACTION - SH_FOUR),
    SH_SCHEMA_CAP = SH_BYTE, SH_RAW_CAP = SH_BYTE << SH_FOUR, SH_PLACE_BUF = SH_BYTE << SH_TWO,
    SH_MIN_SUP = SH_FOUR, SH_BP_HIST = CHAR_BIT, SH_BP_NIB = SH_FOUR, SH_BP_NIB_ST = SH_SIXTEEN,
    SH_BP_NIB_MASK = SH_SIXTEEN - 1, SH_BP_NIB_OPS = SH_FOUR, SH_BP_NIB_TOT = SH_BP_NIB_OPS + SH_TWO,
    SH_BP_MIN_TOT = SPAN_PLACES, SH_BP_CHECK = SPAN_PLACES,
    SH_NIB_PAIRS = (SH_BP_NIB * (SH_BP_NIB - 1)) >> 1,
    SH_BIT_LANES = ((SH_BP_HIST * (SH_BP_HIST - 1)) >> 1) + SH_BP_HIST,
    SH_NIB_LANES = SH_NIB_PAIRS * SH_BP_NIB_TOT, SH_INLINE_CAP = SPAN_PLACES, SH_CAR_RING = SPAN_PLACES << 1,
    SH_MAX_CRT = CHAR_BIT, SH_MAX_DIGITS = SPAN_PLACES, SH_MIN_CARRY_EQ = SH_FOUR, SH_MAX_RSEPS = CHAR_BIT
};
typedef enum : size_t {
    ALU_NONE = 0, ALU_ADD = 1, ALU_SUB = SH_TWO, ALU_MUL = SH_THREE, ALU_DIV = SH_FOUR, ALU_MOD = SH_FIVE,
    ALU_XOR = SH_SIX, ALU_AFFINE = SH_SIX | 1, ALU_ACTION = SH_EIGHT,
    ALU_COMP_ZB = SH_EIGHT | 1, ALU_COMP_ZA = SH_TEN, ALU_COMP_AZ = SH_TEN | 1, ALU_COMP_BZ = SH_TEN | SH_TWO
} AluKind;
typedef enum : size_t { PERM_NONE = 0, PERM_SINGLE = 1, PERM_COMP_LR = SH_TWO, PERM_COMP_RL = SH_THREE, PERM_SPLIT_FIRST = SH_FOUR, PERM_SPLIT_SECOND = SH_FIVE } PermKind;
typedef enum : size_t { CAR_NONE = 0, CAR_CA = 1, CAR_LFSR = SH_TWO, CAR_PCM16 = SH_THREE, CAR_ARCH8 = SH_FOUR, CAR_VIG = SH_FIVE } CarrierKind;
typedef struct {
    size_t kind, stride, aux, aux2, err_q16, hit_q16, edge_hit_q16;
    size_t vig_lag, vig_tot, *vig_hist;
} ShapeCarrier;

typedef struct {
    size_t *buf, len, cap, *prev_buf, prev_len, prev_cap, *prev2_buf, prev2_len, prev2_cap, last_sym, bp_len, car_len, car_pos;
    span sym_mask[BC_MASK_W], prev_mask[BC_MASK_W];
    size_t paired_miss_gen, paired_miss_cid;
    bool has_last; unsigned char bp_ring[SH_BP_HIST], car_ring[SH_CAR_RING], par_state; size_t ibuf[SH_INLINE_CAP];
} ShapePlace;
typedef struct {
    size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES], bp_ne_acc[CHAR_BIT][SPAN_PLACES], bp_x_eq_acc[CHAR_BIT][SPAN_PLACES], bp_x_ne_acc[CHAR_BIT][SPAN_PLACES];
    size_t bp_nib_hit_acc[SH_TWO][SPAN_PLACES], bp_nib_miss_acc[SH_TWO][SPAN_PLACES];
    size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], bp_fast_nib[SH_TWO][SPAN_PLACES], bp_fast_cnt, bp_pack_ne[SPAN_PLACES], bp_pack_cnt;
    size_t bp_pack_nib[SH_TWO][SH_NIB_PAIRS], bp_pack_x[CHAR_BIT][SH_FOUR], bp_x_pack_cnt, bp_seen, bp_bit_one[CHAR_BIT];
    size_t *rec_pos, rec_n, rec_cap, done_cnt, heard_add;
    bool used, bp_dirty;
} ShapeParSlot;
typedef struct { bool active, inv; size_t d1, d2, hit, miss; } BpBitRule;
typedef struct { bool active, inv; size_t d, j, hit, miss; } BpXRule;
typedef struct { bool active, cross; size_t op, d1, d2, hit, miss; } BpNibRule;
typedef struct { size_t off, len; } ShSpan;
typedef struct { bool is_keyval, is_const; size_t *pfx, pfx_len, *key, key_len, min_len, max_len; } ShSlot;
typedef struct { size_t *bytes, bytes_len; ShSpan *tok; } ShRec;
typedef struct { size_t *sel, sel_len, width, *pi, support; } MoveMap;
typedef struct { bool comm_tested, is_commutative, non_abelian; size_t n_commutators; } WiggleSig;
typedef struct {
    size_t alpha_len, *sym, *val, *inv, *sym_to_val, *sym_to_idx, id_idx, turn_sym, carry_base, max_digits;
    size_t crt_factors[SH_MAX_CRT], n_crt;
    bool has_ring, has_xor_only, has_carry_cocycle, from_rings;
} AlphaChart;
typedef struct {
    size_t canon_id, alpha_id, base, mod_m, turn_sym, support;
    ShapeKind kind; AluKind alu_kind;
    bool has_carry_cocycle, is_echo;
    WiggleSig wiggle; Tube ev;
} CanonLaw;
typedef struct {
    size_t codec_id, *op_name, op_len, canon_id, alpha_id, mod_m, comp1, comp2, *pi_to_canon, *pi_from_canon, pi_len, support, *tbl, tbl_r;
    AluKind kind; bool is_echo, rel_ok, act_ok;
    Tube ev; Relation rel; Actions act;
} CodecOpMap;
typedef struct {
    size_t *fname, fn_len, *p0, p0_len, *p1, p1_len, *body_buf, body_len, codec_id;
    CallForest body;
} DefLaw;
typedef struct { size_t kind, out_s, in_s, sel1_s, sel2_s, width; bool split_sel; } PermLaw;
typedef struct { size_t out_s, op_s, a_s, b_s, dst_s, arg1_s, arg2_s, a_src_s, b_src_s, alpha_id, fixed_comp, fixed_op, support; bool has_fixed_op, is_composed; } AluBinding;
typedef struct {
    size_t n_toks; ShSlot *slot; ShRec *rec; size_t n_rec, rec_cap, *rec_ord, rec_ord_cap;
    PermLaw *perm; size_t n_perm, perm_cap; AluBinding *alu; size_t n_alu, alu_cap;
    size_t first_pred_slot, last_frame, hits; bool has_law, has_tmpl, weighed, is_multi;
} ShSchema;
typedef struct { size_t kind, arg_idx, *bytes, len; } TmplPiece;
typedef struct { size_t *op, op_len; TmplPiece *tail; size_t n_tail; } TmplBranch;
typedef struct { bool *is_arg, *is_op; size_t **lit, *lit_len, n_pfx, op_idx, *arg_pos, n_args; TmplBranch *br; size_t n_br, br_cap; } TemplateLaw;
enum : size_t { TMPL_LIT = 0, TMPL_ARG = 1 };
typedef struct { size_t *bytes, len, *prev_bytes, prev_len, *prev2_bytes, prev2_len, rec_sep, tok_sep; } RawCallRec;

typedef struct ShapeBody {
    BoundaryCodec bc;
    size_t *sym_cnt, *pair, *bind_in, *bind_edge, *bind_standalone, *bind_kv_recs, *bind_rec_hits;
    size_t n_seen, rec_sep, tok_sep, bind_sym, cur_place, n_place, place_cap;
    size_t extra_rsep[SH_MAX_RSEPS], n_extra_rsep;
    bool binary_skip, bind_settled, any_lane_binary, dirty, raw_done, law_any_free_first, schema_any_free_first, tmpl_any_free_first, bp_acc_dirty;
    span tmpl_first_mask[BC_MASK_W];
    const bool *ext_lane_binary; size_t ext_lane_binary_n;
    ShapePlace *place;
    size_t *raw_ring, raw_len, raw_cap, pending_pred, pending_op_idx;
    CutSRState pending_cut; bool pending_is_echo;
    size_t law_first_cap, n_law_schemas; bool *law_first_sym, *tmpl_sep;
    ShSchema *schema; size_t n_schema, schema_cap, sc_nt[SH_SCHEMA_CAP], law_idx[SH_SCHEMA_CAP], n_law_idx;
    TemplateLaw *tmpl; size_t n_tmpl, tmpl_cap, tmpl_sep_cap;
    MoveMap *moves; size_t n_moves, moves_cap;
    AlphaChart *alpha; size_t n_alpha, alpha_cap;
    CanonLaw *canon; size_t n_canon, canon_cap;
    CodecOpMap *ops; size_t n_ops, ops_cap;
    DefLaw *defs; size_t n_defs, defs_cap;
    RawCallRec *calls; size_t n_calls, calls_cap, calls_seen, *call_pair_cnt;
    Prerequisites guard_law; Recent guard_recent; size_t prev_op_hash;
    Block bp_eq[CHAR_BIT], bp_ne[CHAR_BIT], bp_x_eq[CHAR_BIT], bp_x_ne[CHAR_BIT], bp_nib_hit[SH_TWO], bp_nib_miss[SH_TWO];
    size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES], bp_ne_acc[CHAR_BIT][SPAN_PLACES], bp_x_eq_acc[CHAR_BIT][SPAN_PLACES], bp_x_ne_acc[CHAR_BIT][SPAN_PLACES];
    size_t bp_nib_hit_acc[SH_TWO][SPAN_PLACES], bp_nib_miss_acc[SH_TWO][SPAN_PLACES];
    size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], bp_fast_nib[SH_TWO][SPAN_PLACES], bp_fast_cnt, bp_pack_ne[SPAN_PLACES], bp_pack_cnt, bp_bit_tbl[SH_BYTE];
    size_t bp_pack_nib[SH_TWO][SH_NIB_PAIRS], bp_pack_x[CHAR_BIT][SH_FOUR], bp_x_pack_cnt;
    BpBitRule bp_rule[CHAR_BIT]; BpXRule bp_x_rule[CHAR_BIT]; BpNibRule bp_nib_rule[SH_TWO];
    size_t bp_seen, bp_n_rules, bp_bit_one[CHAR_BIT], bp_weigh_gen, bp_last_weigh, tmpl_gen; bool bp_dirty;
    ShapeCarrier carrier;
    ShapeParSlot *par_slots; size_t *par_rec_pos, par_rec_cap, par_rec_n, par_done_total;
    _Atomic span par_busy, par_used_mask; _Atomic bool par_any_used, par_ran, par_have_state;
} ShapeBody;

struct ShapeSnapBody {
    size_t cur_place, active_len, *active_buf, prev_len, *prev_buf, prev2_len, *prev2_buf;
    size_t last_sym, bp_len, car_len, car_pos, pending_pred, hits, tries;
    CutSRState pending_cut; bool has_last, pending_is_echo; unsigned char bp_ring[SH_BP_HIST], car_ring[SH_CAR_RING];
};

static inline bool sh_span_eq(const size_t *a, size_t al, const size_t *b, size_t bl) { return al == bl && (!al || !memcmp(a, b, al * sizeof *a)); }
static inline size_t *sh_dup_words(const size_t *s, size_t n) { if (!n) return NULL; size_t *p = nought(n, sizeof *p); memcpy(p, s, n * sizeof *p); return p; }
static inline bool sh_has_prefix(const size_t *t, size_t tl, const size_t *p, size_t pl) { return tl >= pl && (!pl || !memcmp(t, p, pl * sizeof *t)); }
static inline size_t sh_hash_span(const size_t *a, size_t n) { size_t h = 1; for (size_t i = 0; i < n; i++) h = (h * (SH_BYTE + 1)) ^ (a[i] + 1); return h; }
static inline size_t *sh_pl_buf(ShapePlace *pl) { return pl->buf ? pl->buf : pl->ibuf; }
static inline const size_t *sh_pl_cbuf(const ShapePlace *pl) { return pl->buf ? pl->buf : pl->ibuf; }

void sh_alpha_free(AlphaChart *ac); void sh_canon_free(CanonLaw *cl); void sh_op_free(CodecOpMap *op); void sh_def_free(DefLaw *dl);
size_t sh_bp_add_mod(size_t a, size_t b, size_t mod); size_t sh_bp_sub_mod(size_t a, size_t b, size_t mod); size_t sh_bp_xor(size_t a, size_t b);
size_t sh_table_identity(const size_t *tbl, size_t R);
bool sh_try_cyclic_chart(const size_t *tbl, size_t R, size_t e, size_t g, size_t *val);
bool sh_try_xor_only_chart(const size_t *tbl, size_t R, size_t e, size_t *val);
size_t sh_verify_xor_chart(const size_t *tbl, size_t R, const size_t *val);
size_t sh_verify_sub_chart(const size_t *tbl, size_t R, const size_t *val);
size_t sh_chart_seed_rings(AlphaChart *ac, const Rings *r);
size_t sh_solve_positional_chart(ShapeEngine *se, const CallForest *const *forests, const size_t *const *bufs, size_t n_ex,
                                 size_t K, bool *is_sub_out, bool *is_mul_out, bool need_witness);
bool sh_verify_mod_ex(const AlphaChart *ac, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, bool is_sub, size_t mod_m);
size_t sh_solve_mod_chart(ShapeEngine *se, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex,
                          size_t K, bool *is_sub_out, size_t *mod_out);
bool sh_solve_nested_mod(ShapeEngine *se, size_t cid, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, size_t K);
size_t sh_solve_cayley_op(ShapeEngine *se, const CallForest *const *fs, const size_t *const *bufs, size_t n_ex, size_t K, Actions *act_out, size_t **tbl_out, size_t *order_out);
bool sh_parse_int_chart(const AlphaChart *ac, const size_t *s, size_t len, Count *mag_out, bool *neg_out);
size_t sh_format_int_chart(const AlphaChart *ac, const Count *mag, bool neg, size_t *out, size_t cap);
void sh_measure_sq_defect(ShapeTelemetry *tel, const AlphaChart *ac, const size_t *tbl, size_t R, bool cyclic);
void sh_measure_smith(ShapeTelemetry *tel, size_t base);
void sh_measure_wiggle_ops(ShapeEngine *se);
size_t sh_canon_register_or_merge(ShapeEngine *se, size_t op_id);
bool sh_try_bridge_transfer(ShapeEngine *se, size_t codec_id, const size_t *op_name, size_t op_len,
                            const CallForest *const *forests, const size_t *const *bufs, size_t n_ex);

void sh_bp_free_blocks(ShapeBody *b);
void sh_bp_flush_packed(size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], size_t bp_fast_nib[SH_TWO][SPAN_PLACES], size_t *bp_fast_cnt,
                        size_t bp_pack_ne[SPAN_PLACES], size_t *bp_pack_cnt, size_t bp_pack_nib[SH_TWO][SH_NIB_PAIRS],
                        size_t bp_pack_x[CHAR_BIT][SH_FOUR], size_t *bp_x_pack_cnt, size_t bp_x_eq_acc[CHAR_BIT][SPAN_PLACES],
                        size_t bp_x_ne_acc[CHAR_BIT][SPAN_PLACES], bool to_acc, size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES],
                        size_t bp_ne_acc[CHAR_BIT][SPAN_PLACES], size_t bp_nib_hit_acc[SH_TWO][SPAN_PLACES],
                        size_t bp_nib_miss_acc[SH_TWO][SPAN_PLACES], size_t dst_fast_ne[SPAN_PLACES][CHAR_BIT],
                        size_t dst_fast_nib[SH_TWO][SPAN_PLACES], size_t *dst_fast_cnt);
void sh_bp_flush(ShapeBody *b);
void sh_bp_observe_into(const ShapeBody *b, ShapePlace *pl, size_t sym, bool learn, bool want_x,
                        size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES], size_t bp_ne_acc[CHAR_BIT][SPAN_PLACES],
                        size_t bp_x_eq_acc[CHAR_BIT][SPAN_PLACES], size_t bp_x_ne_acc[CHAR_BIT][SPAN_PLACES],
                        size_t bp_nib_hit_acc[SH_TWO][SPAN_PLACES], size_t bp_nib_miss_acc[SH_TWO][SPAN_PLACES],
                        size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], size_t bp_fast_nib[SH_TWO][SPAN_PLACES], size_t *bp_fast_cnt,
                        size_t bp_pack_ne[SPAN_PLACES], size_t *bp_pack_cnt, size_t bp_pack_nib[SH_TWO][SH_NIB_PAIRS],
                        size_t bp_pack_x[CHAR_BIT][SH_FOUR], size_t *bp_x_pack_cnt, size_t bp_bit_one[CHAR_BIT],
                        size_t *bp_seen, bool *bp_dirty);
void sh_bp_weigh(ShapeEngine *se);
bool sh_bp_predict_tilt(const ShapeEngine *se, size_t place_id, size_t *tilt, size_t n_sym);
size_t sh_eval_single_op(const ShapeBody *b, size_t op_id, size_t va, size_t vb);
size_t sh_eval_comp_op(const ShapeBody *b, size_t kind, size_t op1, size_t op2, size_t va, size_t vb);
size_t sh_eval_any_op(const ShapeBody *b, size_t op_id, size_t va, size_t vb);
size_t sh_find_op_by_name(const ShapeBody *b, const size_t *name, size_t nlen);
void sh_discover_moves_single(ShapeBody *b, ShSchema *sc, bool multi_byte);
void sh_discover_moves_composed(ShapeBody *b, ShSchema *sc);
void sh_discover_alu_single(ShapeEngine *se, ShSchema *sc);
void sh_discover_alu_direct_composed(ShapeBody *b, ShSchema *sc);
void sh_discover_alu_trace(ShapeEngine *se, ShSchema *sc);
void sh_discover_templates(ShapeEngine *se);
void sh_discover_codec_laws(ShapeEngine *se, bool discover_bc);
void sh_rebuild_first_sym(ShapeEngine *se);
size_t sh_predict_next_sym(const ShapeEngine *se, size_t place_id, CutSRState *cut_out, bool *is_echo_out, size_t *op_idx_out);
void sh_calibrated_tilt(const ShapeEngine *se, size_t pred, bool is_echo, size_t op_idx, size_t *tilt, size_t n_sym);
void sh_tmpl_free(TemplateLaw *tl);

bool sh_slot_is_fixed_var(const ShSchema *sc, size_t s, size_t min_w);
size_t sh_split_tokens(const size_t *buf, size_t len, size_t sep1, size_t sep2, ShSpan *out, size_t max_out);
size_t sh_split_tokens_dyn(const size_t *buf, size_t len, size_t sep1, size_t sep2, ShSpan **out, size_t *cap);
size_t sh_tmpl_subtok_dyn(const size_t *buf, size_t len, size_t tok_sep, const bool *seps, size_t K, ShSpan **out, bool **is_sep, size_t *cap);
bool sh_jb_any(const ShapeEngine *se); size_t sh_jb_kinds(const ShapeEngine *se);
bool sh_jb_sep(const ShapeEngine *se, size_t s); size_t sh_jb_bracket(const ShapeEngine *se, size_t s);
bool sh_is_rsep(const ShapeBody *b, size_t sym);
#endif
