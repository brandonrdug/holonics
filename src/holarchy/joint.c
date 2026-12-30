/* joint.c: Coupled-Joint Cayley Action, Chart-Equivariant Positional Move, and Bit-Plane/Linear
 * Algebra Organ (Epoch 2: Holon/Cayley, HNN/GroupKeys, NormalPhases, Mathematics/Unfolding).
 *
 * Modality-agnostic, zero-hardcode (no ASCII delimiters, opcodes, or digit ranges), integer-codec (no IEEE floats),
 * zero signed types, zero bare literals > 1, deterministic io, leak-free snapshots, and exact
 * BoundaryDuality (clamped == free across hear/ask/say).
 */
#include "holarchy/joint.h"
#include "holarchy/actions.h"
#include "holarchy/prerequisites.h"
#include "planes/planes.h"
#include "transport/relation.h"

#include <limits.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum : size_t {
    J_TWO = 1 << 1, J_FOUR = J_TWO << 1, J_EIGHT = J_FOUR << 1, J_SIXTEEN = J_EIGHT << 1,
    J_BYTE_KINDS = (size_t)1 << CHAR_BIT, J_REC_CAP = (size_t)1 << (HOLD_FRACTION - J_FOUR),
    J_SCHEMA_CAP = J_BYTE_KINDS, J_RAW_CAP = J_BYTE_KINDS << J_FOUR,
    J_PLACE_BUF_CAP = J_BYTE_KINDS << J_TWO, J_MIN_SUPPORT = J_FOUR,
    J_BP_HIST = CHAR_BIT, J_BP_NIB = J_FOUR, J_BP_NIB_STATES = J_SIXTEEN,
    J_BP_NIB_MASK = J_SIXTEEN - 1,
    J_BP_NIB_OPS = J_FOUR, J_BP_MIN_TOT = SPAN_PLACES, J_BP_CHECK = SPAN_PLACES,
    J_NIB_PAIRS = (J_BP_NIB * (J_BP_NIB - 1)) >> 1, J_TMPL_MASK_W = J_BYTE_KINDS / SPAN_PLACES,
    J_NIB_OPS_TOT = J_BP_NIB_OPS + J_TWO,
    J_INLINE_CAP = SPAN_PLACES
};

enum AluKind { ALU_NONE = 0, ALU_ADD, ALU_SUB, ALU_XOR, ALU_AFFINE, ALU_ACTION, ALU_COMP_ZB, ALU_COMP_ZA, ALU_COMP_AZ, ALU_COMP_BZ };
enum PermKind { PERM_NONE = 0, PERM_SINGLE, PERM_COMP_LR, PERM_COMP_RL, PERM_SPLIT_FIRST, PERM_SPLIT_SECOND };
typedef struct {
    size_t *buf, len, cap, *prev_buf, prev_len, prev_cap, *prev2_buf, prev2_len, prev2_cap, last_sym, bp_len;
    bool has_last;
    unsigned char bp_ring[J_BP_HIST], par_state;
    size_t ibuf[J_INLINE_CAP];
} JointPlace;
typedef struct {
    size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES], bp_ne_acc[CHAR_BIT][SPAN_PLACES];
    size_t bp_x_eq_acc[CHAR_BIT][SPAN_PLACES], bp_x_ne_acc[CHAR_BIT][SPAN_PLACES];
    size_t bp_nib_hit_acc[J_TWO][SPAN_PLACES], bp_nib_miss_acc[J_TWO][SPAN_PLACES];
    size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], bp_fast_nib[J_TWO][SPAN_PLACES], bp_fast_cnt;
    size_t bp_pack_ne[SPAN_PLACES], bp_pack_cnt, bp_pack_nib[J_TWO][J_NIB_PAIRS], bp_pack_x[CHAR_BIT][J_FOUR], bp_x_pack_cnt;
    size_t bp_seen, bp_bit_one[CHAR_BIT];
    size_t *rec_pos, rec_n, rec_cap, done_cnt, heard_add;
    bool used, bp_dirty;
} JointParSlot;
typedef struct { bool active, inv; size_t d1, d2, hit, miss; } BpBitRule;
typedef struct { bool active, inv; size_t d, j, hit, miss; } BpXRule;
typedef struct { bool active, cross; size_t op, d1, d2, hit, miss; } BpNibRule;
typedef struct { size_t off, len; } JointSpan;
typedef struct { bool is_keyval, is_const; size_t *pfx, pfx_len, *key, key_len, min_len, max_len; } JointSlot;
typedef struct { size_t *bytes, bytes_len; JointSpan *tok; } JointRec;
typedef struct { size_t *sel, sel_len, width, *pi, support; } MoveMap;
typedef struct { size_t *name, name_len, alpha_id, kind, comp1, comp2, support; Relation rel; bool rel_ok; Actions act; bool act_ok; } OpLaw;
typedef struct { size_t alpha_len, *sym, *val, *inv, *sym_to_val, *sym_to_idx, id_idx; bool has_ring, has_xor_only; } AlphaChart;
typedef struct { size_t kind, out_s, in_s, sel1_s, sel2_s, width; bool split_sel; } PermLaw;
typedef struct { size_t out_s, op_s, a_s, b_s, dst_s, arg1_s, arg2_s, a_src_s, b_src_s, alpha_id, fixed_comp, fixed_op; bool has_fixed_op, is_composed; size_t support; } AluBinding;
typedef struct { size_t n_toks; JointSlot *slot; JointRec *rec; size_t n_rec, rec_cap, *rec_ord, rec_ord_cap; PermLaw *perm; size_t n_perm, perm_cap; AluBinding *alu; size_t n_alu, alu_cap, first_pred_slot, last_frame, hits; bool has_law, has_tmpl, weighed, is_multi; } JointSchema;
typedef struct { size_t kind, arg_idx, *bytes, len; } TmplPiece;
typedef struct { size_t *op, op_len; TmplPiece *tail; size_t n_tail; } TmplBranch;
typedef struct { bool *is_arg, *is_op; size_t **lit, *lit_len, n_pfx, op_idx, *arg_pos, n_args; TmplBranch *br; size_t n_br, br_cap; } TemplateLaw;
typedef struct { const size_t *bytes; size_t bytes_len, na, sc_idx, n_lines; JointSpan *a; bool *is_sep; } TmplRec;
enum { TMPL_LIT = 0, TMPL_ARG };

typedef struct { size_t tmpl, br; } TmplOpHit;
typedef struct { size_t off, len; bool has_multi; } TmplOpSpan;
typedef struct JointBody JointBody;
typedef struct JointSnapBody JointSnapBody;
struct JointBody {
    size_t *sym_cnt, *pair, *bind_in, *bind_edge, *bind_standalone, *bind_kv_recs, *bind_rec_hits;
    size_t n_seen, rec_sep, tok_sep, bind_sym, cur_place, n_place, place_cap;
    bool binary_skip, bind_settled, any_lane_binary, dirty, raw_done, law_any_free_first, tmpl_any_free_first, tmpl_has_multi, bp_acc_dirty;
    const bool *ext_lane_binary;
    size_t ext_lane_binary_n;
    JointPlace *place;
    size_t *raw_ring, raw_len, raw_cap, pending_pred, law_first_cap, n_law_schemas;
    bool *law_first_sym, *tmpl_sep;
    JointSchema *schema; size_t n_schema, schema_cap;
    size_t sc_nt[J_SCHEMA_CAP];
    size_t law_idx[J_SCHEMA_CAP], n_law_idx, law_min_pred_slot;
    TemplateLaw *tmpl; size_t n_tmpl, tmpl_cap, tmpl_sep_cap;
    MoveMap *moves; size_t n_moves, moves_cap;
    AlphaChart *alpha; size_t n_alpha, alpha_cap;
    OpLaw *ops; size_t n_ops, ops_cap;
    Prerequisites guard_law; Recent guard_recent; size_t prev_op_hash;
    Block bp_eq[CHAR_BIT], bp_ne[CHAR_BIT], bp_x_eq[CHAR_BIT], bp_x_ne[CHAR_BIT], bp_nib_hit[J_TWO], bp_nib_miss[J_TWO];
    size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES], bp_ne_acc[CHAR_BIT][SPAN_PLACES];
    size_t bp_x_eq_acc[CHAR_BIT][SPAN_PLACES], bp_x_ne_acc[CHAR_BIT][SPAN_PLACES];
    size_t bp_nib_hit_acc[J_TWO][SPAN_PLACES], bp_nib_miss_acc[J_TWO][SPAN_PLACES];
    size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], bp_fast_nib[J_TWO][SPAN_PLACES], bp_fast_cnt;
    size_t bp_pack_ne[SPAN_PLACES], bp_pack_cnt, bp_bit_tbl[J_BYTE_KINDS];
    size_t bp_pack_nib[J_TWO][J_NIB_PAIRS], bp_pack_x[CHAR_BIT][J_FOUR], bp_x_pack_cnt;
    BpBitRule bp_rule[CHAR_BIT]; BpXRule bp_x_rule[CHAR_BIT]; BpNibRule bp_nib_rule[J_TWO];
    size_t bp_seen, bp_n_rules, bp_bit_one[CHAR_BIT]; bool bp_dirty;
    bool schema_any_free_first;
    bool *schema_first_sym;
    size_t schema_first_cap;
    bool *tmpl_is_multi;
    size_t tmpl_multi_cap;
    size_t *tmpl_idx_pool, tmpl_idx_cap, tmpl_first_off[J_BYTE_KINDS + 1];
    size_t *tmpl_free_idx, tmpl_n_free, tmpl_free_cap;
    size_t *tmpl_req_mask, *tmpl_op_mask, tmpl_mask_cap;
    bool *tmpl_has_op_wild;
    size_t *tmpl_min_bytes, *tmpl_min_seps, tmpl_min_cap;
    size_t tmpl_free_min_bytes, tmpl_free_min_seps, tmpl_free_req_all[J_TMPL_MASK_W];
    Runs *tmpl_op_trie; size_t tmpl_op_trie_n, tmpl_op_trie_cap;
    TmplOpSpan *tmpl_op_span; size_t tmpl_n_op_span, tmpl_op_span_cap;
    TmplOpHit *tmpl_op_hits; size_t tmpl_n_op_hits, tmpl_op_hits_cap;
    size_t *tmpl_op_pos, tmpl_n_op_pos, tmpl_op_pos_cap, tmpl_max_pfx, tmpl_min_op_idx;
    size_t *tmpl_wild_op, tmpl_n_wild_op, tmpl_wild_op_cap;
    size_t *tmpl_multi_late_pool, tmpl_multi_late_cap, tmpl_multi_late_off[J_BYTE_KINDS + 1];
    size_t *tmpl_multi_late_free, tmpl_n_multi_late_free, tmpl_multi_late_free_cap;
    size_t tmpl_multi_max_op_idx, tmpl_sep_mask[J_TMPL_MASK_W], tmpl_any_op_first_mask[J_TMPL_MASK_W];
    size_t *tmpl_op_first_mask, *tmpl_op_len_mask, tmpl_op_mask_cap;
    size_t bp_weigh_gen, tmpl_gen, bp_last_weigh;
    JointParSlot *par_slots;
    size_t *par_rec_pos, par_rec_cap, par_rec_n, par_done_total;
    _Atomic span par_busy, par_used_mask;
    _Atomic bool par_any_used, par_ran, par_have_state;
};

struct JointSnapBody {
    size_t cur_place, active_len, *active_buf, prev_len, *prev_buf, prev2_len, *prev2_buf, last_sym, bp_len, pending_pred, hits, tries;
    bool has_last; unsigned char bp_ring[J_BP_HIST];
};

/* ---- helpers -------------------------------------------------------------------------------- */

static bool span_eq(const size_t *a, size_t al, const size_t *b, size_t bl) { return al == bl && (!al || !memcmp(a, b, al * sizeof *a)); }
static size_t *dup_words(const size_t *src, size_t n) { if (!n) return NULL; size_t *p = nought(n, sizeof *p); memcpy(p, src, n * sizeof *p); return p; }
static size_t hash_span(const size_t *a, size_t n) { size_t h = 1; for (size_t i = 0; i < n; i++) h = (h * (J_BYTE_KINDS + 1)) ^ (a[i] + 1); return h; }
static bool has_prefix(const size_t *tok, size_t tlen, const size_t *pfx, size_t plen) { return tlen >= plen && (!plen || !memcmp(tok, pfx, plen * sizeof *tok)); }
static void slot_free(JointSlot *sl) { free(sl->pfx), free(sl->key), *sl = (JointSlot){0}; }
static void rec_free(JointRec *r) { free(r->bytes), free(r->tok), *r = (JointRec){0}; }
static void schema_free(JointSchema *sc) {
    for (size_t i = 0; i < sc->n_toks; i++) slot_free(&sc->slot[i]);
    for (size_t i = 0; i < sc->n_rec; i++) rec_free(&sc->rec[i]);
    free(sc->slot), free(sc->rec), free(sc->rec_ord), free(sc->perm), free(sc->alu), *sc = (JointSchema){0};
}
static void alpha_free(AlphaChart *a) { free(a->sym), free(a->val), free(a->inv), free(a->sym_to_val), free(a->sym_to_idx), *a = (AlphaChart){0}; }
static void op_free(OpLaw *op) { free(op->name); if (op->rel_ok) relation_free(&op->rel); if (op->act_ok) actions_free(&op->act); *op = (OpLaw){0}; }
static void tmpl_free(TemplateLaw *tl) {
    for (size_t i = 0; i < tl->n_pfx; i++) free(tl->lit[i]);
    free(tl->is_arg), free(tl->is_op), free(tl->lit), free(tl->lit_len), free(tl->arg_pos);
    for (size_t i = 0; i < tl->n_br; i++) {
        free(tl->br[i].op);
        for (size_t k = 0; k < tl->br[i].n_tail; k++) free(tl->br[i].tail[k].bytes);
        free(tl->br[i].tail);
    }
    free(tl->br), *tl = (TemplateLaw){0};
}
static _Atomic size_t e33_bp_uid;
static _Atomic size_t e33_tmpl_uid;
static void bp_free_blocks(JointBody *b) {
    for (size_t k = 0; k < CHAR_BIT; k++) block_free(&b->bp_eq[k]), block_free(&b->bp_ne[k]), block_free(&b->bp_x_eq[k]), block_free(&b->bp_x_ne[k]);
    for (size_t nh = 0; nh < J_TWO; nh++) block_free(&b->bp_nib_hit[nh]), block_free(&b->bp_nib_miss[nh]);
    memset(b->bp_eq_acc, 0, sizeof b->bp_eq_acc), memset(b->bp_ne_acc, 0, sizeof b->bp_ne_acc);
    memset(b->bp_x_eq_acc, 0, sizeof b->bp_x_eq_acc), memset(b->bp_x_ne_acc, 0, sizeof b->bp_x_ne_acc);
    memset(b->bp_nib_hit_acc, 0, sizeof b->bp_nib_hit_acc), memset(b->bp_nib_miss_acc, 0, sizeof b->bp_nib_miss_acc);
    memset(b->bp_fast_ne, 0, sizeof b->bp_fast_ne), memset(b->bp_fast_nib, 0, sizeof b->bp_fast_nib);
    memset(b->bp_pack_ne, 0, sizeof b->bp_pack_ne), b->bp_pack_cnt = 0;
    memset(b->bp_pack_nib, 0, sizeof b->bp_pack_nib), memset(b->bp_pack_x, 0, sizeof b->bp_pack_x), b->bp_x_pack_cnt = 0;
    b->bp_fast_cnt = 0;
    memset(b->bp_rule, 0, sizeof b->bp_rule), memset(b->bp_x_rule, 0, sizeof b->bp_x_rule), memset(b->bp_nib_rule, 0, sizeof b->bp_nib_rule);
    memset(b->bp_bit_one, 0, sizeof b->bp_bit_one);
    b->bp_seen = b->bp_n_rules = b->bp_last_weigh = 0, b->bp_dirty = b->bp_acc_dirty = false;
    b->bp_weigh_gen = ++e33_bp_uid;
}

static void body_clear_laws(JointBody *b) {
    for (size_t i = 0; i < b->n_tmpl; i++) tmpl_free(&b->tmpl[i]);
    free(b->tmpl), b->tmpl = NULL, b->n_tmpl = b->tmpl_cap = 0;
    if (b->tmpl_sep && b->tmpl_sep_cap) memset(b->tmpl_sep, 0, b->tmpl_sep_cap * sizeof *b->tmpl_sep);
    for (size_t i = 0; i < b->n_moves; i++) free(b->moves[i].sel), free(b->moves[i].pi);
    free(b->moves), b->moves = NULL, b->n_moves = b->moves_cap = 0;
    for (size_t i = 0; i < b->n_alpha; i++) alpha_free(&b->alpha[i]);
    free(b->alpha), b->alpha = NULL, b->n_alpha = b->alpha_cap = 0;
    for (size_t i = 0; i < b->n_ops; i++) op_free(&b->ops[i]);
    free(b->ops), b->ops = NULL, b->n_ops = b->ops_cap = 0;
    for (size_t i = 0; i < b->n_schema; i++)
        b->schema[i].n_perm = b->schema[i].n_alu = 0, b->schema[i].has_law = b->schema[i].has_tmpl = false, b->schema[i].first_pred_slot = NONE;
    prerequisites_free(&b->guard_law), b->guard_law.kind = PRIOR_SINGLE;
    recent_free(&b->guard_recent), b->prev_op_hash = 0;
    if (b->law_first_sym && b->law_first_cap) memset(b->law_first_sym, 0, b->law_first_cap * sizeof *b->law_first_sym);
    b->law_any_free_first = b->tmpl_any_free_first = b->tmpl_has_multi = false;
    b->n_law_schemas = 0, b->n_law_idx = 0, b->law_min_pred_slot = NONE;
    for (size_t i = 0; i < b->tmpl_op_trie_n; i++) runs_free(&b->tmpl_op_trie[i]);
    b->tmpl_op_trie_n = b->tmpl_n_op_span = b->tmpl_n_op_hits = 0;
    b->tmpl_n_op_pos = b->tmpl_n_wild_op = b->tmpl_n_multi_late_free = b->tmpl_max_pfx = 0;
    b->tmpl_min_op_idx = NONE, b->tmpl_multi_max_op_idx = 0;
    memset(b->tmpl_multi_late_off, 0, sizeof b->tmpl_multi_late_off);
    memset(b->tmpl_sep_mask, 0, sizeof b->tmpl_sep_mask);
    b->tmpl_gen = ++e33_tmpl_uid;
}
static void body_clear_schemas(JointBody *b) {
    body_clear_laws(b);
    for (size_t i = 0; i < b->n_schema; i++) schema_free(&b->schema[i]);
    free(b->schema), b->schema = NULL, b->n_schema = b->schema_cap = 0;
    memset(b->sc_nt, 0, sizeof b->sc_nt);
}
static inline size_t *pl_buf(JointPlace *pl) { return pl->buf ? pl->buf : pl->ibuf; }
static inline const size_t *pl_cbuf(const JointPlace *pl) { return pl->buf ? pl->buf : pl->ibuf; }
static inline void pl_buf_push(JointPlace *pl, size_t sym) {
    if (!pl->buf && pl->len < J_INLINE_CAP) { pl->ibuf[pl->len++] = sym; return; }
    if (!pl->buf) {
        pl->buf = room_for(pl->buf, &pl->cap, pl->len + 1, sizeof *pl->buf);
        if (pl->len) memcpy(pl->buf, pl->ibuf, pl->len * sizeof *pl->buf);
    } else pl->buf = room_for(pl->buf, &pl->cap, pl->len + 1, sizeof *pl->buf);
    pl->buf[pl->len++] = sym;
}
static inline void pl_buf_copy_in(JointPlace *pl, const size_t *src, size_t len) {
    if (!len) { pl->len = 0; return; }
    if (len <= J_INLINE_CAP && !pl->buf) { memcpy(pl->ibuf, src, len * sizeof *src); pl->len = len; return; }
    pl->buf = room_for(pl->buf, &pl->cap, len, sizeof *pl->buf);
    memcpy(pl->buf, src, len * sizeof *src);
    pl->len = len;
}
static JointPlace *place_at(JointBody *b, size_t p) {
    if (p >= b->n_place) { size_t need = p + 1; b->place = nought_for(b->place, &b->place_cap, need, sizeof *b->place); b->n_place = need; }
    return &b->place[p];
}
static bool buf_has_sym(const size_t *buf, size_t len, size_t sym) {
    if (sym == NONE) return false;
    for (size_t i = 0; i < len; i++) if (buf[i] == sym) return true;
    return false;
}
static size_t split_tokens_sep(const size_t *buf, size_t len, size_t sep1, size_t sep2, JointSpan **out, size_t *cap) {
    size_t n = 0, i = 0;
    while (i < len) {
        while (i < len && (buf[i] == sep1 || buf[i] == sep2)) i++;
        if (i == len) break;
        size_t st = i; while (i < len && buf[i] != sep1 && buf[i] != sep2) i++;
        *out = room_for(*out, cap, n + 1, sizeof **out), (*out)[n++] = (JointSpan){st, i - st};
    }
    return n;
}
static size_t split_tokens_sep_into(const size_t *buf, size_t len, size_t sep1, size_t sep2, JointSpan *out, size_t max_out) {
    size_t n = 0, i = 0;
    while (i < len) {
        while (i < len && (buf[i] == sep1 || buf[i] == sep2)) i++;
        if (i == len) break;
        size_t st = i; while (i < len && buf[i] != sep1 && buf[i] != sep2) i++;
        if (n >= max_out) return NONE;
        out[n++] = (JointSpan){st, i - st};
    }
    return n;
}
static size_t split_tokens(const size_t *buf, size_t len, size_t tok_sep, JointSpan **out, size_t *cap) {
    return split_tokens_sep(buf, len, tok_sep, tok_sep, out, cap);
}
static size_t split_tokens_into(const size_t *buf, size_t len, size_t tok_sep, JointSpan *out, size_t max_out) {
    return split_tokens_sep_into(buf, len, tok_sep, tok_sep, out, max_out);
}
static void rebuild_law_first_sym(CoupledJoint *j) {
    JointBody *b = j->body; size_t K = j->kinds ? j->kinds : 1;
    if (b->law_first_cap != K || !b->law_first_sym)
        free(b->law_first_sym), b->law_first_sym = nought(K, sizeof *b->law_first_sym), b->law_first_cap = K;
    else memset(b->law_first_sym, 0, K * sizeof *b->law_first_sym);
    if (b->schema_first_cap != K || !b->schema_first_sym)
        free(b->schema_first_sym), b->schema_first_sym = nought(K, sizeof *b->schema_first_sym), b->schema_first_cap = K;
    else memset(b->schema_first_sym, 0, K * sizeof *b->schema_first_sym);
    b->law_any_free_first = b->schema_any_free_first = b->tmpl_any_free_first = b->tmpl_has_multi = false;
    b->n_law_schemas = 0, b->n_law_idx = 0, b->law_min_pred_slot = NONE;
    for (size_t s = 0; s < b->n_schema; s++) {
        const JointSchema *sc = &b->schema[s];
        if (!sc->has_law || sc->first_pred_slot == NONE || !sc->n_toks) continue;
        b->n_law_schemas++;
        if (b->n_law_idx < J_SCHEMA_CAP) b->law_idx[b->n_law_idx++] = s;
        if (sc->first_pred_slot < b->law_min_pred_slot) b->law_min_pred_slot = sc->first_pred_slot;
        const JointSlot *s0 = &sc->slot[0];
        if ((s0->is_const || s0->is_keyval) && s0->pfx_len > 0 && s0->pfx[0] < j->kinds)
            b->law_first_sym[s0->pfx[0]] = true, b->schema_first_sym[s0->pfx[0]] = true;
        else b->law_any_free_first = b->schema_any_free_first = true;
    }
    if (b->n_tmpl > b->tmpl_multi_cap) {
        b->tmpl_is_multi = resized(b->tmpl_is_multi, b->n_tmpl, sizeof *b->tmpl_is_multi);
        b->tmpl_multi_cap = b->n_tmpl;
    }
    if (b->n_tmpl > b->tmpl_mask_cap) {
        b->tmpl_req_mask = resized(b->tmpl_req_mask, b->n_tmpl * J_TMPL_MASK_W, sizeof *b->tmpl_req_mask);
        b->tmpl_op_mask = resized(b->tmpl_op_mask, b->n_tmpl * J_TMPL_MASK_W, sizeof *b->tmpl_op_mask);
        b->tmpl_has_op_wild = resized(b->tmpl_has_op_wild, b->n_tmpl, sizeof *b->tmpl_has_op_wild);
        b->tmpl_mask_cap = b->n_tmpl;
    }
    if (b->n_tmpl > b->tmpl_idx_cap) {
        b->tmpl_idx_pool = resized(b->tmpl_idx_pool, b->n_tmpl, sizeof *b->tmpl_idx_pool);
        b->tmpl_idx_cap = b->n_tmpl;
    }
    if (b->n_tmpl > b->tmpl_free_cap) {
        b->tmpl_free_idx = resized(b->tmpl_free_idx, b->n_tmpl, sizeof *b->tmpl_free_idx);
        b->tmpl_free_cap = b->n_tmpl;
    }
    if (b->n_tmpl > b->tmpl_min_cap) {
        b->tmpl_min_bytes = resized(b->tmpl_min_bytes, b->n_tmpl, sizeof *b->tmpl_min_bytes);
        b->tmpl_min_seps = resized(b->tmpl_min_seps, b->n_tmpl, sizeof *b->tmpl_min_seps);
        b->tmpl_min_cap = b->n_tmpl;
    }
    size_t fcnt[J_BYTE_KINDS] = {0};
    b->tmpl_n_free = 0;
    b->tmpl_free_min_bytes = NONE, b->tmpl_free_min_seps = NONE;
    memset(b->tmpl_free_req_all, 0, sizeof b->tmpl_free_req_all);
    bool free_req_init = false;
    for (size_t i = 0; i < b->n_tmpl; i++) {
        const TemplateLaw *tl = &b->tmpl[i];
        b->tmpl_is_multi[i] = false;
        size_t *rm = b->tmpl_req_mask + i * J_TMPL_MASK_W, *om = b->tmpl_op_mask + i * J_TMPL_MASK_W;
        memset(rm, 0, J_TMPL_MASK_W * sizeof *rm), memset(om, 0, J_TMPL_MASK_W * sizeof *om);
        b->tmpl_has_op_wild[i] = false;
        b->tmpl_min_bytes[i] = b->tmpl_min_seps[i] = 0;
        if (!tl->n_br || !tl->n_pfx) continue;
        bool op_may_sep = false;
        size_t min_op = NONE;
        for (size_t br = 0; br < tl->n_br; br++) {
            if (tl->br[br].op_len < min_op) min_op = tl->br[br].op_len;
            if (tl->br[br].op_len == 1 && tl->br[br].op[0] < j->kinds && b->tmpl_sep && b->tmpl_sep[tl->br[br].op[0]])
                op_may_sep = true;
            if (!tl->br[br].op_len || tl->br[br].op[0] >= J_BYTE_KINDS) { b->tmpl_has_op_wild[i] = true; continue; }
            size_t ch = tl->br[br].op[0];
            om[ch / SPAN_PLACES] |= (size_t)1 << (ch % SPAN_PLACES);
        }
        if (min_op == NONE) min_op = 0;
        size_t mb = 0, ms = 0;
        bool prev_may_sep = true;
        for (size_t q = 0; q < tl->n_pfx; q++) {
            bool cur_may_sep = false, cur_is_sep = false;
            if (tl->is_op[q]) {
                mb += min_op;
                cur_may_sep = op_may_sep || !min_op;
            } else if (tl->is_arg[q]) {
                mb += 1;
            } else if (tl->lit_len[q]) {
                mb += tl->lit_len[q];
                if (tl->lit_len[q] == 1 && tl->lit[q][0] < j->kinds && b->tmpl_sep && b->tmpl_sep[tl->lit[q][0]])
                    cur_is_sep = cur_may_sep = true, ms++;
                for (size_t c = 0; c < tl->lit_len[q]; c++) {
                    size_t ch = tl->lit[q][c];
                    if (ch < J_BYTE_KINDS) rm[ch / SPAN_PLACES] |= (size_t)1 << (ch % SPAN_PLACES);
                }
            }
            if (q && !prev_may_sep && !cur_may_sep) mb++, ms++;
            prev_may_sep = cur_may_sep || cur_is_sep;
        }
        b->tmpl_min_bytes[i] = mb, b->tmpl_min_seps[i] = ms;
        bool is_free = false;
        if (!tl->is_op[0] && !tl->is_arg[0] && tl->lit_len[0] && tl->lit[0][0] < j->kinds) {
            b->law_first_sym[tl->lit[0][0]] = true;
            if (tl->lit[0][0] < J_BYTE_KINDS) fcnt[tl->lit[0][0]]++;
            else b->tmpl_free_idx[b->tmpl_n_free++] = i, is_free = true;
        } else {
            b->law_any_free_first = b->tmpl_any_free_first = true;
            b->tmpl_free_idx[b->tmpl_n_free++] = i, is_free = true;
        }
        if (is_free) {
            if (mb < b->tmpl_free_min_bytes) b->tmpl_free_min_bytes = mb;
            if (ms < b->tmpl_free_min_seps) b->tmpl_free_min_seps = ms;
            if (!free_req_init) memcpy(b->tmpl_free_req_all, rm, J_TMPL_MASK_W * sizeof *rm), free_req_init = true;
            else for (size_t w = 0; w < J_TMPL_MASK_W; w++) b->tmpl_free_req_all[w] &= rm[w];
        }
        bool multi = false;
        if (b->rec_sep != NONE) {
            for (size_t q = 0; q < tl->n_pfx && !multi; q++)
                if (!tl->is_op[q] && !tl->is_arg[q] && tl->lit_len[q] == 1 && tl->lit[q][0] == b->rec_sep) multi = true;
            for (size_t br = 0; br < tl->n_br && !multi; br++)
                for (size_t k = 0; k < tl->br[br].n_tail && !multi; k++)
                    if (tl->br[br].tail[k].kind == TMPL_LIT)
                        for (size_t q = 0; q < tl->br[br].tail[k].len && !multi; q++)
                            if (tl->br[br].tail[k].bytes[q] == b->rec_sep) multi = true;
        }
        b->tmpl_is_multi[i] = multi;
        if (multi) b->tmpl_has_multi = true;
    }
    b->tmpl_first_off[0] = 0;
    for (size_t c = 0; c < J_BYTE_KINDS; c++) b->tmpl_first_off[c + 1] = b->tmpl_first_off[c] + fcnt[c], fcnt[c] = b->tmpl_first_off[c];
    for (size_t i = 0; i < b->n_tmpl; i++) {
        const TemplateLaw *tl = &b->tmpl[i];
        if (!tl->n_br || !tl->n_pfx) continue;
        if (!tl->is_op[0] && !tl->is_arg[0] && tl->lit_len[0] && tl->lit[0][0] < j->kinds && tl->lit[0][0] < J_BYTE_KINDS)
            b->tmpl_idx_pool[fcnt[tl->lit[0][0]]++] = i;
    }
    /* Exact op-token Runs trie: O(len(op)) lookup, zero linear scans over branches. */
    for (size_t i = 0; i < b->tmpl_op_trie_n; i++) runs_free(&b->tmpl_op_trie[i]);
    b->tmpl_op_trie_n = b->tmpl_n_op_span = b->tmpl_n_op_hits = 0;
    b->tmpl_n_op_pos = b->tmpl_n_wild_op = b->tmpl_n_multi_late_free = b->tmpl_max_pfx = 0;
    b->tmpl_min_op_idx = NONE, b->tmpl_multi_max_op_idx = 0;
    size_t max_oi = 0, ml_cnt[J_BYTE_KINDS] = {0};
    bool any_oi = false;
    for (size_t i = 0; i < b->n_tmpl; i++) {
        const TemplateLaw *tl = &b->tmpl[i];
        if (!tl->n_br || !tl->n_pfx) continue;
        any_oi = true;
        if (tl->n_pfx > b->tmpl_max_pfx) b->tmpl_max_pfx = tl->n_pfx;
        if (tl->op_idx < b->tmpl_min_op_idx) b->tmpl_min_op_idx = tl->op_idx;
        if (tl->op_idx > max_oi) max_oi = tl->op_idx;
        if (b->tmpl_is_multi[i]) {
            if (tl->op_idx > b->tmpl_multi_max_op_idx) b->tmpl_multi_max_op_idx = tl->op_idx;
            if (!tl->is_op[0] && !tl->is_arg[0] && tl->lit_len[0] && tl->lit[0][0] < J_BYTE_KINDS)
                ml_cnt[tl->lit[0][0]]++;
            else {
                b->tmpl_multi_late_free = room_for(b->tmpl_multi_late_free, &b->tmpl_multi_late_free_cap,
                                                   b->tmpl_n_multi_late_free + 1, sizeof *b->tmpl_multi_late_free);
                b->tmpl_multi_late_free[b->tmpl_n_multi_late_free++] = i;
            }
        }
        bool seen_pos = false;
        for (size_t q = 0; q < b->tmpl_n_op_pos && !seen_pos; q++) seen_pos = b->tmpl_op_pos[q] == tl->op_idx;
        if (!seen_pos) {
            b->tmpl_op_pos = room_for(b->tmpl_op_pos, &b->tmpl_op_pos_cap, b->tmpl_n_op_pos + 1, sizeof *b->tmpl_op_pos);
            b->tmpl_op_pos[b->tmpl_n_op_pos++] = tl->op_idx;
        }
    }
    b->tmpl_multi_late_off[0] = 0;
    for (size_t c = 0; c < J_BYTE_KINDS; c++)
        b->tmpl_multi_late_off[c + 1] = b->tmpl_multi_late_off[c] + ml_cnt[c], ml_cnt[c] = b->tmpl_multi_late_off[c];
    if (b->tmpl_multi_late_off[J_BYTE_KINDS] > b->tmpl_multi_late_cap) {
        b->tmpl_multi_late_pool = resized(b->tmpl_multi_late_pool, b->tmpl_multi_late_off[J_BYTE_KINDS], sizeof *b->tmpl_multi_late_pool);
        b->tmpl_multi_late_cap = b->tmpl_multi_late_off[J_BYTE_KINDS];
    }
    for (size_t i = 0; i < b->n_tmpl; i++) {
        const TemplateLaw *tl = &b->tmpl[i];
        if (!tl->n_br || !tl->n_pfx || !b->tmpl_is_multi[i]) continue;
        if (!tl->is_op[0] && !tl->is_arg[0] && tl->lit_len[0] && tl->lit[0][0] < J_BYTE_KINDS)
            b->tmpl_multi_late_pool[ml_cnt[tl->lit[0][0]]++] = i;
    }
    for (size_t a = 1; a < b->tmpl_n_op_pos; a++) {
        size_t v = b->tmpl_op_pos[a], q = a;
        while (q && b->tmpl_op_pos[q - 1] > v) b->tmpl_op_pos[q] = b->tmpl_op_pos[q - 1], q--;
        b->tmpl_op_pos[q] = v;
    }
    if (!any_oi) return;
    size_t ntrie = max_oi + 1;
    if (ntrie > b->tmpl_op_trie_cap) {
        b->tmpl_op_trie = resized(b->tmpl_op_trie, ntrie, sizeof *b->tmpl_op_trie);
        b->tmpl_op_trie_cap = ntrie;
    }
    if (ntrie > b->tmpl_op_mask_cap) {
        b->tmpl_op_first_mask = resized(b->tmpl_op_first_mask, ntrie * J_TMPL_MASK_W, sizeof *b->tmpl_op_first_mask);
        b->tmpl_op_len_mask = resized(b->tmpl_op_len_mask, ntrie, sizeof *b->tmpl_op_len_mask);
        b->tmpl_op_mask_cap = ntrie;
    }
    memset(b->tmpl_op_first_mask, 0, ntrie * J_TMPL_MASK_W * sizeof *b->tmpl_op_first_mask);
    memset(b->tmpl_op_len_mask, 0, ntrie * sizeof *b->tmpl_op_len_mask);
    memset(b->tmpl_sep_mask, 0, sizeof b->tmpl_sep_mask);
    if (b->tmpl_sep) {
        size_t klim = b->tmpl_sep_cap < J_BYTE_KINDS ? b->tmpl_sep_cap : J_BYTE_KINDS;
        for (size_t c = 0; c < klim; c++)
            if (b->tmpl_sep[c]) b->tmpl_sep_mask[c / SPAN_PLACES] |= (size_t)1 << (c % SPAN_PLACES);
    }
    if (b->tok_sep < J_BYTE_KINDS) b->tmpl_sep_mask[b->tok_sep / SPAN_PLACES] |= (size_t)1 << (b->tok_sep % SPAN_PLACES);
    for (size_t q = 0; q < ntrie; q++) runs_init(&b->tmpl_op_trie[q], NONE), b->tmpl_op_trie[q].flat_root = true;
    b->tmpl_op_trie_n = ntrie;
    size_t n_span = 0, n_hits = 0;
    for (size_t i = 0; i < b->n_tmpl; i++) {
        const TemplateLaw *tl = &b->tmpl[i];
        if (!tl->n_br || !tl->n_pfx) continue;
        Runs *tr = &b->tmpl_op_trie[tl->op_idx];
        size_t *fm = b->tmpl_op_first_mask + tl->op_idx * J_TMPL_MASK_W;
        bool has_wild = false;
        for (size_t br = 0; br < tl->n_br; br++) {
            const TmplBranch *tb = &tl->br[br];
            if (!tb->op_len || tb->op[0] >= J_BYTE_KINDS) { has_wild = true; continue; }
            fm[tb->op[0] / SPAN_PLACES] |= (size_t)1 << (tb->op[0] % SPAN_PLACES);
            b->tmpl_op_len_mask[tl->op_idx] |= tb->op_len < SPAN_PLACES ? ((size_t)1 << tb->op_len) : ((size_t)1 << (SPAN_PLACES - 1));
            size_t at = 0;
            for (size_t k = 0; k < tb->op_len; k++) at = runs_child(tr, at, tb->op[k], NONE);
            if (tr->node[at].n == NONE) {
                tr->node[at].n = n_span++;
                b->tmpl_op_span = room_for(b->tmpl_op_span, &b->tmpl_op_span_cap, n_span, sizeof *b->tmpl_op_span);
                b->tmpl_op_span[n_span - 1] = (TmplOpSpan){0, 0, false};
            }
            TmplOpSpan *sp = &b->tmpl_op_span[tr->node[at].n];
            sp->len++;
            if (b->tmpl_is_multi[i]) sp->has_multi = true;
            n_hits++;
        }
        if (has_wild) {
            b->tmpl_wild_op = room_for(b->tmpl_wild_op, &b->tmpl_wild_op_cap, b->tmpl_n_wild_op + 1, sizeof *b->tmpl_wild_op);
            b->tmpl_wild_op[b->tmpl_n_wild_op++] = i;
        }
    }
    b->tmpl_n_op_span = n_span, b->tmpl_n_op_hits = n_hits;
    if (n_hits > b->tmpl_op_hits_cap) {
        b->tmpl_op_hits = resized(b->tmpl_op_hits, n_hits, sizeof *b->tmpl_op_hits);
        b->tmpl_op_hits_cap = n_hits;
    }
    size_t cur = 0;
    for (size_t s = 0; s < n_span; s++) b->tmpl_op_span[s].off = cur, cur += b->tmpl_op_span[s].len, b->tmpl_op_span[s].len = 0;
    memset(b->tmpl_any_op_first_mask, 0, sizeof b->tmpl_any_op_first_mask);
    for (size_t oi = 0; oi < b->tmpl_op_trie_n; oi++)
        for (size_t w = 0; w < J_TMPL_MASK_W; w++)
            b->tmpl_any_op_first_mask[w] |= b->tmpl_op_first_mask[oi * J_TMPL_MASK_W + w];
    for (size_t i = 0; i < b->n_tmpl; i++) {
        const TemplateLaw *tl = &b->tmpl[i];
        if (!tl->n_br || !tl->n_pfx) continue;
        const Runs *tr = &b->tmpl_op_trie[tl->op_idx];
        for (size_t br = 0; br < tl->n_br; br++) {
            const TmplBranch *tb = &tl->br[br];
            if (!tb->op_len || tb->op[0] >= J_BYTE_KINDS) continue;
            size_t at = 0;
            for (size_t k = 0; k < tb->op_len; k++) at = runs_find(tr, at, tb->op[k]);
            TmplOpSpan *sp = &b->tmpl_op_span[tr->node[at].n];
            b->tmpl_op_hits[sp->off + sp->len++] = (TmplOpHit){i, br};
        }
    }
    b->tmpl_gen = ++e33_tmpl_uid;
}

/* ---- codec-agnostic delimiter discovery (zero ASCII) ---------------------------------------- */

static bool jb_any(const CoupledJoint *j) {
    if (!j->h) return false;
    return j->h->binder_snap.live ? j->h->binder_snap.any : (j->h->binder && j->h->binder->any && j->h->binder->rest);
}
static bool jb_was_any(const CoupledJoint *j) {
    if (!j->h) return false;
    return j->h->binder_snap.live ? j->h->binder_snap.was_any : (j->h->binder && j->h->binder->was_any && j->h->binder->was_rest);
}
static size_t jb_kinds(const CoupledJoint *j) {
    if (!j->h) return 0;
    return j->h->binder_snap.live ? j->h->binder_snap.kinds : (j->h->binder ? j->h->binder->kinds : 0);
}
static size_t jb_space(const CoupledJoint *j) {
    if (!j->h) return NONE;
    return j->h->binder_snap.live ? j->h->binder_snap.space : (j->h->binder ? j->h->binder->space : NONE);
}
static size_t jb_was_space(const CoupledJoint *j) {
    if (!j->h) return NONE;
    return j->h->binder_snap.live ? j->h->binder_snap.was_space : (j->h->binder ? j->h->binder->was_space : NONE);
}
static bool jb_rest(const CoupledJoint *j, size_t s) {
    if (!j->h) return false;
    if (j->h->binder_snap.live) return s < j->h->binder_snap.kinds && j->h->binder_snap.rest[s];
    return j->h->binder && j->h->binder->rest && s < j->h->binder->kinds && j->h->binder->rest[s];
}
static bool jb_was_rest(const CoupledJoint *j, size_t s) {
    if (!j->h) return false;
    if (j->h->binder_snap.live) return s < j->h->binder_snap.kinds && j->h->binder_snap.was_rest[s];
    return j->h->binder && j->h->binder->was_rest && s < j->h->binder->kinds && j->h->binder->was_rest[s];
}
static bool jb_sep(const CoupledJoint *j, size_t s) {
    if (!j->h) return false;
    if (j->h->binder_snap.live) return s < j->h->binder_snap.kinds && j->h->binder_snap.sep[s];
    return j->h->binder && j->h->binder->sep && s < j->h->binder->kinds && j->h->binder->sep[s];
}
static bool jb_bracket(const CoupledJoint *j, size_t s) {
    if (!j->h) return false;
    if (j->h->binder_snap.live) return s < j->h->binder_snap.kinds && j->h->binder_snap.bracket[s];
    return j->h->binder && j->h->binder->bracket && s < j->h->binder->kinds && j->h->binder->bracket(j->h->binder->bracket_of, s);
}

static void discover_delims(CoupledJoint *j) {
    JointBody *b = j->body;
    size_t K = j->kinds;
    if (!K || b->n_seen < J_TWO || j->heard < (b->n_seen * J_FOUR)) return;

    size_t active_seen = 0, act_div = J_BYTE_KINDS << J_TWO;
    for (size_t s = 0; s < K; s++) {
        size_t c = b->sym_cnt[s];
        if (c >= J_FOUR && (j->heard < J_RAW_CAP || c * act_div >= j->heard)) active_seen++;
    }
    size_t min_rec_cnt = j->heard / act_div;
    if (min_rec_cnt < J_FOUR) min_rec_cnt = J_FOUR;
    bool mixed_bin = b->any_lane_binary;
    size_t best_rec = NONE, best_tok = NONE;
    /* 1. Multi-domain agreed binder: once two Holarchy cuts agree on primary rest & space, adopt
     * them directly (immune to rare UTF-8 lead octets like 0xF0 that have 100% follower concentration).
     * When mixed binary + symbolic lanes are active, BoundaryCutter is not yet lane-filtered, so run
     * intrinsic symbolic-only discovery first whenever active_seen <= 128. */
    size_t sp_now = jb_space(j);
    if (!mixed_bin && jb_any(j) && sp_now != NONE && sp_now < K) {
        size_t rk = jb_kinds(j) < K ? jb_kinds(j) : K, best_rc = 0;
        for (size_t s = 0; s < rk; s++) {
            if (s == sp_now || !jb_rest(j, s)) continue;
            size_t c = b->sym_cnt[s];
            if (c >= min_rec_cnt && c > best_rc) best_rec = s, best_rc = c;
        }
        if (best_rec != NONE && b->sym_cnt[sp_now] >= min_rec_cnt) best_tok = sp_now;
        else best_rec = NONE;
    }

    /* 2. Exact single-domain record terminator: frequent (>= 1 per 128 bytes), high left diversity,
     * concentrated NON-SPACE right follower (>= 50%), non-self-repeating. */
    if (best_rec == NONE && (b->n_seen <= (J_BYTE_KINDS >> 1) || active_seen <= (J_BYTE_KINDS >> 1))) {
        /* Identify dominant bilateral token separator first so operators followed by space
         * (e.g. ' = ', ', ', ': ') are never mistaken for record terminators. */
        size_t dom_tok = NONE, dom_tc = 0;
        for (size_t s = 0; s < K; s++) {
            if (!b->sym_cnt[s]) continue;
            size_t bwd_d = 0, fwd_d = 0;
            for (size_t x = 0; x < K; x++) {
                if (x == s) continue;
                bwd_d += b->pair[x * K + s] != 0;
                fwd_d += b->pair[s * K + x] != 0;
            }
            if (bwd_d < J_TWO || fwd_d < J_TWO) continue;
            if (dom_tok == NONE || b->sym_cnt[s] > dom_tc) dom_tok = s, dom_tc = b->sym_cnt[s];
        }
        unsigned __int128 best_rn = 0, best_rd = 1;
        for (size_t s = 0; s < K; s++) {
            size_t c = b->sym_cnt[s];
            if (s == dom_tok || c < J_FOUR || c * (J_BYTE_KINDS >> 1) < j->heard) continue;
            size_t bb = b->pair[s * K + s];
            if ((bb << 1) >= c) continue;
            size_t bwd_d = 0, fwd_d = 0, max_bwd = 0, max_fwd = 0, cn = c - bb, only_prev = NONE;
            unsigned __int128 p_rev = 0;
            for (size_t x = 0; x < K; x++) {
                if (x == s) continue;
                size_t lc = b->pair[x * K + s], rc = b->pair[s * K + x];
                if (lc) bwd_d++, only_prev = x;
                fwd_d += rc != 0;
                if (lc > max_bwd) max_bwd = lc;
                if (rc > max_fwd) max_fwd = rc;
                if (rc && x != dom_tok && b->sym_cnt[x])
                    p_rev += (((unsigned __int128)rc * rc) << HOLD_FRACTION) / b->sym_cnt[x];
            }
            /* Digraph boundary support: if s always follows a single non-space byte only_prev
             * (e.g. '.\n' in multi-sentence prose where '.' also precedes ' '), inherit only_prev's
             * left diversity when s itself is never followed by dom_tok. */
            if (bwd_d == 1 && only_prev != NONE && only_prev != dom_tok && !b->pair[s * K + dom_tok]) {
                size_t pbwd = 0;
                for (size_t x = 0; x < K; x++) if (x != only_prev && b->pair[x * K + only_prev]) pbwd++;
                if (pbwd >= J_TWO) bwd_d = pbwd;
            }
            if (bwd_d < J_TWO || !p_rev || bwd_d < fwd_d || (b->pair[s * K + dom_tok] << 1) >= cn) continue;
            if ((max_fwd << J_TWO) < cn) continue;
            size_t bwd_spread = cn > max_bwd ? cn - max_bwd : 1, rtp_q = (size_t)(p_rev / cn);
            size_t bsp_q = (size_t)(((unsigned __int128)bwd_spread << HOLD_FRACTION) / cn);
            size_t mf_q = (size_t)(((unsigned __int128)max_fwd << HOLD_FRACTION) / cn);
            size_t freq_q = (size_t)(((unsigned __int128)c << HOLD_FRACTION) / (j->heard ? j->heard : 1));
            unsigned __int128 num = (((unsigned __int128)bwd_d * bwd_d * bsp_q * mf_q * freq_q) >> HOLD_FRACTION) * rtp_q * rtp_q;
            unsigned __int128 den = (unsigned __int128)fwd_d * fwd_d;
            bool tie_rest = jb_rest(j, s);
            if (best_rec == NONE || num * best_rd > best_rn * den || (num * best_rd == best_rn * den && tie_rest))
                best_rec = s, best_rn = num, best_rd = den;
        }
        if (best_rec != NONE && dom_tok != NONE) {
            /* Promote a deterministic non-space boundary digraph (e.g. '.\n', ';\n', '\r\n') to its
             * closing terminator so records lacking the leading punctuation still terminate cleanly. */
            for (size_t hop = 0; hop < J_TWO; hop++) {
                size_t rc = b->sym_cnt[best_rec], rbb = b->pair[best_rec * K + best_rec];
                size_t rcn = rc > rbb ? rc - rbb : 0, best_f = NONE, best_fc = 0;
                if (!rcn) break;
                for (size_t x = 0; x < K; x++) {
                    if (x == best_rec || x == dom_tok) continue;
                    size_t fc = b->pair[best_rec * K + x];
                    if (fc > best_fc) best_fc = fc, best_f = x;
                }
                if (best_f == NONE || (best_fc << J_TWO) < rcn * (J_FOUR - 1)) break;
                size_t fcnt = b->sym_cnt[best_f], fbb = b->pair[best_f * K + best_f];
                if (fcnt < rc || (fbb << 1) >= fcnt) break;
                size_t fbwd = 0, ffwd = 0;
                for (size_t x = 0; x < K; x++) {
                    if (x == best_f) continue;
                    fbwd += b->pair[x * K + best_f] != 0;
                    ffwd += b->pair[best_f * K + x] != 0;
                }
                if (!fbwd || ffwd < J_TWO) break;
                best_rec = best_f;
            }
            best_tok = dom_tok;
        } else best_rec = NONE;
    }

    /* 2b. If mixed binary + symbolic lanes fell through step 2, accept agreed binder only for
     * frequent symbolic rests. */
    if (best_rec == NONE && mixed_bin && jb_any(j) && sp_now != NONE && sp_now < K) {
        size_t rk = jb_kinds(j) < K ? jb_kinds(j) : K, best_rc = 0;
        for (size_t s = 0; s < rk; s++) {
            if (s == sp_now || !jb_rest(j, s)) continue;
            size_t c = b->sym_cnt[s];
            if (c >= min_rec_cnt && c > best_rc) best_rec = s, best_rc = c;
        }
        if (best_rec != NONE && b->sym_cnt[sp_now] >= min_rec_cnt) best_tok = sp_now;
        else best_rec = NONE;
    }

    /* 3. Early single-cut binder fallback for multi-domain streams before two cuts agree. */
    size_t sp_was = jb_was_space(j);
    if (best_rec == NONE && jb_was_any(j) && sp_was != NONE && sp_was < K) {
        size_t rk = jb_kinds(j) < K ? jb_kinds(j) : K, best_rc = 0;
        for (size_t s = 0; s < rk; s++) {
            if (s == sp_was || !jb_was_rest(j, s)) continue;
            size_t c = b->sym_cnt[s];
            if (c >= min_rec_cnt && c > best_rc) best_rec = s, best_rc = c;
        }
        if (best_rec != NONE && b->sym_cnt[sp_was] >= min_rec_cnt) best_tok = sp_was;
        else best_rec = NONE;
    }

    if (best_rec == NONE) {
        if (active_seen > (J_BYTE_KINDS >> 1) && b->rec_sep == NONE && j->heard >= (J_RAW_CAP << J_TWO) && !jb_any(j) && !jb_was_any(j))
            b->binary_skip = true;
        return;
    }

    bool changed = b->rec_sep != best_rec || b->tok_sep != best_tok;
    b->rec_sep = best_rec;
    b->tok_sep = best_tok;
    if (changed) {
        b->bind_settled = false;
        if (b->n_schema) body_clear_schemas(b);
    }
}

static void observe_bind_record(JointBody *b, size_t K, const size_t *buf, size_t len, JointSpan **sp, size_t *cap) {
    if (len < J_FOUR || b->tok_sep == NONE) return;
    size_t nt = split_tokens(buf, len, b->tok_sep, sp, cap);
    for (size_t t = 0; t < nt; t++) {
        const size_t *w = buf + (*sp)[t].off; size_t wl = (*sp)[t].len; if (!wl) continue;
        if (wl == 1 && w[0] < K) b->bind_standalone[w[0]]++;
        if (w[0] < K) b->bind_edge[w[0]]++;
        if (wl > 1 && w[wl - 1] < K) b->bind_edge[w[wl - 1]]++;
        for (size_t k = 1; k + 1 < wl; k++) if (w[k] < K) {
            size_t sym = w[k]; b->bind_in[sym]++;
            if (wl - 1 - k <= J_FOUR) {
                bool dup = false; for (size_t q = 0; q < wl && !dup; q++) if (q != k && w[q] == sym) dup = true;
                if (!dup) b->bind_rec_hits[sym]++;
            }
        }
    }
    for (size_t t = 0; t < nt; t++) {
        const size_t *w = buf + (*sp)[t].off; size_t wl = (*sp)[t].len;
        for (size_t k = 1; k + 1 < wl; k++) {
            size_t sym = w[k];
            if (sym < K && b->bind_rec_hits[sym]) { if (b->bind_rec_hits[sym] >= J_TWO) b->bind_kv_recs[sym]++; b->bind_rec_hits[sym] = 0; }
        }
    }
}
static size_t select_bind_sym(const CoupledJoint *j, const JointBody *b, size_t K) {
    size_t best = NONE, best_sc = 0;
    for (size_t s = 0; s < K; s++) {
        if (s == b->rec_sep || s == b->tok_sep || b->bind_kv_recs[s] < J_TWO) continue;
        size_t nse = b->bind_edge[s] > b->bind_standalone[s] ? b->bind_edge[s] - b->bind_standalone[s] : 0;
        bool pure = !nse, is_reg_sep = jb_sep(j, s);
        bool multi = !is_reg_sep && b->bind_kv_recs[s] >= J_FOUR && b->bind_standalone[s] >= J_TWO &&
                     b->bind_standalone[s] * (J_FOUR << J_TWO) >= b->bind_in[s] && (nse << J_TWO) <= b->bind_in[s];
        if (!pure && !multi) continue;
        size_t pfx_d = 0; for (size_t x = 0; x < K; x++) pfx_d += b->pair[x * K + s] != 0;
        if (pfx_d < J_TWO) continue;
        size_t sc = b->bind_kv_recs[s] * pfx_d; if (best == NONE || sc > best_sc) best = s, best_sc = sc;
    }
    return best;
}
static bool rec_has_structure_cue(const size_t *buf, size_t len) {
    for (size_t i = 0; i < len; i++) {
        size_t c = buf[i];
        if (c == (size_t)'=' || c == (size_t)'|' || c == (size_t)':') return true;
        if (c == (size_t)'-' && i + 1 < len && buf[i + 1] == (size_t)'>') return true;
        if (c == (size_t)'d' && i + J_FOUR <= len &&
            buf[i + 1] == (size_t)'e' && buf[i + J_TWO] == (size_t)'f' && buf[i + J_TWO + 1] == (size_t)' ' &&
            (!i || buf[i - 1] == (size_t)' ' || buf[i - 1] == (size_t)'\t' || buf[i - 1] == (size_t)'\n'))
            return true;
    }
    return false;
}
static bool lane_is_binary_now(const JointBody *b, size_t pl_id) {
    if (b->ext_lane_binary && pl_id < b->ext_lane_binary_n) return b->ext_lane_binary[pl_id];
    return b->binary_skip;
}
static bool bp_binary_mode(const JointBody *b) {
    return b->binary_skip || b->any_lane_binary;
}
static size_t discover_bind_from_places(CoupledJoint *j, JointBody *b, size_t K) {
    if (b->rec_sep == NONE || b->tok_sep == NONE) return 0;
    memset(b->bind_in, 0, K * sizeof *b->bind_in), memset(b->bind_edge, 0, K * sizeof *b->bind_edge);
    memset(b->bind_standalone, 0, K * sizeof *b->bind_standalone), memset(b->bind_kv_recs, 0, K * sizeof *b->bind_kv_recs);
    memset(b->bind_rec_hits, 0, K * sizeof *b->bind_rec_hits);
    JointSpan *sp = NULL; size_t cap = 0, n_recs = 0;
    for (size_t p = 0; p < b->n_place; p++) {
        const JointPlace *pl = &b->place[p]; if (!pl->len) continue;
        size_t st = 0, i = 0;
        if (p > 0) { while (i < pl->len && pl_cbuf(pl)[i] != b->rec_sep) i++; if (i >= pl->len) continue; st = ++i; }
        for (; i < pl->len; i++) if (pl_cbuf(pl)[i] == b->rec_sep) {
            if (i - st >= J_FOUR && rec_has_structure_cue(pl_cbuf(pl) + st, i - st))
                n_recs++, observe_bind_record(b, K, pl_cbuf(pl) + st, i - st, &sp, &cap);
            st = i + 1;
        }
    }
    free(sp); b->bind_sym = select_bind_sym(j, b, K); return n_recs;
}
static size_t find_bind_pos(const size_t *tok, size_t tlen, size_t bind_sym) {
    if (bind_sym == NONE || tlen < J_TWO) return NONE;
    size_t pos = NONE;
    for (size_t i = 1; i + 1 < tlen; i++) if (tok[i] == bind_sym) { if (pos != NONE) return NONE; pos = i; }
    return pos;
}

/* ---- record ingestion & schema discovery ---------------------------------------------------- */

static bool schema_match_record(const JointSchema *sc, const size_t *buf, const JointSpan *sp, size_t nt,
                                size_t bind_sym, bool multi, bool *flip_const) {
    if (sc->n_toks != nt || sc->is_multi != multi) return false;
    size_t diff_non_kv = 0, exact_ok = 0;
    for (size_t t = 0; t < nt; t++) {
        const JointSlot *sl = &sc->slot[t];
        const size_t *w = buf + sp[t].off;
        size_t wl = sp[t].len;
        size_t bp = find_bind_pos(w, wl, bind_sym);
        bool is_kv = bp != NONE;
        if (sl->is_keyval != is_kv) return false;
        if (is_kv) {
            if (!span_eq(w, bp + 1, sl->pfx, sl->pfx_len)) return false;
            exact_ok++;
        } else if (sl->is_const) {
            if (span_eq(w, wl, sl->pfx, sl->pfx_len)) exact_ok++;
            else diff_non_kv++;
        }
    }
    if (!diff_non_kv) {
        if (flip_const) *flip_const = false;
        return true;
    }
    /* Allow non-keyval slots to transition from const to variable (e.g. OP or output token)
     * strictly when the majority of structural slots still agree identically. */
    if (sc->n_rec == 1 && diff_non_kv <= J_TWO && exact_ok > diff_non_kv) {
        if (flip_const) *flip_const = true;
        return true;
    }
    if (sc->n_rec > 1 && diff_non_kv == 1 && exact_ok > J_TWO) {
        /* Only flip if the differing slot is NOT flanked as a structural key-register match:
         * safe for OP/output slots when all other slots match identically. */
        if (flip_const) *flip_const = true;
        return true;
    }
    return false;
}

static size_t rec_cmp_buf(const JointRec *rc, const size_t *buf, size_t len) {
    if (rc->bytes_len != len) return rc->bytes_len < len ? 1 : J_TWO;
    for (size_t i = 0; i < len; i++)
        if (rc->bytes[i] != buf[i]) return rc->bytes[i] < buf[i] ? 1 : J_TWO;
    return 0;
}

static size_t schema_find_rec(const JointSchema *sc, const size_t *buf, size_t len, bool *found) {
    size_t lo = 0, hi = sc->n_rec;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        size_t c = rec_cmp_buf(&sc->rec[sc->rec_ord[mid]], buf, len);
        if (!c) { *found = true; return mid; }
        if (c == 1) lo = mid + 1;
        else hi = mid;
    }
    *found = false;
    return lo;
}

static void ingest_record(CoupledJoint *j, const size_t *buf, size_t len) {
    JointBody *b = j->body;
    if (len < J_FOUR || b->rec_sep == NONE || b->tok_sep == NONE) return;
    bool multi = buf_has_sym(buf, len, b->rec_sep);
    JointSpan sp_stack[J_PLACE_BUF_CAP], *sp = sp_stack;
    size_t cap = 0, nt = split_tokens_sep_into(buf, len, b->tok_sep, multi ? b->rec_sep : b->tok_sep, sp_stack, J_PLACE_BUF_CAP);
    if (nt == NONE) nt = split_tokens_sep(buf, len, b->tok_sep, multi ? b->rec_sep : b->tok_sep, &sp, &cap);
    if (nt < J_SCHEMA_CAP && nt >= J_TWO) {
        size_t match = NONE;
        bool flip = false;
        for (size_t s = 0; s < b->n_schema; s++) {
            if (b->sc_nt[s] != nt || b->schema[s].is_multi != multi) continue;
            bool fl = false;
            if (schema_match_record(&b->schema[s], buf, sp, nt, b->bind_sym, multi, &fl)) {
                /* Prefer exact const match over flipping an existing const slot. */
                if (!fl) { match = s, flip = false; break; }
                if (match == NONE) match = s, flip = true;
            }
        }
        /* Protect distinct schemas with identical keyval prefixes but different register literals
         * (e.g. "r2" vs "r3"): if the differing slot equals a keyval's stripped key name, keep separate. */
        if (match != NONE && flip) {
            JointSchema *sc = &b->schema[match];
            for (size_t t = 0; t < nt; t++) {
                const JointSlot *sl = &sc->slot[t];
                if (sl->is_keyval || !sl->is_const) continue;
                const size_t *w = buf + sp[t].off;
                size_t wl = sp[t].len;
                if (span_eq(w, wl, sl->pfx, sl->pfx_len)) continue;
                for (size_t k = 0; k < nt; k++) {
                    if (!sc->slot[k].is_keyval) continue;
                    if (span_eq(sl->pfx, sl->pfx_len, sc->slot[k].key, sc->slot[k].key_len) ||
                        span_eq(w, wl, sc->slot[k].key, sc->slot[k].key_len)) {
                        match = NONE;
                        break;
                    }
                }
                if (match == NONE) break;
            }
        }
        if (match == NONE) {
            /* Solve-et-Coagula schema economy: protect live algebraic/template laws (has_law || has_tmpl)
             * and cap multi-line template scaffolds to J_SCHEMA_CAP/4 so they never evict single-line laws. */
            size_t n_multi = 0;
            if (multi) for (size_t s = 0; s < b->n_schema; s++) n_multi += b->schema[s].is_multi;
            bool cap_hit = b->n_schema >= J_SCHEMA_CAP || (multi && n_multi >= (J_SCHEMA_CAP >> J_TWO));
            if (cap_hit) {
                size_t vic = NONE;
                for (size_t s = 0; s < b->n_schema; s++) {
                    if (b->schema[s].has_law || b->schema[s].has_tmpl) continue;
                    if (multi && n_multi >= (J_SCHEMA_CAP >> J_TWO) && !b->schema[s].is_multi) continue;
                    bool v_low = vic != NONE && b->schema[vic].hits < J_MIN_SUPPORT;
                    bool s_low = b->schema[s].hits < J_MIN_SUPPORT;
                    if (vic == NONE || (s_low && !v_low) ||
                        (s_low == v_low && b->schema[s].last_frame < b->schema[vic].last_frame))
                        vic = s;
                }
                if (vic == NONE) { if (sp != sp_stack) free(sp); return; }
                schema_free(&b->schema[vic]);
                match = vic;
            } else {
                b->schema = nought_for(b->schema, &b->schema_cap, b->n_schema + 1, sizeof *b->schema);
                match = b->n_schema++;
            }
            JointSchema *sc = &b->schema[match];
            b->sc_nt[match] = nt;
            sc->n_toks = nt;
            sc->is_multi = multi;
            sc->slot = nought(nt, sizeof *sc->slot);
            sc->first_pred_slot = NONE;
            sc->last_frame = j->frames;
            for (size_t t = 0; t < nt; t++) {
                const size_t *w = buf + sp[t].off;
                size_t wl = sp[t].len;
                size_t bp = find_bind_pos(w, wl, b->bind_sym);
                JointSlot *sl = &sc->slot[t];
                if (bp != NONE) {
                    sl->is_keyval = true;
                    sl->is_const = false;
                    sl->pfx_len = bp + 1;
                    sl->pfx = dup_words(w, sl->pfx_len);
                    sl->key_len = bp;
                    sl->key = dup_words(w, sl->key_len);
                    size_t pl = wl - sl->pfx_len;
                    sl->min_len = sl->max_len = pl;
                } else {
                    sl->is_keyval = false;
                    sl->is_const = true;
                    sl->pfx_len = wl;
                    sl->pfx = dup_words(w, wl);
                    sl->min_len = sl->max_len = wl;
                }
            }
        }
        JointSchema *sc = &b->schema[match];
        j->frames++;
        sc->last_frame = j->frames, sc->hits++;
        if (flip) {
            for (size_t t = 0; t < nt; t++) {
                JointSlot *sl = &sc->slot[t];
                if (sl->is_keyval || !sl->is_const) continue;
                const size_t *w = buf + sp[t].off;
                size_t wl = sp[t].len;
                if (!span_eq(w, wl, sl->pfx, sl->pfx_len)) {
                    sl->is_const = false;
                    free(sl->pfx), sl->pfx = NULL, sl->pfx_len = 0;
                    if (wl < sl->min_len) sl->min_len = wl;
                    if (wl > sl->max_len) sl->max_len = wl;
                }
            }
        } else {
            for (size_t t = 0; t < nt; t++) {
                JointSlot *sl = &sc->slot[t];
                size_t pl = sl->is_keyval ? sp[t].len - sl->pfx_len : sp[t].len;
                if (pl < sl->min_len) sl->min_len = pl;
                if (pl > sl->max_len) sl->max_len = pl;
            }
        }
        /* Semelparous frame condensation: bound raw sc->rec hoarding only after joint_weigh has weighed sc. */
        size_t rec_lim = (sc->has_law || sc->has_tmpl || sc->weighed) ? (J_BYTE_KINDS << 1) : J_REC_CAP;
        if (sc->n_rec < rec_lim) {
            bool found = false;
            size_t ins = schema_find_rec(sc, buf, len, &found);
            if (!found) {
                size_t idx = sc->n_rec;
                sc->rec = room_for(sc->rec, &sc->rec_cap, sc->n_rec + 1, sizeof *sc->rec);
                sc->rec_ord = room_for(sc->rec_ord, &sc->rec_ord_cap, sc->n_rec + 1, sizeof *sc->rec_ord);
                if (ins < idx) memmove(sc->rec_ord + ins + 1, sc->rec_ord + ins, (idx - ins) * sizeof *sc->rec_ord);
                sc->rec_ord[ins] = idx;
                JointRec *rc = &sc->rec[sc->n_rec++];
                rc->bytes = dup_words(buf, len);
                rc->bytes_len = len;
                rc->tok = nought(nt, sizeof *rc->tok);
                for (size_t t = 0; t < nt; t++) {
                    const JointSlot *sl = &sc->slot[t];
                    size_t off = sp[t].off + (sl->is_keyval ? sl->pfx_len : 0);
                    size_t pl = sp[t].len - (sl->is_keyval ? sl->pfx_len : 0);
                    rc->tok[t] = (JointSpan){off, pl};
                }
                b->dirty = true;
            }
        }
    }
    if (sp != sp_stack) free(sp);
}

/* ---- Sub-Engine A: chart-equivariant positional permutations (helical.move-is-identity) ----- */

static bool add_or_verify_move(JointBody *b, const size_t *sel, size_t sel_len, size_t width, const size_t *pi, size_t support) {
    for (size_t i = 0; i < b->n_moves; i++) {
        MoveMap *m = &b->moves[i];
        if (m->width == width && span_eq(m->sel, m->sel_len, sel, sel_len)) {
            if (!memcmp(m->pi, pi, width * sizeof *pi)) return m->support += support, true;
            return false;
        }
    }
    b->moves = room_for(b->moves, &b->moves_cap, b->n_moves + 1, sizeof *b->moves);
    b->moves[b->n_moves++] = (MoveMap){dup_words(sel, sel_len), sel_len, width, dup_words(pi, width), support};
    return true;
}
static const MoveMap *find_move(const JointBody *b, const size_t *sel, size_t sel_len, size_t width) {
    for (size_t i = 0; i < b->n_moves; i++)
        if (b->moves[i].width == width && span_eq(b->moves[i].sel, b->moves[i].sel_len, sel, sel_len)) return &b->moves[i];
    return NULL;
}
static bool slot_is_fixed_var(const JointSchema *sc, size_t s, size_t min_w) {
    const JointSlot *sl = &sc->slot[s]; return !sl->is_const && sl->min_len == sl->max_len && sl->min_len >= min_w;
}

/* Learn 1-move positional permutations pi[0..L-1] (independent of symbol identity!). */
static void discover_moves_single(JointBody *b, JointSchema *sc, bool multi_byte) {
    if (sc->n_rec < J_MIN_SUPPORT) return;
    size_t nt = sc->n_toks;
    for (size_t out_s = 1; out_s < nt; out_s++) {
        if (!slot_is_fixed_var(sc, out_s, J_TWO)) continue;
        bool already = false;
        for (size_t p = 0; p < sc->n_perm && !already; p++) already = sc->perm[p].out_s == out_s;
        if (already) continue;
        size_t L = sc->slot[out_s].min_len;
        for (size_t in_s = 0; in_s < out_s; in_s++) {
            if (!slot_is_fixed_var(sc, in_s, L) || sc->slot[in_s].min_len != L) continue;
            /* Exact permutation invariant: every record must preserve byte sum and byte XOR between in_s and out_s. */
            bool is_perm = true;
            for (size_t r = 0; r < sc->n_rec && is_perm; r++) {
                const JointRec *rc = &sc->rec[r];
                const size_t *op = rc->bytes + rc->tok[out_s].off, *ip = rc->bytes + rc->tok[in_s].off;
                size_t osum = 0, isum = 0, ox = 0, ix = 0;
                for (size_t q = 0; q < L; q++) osum += op[q], isum += ip[q], ox ^= op[q], ix ^= ip[q];
                is_perm = osum == isum && ox == ix;
            }
            if (!is_perm) continue;
            for (size_t sel_s = 0; sel_s < out_s; sel_s++) {
                if (sel_s == in_s || sc->slot[sel_s].is_const || !sc->slot[sel_s].max_len) continue;
                if (!multi_byte && sc->slot[sel_s].max_len > 1) continue;
                if (multi_byte && sc->slot[sel_s].max_len == 1) continue;
                /* Collect distinct selector values (exact pigeonhole bound: every selector needs >= J_MIN_SUPPORT). */
                size_t **sels = NULL, *sellens = NULL, ns = 0, scap = 0;
                bool impossible = false;
                for (size_t r = 0; r < sc->n_rec && !impossible; r++) {
                    const JointRec *rc = &sc->rec[r];
                    const size_t *sp = rc->bytes + rc->tok[sel_s].off;
                    size_t sl = rc->tok[sel_s].len;
                    bool found = false;
                    for (size_t k = 0; k < ns && !found; k++) found = span_eq(sels[k], sellens[k], sp, sl);
                    if (!found) {
                        if ((ns + 1) * J_MIN_SUPPORT > sc->n_rec) { impossible = true; break; }
                        sels = room_for(sels, &scap, ns + 1, sizeof *sels);
                        sellens = resized(sellens, scap, sizeof *sellens);
                        sels[ns] = dup_words(sp, sl), sellens[ns++] = sl;
                    }
                }
                if (impossible) {
                    for (size_t k = 0; k < ns; k++) free(sels[k]);
                    free(sels), free(sellens);
                    continue;
                }
                size_t ok_sels = 0;
                for (size_t k = 0; k < ns; k++) {
                    size_t *pi = nought(L, sizeof *pi);
                    bool *amb = nought(L, sizeof *amb);
                    size_t cnt = 0;
                    bool valid = true;
                    for (size_t pos = 0; pos < L && valid; pos++) {
                        bool pinned = false;
                        for (size_t src = 0; src < L; src++) {
                            bool all_eq = true;
                            size_t seen_r = 0;
                            for (size_t r = 0; r < sc->n_rec; r++) {
                                const JointRec *rc = &sc->rec[r];
                                if (!span_eq(rc->bytes + rc->tok[sel_s].off, rc->tok[sel_s].len, sels[k], sellens[k])) continue;
                                seen_r++;
                                if (rc->bytes[rc->tok[out_s].off + pos] != rc->bytes[rc->tok[in_s].off + src]) {
                                    all_eq = false;
                                    break;
                                }
                            }
                            if (seen_r && all_eq) {
                                if (pinned) amb[pos] = true;
                                else pi[pos] = src, pinned = true;
                            }
                        }
                        if (!pinned || amb[pos]) valid = false;
                    }
                    if (valid) {
                        for (size_t r = 0; r < sc->n_rec; r++) {
                            const JointRec *rc = &sc->rec[r];
                            if (span_eq(rc->bytes + rc->tok[sel_s].off, rc->tok[sel_s].len, sels[k], sellens[k])) cnt++;
                        }
                        if (cnt >= J_MIN_SUPPORT && add_or_verify_move(b, sels[k], sellens[k], L, pi, cnt)) ok_sels++;
                    }
                    free(pi), free(amb);
                }
                for (size_t k = 0; k < ns; k++) free(sels[k]);
                free(sels), free(sellens);
                if (ok_sels && ok_sels == ns) {
                    sc->perm = room_for(sc->perm, &sc->perm_cap, sc->n_perm + 1, sizeof *sc->perm);
                    sc->perm[sc->n_perm++] = (PermLaw){PERM_SINGLE, out_s, in_s, sel_s, NONE, L, false};
                    sc->has_law = true;
                    break;
                }
            }
        }
    }
}

/* Attach composed 2-move laws (both W=m1 m2 -> s2 and T=m1 m2 -> s1 -> s2) using learned MoveMap. */
static void discover_moves_composed(JointBody *b, JointSchema *sc) {
    if (!b->n_moves || sc->n_rec < J_MIN_SUPPORT) return;
    size_t nt = sc->n_toks;
    for (size_t out_s = 1; out_s < nt; out_s++) {
        if (!slot_is_fixed_var(sc, out_s, J_TWO)) continue;
        bool already = false;
        for (size_t p = 0; p < sc->n_perm && !already; p++) already = sc->perm[p].out_s == out_s;
        if (already) continue;
        size_t L = sc->slot[out_s].min_len;
        for (size_t in_s = 0; in_s < out_s && !already; in_s++) {
            if (!slot_is_fixed_var(sc, in_s, L) || sc->slot[in_s].min_len != L) continue;
            /* First try single-move law transferred from another schema (handles trace s1 and s2!). */
            for (size_t sel_s = 0; sel_s < out_s && !already; sel_s++) {
                if (sel_s == in_s || sc->slot[sel_s].is_const) continue;
                size_t checked = 0;
                bool ok = true;
                for (size_t r = 0; r < sc->n_rec && ok; r++) {
                    const JointRec *rc = &sc->rec[r];
                    const MoveMap *mv = find_move(b, rc->bytes + rc->tok[sel_s].off, rc->tok[sel_s].len, L);
                    if (!mv) { ok = false; break; }
                    for (size_t pos = 0; pos < L && ok; pos++)
                        ok = rc->bytes[rc->tok[out_s].off + pos] == rc->bytes[rc->tok[in_s].off + mv->pi[pos]];
                    checked++;
                }
                if (ok && checked >= J_MIN_SUPPORT) {
                    sc->perm = room_for(sc->perm, &sc->perm_cap, sc->n_perm + 1, sizeof *sc->perm);
                    sc->perm[sc->n_perm++] = (PermLaw){PERM_SINGLE, out_s, in_s, sel_s, NONE, L, false};
                    sc->has_law = true, already = true;
                }
            }
            if (already) break;
            /* Next try 2-move composition across two selector slots (both LR and RL). */
            for (size_t s1 = 0; s1 < out_s && !already; s1++) {
                if (s1 == in_s || sc->slot[s1].is_const) continue;
                for (size_t s2 = s1 + 1; s2 < out_s && !already; s2++) {
                    if (s2 == in_s || sc->slot[s2].is_const) continue;
                    for (size_t dir = 0; dir < J_TWO && !already; dir++) {
                        size_t checked = 0;
                        bool ok = true;
                        for (size_t r = 0; r < sc->n_rec && ok; r++) {
                            const JointRec *rc = &sc->rec[r];
                            const MoveMap *m1 = find_move(b, rc->bytes + rc->tok[s1].off, rc->tok[s1].len, L);
                            const MoveMap *m2 = find_move(b, rc->bytes + rc->tok[s2].off, rc->tok[s2].len, L);
                            if (!m1 || !m2) { ok = false; break; }
                            for (size_t pos = 0; pos < L && ok; pos++) {
                                size_t src = !dir ? m1->pi[m2->pi[pos]] : m2->pi[m1->pi[pos]];
                                ok = rc->bytes[rc->tok[out_s].off + pos] == rc->bytes[rc->tok[in_s].off + src];
                            }
                            checked++;
                        }
                        if (ok && checked >= J_MIN_SUPPORT) {
                            sc->perm = room_for(sc->perm, &sc->perm_cap, sc->n_perm + 1, sizeof *sc->perm);
                            sc->perm[sc->n_perm++] = (PermLaw){!dir ? PERM_COMP_LR : PERM_COMP_RL, out_s, in_s, s1, s2, L, false};
                            sc->has_law = true, already = true;
                        }
                    }
                }
            }
            if (already) break;
            /* Single-byte slice of a 2-byte selector token (e.g. T=FR -> st1 -> st2). */
            for (size_t s1 = 0; s1 < out_s && !already; s1++) {
                if (s1 == in_s || sc->slot[s1].is_const || sc->slot[s1].min_len != J_TWO || sc->slot[s1].max_len != J_TWO) continue;
                for (size_t half = 0; half < J_TWO && !already; half++) {
                    size_t checked = 0;
                    bool ok = true;
                    for (size_t r = 0; r < sc->n_rec && ok; r++) {
                        const JointRec *rc = &sc->rec[r];
                        const size_t *selp = rc->bytes + rc->tok[s1].off;
                        const MoveMap *mv = find_move(b, selp + half, 1, L);
                        if (!mv) { ok = false; break; }
                        for (size_t pos = 0; pos < L && ok; pos++)
                            ok = rc->bytes[rc->tok[out_s].off + pos] == rc->bytes[rc->tok[in_s].off + mv->pi[pos]];
                        checked++;
                    }
                    if (ok && checked >= J_MIN_SUPPORT) {
                        sc->perm = room_for(sc->perm, &sc->perm_cap, sc->n_perm + 1, sizeof *sc->perm);
                        sc->perm[sc->n_perm++] = (PermLaw){!half ? PERM_SPLIT_FIRST : PERM_SPLIT_SECOND, out_s, in_s, s1, NONE, L, true};
                        sc->has_law = true, already = true;
                    }
                }
            }
            if (already) break;
            /* Compound 2-byte single selector token (e.g. W=UR). */
            for (size_t s1 = 0; s1 < out_s && !already; s1++) {
                if (s1 == in_s || sc->slot[s1].is_const || sc->slot[s1].min_len != J_TWO || sc->slot[s1].max_len != J_TWO) continue;
                for (size_t dir = 0; dir < J_TWO && !already; dir++) {
                    size_t checked = 0;
                    bool ok = true;
                    for (size_t r = 0; r < sc->n_rec && ok; r++) {
                        const JointRec *rc = &sc->rec[r];
                        const size_t *selp = rc->bytes + rc->tok[s1].off;
                        const MoveMap *m1 = find_move(b, selp, 1, L);
                        const MoveMap *m2 = find_move(b, selp + 1, 1, L);
                        if (!m1 || !m2) { ok = false; break; }
                        for (size_t pos = 0; pos < L && ok; pos++) {
                            size_t src = !dir ? m1->pi[m2->pi[pos]] : m2->pi[m1->pi[pos]];
                            ok = rc->bytes[rc->tok[out_s].off + pos] == rc->bytes[rc->tok[in_s].off + src];
                        }
                        checked++;
                    }
                    if (ok && checked >= J_MIN_SUPPORT) {
                        sc->perm = room_for(sc->perm, &sc->perm_cap, sc->n_perm + 1, sizeof *sc->perm);
                        sc->perm[sc->n_perm++] = (PermLaw){!dir ? PERM_COMP_LR : PERM_COMP_RL, out_s, in_s, s1, NONE, L, true};
                        sc->has_law = true, already = true;
                    }
                }
            }
        }
    }
}

/* ---- Sub-Engine B: bit-plane carry-tower ALU (planes.h), Relation & Actions/Prerequisites --- */

/* Exact modular addition via bit-sliced planes_add (planes.h) over a single lane. */
static size_t bp_add_mod(size_t a, size_t b, size_t mod) {
    if (!mod) return 0;
    size_t wa = hold_places(a ? a : 1), wb = hold_places(b ? b : 1), wz = (wa > wb ? wa : wb) + 1, s = 0;
    span pa[SPAN_PLACES], pb[SPAN_PLACES], pz[SPAN_PLACES + 1];
    for (size_t k = 0; k < wa; k++) pa[k] = (span)((a >> k) & 1);
    for (size_t k = 0; k < wb; k++) pb[k] = (span)((b >> k) & 1);
    planes_add(pz, wz, pa, wa, pb, wb, 1);
    for (size_t k = 0; k < wz; k++) if (pz[k] & 1) s |= (size_t)1 << k;
    return s >= mod ? s - mod : s;
}
static size_t bp_sub_mod(size_t a, size_t b, size_t mod) { return mod ? bp_add_mod(a, b ? mod - b : 0, mod) : 0; }
static size_t bp_xor(size_t a, size_t b) {
    size_t w = hold_places((a | b) ? (a | b) : 1), out = 0;
    for (size_t k = 0; k < w; k++) { span c = 0; if (plane_add((span)((a >> k) & 1), (span)((b >> k) & 1), &c) & 1) out |= (size_t)1 << k; }
    return out;
}
static size_t eval_single_op(const JointBody *b, size_t op_id, size_t va, size_t vb) {
    if (op_id == NONE || op_id >= b->n_ops) return NONE;
    const OpLaw *op = &b->ops[op_id]; const AlphaChart *ac = &b->alpha[op->alpha_id]; size_t R = ac->alpha_len;
    if (va >= R || vb >= R) return NONE;
    switch (op->kind) {
    case ALU_ADD: return bp_add_mod(va, vb, R);
    case ALU_SUB: return bp_sub_mod(va, vb, R);
    case ALU_XOR: return bp_xor(va, vb);
    case ALU_AFFINE: if (op->rel_ok) { size_t y[1 + J_TWO] = {1, va, vb}, out[1] = {0}; if (relation_ports(&op->rel, y, NULL, out) && out[0] < R) return out[0]; } return NONE;
    case ALU_ACTION: if (op->act_ok) { size_t x[J_TWO] = {ac->sym_to_idx[ac->inv[va]], ac->sym_to_idx[ac->inv[vb]]}; ActionReading rd = actions_read((Actions *)&op->act, x, NONE); if (rd.state != NONE && rd.state < R) return ac->val[rd.state]; } return NONE;
    default: return NONE;
    }
}
static size_t eval_comp_op(const JointBody *b, size_t kind, size_t op1, size_t op2, size_t va, size_t vb) {
    size_t z = eval_single_op(b, op1, va, vb);
    if (z == NONE) return NONE;
    switch (kind) {
    case ALU_COMP_ZB: return eval_single_op(b, op2, z, vb);
    case ALU_COMP_ZA: return eval_single_op(b, op2, z, va);
    case ALU_COMP_AZ: return eval_single_op(b, op2, va, z);
    case ALU_COMP_BZ: return eval_single_op(b, op2, vb, z);
    default: return NONE;
    }
}
static size_t eval_any_op(const JointBody *b, size_t op_id, size_t va, size_t vb) {
    if (op_id == NONE || op_id >= b->n_ops) return NONE;
    const OpLaw *op = &b->ops[op_id];
    return (op->kind >= ALU_COMP_ZB && op->kind <= ALU_COMP_BZ) ? eval_comp_op(b, op->kind, op->comp1, op->comp2, va, vb) : eval_single_op(b, op_id, va, vb);
}
static size_t find_op_by_name(const JointBody *b, const size_t *name, size_t nlen) {
    for (size_t i = 0; i < b->n_ops; i++) if (b->ops[i].kind != ALU_NONE && span_eq(b->ops[i].name, b->ops[i].name_len, name, nlen)) return i;
    return NONE;
}
static size_t find_keyval_slot_by_key(const JointSchema *sc, const size_t *key, size_t klen, size_t before) {
    for (size_t t = before; t-- > 0;) if (sc->slot[t].is_keyval && span_eq(sc->slot[t].key, sc->slot[t].key_len, key, klen)) return t;
    return NONE;
}

/* Discover identity element of a partial Cayley table tbl[R*R]. */
static size_t table_identity(const size_t *tbl, size_t R) {
    size_t best = NONE, best_hits = 0;
    for (size_t e = 0; e < R; e++) {
        size_t hits = 0; bool ok = true;
        for (size_t a = 0; a < R && ok; a++) {
            size_t r1 = tbl[a * R + e], r2 = tbl[e * R + a];
            if (r1 != NONE) { if (r1 != a) ok = false; else hits++; }
            if (r2 != NONE) { if (r2 != a) ok = false; else hits++; }
        }
        if (ok && hits >= J_TWO && hits > best_hits) best = e, best_hits = hits;
    }
    return best;
}
static bool try_cyclic_chart(const size_t *tbl, size_t R, size_t e, size_t g, size_t *idx_to_val) {
    bool *known = nought(R, sizeof *known), *used_v = nought(R, sizeof *used_v), ok = true, prog = true;
    known[e] = true, idx_to_val[e] = 0, used_v[0] = true, known[g] = true, idx_to_val[g] = 1, used_v[1] = true;
    size_t n_known = J_TWO;
    while (prog && ok && n_known < R) {
        prog = false;
        for (size_t a = 0; a < R && ok; a++) for (size_t c = 0; c < R && ok; c++) {
            size_t z = tbl[a * R + c]; if (z == NONE || z >= R) continue;
            if ((size_t)known[a] + (size_t)known[c] + (size_t)known[z] != J_TWO) continue;
            size_t target = known[a] && known[c] ? z : known[a] && known[z] ? c : a;
            size_t v = known[a] && known[c] ? bp_add_mod(idx_to_val[a], idx_to_val[c], R)
                     : known[a] && known[z] ? bp_sub_mod(idx_to_val[z], idx_to_val[a], R)
                     : bp_sub_mod(idx_to_val[z], idx_to_val[c], R);
            if (v >= R || used_v[v]) { ok = false; break; }
            known[target] = true, idx_to_val[target] = v, used_v[v] = true, n_known++, prog = true;
        }
    }
    free(known), free(used_v); if (!ok || n_known != R) return false;
    size_t verified = 0;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) {
        size_t z = tbl[a * R + c]; if (z == NONE) continue;
        if (bp_add_mod(idx_to_val[a], idx_to_val[c], R) != idx_to_val[z]) return false;
        verified++;
    }
    return verified >= J_MIN_SUPPORT;
}
static size_t verify_xor_chart(const size_t *tbl, size_t R, const size_t *idx_to_val) {
    if (R & (R - 1)) return 0; size_t verified = 0;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) {
        size_t z = tbl[a * R + c]; if (z == NONE) continue;
        if (bp_xor(idx_to_val[a], idx_to_val[c]) != idx_to_val[z]) return 0; verified++;
    }
    return verified;
}
static size_t verify_sub_chart(const size_t *tbl, size_t R, const size_t *idx_to_val) {
    size_t verified = 0;
    for (size_t a = 0; a < R; a++) for (size_t c = 0; c < R; c++) {
        size_t z = tbl[a * R + c]; if (z == NONE) continue;
        if (bp_sub_mod(idx_to_val[a], idx_to_val[c], R) != idx_to_val[z]) return 0; verified++;
    }
    return verified;
}

/* Discover elementary Abelian 2-group (Z/2)^k chart from an involution table alone. */
static bool try_xor_only_chart(const size_t *tbl, size_t R, size_t e, size_t *idx_to_val) {
    if (R < J_TWO || (R & (R - 1))) return false;
    bool *in_span = nought(R, sizeof *in_span); size_t *members = nought(R, sizeof *members), nm = 0, bit = 1;
    in_span[e] = true, idx_to_val[e] = 0, members[nm++] = e;
    while (nm < R) {
        size_t g = NONE;
        for (size_t x = 0; x < R; x++) if (!in_span[x] && tbl[x * R + x] == e) { g = x; break; }
        if (g == NONE) { free(in_span), free(members); return false; }
        size_t prev_nm = nm;
        for (size_t i = 0; i < prev_nm; i++) {
            size_t y = tbl[members[i] * R + g];
            if (y == NONE || in_span[y]) { free(in_span), free(members); return false; }
            in_span[y] = true, idx_to_val[y] = idx_to_val[members[i]] | bit, members[nm++] = y;
        }
        bit <<= 1;
    }
    free(in_span), free(members);
    return verify_xor_chart(tbl, R, idx_to_val) >= J_MIN_SUPPORT;
}
static size_t gcd_sz(size_t a, size_t b) { while (b) { size_t t = a % b; a = b, b = t; } return a; }

/* Discover single-digit ALU schemas (r0=a r1=b | OP r2 r0 r1 -> r2=c) using planes.h, relation.h,
 * actions.h, and prerequisites.h — zero hardcoded digits or opcodes. */
static void discover_alu_single(CoupledJoint *j, JointSchema *sc) {
    JointBody *b = j->body;
    size_t nt = sc->n_toks, K = j->kinds;
    if (sc->n_rec < J_MIN_SUPPORT) return;
    /* Find output keyval slot (last fixed-len=1 variable keyval slot) and two preceding len=1 input keyval slots. */
    size_t out_s = NONE, a_s = NONE, b_s = NONE, op_s = NONE;
    for (size_t t = nt; t-- > 0;) {
        if (sc->slot[t].is_keyval && slot_is_fixed_var(sc, t, 1) && sc->slot[t].max_len == 1) {
            if (out_s == NONE) out_s = t;
            else if (b_s == NONE) b_s = t;
            else if (a_s == NONE) a_s = t;
        }
    }
    if (out_s == NONE || a_s == NONE || b_s == NONE) return;
    /* Operator slot: prefer a non-const non-keyval slot between inputs and output;
     * if only one operator appears in the schema, accept the first non-keyval slot there. */
    for (size_t t = b_s + 1; t < out_s; t++)
        if (!sc->slot[t].is_const && !sc->slot[t].is_keyval) { op_s = t; break; }
    if (op_s == NONE) {
        for (size_t t = b_s + 1; t < out_s; t++)
            if (!sc->slot[t].is_keyval) { op_s = t; break; }
    }
    if (op_s == NONE) return;

    /* Collect operand/output alphabet across all records. */
    bool *seen = nought(K, sizeof *seen);
    size_t R = 0;
    for (size_t r = 0; r < sc->n_rec; r++) {
        const JointRec *rc = &sc->rec[r];
        size_t ca = rc->bytes[rc->tok[a_s].off], cb = rc->bytes[rc->tok[b_s].off], cc = rc->bytes[rc->tok[out_s].off];
        if (ca < K && !seen[ca]) seen[ca] = true, R++;
        if (cb < K && !seen[cb]) seen[cb] = true, R++;
        if (cc < K && !seen[cc]) seen[cc] = true, R++;
    }
    if (R < J_TWO || R > J_BYTE_KINDS) { free(seen); return; }
    size_t *asym = nought(R, sizeof *asym), *s2i = nought(K, sizeof *s2i), ai = 0;
    for (size_t s = 0; s < K; s++) s2i[s] = NONE;
    for (size_t s = 0; s < K; s++)
        if (seen[s]) s2i[s] = ai, asym[ai++] = s;
    free(seen);

    /* Collect distinct operator names and build their partial Cayley tables. */
    size_t **oname = NULL, *olen = NULL, no = 0, ocap = 0;
    size_t **tbl = NULL;
    for (size_t r = 0; r < sc->n_rec; r++) {
        const JointRec *rc = &sc->rec[r];
        const size_t *nm = rc->bytes + rc->tok[op_s].off;
        size_t nl = rc->tok[op_s].len;
        size_t oi = NONE;
        for (size_t k = 0; k < no && oi == NONE; k++)
            if (span_eq(oname[k], olen[k], nm, nl)) oi = k;
        if (oi == NONE) {
            oname = room_for(oname, &ocap, no + 1, sizeof *oname);
            olen = resized(olen, ocap, sizeof *olen);
            tbl = resized(tbl, ocap, sizeof *tbl);
            oname[no] = dup_words(nm, nl), olen[no] = nl;
            tbl[no] = nought(R * R, sizeof *tbl[no]);
            for (size_t q = 0; q < R * R; q++) tbl[no][q] = NONE;
            oi = no++;
        }
        size_t ia = s2i[rc->bytes[rc->tok[a_s].off]];
        size_t ib = s2i[rc->bytes[rc->tok[b_s].off]];
        size_t ic = s2i[rc->bytes[rc->tok[out_s].off]];
        if (tbl[oi][ia * R + ib] == NONE) tbl[oi][ia * R + ib] = ic;
        else if (tbl[oi][ia * R + ib] != ic) tbl[oi][ia * R + ib] = NONE;
    }

    /* Try to build a canonical ring chart val[] from a cyclic op (aligned with any involution/XOR op!). */
    size_t *best_val = nought(R, sizeof *best_val), *cand_val = nought(R, sizeof *cand_val);
    bool have_ring = false, have_xor_only = false;
    size_t best_id = NONE, best_score = 0;
    for (size_t oi = 0; oi < no; oi++) {
        size_t e = table_identity(tbl[oi], R);
        if (e == NONE) continue;
        for (size_t g = 0; g < R; g++) {
            if (g == e) continue;
            if (!try_cyclic_chart(tbl[oi], R, e, g, cand_val)) continue;
            /* Check alignment across all other ops (so ADD, SUB, XOR share one exact isomorphism!). */
            size_t score = 1;
            for (size_t oj = 0; oj < no; oj++) {
                if (oj == oi) continue;
                if (verify_xor_chart(tbl[oj], R, cand_val) >= J_MIN_SUPPORT) score += R;
                if (verify_sub_chart(tbl[oj], R, cand_val) >= J_MIN_SUPPORT) score += J_TWO;
            }
            if (!have_ring || score > best_score) {
                memcpy(best_val, cand_val, R * sizeof *best_val);
                have_ring = true, best_id = e, best_score = score;
            }
            /* Stop early only once all remaining ops agree (including XOR alignment when present). */
            if (no > 1 && score >= 1 + R) break;
        }
        /* Try all odd-order coprime generators via multiplication if direct tbl[oi][cur][g] missed. */
        if (have_ring && best_score == 1 && no > 1) {
            size_t *base_v = dup_words(best_val, R);
            for (size_t k = 1; k < R; k++) {
                if (gcd_sz(k, R) != 1) continue;
                for (size_t x = 0; x < R; x++) cand_val[x] = (base_v[x] * k) % R;
                size_t score = 1;
                for (size_t oj = 0; oj < no; oj++) {
                    if (oj == oi) continue;
                    if (verify_xor_chart(tbl[oj], R, cand_val) >= J_MIN_SUPPORT) score += R;
                    if (verify_sub_chart(tbl[oj], R, cand_val) >= J_MIN_SUPPORT) score += J_TWO;
                }
                if (score > best_score) {
                    memcpy(best_val, cand_val, R * sizeof *best_val);
                    best_score = score;
                }
            }
            free(base_v);
        }
    }
    if (!have_ring) {
        for (size_t oi = 0; oi < no && !have_xor_only; oi++) {
            size_t e = table_identity(tbl[oi], R);
            if (e != NONE && try_xor_only_chart(tbl[oi], R, e, best_val)) {
                have_xor_only = true, best_id = e;
            }
        }
    }
    free(cand_val);

    if (!have_ring && !have_xor_only) {
        /* Fallback identity chart for Relation / Actions discovery on non-ring tables. */
        for (size_t x = 0; x < R; x++) best_val[x] = x;
        for (size_t oi = 0; oi < no && best_id == NONE; oi++) best_id = table_identity(tbl[oi], R);
    }

    /* Register AlphaChart. */
    b->alpha = room_for(b->alpha, &b->alpha_cap, b->n_alpha + 1, sizeof *b->alpha);
    size_t aid = b->n_alpha++;
    AlphaChart *ac = &b->alpha[aid];
    *ac = (AlphaChart){R, asym, best_val, nought(R, sizeof *ac->inv), nought(K, sizeof *ac->sym_to_val), s2i, best_id, have_ring, have_xor_only};
    for (size_t s = 0; s < K; s++) ac->sym_to_val[s] = NONE;
    for (size_t x = 0; x < R; x++) {
        ac->inv[ac->val[x]] = ac->sym[x];
        ac->sym_to_val[ac->sym[x]] = ac->val[x];
    }

    /* Feed binary causal guards into Prerequisites (live production causal guard organ). */
    b->guard_law.kind = PRIOR_SINGLE;
    size_t any_op = 0;
    for (size_t oi = 0; oi < no; oi++) {
        size_t kind = ALU_NONE, sup = 0;
        if (ac->has_ring) {
            size_t add_ok = 0, sub_ok = 0, xor_ok = 0;
            for (size_t ia = 0; ia < R; ia++)
                for (size_t ib = 0; ib < R; ib++) {
                    size_t ic = tbl[oi][ia * R + ib];
                    if (ic == NONE) continue;
                    size_t va = ac->val[ia], vb = ac->val[ib], vc = ac->val[ic];
                    add_ok += bp_add_mod(va, vb, R) == vc;
                    sub_ok += bp_sub_mod(va, vb, R) == vc;
                    if (!(R & (R - 1))) xor_ok += bp_xor(va, vb) == vc;
                    sup++;
                }
            if (sup >= J_MIN_SUPPORT && add_ok == sup) kind = ALU_ADD;
            else if (sup >= J_MIN_SUPPORT && sub_ok == sup) kind = ALU_SUB;
            else if (sup >= J_MIN_SUPPORT && xor_ok == sup) kind = ALU_XOR;
        } else if (ac->has_xor_only) {
            size_t xor_ok = 0;
            for (size_t ia = 0; ia < R; ia++)
                for (size_t ib = 0; ib < R; ib++) {
                    size_t ic = tbl[oi][ia * R + ib];
                    if (ic == NONE) continue;
                    xor_ok += bp_xor(ac->val[ia], ac->val[ib]) == ac->val[ic];
                    sup++;
                }
            if (sup >= J_MIN_SUPPORT && xor_ok == sup) kind = ALU_XOR;
        }

        Relation rel = {0};
        bool rel_ok = false;
        Actions act = {0};
        bool act_ok = false;
        if (kind == ALU_NONE) {
            /* Try exact linear Relation (relation.h) with leave-one-out Corroboration. */
            Corroboration cor = {0};
            relation_init(&rel, 1 + J_TWO, 1);
            size_t cnt = 0;
            for (size_t ia = 0; ia < R; ia++)
                for (size_t ib = 0; ib < R; ib++) {
                    size_t ic = tbl[oi][ia * R + ib];
                    if (ic == NONE) continue;
                    size_t y[1 + J_TWO] = {1, ac->val[ia], ac->val[ib]}, x[1] = {ac->val[ic]};
                    corroborate(&cor, &rel, y, x);
                    cnt++;
                }
            corroboration_free(&cor);
            relation_seal(&rel);
            bool exact = cnt >= J_MIN_SUPPORT && rel.rank >= 1 + J_TWO;
            for (size_t ia = 0; ia < R && exact; ia++)
                for (size_t ib = 0; ib < R && exact; ib++) {
                    size_t ic = tbl[oi][ia * R + ib];
                    if (ic == NONE) continue;
                    size_t y[1 + J_TWO] = {1, ac->val[ia], ac->val[ib]}, out[1] = {0};
                    exact = relation_ports(&rel, y, NULL, out) && out[0] == ac->val[ic];
                }
            if (exact) kind = ALU_AFFINE, rel_ok = true, sup = cnt;
            else relation_free(&rel);
        }

        /* Always run live Actions (actions.h) when not already a ring/XOR op, or to verify group action. */
        if (kind == ALU_NONE) {
            actions_init(&act, J_TWO, R);
            size_t obs = 0;
            for (size_t ia = 0; ia < R; ia++)
                for (size_t ib = 0; ib < R; ib++) {
                    size_t ic = tbl[oi][ia * R + ib];
                    if (ic == NONE) continue;
                    size_t x[J_TWO] = {ia, ib};
                    (void)actions_read(&act, x, ic);
                    obs++;
                    /* Causal guard update in Prerequisites: tracks zero/identity/equality transitions. */
                    size_t h_op = hash_span(oname[oi], olen[oi]);
                    Receipt rcpt[J_TWO] = {
                        {0, h_op != b->prev_op_hash ? 1 : 0},
                        {1, (ac->id_idx != NONE && ic == ac->id_idx) ? 1 : 0}
                    };
                    (void)prerequisite(&b->guard_law, &b->guard_recent, 1, rcpt[1].value);
                    recent_install(&b->guard_recent, rcpt, J_TWO);
                    b->prev_op_hash = h_op;
                }
            if (obs >= J_MIN_SUPPORT && act.tested >= J_MIN_SUPPORT && act.right == act.tested && !act.ambiguous) {
                kind = ALU_ACTION, act_ok = true, sup = obs;
            } else {
                actions_free(&act);
            }
        }

        if (kind != ALU_NONE) {
            b->ops = room_for(b->ops, &b->ops_cap, b->n_ops + 1, sizeof *b->ops);
            b->ops[b->n_ops++] = (OpLaw){dup_words(oname[oi], olen[oi]), olen[oi], aid, kind, NONE, NONE, sup, rel, rel_ok, act, act_ok};
            any_op++;
        }
    }

    if (any_op && any_op == no) {
        sc->alu = room_for(sc->alu, &sc->alu_cap, sc->n_alu + 1, sizeof *sc->alu);
        sc->alu[sc->n_alu++] = (AluBinding){out_s, op_s, a_s, b_s, NONE, NONE, NONE, a_s, b_s, aid, ALU_NONE, 0, false, false, sc->n_rec};
        sc->has_law = true;
    } else if (any_op) {
        /* Drop partial spurious ops (e.g. identity-cancelling pairs in composed schemas). */
        while (any_op--) {
            op_free(&b->ops[--b->n_ops]);
        }
    }

    for (size_t oi = 0; oi < no; oi++) free(oname[oi]), free(tbl[oi]);
    free(oname), free(olen), free(tbl);
}

/* Discover 2-op direct composition schemas (r0=a r1=b | OP1_OP2 r3 r0 r1 -> r3=w). */
static void discover_alu_direct_composed(JointBody *b, JointSchema *sc) {
    if (!b->n_ops || sc->n_rec < J_MIN_SUPPORT || sc->n_alu) return;
    size_t nt = sc->n_toks;
    size_t out_s = NONE, a_s = NONE, b_s = NONE, op_s = NONE;
    for (size_t t = nt; t-- > 0;) {
        if (sc->slot[t].is_keyval && slot_is_fixed_var(sc, t, 1) && sc->slot[t].max_len == 1) {
            if (out_s == NONE) out_s = t;
            else if (b_s == NONE) b_s = t;
            else if (a_s == NONE) a_s = t;
        }
    }
    if (out_s == NONE || a_s == NONE || b_s == NONE) return;
    for (size_t t = b_s + 1; t < out_s; t++)
        if (!sc->slot[t].is_const && !sc->slot[t].is_keyval) { op_s = t; break; }
    if (op_s == NONE) {
        for (size_t t = b_s + 1; t < out_s && op_s == NONE; t++) {
            if (!sc->slot[t].is_const || sc->slot[t].is_keyval) continue;
            const size_t *nm = sc->slot[t].pfx;
            size_t nl = sc->slot[t].pfx_len;
            for (size_t d = 1; d + 1 < nl; d++) {
                if (find_op_by_name(b, nm, d) != NONE && find_op_by_name(b, nm + d + 1, nl - d - 1) != NONE) {
                    op_s = t;
                    break;
                }
            }
        }
    }
    if (op_s == NONE) return;

    size_t aid = b->ops[0].alpha_id;
    const AlphaChart *ac = &b->alpha[aid];
    size_t K = b->sym_cnt ? (ac->sym_to_val ? 1 : 0) : 0;
    (void)K;

    /* Test all 4 routing modes against observed composed ops (both delimiter-split and pair-search!). */
    static const size_t modes[J_FOUR] = {ALU_COMP_ZB, ALU_COMP_ZA, ALU_COMP_AZ, ALU_COMP_BZ};
    size_t best_mode = ALU_NONE, best_ok = 0;
    for (size_t mi = 0; mi < J_FOUR; mi++) {
        size_t mode = modes[mi], ok_r = 0;
        bool valid = true;
        for (size_t r = 0; r < sc->n_rec && valid; r++) {
            const JointRec *rc = &sc->rec[r];
            const size_t *nm = rc->bytes + rc->tok[op_s].off;
            size_t nl = rc->tok[op_s].len;
            size_t va = ac->sym_to_val[rc->bytes[rc->tok[a_s].off]];
            size_t vb = ac->sym_to_val[rc->bytes[rc->tok[b_s].off]];
            size_t vc = ac->sym_to_val[rc->bytes[rc->tok[out_s].off]];
            if (va == NONE || vb == NONE || vc == NONE) { valid = false; break; }
            /* Split compound op name at any internal byte where both halves match learned Ops. */
            bool matched = false;
            for (size_t d = 1; d + 1 < nl && !matched; d++) {
                size_t o1 = find_op_by_name(b, nm, d);
                size_t o2 = find_op_by_name(b, nm + d + 1, nl - d - 1);
                if (o1 == NONE || o2 == NONE) continue;
                if (eval_comp_op(b, mode, o1, o2, va, vb) != vc) { valid = false; break; }
                matched = true, ok_r++;
            }
            if (valid && !matched) {
                /* Fallback: check if already registered as a compound op law. */
                size_t ox = find_op_by_name(b, nm, nl);
                if (ox != NONE && eval_any_op(b, ox, va, vb) == vc) ok_r++;
                else valid = false;
            }
        }
        if (valid && ok_r >= J_MIN_SUPPORT && ok_r > best_ok) best_mode = mode, best_ok = ok_r;
    }
    if (best_mode == ALU_NONE) return;

    sc->alu = room_for(sc->alu, &sc->alu_cap, sc->n_alu + 1, sizeof *sc->alu);
    sc->alu[sc->n_alu++] = (AluBinding){out_s, op_s, a_s, b_s, NONE, NONE, NONE, a_s, b_s, aid, best_mode, 0, false, true, best_ok};
    sc->has_law = true;
}

/* Discover multi-step register-trace schemas (r0=a r1=b | OP1 r2 r0 r1 ; OP2 r3 r2 r1 -> r2=z r3=w)
 * by binding each output keyval slot's key name to its matching earlier instruction clause! */
static void discover_alu_trace(JointBody *b, JointSchema *sc) {
    if (!b->n_ops || sc->n_rec < J_MIN_SUPPORT || sc->n_alu) return;
    size_t nt = sc->n_toks, aid = b->ops[0].alpha_id;
    const AlphaChart *ac = &b->alpha[aid];
    size_t bound_n = 0;
    for (size_t out_s = 0; out_s < nt; out_s++) {
        const JointSlot *osl = &sc->slot[out_s];
        if (!osl->is_keyval || !slot_is_fixed_var(sc, out_s, 1) || osl->max_len != 1) continue;
        /* Search for an instruction clause (op, dst, arg1, arg2) before out_s whose dst == osl.key! */
        for (size_t op_s = 0; op_s + 1 + J_TWO < out_s; op_s++) {
            if (sc->slot[op_s].is_const || sc->slot[op_s].is_keyval) continue;
            size_t dst_s = op_s + 1, arg1_s = op_s + J_TWO, arg2_s = op_s + 1 + J_TWO;
            if (!sc->slot[dst_s].is_const || !sc->slot[arg1_s].is_const || !sc->slot[arg2_s].is_const) continue;
            if (!span_eq(sc->slot[dst_s].pfx, sc->slot[dst_s].pfx_len, osl->key, osl->key_len)) continue;
            size_t src1 = find_keyval_slot_by_key(sc, sc->slot[arg1_s].pfx, sc->slot[arg1_s].pfx_len, out_s);
            size_t src2 = find_keyval_slot_by_key(sc, sc->slot[arg2_s].pfx, sc->slot[arg2_s].pfx_len, out_s);
            if (src1 == NONE || src2 == NONE) continue;
            size_t ok_r = 0;
            bool valid = true;
            for (size_t r = 0; r < sc->n_rec && valid; r++) {
                const JointRec *rc = &sc->rec[r];
                size_t op_id = find_op_by_name(b, rc->bytes + rc->tok[op_s].off, rc->tok[op_s].len);
                if (op_id == NONE) { valid = false; break; }
                size_t va = ac->sym_to_val[rc->bytes[rc->tok[src1].off]];
                size_t vb = ac->sym_to_val[rc->bytes[rc->tok[src2].off]];
                size_t vc = ac->sym_to_val[rc->bytes[rc->tok[out_s].off]];
                if (va == NONE || vb == NONE || vc == NONE || eval_any_op(b, op_id, va, vb) != vc) {
                    valid = false;
                    break;
                }
                ok_r++;
            }
            if (valid && ok_r >= J_MIN_SUPPORT) {
                sc->alu = room_for(sc->alu, &sc->alu_cap, sc->n_alu + 1, sizeof *sc->alu);
                sc->alu[sc->n_alu++] = (AluBinding){out_s, op_s, src1, src2, dst_s, arg1_s, arg2_s, src1, src2, aid, ALU_NONE, 0, false, false, ok_r};
                bound_n++;
                break;
            }
        }
    }
    if (bound_n) { sc->has_law = true; return; }
    /* Fallback for compact constant-op multi-output traces (e.g. r0=a r1=b | STEP_OP -> r2=z r3=w):
     * match each output keyval slot directly to any learned binary op over earlier keyval slots. */
    size_t kv[J_BYTE_KINDS], n_kv = 0;
    for (size_t t = 0; t < nt && n_kv < J_BYTE_KINDS; t++)
        if (sc->slot[t].is_keyval && slot_is_fixed_var(sc, t, 1) && sc->slot[t].max_len == 1) kv[n_kv++] = t;
    if (n_kv < J_FOUR) return;
    for (size_t oi = J_TWO; oi < n_kv; oi++) {
        size_t out_s = kv[oi];
        bool matched = false;
        for (size_t ia = 0; ia < oi && !matched; ia++) {
            for (size_t ib = 0; ib < oi && !matched; ib++) {
                if (ia == ib) continue;
                size_t src1 = kv[ia], src2 = kv[ib];
                for (size_t op_id = 0; op_id < b->n_ops && !matched; op_id++) {
                    size_t ok_r = 0;
                    bool valid = true;
                    for (size_t r = 0; r < sc->n_rec && valid; r++) {
                        const JointRec *rc = &sc->rec[r];
                        size_t va = ac->sym_to_val[rc->bytes[rc->tok[src1].off]];
                        size_t vb = ac->sym_to_val[rc->bytes[rc->tok[src2].off]];
                        size_t vc = ac->sym_to_val[rc->bytes[rc->tok[out_s].off]];
                        if (va == NONE || vb == NONE || vc == NONE || eval_any_op(b, op_id, va, vb) != vc) {
                            valid = false;
                            break;
                        }
                        ok_r++;
                    }
                    if (valid && ok_r >= J_MIN_SUPPORT) {
                        sc->alu = room_for(sc->alu, &sc->alu_cap, sc->n_alu + 1, sizeof *sc->alu);
                        sc->alu[sc->n_alu++] = (AluBinding){out_s, 0, src1, src2, NONE, NONE, NONE, src1, src2, aid, ALU_NONE, op_id, true, false, ok_r};
                        bound_n++, matched = true;
                    }
                }
            }
        }
    }
    if (bound_n) sc->has_law = true;
}

/* ---- Sub-Engine C: chart-equivariant variable-token substitution templates ---------------- */
static void tmpl_push_pc(TmplPiece **pcs, size_t *npc, size_t *pcc, size_t kind, size_t ai, const size_t *src, size_t len) {
    *pcs = room_for(*pcs, pcc, *npc + 1, sizeof **pcs);
    (*pcs)[(*npc)++] = (TmplPiece){kind, ai, kind == TMPL_LIT ? dup_words(src, len) : NULL, len};
}
static size_t tmpl_subtok(const size_t *buf, size_t len, size_t tok_sep, const bool *seps, size_t K,
                          JointSpan *out, bool *is_sep, size_t max_out) {
    size_t n = 0, i = 0;
    while (i < len) {
        while (i < len && buf[i] == tok_sep) i++;
        if (i == len) break;
        if (n >= max_out) return NONE;
        if (buf[i] < K && seps[buf[i]]) { out[n] = (JointSpan){i, 1}, is_sep[n++] = true, i++; continue; }
        size_t st = i;
        while (i < len && buf[i] != tok_sep && !(buf[i] < K && seps[buf[i]])) i++;
        out[n] = (JointSpan){st, i - st}, is_sep[n++] = false;
    }
    return n;
}
static bool tmpl_atom_eq(const TmplRec *r1, size_t i1, const TmplRec *r2, size_t i2) {
    return span_eq(r1->bytes + r1->a[i1].off, r1->a[i1].len, r2->bytes + r2->a[i2].off, r2->a[i2].len);
}
static bool tmpl_instantiate(const TmplBranch *br, const JointSpan *args,
                             const size_t *buf, size_t *out, size_t cap, size_t *out_len) {
    size_t pos = 0;
    for (size_t k = 0; k < br->n_tail; k++) {
        const TmplPiece *pc = &br->tail[k];
        const size_t *src = pc->kind == TMPL_ARG ? buf + args[pc->arg_idx].off : pc->bytes;
        size_t sl = pc->kind == TMPL_ARG ? args[pc->arg_idx].len : pc->len;
        if (pos + sl > cap) return false;
        if (sl) memcpy(out + pos, src, sl * sizeof *out);
        pos += sl;
    }
    return *out_len = pos, true;
}
static void tmpl_build_seps(const CoupledJoint *j, JointBody *b, bool *seps, size_t K) {
    memset(seps, 0, K * sizeof *seps);
    if (b->tok_sep < K) seps[b->tok_sep] = true;
    if (b->rec_sep < K) seps[b->rec_sep] = true;
    bool learned_seps = false;
    if (j->h && j->h->n_cut0)
        for (size_t s = 0; s < j->h->n_cut0 && s < K; s++) if (j->h->cut0[s] == CUT_SEP) seps[s] = true, learned_seps = true;
    size_t rk = jb_kinds(j) < K ? jb_kinds(j) : K;
    for (size_t s = 0; s < rk; s++) {
        if (jb_sep(j, s)) seps[s] = true, learned_seps = true;
        if (jb_bracket(j, s)) seps[s] = true;
    }
    size_t *flank = learned_seps ? NULL : nought(K, sizeof *flank);
    size_t *f_seen = learned_seps ? NULL : nought(K, sizeof *f_seen);
    size_t rid = 0, max_fl = 0;
    JointSpan sp[J_PLACE_BUF_CAP];
    for (size_t s = 0; !learned_seps && s < b->n_schema; s++) {
        if (b->schema[s].has_law) continue;
        for (size_t r = 0; r < b->schema[s].n_rec; r++) {
            const JointRec *rc = &b->schema[s].rec[r]; size_t nt = 0; rid++;
            for (size_t i = 0; i < rc->bytes_len; ) {
                while (i < rc->bytes_len && (rc->bytes[i] == b->tok_sep || rc->bytes[i] == b->rec_sep)) i++;
                if (i == rc->bytes_len) break;
                size_t st = i; while (i < rc->bytes_len && rc->bytes[i] != b->tok_sep && rc->bytes[i] != b->rec_sep) i++;
                if (nt >= J_PLACE_BUF_CAP) { nt = NONE; break; }
                sp[nt++] = (JointSpan){st, i - st};
            }
            if (nt == NONE || nt < J_TWO) continue;
            for (size_t t = 1; t < nt; t++) {
                if (sp[t].len != 1) continue;
                size_t tw0 = rc->bytes[sp[t].off];
                for (size_t q = 0; q < nt; q++) {
                    if (q == t || sp[q].len <= 1) continue;
                    const size_t *qw = rc->bytes + sp[q].off;
                    for (size_t p = 0; p < sp[q].len; p++) {
                        if (qw[p] != tw0) continue;
                        for (size_t side = 0; side < J_TWO; side++) {
                            if (side ? (p + 1 >= sp[q].len) : !p) continue;
                            size_t ch = side ? qw[p + 1] : qw[p - 1];
                            if (ch >= K || ch == b->tok_sep || ch == b->rec_sep) continue;
                            if (f_seen[ch] != rid) f_seen[ch] = rid, flank[ch]++;
                        }
                    }
                }
            }
        }
    }
    if (flank) for (size_t s = 0; s < K; s++) if (s != b->tok_sep && s != b->rec_sep && flank[s] > max_fl) max_fl = flank[s];
    for (size_t s = 0; s < K; s++) {
        if (s == b->tok_sep || s == b->rec_sep || !b->sym_cnt[s]) continue;
        size_t r_sep = b->pair ? b->pair[s * K + b->tok_sep] + b->pair[s * K + b->rec_sep] : 0;
        if (flank && flank[s] >= J_TWO && (flank[s] << 1) >= max_fl) seps[s] = true;
        else if (b->pair && b->sym_cnt[s] >= J_TWO) {
            size_t bd = 0, out_tot = 0, in_tot = 0, l_sep = b->pair[b->tok_sep * K + s] + b->pair[b->rec_sep * K + s];
            for (size_t x = 0; x < K; x++) {
                out_tot += b->pair[s * K + x], in_tot += b->pair[x * K + s];
                bd += (x != s && x != b->tok_sep && x != b->rec_sep && b->pair[x * K + s] != 0);
            }
            if (bd >= J_TWO && out_tot >= J_TWO && r_sep * J_EIGHT >= out_tot * (J_FOUR + 1) && (!learned_seps || (l_sep << J_TWO) < in_tot)) seps[s] = true;
        }
    }
    free(flank), free(f_seen);
}
static size_t tmpl_cmp_span(const TmplRec *ra, size_t ia, const TmplRec *rb, size_t ib) {
    size_t la = ra->a[ia].len, lb = rb->a[ib].len, m = la < lb ? la : lb;
    const size_t *pa = ra->bytes + ra->a[ia].off, *pb = rb->bytes + rb->a[ib].off;
    for (size_t k = 0; k < m; k++) if (pa[k] != pb[k]) return pa[k] < pb[k] ? 1 : J_TWO;
    return la < lb ? 1 : (la > lb ? J_TWO : 0);
}
static bool tmpl_rec_before(const TmplRec *pool, size_t a, size_t b, bool use_a1) {
    if (pool[a].n_lines != pool[b].n_lines) return pool[a].n_lines < pool[b].n_lines;
    size_t c0 = tmpl_cmp_span(&pool[a], 0, &pool[b], 0);
    if (c0) return c0 == 1;
    if (use_a1) {
        size_t c1 = tmpl_cmp_span(&pool[a], 1, &pool[b], 1);
        if (c1) return c1 == 1;
    }
    return a < b;
}
static void tmpl_sort(const TmplRec *pool, size_t *ord, size_t *tmp, size_t n, bool use_a1) {
    for (size_t width = 1; width < n; width <<= 1) {
        for (size_t lo = 0; lo < n; lo += width << 1) {
            size_t mid = lo + width < n ? lo + width : n, hi = mid + width < n ? mid + width : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) tmp[k++] = tmpl_rec_before(pool, ord[i], ord[j], use_a1) ? ord[i++] : ord[j++];
            while (i < mid) tmp[k++] = ord[i++];
            while (j < hi) tmp[k++] = ord[j++];
        }
        memcpy(ord, tmp, n * sizeof *ord);
    }
}
static void discover_templates(CoupledJoint *j) {
    JointBody *b = j->body;
    size_t K = j->kinds;
    if (!K || b->tok_sep == NONE || b->rec_sep == NONE || !b->n_schema) return;
    if (b->tmpl_sep_cap != K || !b->tmpl_sep)
        free(b->tmpl_sep), b->tmpl_sep = nought(K, sizeof *b->tmpl_sep), b->tmpl_sep_cap = K;
    tmpl_build_seps(j, b, b->tmpl_sep, K);
    TmplRec *pool = NULL;
    size_t npool = 0, pcap = 0;
    JointSpan tmp_a[J_PLACE_BUF_CAP];
    bool tmp_s[J_PLACE_BUF_CAP];
    size_t r_lim = J_BYTE_KINDS >> J_TWO, g_lim = J_BYTE_KINDS >> 1;
    for (size_t s = 0; s < b->n_schema; s++) {
        if (b->schema[s].has_law) continue;
        size_t nr = b->schema[s].n_rec, r0 = nr > r_lim ? nr - r_lim : 0;
        for (size_t r = r0; r < nr; r++) {
            const JointRec *rc = &b->schema[s].rec[r];
            size_t na = tmpl_subtok(rc->bytes, rc->bytes_len, b->tok_sep, b->tmpl_sep, K, tmp_a, tmp_s, J_PLACE_BUF_CAP);
            if (na == NONE || na < J_FOUR) continue;
            size_t n_lines = 0;
            for (size_t t = 0; t < na; t++) if (tmp_s[t] && rc->bytes[tmp_a[t].off] == b->rec_sep) n_lines++;
            pool = room_for(pool, &pcap, npool + 1, sizeof *pool);
            TmplRec *tr = &pool[npool++];
            *tr = (TmplRec){rc->bytes, rc->bytes_len, na, s, n_lines, nought(na, sizeof *tr->a), nought(na, sizeof *tr->is_sep)};
            memcpy(tr->a, tmp_a, na * sizeof *tr->a), memcpy(tr->is_sep, tmp_s, na * sizeof *tr->is_sep);
        }
    }
    if (!npool) { free(pool); return; }
    size_t *ord1 = nought(npool, sizeof *ord1), *ord2 = nought(npool, sizeof *ord2), *tmp_o = nought(npool, sizeof *tmp_o);
    size_t *pos1 = nought(npool, sizeof *pos1), *lo1 = nought(npool, sizeof *lo1);
    size_t *pos2 = nought(npool, sizeof *pos2), *lo2 = nought(npool, sizeof *lo2);
    for (size_t i = 0; i < npool; i++) ord1[i] = ord2[i] = i;
    tmpl_sort(pool, ord1, tmp_o, npool, false);
    tmpl_sort(pool, ord2, tmp_o, npool, true);
    free(tmp_o);
    for (size_t p = 0, st = 0; p < npool; p++) {
        size_t id = ord1[p];
        if (p && (pool[id].n_lines != pool[ord1[st]].n_lines || !tmpl_atom_eq(&pool[id], 0, &pool[ord1[st]], 0))) st = p;
        pos1[id] = p, lo1[id] = st;
    }
    for (size_t p = 0, st = 0; p < npool; p++) {
        size_t id = ord2[p];
        if (p && (pool[id].n_lines != pool[ord2[st]].n_lines || !tmpl_atom_eq(&pool[id], 0, &pool[ord2[st]], 0) ||
                  !tmpl_atom_eq(&pool[id], 1, &pool[ord2[st]], 1))) st = p;
        pos2[id] = p, lo2[id] = st;
    }
    bool *used = nought(npool, sizeof *used), *tried = nought(npool, sizeof *tried);
    for (size_t pass = 0; pass < J_TWO + 1; pass++) {
        memset(tried, 0, npool * sizeof *tried);
        const size_t *ord = pass < J_TWO ? ord2 : ord1, *pos = pass < J_TWO ? pos2 : pos1, *lo = pass < J_TWO ? lo2 : lo1;
        for (size_t gi = npool; gi-- > 0; ) {
            size_t g0 = ord[gi];
            if (used[g0] || tried[g0]) continue;
            size_t *grp = nought(g_lim, sizeof *grp), ng = 0, a0 = NONE, a1 = NONE, a2 = NONE, anc = NONE;
            if (!pass) {
                for (size_t t = J_TWO + 1; t < pool[g0].na && anc == NONE; t++) if (pool[g0].is_sep[t]) anc = t;
                if (anc != NONE && anc + J_TWO < pool[g0].na && !pool[g0].is_sep[anc + 1] && !pool[g0].is_sep[anc + J_TWO]) a0 = anc, a1 = anc + 1, a2 = anc + J_TWO;
                else if (anc != NONE && anc >= J_FOUR + 1) a0 = anc - J_TWO, a1 = anc - 1, a2 = anc;
            }
            for (size_t p = pos[g0] + 1; p-- > lo[g0]; ) {
                size_t i = ord[p];
                if (used[i] || tried[i]) continue;
                if (!pass && (a2 == NONE ? pool[i].na != pool[g0].na : (pool[i].na <= a2 || !tmpl_atom_eq(&pool[g0], a0, &pool[i], a0) ||
                    !tmpl_atom_eq(&pool[g0], a1, &pool[i], a1) || !tmpl_atom_eq(&pool[g0], a2, &pool[i], a2)))) continue;
                tried[i] = true; if (ng < g_lim) grp[ng++] = i;
            }
            if (ng < J_TWO) { free(grp); continue; }
            size_t min_na = pool[grp[0]].na, op_idx = NONE;
            for (size_t i = 1; i < ng; i++) if (pool[grp[i]].na < min_na) min_na = pool[grp[i]].na;
            for (size_t t = 1; t < min_na && op_idx == NONE; t++) {
                size_t diff = 0;
                for (size_t i = 1; i < ng; i++) if (!tmpl_atom_eq(&pool[grp[0]], t, &pool[grp[i]], t)) diff++;
                if (diff && !pool[grp[0]].is_sep[t]) op_idx = t;
            }
            if (op_idx == NONE) { free(grp); continue; }
            size_t ng2 = 0;
            for (size_t i = 0; i < ng; i++) {
                bool ok = true;
                for (size_t t = 0; t < op_idx && ok; t++) ok = tmpl_atom_eq(&pool[grp[0]], t, &pool[grp[i]], t);
                if (ok) grp[ng2++] = grp[i];
            }
            if ((ng = ng2) < J_TWO) { free(grp); continue; }
            size_t n_pfx = op_idx + 1;
            bool *var_pos = nought(min_na, sizeof *var_pos), has_var = false;
            for (; n_pfx < min_na; n_pfx++) {
                bool stop = false, varies = false, same_op_var = false;
                for (size_t i = 0; i < ng && !stop; i++) {
                    const TmplRec *ri = &pool[grp[i]];
                    if (!ri->is_sep[n_pfx])
                        for (size_t q = 0; q < n_pfx; q++)
                            if (q != op_idx && !ri->is_sep[q] && tmpl_atom_eq(ri, q, ri, n_pfx)) { stop = true; break; }
                }
                for (size_t i = 1; i < ng && !stop; i++) if (!tmpl_atom_eq(&pool[grp[0]], n_pfx, &pool[grp[i]], n_pfx)) varies = true;
                for (size_t i = 0; !stop && varies && i < ng && !same_op_var; i++)
                    for (size_t j2 = i + 1; j2 < ng && !same_op_var; j2++)
                        if (tmpl_atom_eq(&pool[grp[i]], op_idx, &pool[grp[j2]], op_idx) && !tmpl_atom_eq(&pool[grp[i]], n_pfx, &pool[grp[j2]], n_pfx))
                            same_op_var = true;
                if (!stop && varies && has_var && !same_op_var)
                    for (size_t i = 0; i < ng && !stop; i++)
                        for (size_t j2 = i + 1; j2 < ng && !stop; j2++) {
                            if (tmpl_atom_eq(&pool[grp[i]], op_idx, &pool[grp[j2]], op_idx)) continue;
                            bool same_a = true;
                            for (size_t q = op_idx + 1; q < n_pfx && same_a; q++)
                                if (var_pos[q]) same_a = tmpl_atom_eq(&pool[grp[i]], q, &pool[grp[j2]], q);
                            if (same_a && !tmpl_atom_eq(&pool[grp[i]], n_pfx, &pool[grp[j2]], n_pfx)) stop = true;
                        }
                if (stop) break;
                if (varies) var_pos[n_pfx] = has_var = true;
            }
            size_t ng3 = 0, n_ops = 0;
            for (size_t i = 0; i < ng; i++) {
                bool ok = true;
                for (size_t q = 0; q < n_pfx && ok; q++)
                    if (q != op_idx && !var_pos[q]) ok = tmpl_atom_eq(&pool[grp[0]], q, &pool[grp[i]], q);
                if (ok) grp[ng3++] = grp[i];
            }
            ng = ng3;
            for (size_t i = 0; i < ng; i++) {
                bool dup = false;
                for (size_t k = 0; k < i && !dup; k++) dup = tmpl_atom_eq(&pool[grp[i]], op_idx, &pool[grp[k]], op_idx);
                if (!dup) n_ops++;
            }
            if (n_pfx <= op_idx + 1 || n_ops < J_TWO) { free(var_pos), free(grp); continue; }
            bool *is_arg = nought(n_pfx, sizeof *is_arg);
            size_t n_args = 0;
            for (size_t q = 0; q < n_pfx; q++) {
                if (q == op_idx || pool[grp[0]].is_sep[q]) continue;
                if (var_pos[q]) { is_arg[q] = true, n_args++; continue; }
                size_t recur = 0;
                for (size_t i = 0; i < ng; i++) {
                    const TmplRec *ri = &pool[grp[i]];
                    bool dup = false;
                    for (size_t k = 0; k < i && !dup; k++) dup = tmpl_atom_eq(ri, op_idx, &pool[grp[k]], op_idx);
                    if (dup) continue;
                    for (size_t t = n_pfx; t < ri->na; t++) if (!ri->is_sep[t] && tmpl_atom_eq(ri, q, ri, t)) { recur++; break; }
                }
                if (recur >= J_TWO) is_arg[q] = true, n_args++;
            }
            if (!n_args) { free(var_pos), free(is_arg), free(grp); continue; }
            TemplateLaw tl = {
                .is_arg = is_arg, .is_op = nought(n_pfx, sizeof *tl.is_op),
                .lit = nought(n_pfx, sizeof *tl.lit), .lit_len = nought(n_pfx, sizeof *tl.lit_len),
                .n_pfx = n_pfx, .op_idx = op_idx, .arg_pos = nought(n_args, sizeof *tl.arg_pos), .n_args = n_args
            };
            tl.is_op[op_idx] = true;
            for (size_t q = 0, ai = 0; q < n_pfx; q++) {
                if (is_arg[q]) tl.arg_pos[ai++] = q;
                else if (q != op_idx) {
                    const TmplRec *r0 = &pool[grp[0]];
                    tl.lit[q] = dup_words(r0->bytes + r0->a[q].off, r0->a[q].len), tl.lit_len[q] = r0->a[q].len;
                }
            }
            size_t chk_buf[J_PLACE_BUF_CAP], n_var_br = 0, n_wit_br = 0;
            for (size_t i = 0; i < ng; i++) {
                const TmplRec *r0 = &pool[grp[i]];
                bool dup = false;
                for (size_t k = 0; k < i && !dup; k++) dup = tmpl_atom_eq(r0, op_idx, &pool[grp[k]], op_idx);
                if (dup) continue;
                size_t cur = r0->a[n_pfx - 1].off + r0->a[n_pfx - 1].len, npc = 0, pcc = 0, op_cnt = 0;
                TmplPiece *pcs = NULL;
                bool uses_var = false;
                for (size_t t = n_pfx; t < r0->na; t++) {
                    size_t ma = NONE;
                    if (!r0->is_sep[t])
                        for (size_t k = 0; k < n_args; k++) if (tmpl_atom_eq(r0, tl.arg_pos[k], r0, t)) { ma = k; break; }
                    if (ma == NONE) continue;
                    if (r0->a[t].off > cur) tmpl_push_pc(&pcs, &npc, &pcc, TMPL_LIT, 0, r0->bytes + cur, r0->a[t].off - cur);
                    tmpl_push_pc(&pcs, &npc, &pcc, TMPL_ARG, ma, NULL, 0);
                    if (var_pos[tl.arg_pos[ma]]) uses_var = true;
                    cur = r0->a[t].off + r0->a[t].len;
                }
                if (r0->bytes_len > cur) tmpl_push_pc(&pcs, &npc, &pcc, TMPL_LIT, 0, r0->bytes + cur, r0->bytes_len - cur);
                TmplBranch br = {dup_words(r0->bytes + r0->a[op_idx].off, r0->a[op_idx].len), r0->a[op_idx].len, pcs, npc};
                bool br_ok = npc > 0;
                for (size_t k = 0; k < ng && br_ok; k++) {
                    const TmplRec *rk = &pool[grp[k]];
                    if (!tmpl_atom_eq(r0, op_idx, rk, op_idx)) continue;
                    op_cnt++;
                    JointSpan args[J_PLACE_BUF_CAP];
                    for (size_t a2 = 0; a2 < n_args; a2++) args[a2] = rk->a[tl.arg_pos[a2]];
                    size_t tst = rk->a[n_pfx - 1].off + rk->a[n_pfx - 1].len, clen = 0;
                    br_ok = tmpl_instantiate(&br, args, rk->bytes, chk_buf, J_PLACE_BUF_CAP, &clen) &&
                            span_eq(chk_buf, clen, rk->bytes + tst, rk->bytes_len - tst);
                }
                if (br_ok) { tl.br = room_for(tl.br, &tl.br_cap, tl.n_br + 1, sizeof *tl.br), tl.br[tl.n_br++] = br; if (uses_var) { n_var_br++; if (op_cnt >= J_TWO) n_wit_br++; } }
                else { free(br.op); for (size_t k = 0; k < br.n_tail; k++) free(br.tail[k].bytes); free(br.tail); }
            }
            if (tl.n_br >= J_TWO && n_var_br >= J_TWO && n_wit_br) {
                for (size_t i = 0; i < ng; i++) used[grp[i]] = true, b->schema[pool[grp[i]].sc_idx].has_tmpl = true;
                b->tmpl = room_for(b->tmpl, &b->tmpl_cap, b->n_tmpl + 1, sizeof *b->tmpl), b->tmpl[b->n_tmpl++] = tl;
            } else tmpl_free(&tl);
            free(var_pos), free(grp);
        }
    }
    free(tried), free(used), free(ord1), free(ord2), free(pos1), free(lo1), free(pos2), free(lo2);
    for (size_t i = 0; i < npool; i++) free(pool[i].a), free(pool[i].is_sep);
    free(pool);
}
static size_t tmpl_subtok_n(const size_t *buf, size_t len, size_t tok_sep, const bool *seps, const size_t *sep_mask, size_t K,
                            JointSpan *out, bool *is_sep, size_t max_out) {
    size_t n = 0, i = 0, m0 = sep_mask[0], m1 = sep_mask[1], m2 = sep_mask[J_TWO], m3 = sep_mask[J_TWO + 1];
    while (i < len && n < max_out) {
        while (i < len && buf[i] == tok_sep) i++;
        if (i == len) break;
        size_t ch = buf[i];
        bool is_s = ch < J_BYTE_KINDS
            ? ((((ch < SPAN_PLACES ? m0 : ch < (SPAN_PLACES << 1) ? m1 : ch < (SPAN_PLACES * (J_TWO + 1)) ? m2 : m3) >> (ch & (SPAN_PLACES - 1))) & 1) != 0)
            : (ch < K && seps[ch]);
        if (is_s) {
            out[n] = (JointSpan){i, 1}, is_sep[n++] = true, i++;
            continue;
        }
        size_t st = i;
        while (i < len) {
            size_t c = buf[i];
            bool cs = c < J_BYTE_KINDS
                ? ((((c < SPAN_PLACES ? m0 : c < (SPAN_PLACES << 1) ? m1 : c < (SPAN_PLACES * (J_TWO + 1)) ? m2 : m3) >> (c & (SPAN_PLACES - 1))) & 1) != 0)
                : (c == tok_sep || (c < K && seps[c]));
            if (cs) break;
            i++;
        }
        out[n] = (JointSpan){st, i - st}, is_sep[n++] = false;
    }
    return n;
}
static bool tmpl_first_possible(const CoupledJoint *j, const size_t *buf, size_t len) {
    const JointBody *b = j->body;
    if (!b->n_tmpl || !b->tmpl_has_multi || !b->tmpl_sep || b->tmpl_sep_cap != j->kinds || !len) return false;
    JointSpan pa[J_PLACE_BUF_CAP];
    bool ps[J_PLACE_BUF_CAP];
    size_t limit = b->tmpl_max_pfx < J_PLACE_BUF_CAP ? b->tmpl_max_pfx : J_PLACE_BUF_CAP;
    size_t npa = tmpl_subtok_n(buf, len, b->tok_sep, b->tmpl_sep, b->tmpl_sep_mask, j->kinds, pa, ps, limit);
    if (!npa) return false;
    for (size_t pi = 0; pi < b->tmpl_n_op_pos; pi++) {
        size_t oi = b->tmpl_op_pos[pi];
        if (oi >= npa || oi >= b->tmpl_op_trie_n) break;
        const size_t *os = buf + pa[oi].off;
        size_t ol = pa[oi].len;
        if (!ol || os[0] >= J_BYTE_KINDS) continue;
        size_t lbit = ol < SPAN_PLACES ? ((size_t)1 << ol) : ((size_t)1 << (SPAN_PLACES - 1));
        if (!(b->tmpl_op_len_mask[oi] & lbit)) continue;
        if (!((b->tmpl_op_first_mask[oi * J_TMPL_MASK_W + os[0] / SPAN_PLACES] >> (os[0] % SPAN_PLACES)) & 1)) continue;
        const Runs *tr = &b->tmpl_op_trie[oi];
        size_t at = 0;
        for (size_t k = 0; k < ol && at != NONE; k++) at = runs_find(tr, at, os[k]);
        if (at == NONE || tr->node[at].n == NONE) continue;
        const TmplOpSpan *sp = &b->tmpl_op_span[tr->node[at].n];
        if (!sp->has_multi) continue;
        for (size_t r = sp->off; r < sp->off + sp->len; r++) {
            size_t ti = b->tmpl_op_hits[r].tmpl;
            if (!b->tmpl_is_multi[ti]) continue;
            const TemplateLaw *tl = &b->tmpl[ti];
            size_t lim = npa < tl->n_pfx ? npa : tl->n_pfx;
            bool ok = true;
            for (size_t q = 0; q < lim && ok; q++) {
                if (tl->is_op[q]) continue;
                if (tl->is_arg[q]) { ok = !ps[q]; continue; }
                ok = span_eq(buf + pa[q].off, pa[q].len, tl->lit[q], tl->lit_len[q]);
            }
            if (ok) return true;
        }
    }
    if (npa <= b->tmpl_multi_max_op_idx) {
        size_t c0 = buf[pa[0].off];
        if (c0 < J_BYTE_KINDS) {
            size_t f0 = b->tmpl_multi_late_off[c0], f1 = b->tmpl_multi_late_off[c0 + 1];
            for (size_t idx = f0; idx < f1; idx++) {
                const TemplateLaw *tl = &b->tmpl[b->tmpl_multi_late_pool[idx]];
                if (tl->op_idx < npa) continue;
                bool ok = true;
                for (size_t q = 0; q < npa && q < tl->n_pfx && ok; q++) {
                    if (tl->is_op[q]) continue;
                    if (tl->is_arg[q]) { ok = !ps[q]; continue; }
                    ok = span_eq(buf + pa[q].off, pa[q].len, tl->lit[q], tl->lit_len[q]);
                }
                if (ok) return true;
            }
        }
        for (size_t idx = 0; idx < b->tmpl_n_multi_late_free; idx++) {
            const TemplateLaw *tl = &b->tmpl[b->tmpl_multi_late_free[idx]];
            if (tl->op_idx < npa) continue;
            bool ok = true;
            for (size_t q = 0; q < npa && q < tl->n_pfx && ok; q++) {
                if (tl->is_op[q]) continue;
                if (tl->is_arg[q]) { ok = !ps[q]; continue; }
                ok = span_eq(buf + pa[q].off, pa[q].len, tl->lit[q], tl->lit_len[q]);
            }
            if (ok) return true;
        }
    }
    for (size_t wi = 0; wi < b->tmpl_n_wild_op; wi++) {
        size_t i = b->tmpl_wild_op[wi];
        if (!b->tmpl_is_multi[i]) continue;
        const TemplateLaw *tl = &b->tmpl[i];
        size_t lim = npa < tl->n_pfx ? npa : tl->n_pfx;
        bool ok = true;
        for (size_t q = 0; q < lim && ok; q++) {
            if (tl->is_op[q]) continue;
            if (tl->is_arg[q]) { ok = !ps[q]; continue; }
            ok = span_eq(buf + pa[q].off, pa[q].len, tl->lit[q], tl->lit_len[q]);
        }
        if (ok) return true;
    }
    return false;
}
enum : size_t { J_PREV_CSZ = J_BYTE_KINDS << J_FOUR, J_PREV_CLEN = J_BYTE_KINDS >> J_TWO };
typedef struct {
    const JointBody *body;
    size_t gen, place_id, len;
    bool valid, ok;
    unsigned char bytes[J_PREV_CLEN];
} PrevTmplSlot;
typedef struct { PrevTmplSlot slot[J_PREV_CSZ]; } PrevTmplCache;
static _Thread_local PrevTmplCache e33_ptc, e33_ptc2;
static bool tmpl_first_possible_cached(const CoupledJoint *j, PrevTmplCache *cache, size_t place_id, const size_t *buf, size_t len) {
    const JointBody *b = j->body;
    if (len <= J_PREV_CLEN) {
        PrevTmplSlot *sl = &cache->slot[(place_id ^ (place_id >> CHAR_BIT)) & (J_PREV_CSZ - 1)];
        if (sl->valid && sl->body == b && sl->gen == b->tmpl_gen && sl->place_id == place_id && sl->len == len) {
            bool eq = true;
            for (size_t i = 0; i < len && eq; i++) eq = buf[i] == sl->bytes[i];
            if (eq) return sl->ok;
        }
        bool ok = tmpl_first_possible(j, buf, len);
        bool byte_ok = true;
        for (size_t i = 0; i < len && byte_ok; i++) byte_ok = buf[i] < J_BYTE_KINDS;
        if (byte_ok) {
            sl->body = b, sl->gen = b->tmpl_gen, sl->place_id = place_id, sl->len = len, sl->ok = ok, sl->valid = true;
            for (size_t i = 0; i < len; i++) sl->bytes[i] = (unsigned char)buf[i];
        }
        return ok;
    }
    return tmpl_first_possible(j, buf, len);
}
static size_t predict_template_sym(const CoupledJoint *j, const size_t *buf, size_t len) {
    const JointBody *b = j->body;
    if (!b->n_tmpl || !b->tmpl_sep || b->tmpl_sep_cap != j->kinds || !len) return NONE;
    if ((!b->tmpl_n_op_pos && !b->tmpl_n_wild_op) || b->tmpl_min_op_idx == NONE) return NONE;
    if (len <= b->tmpl_min_op_idx) return NONE;
    if (!b->tmpl_n_wild_op) {
        size_t o0 = b->tmpl_any_op_first_mask[0], o1 = b->tmpl_any_op_first_mask[1], o2 = b->tmpl_any_op_first_mask[J_TWO], o3 = b->tmpl_any_op_first_mask[J_TWO + 1];
        bool any_op = false;
        for (size_t i = 0; i < len && !any_op; i++) {
            size_t ch = buf[i];
            if (ch < J_BYTE_KINDS) {
                size_t m = ch < SPAN_PLACES ? o0 : ch < (SPAN_PLACES << 1) ? o1 : ch < (SPAN_PLACES * (J_TWO + 1)) ? o2 : o3;
                any_op = ((m >> (ch & (SPAN_PLACES - 1))) & 1) != 0;
            }
        }
        if (!any_op) return NONE;
    }
    JointSpan pa[J_PLACE_BUF_CAP], args[J_PLACE_BUF_CAP];
    bool ps[J_PLACE_BUF_CAP];
    size_t limit = b->tmpl_max_pfx < J_PLACE_BUF_CAP ? b->tmpl_max_pfx : J_PLACE_BUF_CAP;
    size_t npa = tmpl_subtok_n(buf, len, b->tok_sep, b->tmpl_sep, b->tmpl_sep_mask, j->kinds, pa, ps, limit);
    if (npa <= b->tmpl_min_op_idx) return NONE;
    TmplOpHit hits_stk[J_BYTE_KINDS], *hits = b->n_tmpl <= J_BYTE_KINDS ? hits_stk : nought(b->n_tmpl, sizeof *hits);
    size_t nh = 0;
    for (size_t pi = 0; pi < b->tmpl_n_op_pos; pi++) {
        size_t oi = b->tmpl_op_pos[pi];
        if (oi >= npa || oi >= b->tmpl_op_trie_n) break;
        const size_t *os = buf + pa[oi].off;
        size_t ol = pa[oi].len;
        if (!ol || os[0] >= J_BYTE_KINDS) continue;
        size_t lbit = ol < SPAN_PLACES ? ((size_t)1 << ol) : ((size_t)1 << (SPAN_PLACES - 1));
        if (!(b->tmpl_op_len_mask[oi] & lbit)) continue;
        if (!((b->tmpl_op_first_mask[oi * J_TMPL_MASK_W + os[0] / SPAN_PLACES] >> (os[0] % SPAN_PLACES)) & 1)) continue;
        const Runs *tr = &b->tmpl_op_trie[oi];
        size_t at = 0;
        for (size_t k = 0; k < ol && at != NONE; k++) at = runs_find(tr, at, os[k]);
        if (at == NONE || tr->node[at].n == NONE) continue;
        const TmplOpSpan *sp = &b->tmpl_op_span[tr->node[at].n];
        for (size_t r = sp->off; r < sp->off + sp->len; r++) {
            TmplOpHit h = b->tmpl_op_hits[r];
            const TemplateLaw *tl = &b->tmpl[h.tmpl];
            if (npa < tl->n_pfx || tl->n_args > J_PLACE_BUF_CAP) continue;
            if (!tl->is_op[0] && !tl->is_arg[0] && !span_eq(buf + pa[0].off, pa[0].len, tl->lit[0], tl->lit_len[0])) continue;
            hits[nh++] = h;
        }
    }
    for (size_t wi = 0; wi < b->tmpl_n_wild_op; wi++) {
        size_t i = b->tmpl_wild_op[wi];
        const TemplateLaw *tl = &b->tmpl[i];
        if (npa < tl->n_pfx || tl->n_args > J_PLACE_BUF_CAP) continue;
        if (!tl->is_op[0] && !tl->is_arg[0] && !span_eq(buf + pa[0].off, pa[0].len, tl->lit[0], tl->lit_len[0])) continue;
        for (size_t k = 0; k < tl->n_br; k++)
            if ((!tl->br[k].op_len || tl->br[k].op[0] >= J_BYTE_KINDS) &&
                span_eq(buf + pa[tl->op_idx].off, pa[tl->op_idx].len, tl->br[k].op, tl->br[k].op_len)) {
                hits[nh++] = (TmplOpHit){i, k};
                break;
            }
    }
    if (!nh) { if (hits != hits_stk) free(hits); return NONE; }
    if (nh > 1) {
        for (size_t a = 1; a < nh; a++) {
            TmplOpHit v = hits[a]; size_t q = a;
            while (q && hits[q - 1].tmpl > v.tmpl) hits[q] = hits[q - 1], q--;
            hits[q] = v;
        }
    }
    size_t out_buf[J_PLACE_BUF_CAP], ans = NONE;
    for (size_t ci = 0; ci < nh && ans == NONE; ci++) {
        const TemplateLaw *tl = &b->tmpl[hits[ci].tmpl];
        bool ok = true;
        for (size_t q = 0, ai = 0; q < tl->n_pfx && ok; q++) {
            if (tl->is_op[q]) continue;
            if (tl->is_arg[q]) { if (ps[q]) ok = false; else args[ai++] = pa[q]; continue; }
            ok = span_eq(buf + pa[q].off, pa[q].len, tl->lit[q], tl->lit_len[q]);
        }
        if (!ok) continue;
        const TmplBranch *br = &tl->br[hits[ci].br];
        size_t full_len = 0, tst = pa[tl->n_pfx - 1].off + pa[tl->n_pfx - 1].len, tlen = len >= tst ? len - tst : 0;
        if (!tmpl_instantiate(br, args, buf, out_buf, J_PLACE_BUF_CAP, &full_len)) continue;
        if (tlen < full_len && has_prefix(out_buf, full_len, buf + tst, tlen)) ans = out_buf[tlen];
        else if (tlen == full_len && has_prefix(out_buf, full_len, buf + tst, tlen)) ans = b->rec_sep;
    }
    if (hits != hits_stk) free(hits);
    return ans;
}
/* ---- Sub-Engine D: bit-sliced BitPlaneLaw (planes.c Block counters: XOR, carry-tower, nib-ctx) -- */
static size_t bp_nibble_add(size_t a, size_t b) { return (a + b) & J_BP_NIB_MASK; }
static size_t bp_nibble_sub(size_t a, size_t b) { return (a + J_BP_NIB_STATES - b) & J_BP_NIB_MASK; }
static size_t bp_nibble_xor(size_t a, size_t b) { return (a ^ b) & J_BP_NIB_MASK; }
static size_t bp_eval_nib(size_t op, size_t a, size_t b) {
    return !op ? bp_nibble_add(a, b) : op == 1 ? bp_nibble_sub(a, b) : op == J_TWO ? bp_nibble_sub(b, a) : bp_nibble_xor(a, b);
}
static size_t bp_lane_val(const Block *blk, size_t lane) {
    size_t v = 0, w = blk->w < SPAN_PLACES ? blk->w : SPAN_PLACES;
    for (size_t k = w; k--; ) v = (v << 1) | ((size_t)(blk->plane[k] >> lane) & 1);
    return v;
}
static void bp_flush_one(Block *dst, size_t *acc) {
    size_t max_v = 0;
    for (size_t l = 0; l < SPAN_PLACES; l++) if (acc[l] > max_v) max_v = acc[l];
    if (!max_v) return;
    size_t w = hold_places(max_v);
    span planes[SPAN_PLACES];
    for (size_t p = 0; p < w; p++) planes[p] = 0;
    for (size_t l = 0; l < SPAN_PLACES; l++) {
        size_t v = acc[l];
        if (!v) continue;
        span bit = (span)1 << l;
        for (size_t p = 0; v; p++, v >>= 1) if (v & 1) planes[p] |= bit;
        acc[l] = 0;
    }
    Block delta = {.plane = planes, .w = w, .cap = w}, sum = {0};
    block_add(&sum, dst, &delta);
    block_free(dst);
    *dst = sum;
}
static void bp_flush(JointBody *b) {
    if (!b || !b->bp_acc_dirty) return;
    if (b->bp_pack_cnt) {
        size_t bit_lanes = ((J_BP_HIST * (J_BP_HIST - 1)) >> 1) + J_BP_HIST;
        for (size_t l = 0; l < bit_lanes; l++) {
            size_t w = b->bp_pack_ne[l];
            for (size_t k = 0; k < CHAR_BIT; k++) b->bp_fast_ne[l][k] += (w >> (k * CHAR_BIT)) & (J_BYTE_KINDS - 1);
            b->bp_pack_ne[l] = 0;
        }
        for (size_t nh = 0; nh < J_TWO; nh++) {
            size_t nl = 0;
            for (size_t pr = 0; pr < J_NIB_PAIRS; pr++) {
                size_t w = b->bp_pack_nib[nh][pr];
                for (size_t op = 0; op < J_NIB_OPS_TOT; op++, nl++)
                    b->bp_fast_nib[nh][nl] += (w >> (op * CHAR_BIT)) & (J_BYTE_KINDS - 1);
                b->bp_pack_nib[nh][pr] = 0;
            }
        }
        b->bp_pack_cnt = 0;
    }
    if (b->bp_x_pack_cnt) {
        size_t xc = b->bp_x_pack_cnt;
        for (size_t k = 0; k < CHAR_BIT; k++) {
            size_t xl = 0;
            for (size_t d = 0; d < J_FOUR; d++) {
                size_t w = b->bp_pack_x[k][d];
                for (size_t jb = 0; jb < CHAR_BIT; jb++, xl++) {
                    size_t ne = (w >> (jb * CHAR_BIT)) & (J_BYTE_KINDS - 1);
                    b->bp_x_ne_acc[k][xl] += ne, b->bp_x_eq_acc[k][xl] += xc - ne;
                }
                b->bp_pack_x[k][d] = 0;
            }
        }
        b->bp_x_pack_cnt = 0;
    }
    if (b->bp_fast_cnt) {
        size_t cnt = b->bp_fast_cnt, bit_lanes = ((J_BP_HIST * (J_BP_HIST - 1)) >> 1) + J_BP_HIST;
        size_t nib_lanes = ((J_BP_NIB * (J_BP_NIB - 1)) >> 1) * (J_BP_NIB_OPS + J_TWO);
        for (size_t l = 0; l < bit_lanes; l++) for (size_t k = 0; k < CHAR_BIT; k++) {
            size_t ne = b->bp_fast_ne[l][k];
            b->bp_ne_acc[k][l] += ne, b->bp_eq_acc[k][l] += cnt - ne, b->bp_fast_ne[l][k] = 0;
        }
        for (size_t nh = 0; nh < J_TWO; nh++) for (size_t nl = 0; nl < nib_lanes; nl++) {
            size_t hv = b->bp_fast_nib[nh][nl];
            b->bp_nib_hit_acc[nh][nl] += hv, b->bp_nib_miss_acc[nh][nl] += cnt - hv, b->bp_fast_nib[nh][nl] = 0;
        }
        b->bp_fast_cnt = 0;
    }
    for (size_t k = 0; k < CHAR_BIT; k++) {
        bp_flush_one(&b->bp_eq[k], b->bp_eq_acc[k]), bp_flush_one(&b->bp_ne[k], b->bp_ne_acc[k]);
        bp_flush_one(&b->bp_x_eq[k], b->bp_x_eq_acc[k]), bp_flush_one(&b->bp_x_ne[k], b->bp_x_ne_acc[k]);
    }
    for (size_t nh = 0; nh < J_TWO; nh++) bp_flush_one(&b->bp_nib_hit[nh], b->bp_nib_hit_acc[nh]), bp_flush_one(&b->bp_nib_miss[nh], b->bp_nib_miss_acc[nh]);
    b->bp_acc_dirty = false;
}
static void bp_observe_into(const JointBody *b, JointPlace *pl, size_t sym, bool learn, bool want_x,
                            size_t bp_eq_acc[CHAR_BIT][SPAN_PLACES], size_t bp_ne_acc[CHAR_BIT][SPAN_PLACES],
                            size_t bp_x_eq_acc[CHAR_BIT][SPAN_PLACES], size_t bp_x_ne_acc[CHAR_BIT][SPAN_PLACES],
                            size_t bp_nib_hit_acc[J_TWO][SPAN_PLACES], size_t bp_nib_miss_acc[J_TWO][SPAN_PLACES],
                            size_t bp_fast_ne[SPAN_PLACES][CHAR_BIT], size_t bp_fast_nib[J_TWO][SPAN_PLACES], size_t *bp_fast_cnt,
                            size_t bp_pack_ne[SPAN_PLACES], size_t *bp_pack_cnt,
                            size_t bp_pack_nib[J_TWO][J_NIB_PAIRS], size_t bp_pack_x[CHAR_BIT][J_FOUR], size_t *bp_x_pack_cnt,
                            size_t bp_bit_one[CHAR_BIT], size_t *bp_seen, bool *bp_dirty) {
    if (sym >= J_BYTE_KINDS) { pl->bp_len = 0; return; }
    if (learn && pl->bp_len >= J_TWO) {
        const unsigned char *rg = pl->bp_ring;
        if (pl->bp_len == J_BP_HIST) {
            size_t rv[J_BP_HIST];
            for (size_t d = 0; d < J_BP_HIST; d++) rv[d] = (size_t)rg[d];
            size_t lane = 0, y0 = sym & J_BP_NIB_MASK, y1 = (sym >> J_BP_NIB) & J_BP_NIB_MASK;
            size_t *pne = bp_pack_ne, *pn0 = bp_pack_nib[0], *pn1 = bp_pack_nib[1];
            const size_t *tbl = b->bp_bit_tbl;
            for (size_t d2 = J_TWO; d2 <= J_BP_HIST; d2++) {
                size_t r2 = sym ^ rv[d2 - 1];
                for (size_t d1 = 1; d1 < d2; d1++, lane++) pne[lane] += tbl[r2 ^ rv[d1 - 1]];
            }
            for (size_t d = 1; d <= J_BP_HIST; d++, lane++) pne[lane] += tbl[sym ^ rv[d - 1]];
            size_t pr = 0;
            for (size_t d2 = J_TWO; d2 <= J_BP_NIB; d2++) {
                size_t rc = rv[d2 - 1], c0 = rc & J_BP_NIB_MASK, c1 = (rc >> J_BP_NIB) & J_BP_NIB_MASK;
                for (size_t d1 = 1; d1 < d2; d1++, pr++) {
                    size_t ra = rv[d1 - 1], a0 = ra & J_BP_NIB_MASK, a1 = (ra >> J_BP_NIB) & J_BP_NIB_MASK;
                    size_t sum0 = (a0 + c0) & J_BP_NIB_MASK, sum1 = (a1 + c1) & J_BP_NIB_MASK;
                    size_t xr0 = a0 ^ c0, xr1 = a1 ^ c1;
                    size_t sub0 = (a0 + J_BP_NIB_STATES - c0) & J_BP_NIB_MASK, sub1 = (a1 + J_BP_NIB_STATES - c1) & J_BP_NIB_MASK;
                    size_t rsub0 = (c0 + J_BP_NIB_STATES - a0) & J_BP_NIB_MASK, rsub1 = (c1 + J_BP_NIB_STATES - a1) & J_BP_NIB_MASK;
                    pn0[pr] += (size_t)(sum0 == y0)
                             | ((size_t)(sub0 == y0) << CHAR_BIT)
                             | ((size_t)(rsub0 == y0) << (CHAR_BIT << 1))
                             | ((size_t)(xr0 == y0) << (CHAR_BIT + (CHAR_BIT << 1)))
                             | ((size_t)(sum1 == y0) << (CHAR_BIT << J_TWO))
                             | ((size_t)(xr1 == y0) << ((CHAR_BIT << J_TWO) + CHAR_BIT));
                    pn1[pr] += (size_t)(sum1 == y1)
                             | ((size_t)(sub1 == y1) << CHAR_BIT)
                             | ((size_t)(rsub1 == y1) << (CHAR_BIT << 1))
                             | ((size_t)(xr1 == y1) << (CHAR_BIT + (CHAR_BIT << 1)))
                             | ((size_t)(sum0 == y1) << (CHAR_BIT << J_TWO))
                             | ((size_t)(xr0 == y1) << ((CHAR_BIT << J_TWO) + CHAR_BIT));
                }
            }
            if (++(*bp_pack_cnt) == J_BYTE_KINDS - 1) {
                for (size_t l = 0; l < lane; l++) {
                    size_t w = pne[l];
                    for (size_t k = 0; k < CHAR_BIT; k++) bp_fast_ne[l][k] += (w >> (k * CHAR_BIT)) & (J_BYTE_KINDS - 1);
                    pne[l] = 0;
                }
                for (size_t nh = 0; nh < J_TWO; nh++) {
                    size_t nl = 0;
                    for (size_t p2 = 0; p2 < J_NIB_PAIRS; p2++) {
                        size_t w = bp_pack_nib[nh][p2];
                        for (size_t op = 0; op < J_NIB_OPS_TOT; op++, nl++)
                            bp_fast_nib[nh][nl] += (w >> (op * CHAR_BIT)) & (J_BYTE_KINDS - 1);
                        bp_pack_nib[nh][p2] = 0;
                    }
                }
                *bp_pack_cnt = 0;
            }
            if (want_x) {
                size_t m_all = J_BYTE_KINDS - 1;
                for (size_t d = 0; d < J_FOUR; d++) {
                    size_t rb = rv[d], w0 = tbl[rb], w1 = tbl[rb ^ m_all];
                    for (size_t k = 0; k < CHAR_BIT; k++)
                        bp_pack_x[k][d] += ((sym >> k) & 1) ? w1 : w0;
                }
                if (++(*bp_x_pack_cnt) == m_all) {
                    for (size_t k = 0; k < CHAR_BIT; k++) {
                        size_t xl = 0;
                        for (size_t d = 0; d < J_FOUR; d++) {
                            size_t w = bp_pack_x[k][d];
                            for (size_t jb = 0; jb < CHAR_BIT; jb++, xl++) {
                                size_t ne = (w >> (jb * CHAR_BIT)) & m_all;
                                bp_x_ne_acc[k][xl] += ne, bp_x_eq_acc[k][xl] += m_all - ne;
                            }
                            bp_pack_x[k][d] = 0;
                        }
                    }
                    *bp_x_pack_cnt = 0;
                }
            }
            (*bp_fast_cnt)++;
        } else {
            size_t plen = pl->bp_len, lane = 0;
            for (size_t d2 = J_TWO; d2 <= J_BP_HIST; d2++) {
                if (d2 > plen) { lane += d2 - 1; continue; }
                size_t r2 = sym ^ (size_t)rg[d2 - 1];
                for (size_t d1 = 1; d1 < d2; d1++, lane++) for (size_t diff = r2 ^ (size_t)rg[d1 - 1], k = 0; k < CHAR_BIT; k++) {
                    size_t bit = (diff >> k) & 1; bp_ne_acc[k][lane] += bit, bp_eq_acc[k][lane] += bit ^ 1;
                }
            }
            for (size_t d = 1; d <= J_BP_HIST; d++, lane++) if (d <= plen)
                for (size_t diff = sym ^ (size_t)rg[d - 1], k = 0; k < CHAR_BIT; k++) {
                    size_t bit = (diff >> k) & 1; bp_ne_acc[k][lane] += bit, bp_eq_acc[k][lane] += bit ^ 1;
                }
            for (size_t nh = 0; nh < J_TWO; nh++) {
                size_t sh = nh ? J_BP_NIB : 0, csh = nh ? 0 : J_BP_NIB, yn = (sym >> sh) & J_BP_NIB_MASK, nl = 0;
                size_t *hacc = bp_nib_hit_acc[nh], *macc = bp_nib_miss_acc[nh];
                for (size_t d2 = J_TWO; d2 <= J_BP_NIB; d2++) {
                    if (d2 > plen) { nl += (d2 - 1) * (J_BP_NIB_OPS + J_TWO); continue; }
                    size_t rc = (size_t)rg[d2 - 1], c = (rc >> sh) & J_BP_NIB_MASK, xc = (rc >> csh) & J_BP_NIB_MASK;
                    for (size_t d1 = 1; d1 < d2; d1++) {
                        size_t ra = (size_t)rg[d1 - 1], a = (ra >> sh) & J_BP_NIB_MASK, xa = (ra >> csh) & J_BP_NIB_MASK, hit;
                        hit = ((a + c) & J_BP_NIB_MASK) == yn; hacc[nl] += hit, macc[nl++] += hit ^ 1;
                        hit = ((a + J_BP_NIB_STATES - c) & J_BP_NIB_MASK) == yn; hacc[nl] += hit, macc[nl++] += hit ^ 1;
                        hit = ((c + J_BP_NIB_STATES - a) & J_BP_NIB_MASK) == yn; hacc[nl] += hit, macc[nl++] += hit ^ 1;
                        hit = (a ^ c) == yn; hacc[nl] += hit, macc[nl++] += hit ^ 1;
                        hit = ((xa + xc) & J_BP_NIB_MASK) == yn; hacc[nl] += hit, macc[nl++] += hit ^ 1;
                        hit = (xa ^ xc) == yn; hacc[nl] += hit, macc[nl++] += hit ^ 1;
                    }
                }
            }
        }
        if (pl->bp_len < J_BP_HIST && want_x) {
            size_t dlim = pl->bp_len < J_FOUR ? pl->bp_len : J_FOUR;
            for (size_t k = 0; k < CHAR_BIT; k++) {
                size_t yk = (sym >> k) & 1, *xeq = bp_x_eq_acc[k], *xne = bp_x_ne_acc[k];
                for (size_t d = 1, xl = 0; d <= dlim; d++) {
                    size_t rb = (size_t)rg[d - 1];
                    for (size_t jb = 0; jb < CHAR_BIT; jb++, xl++) {
                        size_t diff = ((rb >> jb) & 1) ^ yk;
                        xne[xl] += diff, xeq[xl] += diff ^ 1;
                    }
                }
            }
        }
        for (size_t k = 0; k < CHAR_BIT; k++) bp_bit_one[k] += (sym >> k) & 1;
        (*bp_seen)++, *bp_dirty = true;
    }
    pl->bp_ring[J_BP_HIST - 1] = pl->bp_ring[J_BP_HIST - J_TWO]; pl->bp_ring[J_BP_HIST - J_TWO] = pl->bp_ring[J_BP_HIST - 1 - J_TWO];
    pl->bp_ring[J_BP_HIST - 1 - J_TWO] = pl->bp_ring[J_FOUR]; pl->bp_ring[J_FOUR] = pl->bp_ring[J_FOUR - 1];
    pl->bp_ring[J_FOUR - 1] = pl->bp_ring[J_TWO]; pl->bp_ring[J_TWO] = pl->bp_ring[1];
    pl->bp_ring[1] = pl->bp_ring[0]; pl->bp_ring[0] = (unsigned char)sym;
    if (pl->bp_len < J_BP_HIST) pl->bp_len++;
}
static void bp_observe(CoupledJoint *j, JointPlace *pl, size_t sym, bool learn) {
    JointBody *b = j->body;
    bool want_x = bp_binary_mode(b) || (b->n_seen > (J_BYTE_KINDS >> 1) && b->bp_seen < J_RAW_CAP);
    bool dirty = false;
    bp_observe_into(b, pl, sym, learn, want_x,
                    b->bp_eq_acc, b->bp_ne_acc, b->bp_x_eq_acc, b->bp_x_ne_acc,
                    b->bp_nib_hit_acc, b->bp_nib_miss_acc,
                    b->bp_fast_ne, b->bp_fast_nib, &b->bp_fast_cnt,
                    b->bp_pack_ne, &b->bp_pack_cnt, b->bp_pack_nib, b->bp_pack_x, &b->bp_x_pack_cnt,
                    b->bp_bit_one, &b->bp_seen, &dirty);
    if (dirty) b->bp_dirty = b->bp_acc_dirty = true;
}
static bool bp_better(size_t hv, size_t mv, size_t bh, size_t bm) {
    return (unsigned __int128)hv * (bm + 1) > (unsigned __int128)bh * (mv + 1);
}
static bool bp_bit_osc(const JointBody *b, size_t k) {
    size_t o = b->bp_bit_one[k], z = b->bp_seen >= o ? b->bp_seen - o : 0;
    return o >= J_EIGHT && z >= J_EIGHT;
}
static size_t bp_bin_ent_q16(size_t a, size_t c) {
    size_t tot = a + c; if (!tot) return 0;
    size_t lt = hold_lg(tot);
    unsigned __int128 s = (a ? (unsigned __int128)a * (lt - hold_lg(a)) : 0) + (c ? (unsigned __int128)c * (lt - hold_lg(c)) : 0);
    return (size_t)(s / tot);
}
static bool bp_beats_marg(const JointBody *b, size_t k, size_t hv, size_t mv, size_t tv) {
    size_t o = b->bp_bit_one[k], z = b->bp_seen >= o ? b->bp_seen - o : 0, mk = o < z ? o : z;
    if (!bp_binary_mode(b)) return hv * J_SIXTEEN >= tv * (J_SIXTEEN - 1) && (unsigned __int128)(mv << J_TWO) * b->bp_seen < (unsigned __int128)mk * tv;
    if (!tv || (unsigned __int128)mv * b->bp_seen >= (unsigned __int128)mk * tv) return false;
    size_t hm = bp_bin_ent_q16(o, z), hc = bp_bin_ent_q16(hv, mv);
    return hm > hc && (unsigned __int128)tv * (hm - hc) > (unsigned __int128)(CHAR_BIT << 1) << HOLD_FRACTION;
}
static void bp_weigh(CoupledJoint *j) {
    JointBody *b = j->body; size_t n_act = 0;
    bp_flush(b);
    for (size_t k = 0; k < CHAR_BIT; k++) {
        b->bp_rule[k] = (BpBitRule){0}; b->bp_x_rule[k] = (BpXRule){0}; if (!bp_bit_osc(b, k)) continue;
        span below = 0, same = 0, above = 0; Block tot = {0};
        block_order(&below, &same, &above, &b->bp_eq[k], &b->bp_ne[k]), block_add(&tot, &b->bp_eq[k], &b->bp_ne[k]);
        size_t lane = 0, bh = 0, bm = 0;
        for (size_t d2 = J_TWO; d2 <= J_BP_HIST; d2++) for (size_t d1 = 1; d1 < d2; d1++, lane++) {
            span m = (span)1 << lane; if (!(above & m) && !(below & m)) continue;
            bool inv = (below & m) != 0; size_t tv = bp_lane_val(&tot, lane); if (tv < J_BP_MIN_TOT) continue;
            size_t hv = bp_lane_val(inv ? &b->bp_ne[k] : &b->bp_eq[k], lane), mv = tv - hv;
            if (bp_beats_marg(b, k, hv, mv, tv) && (!b->bp_rule[k].active || bp_better(hv, mv, bh, bm)))
                b->bp_rule[k] = (BpBitRule){true, inv, d1, d2, hv, mv}, bh = hv, bm = mv;
        }
        for (size_t d = 1; d <= J_BP_HIST; d++, lane++) {
            if (!bp_binary_mode(b) && b->n_seen <= (J_BYTE_KINDS >> 1)) continue;
            span m = (span)1 << lane; if (!(above & m) && !(below & m)) continue;
            bool inv = (below & m) != 0; size_t tv = bp_lane_val(&tot, lane); if (tv < J_BP_MIN_TOT) continue;
            size_t hv = bp_lane_val(inv ? &b->bp_ne[k] : &b->bp_eq[k], lane), mv = tv - hv;
            if (bp_beats_marg(b, k, hv, mv, tv) && (!b->bp_rule[k].active || bp_better(hv, mv, bh, bm)))
                b->bp_rule[k] = (BpBitRule){true, inv, d, 0, hv, mv}, bh = hv, bm = mv;
        }
        block_free(&tot);
        if (bp_binary_mode(b)) {
            span xb = 0, xs = 0, xa = 0; Block xt = {0}; size_t xl = 0, xbh = 0, xbm = 0;
            block_order(&xb, &xs, &xa, &b->bp_x_eq[k], &b->bp_x_ne[k]), block_add(&xt, &b->bp_x_eq[k], &b->bp_x_ne[k]);
            for (size_t d = 1; d <= J_FOUR; d++) for (size_t jb = 0; jb < CHAR_BIT; jb++, xl++) {
                span m = (span)1 << xl; if (!(xa & m) && !(xb & m)) continue;
                bool inv = (xb & m) != 0; size_t tv = bp_lane_val(&xt, xl); if (tv < J_BP_MIN_TOT) continue;
                size_t hv = bp_lane_val(inv ? &b->bp_x_ne[k] : &b->bp_x_eq[k], xl), mv = tv - hv;
                if (bp_beats_marg(b, k, hv, mv, tv) && (!b->bp_x_rule[k].active || bp_better(hv, mv, xbh, xbm)))
                    b->bp_x_rule[k] = (BpXRule){true, inv, d, jb, hv, mv}, xbh = hv, xbm = mv;
            }
            block_free(&xt);
            if (b->bp_x_rule[k].active && (!b->bp_rule[k].active || bp_better(xbh, xbm, bh, bm)))
                b->bp_rule[k].active = false; /* keep single strongest non-redundant bit-plane rule per bit */
            else b->bp_x_rule[k].active = false;
        }
        if (b->bp_rule[k].active || b->bp_x_rule[k].active) n_act++;
    }
    for (size_t nh = 0; nh < J_TWO; nh++) {
        b->bp_nib_rule[nh] = (BpNibRule){0}; size_t sh = nh ? J_BP_NIB : 0, osc = 0;
        for (size_t q = 0; q < J_BP_NIB; q++) osc += bp_bit_osc(b, sh + q);
        if (osc < J_TWO) continue;
        span below = 0, same = 0, above = 0; Block tot = {0};
        block_order(&below, &same, &above, &b->bp_nib_hit[nh], &b->bp_nib_miss[nh]), block_add(&tot, &b->bp_nib_hit[nh], &b->bp_nib_miss[nh]);
        size_t lane = 0, bh = 0, bm = 0;
        for (size_t d2 = J_TWO; d2 <= J_BP_NIB; d2++) for (size_t d1 = 1; d1 < d2; d1++)
            for (size_t op = 0; op < J_BP_NIB_OPS + J_TWO; op++, lane++) {
                if (!(above & ((span)1 << lane))) continue;
                size_t tv = bp_lane_val(&tot, lane); if (tv < J_BP_MIN_TOT) continue;
                size_t hv = bp_lane_val(&b->bp_nib_hit[nh], lane), mv = tv - hv; bool cross = op >= J_BP_NIB_OPS;
                size_t rop = cross ? (op == J_BP_NIB_OPS ? 0 : J_TWO + 1) : op;
                if (hv * J_SIXTEEN >= tv * (J_SIXTEEN - 1) && (!b->bp_nib_rule[nh].active || bp_better(hv, mv, bh, bm)))
                    b->bp_nib_rule[nh] = (BpNibRule){true, cross, rop, d1, d2, hv, mv}, bh = hv, bm = mv;
            }
        block_free(&tot); if (b->bp_nib_rule[nh].active) n_act++;
    }
    b->bp_n_rules = n_act, b->bp_dirty = false;
    b->bp_weigh_gen = ++e33_bp_uid;
    if (n_act) j->settled = true;
}
static size_t bp_scale_pmi(size_t val, size_t mv, size_t hv, size_t mp, size_t mo) {
    unsigned __int128 num = (unsigned __int128)(mv + 1) * (mp + 1), den = (unsigned __int128)(hv + 1) * (mo + 1);
    if (num >= den) return val;
    size_t out = (size_t)(((unsigned __int128)val * num) / den);
    return out ? out : 1;
}
typedef struct {
    size_t val_bit, tag;
    bool has_tilt, nh_ready;
    size_t d_tbl[J_BYTE_KINDS];
    size_t d_tbl_nh[J_FOUR][J_BYTE_KINDS];
} BpTiltSlot;
typedef struct {
    const JointBody *body;
    size_t seen, gen, tag;
    BpTiltSlot slot[J_FOUR];
} BpTiltCache;
static _Thread_local BpTiltCache e33_bpc;
static bool bp_predict_tilt(const CoupledJoint *j, size_t place_id, size_t *tilt, size_t n_sym) {
    const JointBody *b = j->body;
    if (!b || !b->bp_n_rules || place_id >= b->n_place) return false;
    const JointPlace *pl = &b->place[place_id];
    if (pl->bp_len < J_TWO || n_sym < J_TWO) return false;
    size_t lim = n_sym < J_BYTE_KINDS ? n_sym : J_BYTE_KINDS;
    size_t top = (size_t)1 << HOLD_FRACTION << HOLD_FRACTION;
    size_t mask_bit = 0, val_bit = 0, bh[CHAR_BIT] = {0}, bm[CHAR_BIT] = {0}, b_mp[CHAR_BIT] = {0}, b_mo[CHAR_BIT] = {0};
    bool any = false, full = pl->bp_len == J_BP_HIST;
    for (size_t k = 0; k < CHAR_BIT; k++) {
        const BpBitRule *r = &b->bp_rule[k];
        const BpXRule *xr = &b->bp_x_rule[k];
        size_t o = b->bp_bit_one[k], z = b->bp_seen >= o ? b->bp_seen - o : 0, p = 0, hv = 0, mv = 0;
        bool ok = false;
        if (r->active && (full || (r->d1 <= pl->bp_len && (!r->d2 || r->d2 <= pl->bp_len)))) {
            p = ((size_t)pl->bp_ring[r->d1 - 1] >> k) & 1;
            if (r->d2) p ^= ((size_t)pl->bp_ring[r->d2 - 1] >> k) & 1;
            if (r->inv) p ^= 1;
            hv = r->hit, mv = r->miss, ok = true;
        } else if (xr->active && (full || xr->d <= pl->bp_len)) {
            p = ((size_t)pl->bp_ring[xr->d - 1] >> xr->j) & 1;
            if (xr->inv) p ^= 1;
            hv = xr->hit, mv = xr->miss, ok = true;
        }
        if (ok) {
            mask_bit |= (size_t)1 << k; if (p) val_bit |= (size_t)1 << k;
            bh[k] = hv, bm[k] = mv, b_mp[k] = p ? o : z, b_mo[k] = p ? z : o, any = true;
        }
    }
    size_t nm[J_TWO] = {0}, nv[J_TWO] = {0}; bool nact[J_TWO] = {false, false};
    for (size_t nh = 0; nh < J_TWO; nh++) {
        const BpNibRule *nr = &b->bp_nib_rule[nh];
        if (!nr->active || (!full && nr->d2 > pl->bp_len)) continue;
        size_t sh = nr->cross ? (nh ? 0 : J_BP_NIB) : (nh ? J_BP_NIB : 0);
        size_t a = ((size_t)pl->bp_ring[nr->d1 - 1] >> sh) & J_BP_NIB_MASK, c = ((size_t)pl->bp_ring[nr->d2 - 1] >> sh) & J_BP_NIB_MASK;
        nm[nh] = (size_t)J_BP_NIB_MASK << (nh ? J_BP_NIB : 0);
        nv[nh] = bp_eval_nib(nr->op, a, c) << (nh ? J_BP_NIB : 0);
        nact[nh] = true, any = true;
    }
    if (!any) return false;
    if (!tilt) return true;
    bool need_nh = nact[0] || nact[1];
    if (full && n_sym <= J_BYTE_KINDS) {
        if (e33_bpc.body != b || e33_bpc.seen != b->bp_seen || e33_bpc.gen != b->bp_weigh_gen) {
            e33_bpc.body = b, e33_bpc.seen = b->bp_seen, e33_bpc.gen = b->bp_weigh_gen;
            if (!++e33_bpc.tag) memset(e33_bpc.slot, 0, sizeof e33_bpc.slot), e33_bpc.tag = 1;
        }
        size_t si = (val_bit ^ (val_bit >> J_TWO)) & (J_FOUR - 1);
        BpTiltSlot *sl = &e33_bpc.slot[si];
        if (sl->tag != e33_bpc.tag || sl->val_bit != val_bit) {
            size_t ak[CHAR_BIT], n_ak = 0, tbl[J_BYTE_KINDS], n_tbl = 1;
            tbl[0] = top;
            for (size_t k = 0; k < CHAR_BIT; k++) {
                if (!(mask_bit & ((size_t)1 << k))) continue;
                ak[n_ak++] = k;
                for (size_t s = 0; s < n_tbl; s++) tbl[n_tbl + s] = bp_scale_pmi(tbl[s], bm[k], bh[k], b_mp[k], b_mo[k]);
                n_tbl <<= 1;
            }
            size_t lo_t = top, hi_t = 0;
            for (size_t d = 0; d < J_BYTE_KINDS; d++) {
                size_t idx = 0;
                for (size_t q = 0; q < n_ak; q++) idx |= ((d >> ak[q]) & 1) << q;
                size_t v = tbl[idx];
                sl->d_tbl[d] = v;
                if (v < lo_t) lo_t = v;
                if (v > hi_t) hi_t = v;
            }
            sl->tag = e33_bpc.tag, sl->val_bit = val_bit, sl->has_tilt = lo_t < hi_t, sl->nh_ready = false;
        }
        if (!need_nh) {
            if (!sl->has_tilt) return false;
            if (n_sym == J_BYTE_KINDS) {
                for (size_t x = 0; x < J_BYTE_KINDS; x++) tilt[x] = sl->d_tbl[x ^ val_bit];
                return true;
            }
            size_t lo_t = top, hi_t = 0;
            for (size_t x = 0; x < n_sym; x++) {
                size_t v = sl->d_tbl[x ^ val_bit];
                tilt[x] = v; if (v < lo_t) lo_t = v; if (v > hi_t) hi_t = v;
            }
            return lo_t < hi_t;
        }
        if (!sl->nh_ready) {
            for (size_t d = 0; d < J_BYTE_KINDS; d++) {
                size_t v0 = sl->d_tbl[d];
                size_t v1 = nact[0] ? bp_scale_pmi(v0, b->bp_nib_rule[0].miss, b->bp_nib_rule[0].hit, 0, 0) : v0;
                size_t v2 = nact[1] ? bp_scale_pmi(v0, b->bp_nib_rule[1].miss, b->bp_nib_rule[1].hit, 0, 0) : v0;
                size_t v3 = (nact[0] && nact[1]) ? bp_scale_pmi(v1, b->bp_nib_rule[1].miss, b->bp_nib_rule[1].hit, 0, 0) : (nact[0] ? v1 : v2);
                sl->d_tbl_nh[0][d] = v0, sl->d_tbl_nh[1][d] = v1, sl->d_tbl_nh[J_TWO][d] = v2, sl->d_tbl_nh[1 + J_TWO][d] = v3;
            }
            sl->nh_ready = true;
        }
        size_t lo_t = top, hi_t = 0;
        for (size_t x = 0; x < n_sym; x++) {
            size_t nb = (size_t)(nact[0] && (x & nm[0]) != nv[0]) | (size_t)(nact[1] && (x & nm[1]) != nv[1] ? J_TWO : 0);
            size_t v = sl->d_tbl_nh[nb][x ^ val_bit];
            tilt[x] = v; if (v < lo_t) lo_t = v; if (v > hi_t) hi_t = v;
        }
        return lo_t < hi_t;
    }
    /* Build exact 2^popcount(mask_bit) table in ascending k order, then apply active nibble rules once per entry. */
    size_t ak[CHAR_BIT], n_ak = 0, tbl[J_BYTE_KINDS];
    tbl[0] = top;
    size_t n_tbl = 1;
    for (size_t k = 0; k < CHAR_BIT; k++) {
        if (!(mask_bit & ((size_t)1 << k))) continue;
        ak[n_ak++] = k;
        for (size_t s = 0; s < n_tbl; s++) tbl[n_tbl + s] = bp_scale_pmi(tbl[s], bm[k], bh[k], b_mp[k], b_mo[k]);
        n_tbl <<= 1;
    }
    size_t tbl_nh[J_FOUR][J_BYTE_KINDS];
    if (need_nh) {
        memcpy(tbl_nh[0], tbl, n_tbl * sizeof *tbl);
        for (size_t s = 0; s < n_tbl; s++) {
            size_t v1 = nact[0] ? bp_scale_pmi(tbl[s], b->bp_nib_rule[0].miss, b->bp_nib_rule[0].hit, 0, 0) : tbl[s];
            size_t v2 = nact[1] ? bp_scale_pmi(tbl[s], b->bp_nib_rule[1].miss, b->bp_nib_rule[1].hit, 0, 0) : tbl[s];
            size_t v3 = (nact[0] && nact[1]) ? bp_scale_pmi(v1, b->bp_nib_rule[1].miss, b->bp_nib_rule[1].hit, 0, 0) : (nact[0] ? v1 : v2);
            tbl_nh[1][s] = v1, tbl_nh[J_TWO][s] = v2, tbl_nh[1 + J_TWO][s] = v3;
        }
    }
    size_t lo_t = top, hi_t = 0;
    for (size_t x = 0; x < n_sym; x++) {
        size_t v = top;
        if (x < lim) {
            size_t d = x ^ val_bit, idx = 0;
            for (size_t q = 0; q < n_ak; q++) idx |= ((d >> ak[q]) & 1) << q;
            if (!need_nh) v = tbl[idx];
            else {
                size_t nb = (nact[0] && (x & nm[0]) != nv[0]) | (nact[1] && (x & nm[1]) != nv[1] ? J_TWO : 0);
                v = tbl_nh[nb][idx];
            }
        }
        tilt[x] = v; if (v < lo_t) lo_t = v; if (v > hi_t) hi_t = v;
    }
    return lo_t < hi_t;
}
/* ---- prediction (BoundaryDuality-faithful across hear/ask/say) ------------------------------ */

static bool compute_slot_prediction(const CoupledJoint *j, const JointSchema *sc, size_t slot_idx,
                                    const size_t *buf, const JointSpan *sp, size_t n_have,
                                    size_t *out_buf, size_t out_cap, size_t *out_len) {
    const JointBody *b = j->body;
    const JointSlot *sl = &sc->slot[slot_idx];
    if (sl->is_const) {
        if (sl->pfx_len > out_cap) return false;
        if (sl->pfx_len) memcpy(out_buf, sl->pfx, sl->pfx_len * sizeof *out_buf);
        *out_len = sl->pfx_len;
        return true;
    }
    /* Check positional permutation laws. */
    for (size_t p = 0; p < sc->n_perm; p++) {
        const PermLaw *pl = &sc->perm[p];
        if (pl->out_s != slot_idx || pl->in_s >= n_have) continue;
        size_t L = pl->width;
        if (sp[pl->in_s].len != L || L > out_cap || sl->pfx_len > out_cap - L) continue;
        const size_t *inp = buf + sp[pl->in_s].off;
        size_t *dst = out_buf + sl->pfx_len;
        if (pl->kind == PERM_SINGLE || pl->kind == PERM_SPLIT_FIRST || pl->kind == PERM_SPLIT_SECOND) {
            if (pl->sel1_s >= n_have) continue;
            const MoveMap *mv = pl->kind == PERM_SINGLE
                ? find_move(b, buf + sp[pl->sel1_s].off, sp[pl->sel1_s].len, L)
                : sp[pl->sel1_s].len == J_TWO
                ? find_move(b, buf + sp[pl->sel1_s].off + (pl->kind == PERM_SPLIT_SECOND ? 1 : 0), 1, L) : NULL;
            if (!mv) continue;
            if (sl->pfx_len) memcpy(out_buf, sl->pfx, sl->pfx_len * sizeof *out_buf);
            for (size_t i = 0; i < L; i++) dst[i] = inp[mv->pi[i]];
            *out_len = sl->pfx_len + L;
            return true;
        }
        const MoveMap *m1 = NULL, *m2 = NULL;
        if (pl->split_sel) {
            if (pl->sel1_s >= n_have || sp[pl->sel1_s].len != J_TWO) continue;
            const size_t *selp = buf + sp[pl->sel1_s].off;
            m1 = find_move(b, selp, 1, L), m2 = find_move(b, selp + 1, 1, L);
        } else {
            if (pl->sel1_s >= n_have || pl->sel2_s >= n_have) continue;
            m1 = find_move(b, buf + sp[pl->sel1_s].off, sp[pl->sel1_s].len, L);
            m2 = find_move(b, buf + sp[pl->sel2_s].off, sp[pl->sel2_s].len, L);
        }
        if (!m1 || !m2) continue;
        if (sl->pfx_len) memcpy(out_buf, sl->pfx, sl->pfx_len * sizeof *out_buf);
        for (size_t i = 0; i < L; i++) dst[i] = inp[pl->kind == PERM_COMP_LR ? m1->pi[m2->pi[i]] : m2->pi[m1->pi[i]]];
        *out_len = sl->pfx_len + L;
        return true;
    }
    /* Check ALU / bit-plane / linear / composed / trace laws. */
    for (size_t a = 0; a < sc->n_alu; a++) {
        const AluBinding *ab = &sc->alu[a];
        if (ab->out_s != slot_idx || ab->op_s >= n_have || ab->a_src_s >= n_have || ab->b_src_s >= n_have) continue;
        if (sl->pfx_len >= out_cap || !sp[ab->a_src_s].len || !sp[ab->b_src_s].len) continue;
        const AlphaChart *ac = &b->alpha[ab->alpha_id];
        size_t sa = buf[sp[ab->a_src_s].off], sb = buf[sp[ab->b_src_s].off];
        if (sa >= j->kinds || sb >= j->kinds) continue;
        size_t va = ac->sym_to_val[sa], vb = ac->sym_to_val[sb];
        if (va == NONE || vb == NONE) continue;
        const size_t *opn = buf + sp[ab->op_s].off;
        size_t opl = sp[ab->op_s].len, vc = NONE;
        if (ab->has_fixed_op) vc = eval_any_op(b, ab->fixed_op, va, vb);
        else if (ab->is_composed) {
            for (size_t d = 1; d + 1 < opl && vc == NONE; d++) {
                size_t o1 = find_op_by_name(b, opn, d), o2 = find_op_by_name(b, opn + d + 1, opl - d - 1);
                if (o1 != NONE && o2 != NONE) vc = eval_comp_op(b, ab->fixed_comp, o1, o2, va, vb);
            }
            if (vc == NONE) vc = eval_any_op(b, find_op_by_name(b, opn, opl), va, vb);
        } else vc = eval_any_op(b, find_op_by_name(b, opn, opl), va, vb);
        if (vc == NONE || vc >= ac->alpha_len) continue;
        if (sl->pfx_len) memcpy(out_buf, sl->pfx, sl->pfx_len * sizeof *out_buf);
        out_buf[sl->pfx_len] = ac->inv[vc];
        *out_len = sl->pfx_len + 1;
        return true;
    }
    return false;
}

static size_t predict_next_sym(const CoupledJoint *j, size_t place_id) {
    const JointBody *b = j->body;
    if (!j->settled || b->rec_sep == NONE || b->tok_sep == NONE || !b->n_schema || place_id >= b->n_place) return NONE;
    if (!b->n_law_schemas && !b->n_tmpl) return NONE;
    const JointPlace *pl = &b->place[place_id];
    const size_t *buf = pl_cbuf(pl);
    size_t len = pl->len, i0 = 0, p0 = 0, q0 = 0;
    bool multi = b->tmpl_has_multi && b->n_tmpl;
    if (!len && (!multi || (!pl->prev_len && !pl->prev2_len))) return NONE;
    while (i0 < len && buf[i0] == b->tok_sep) i0++;
    if (multi) {
        while (p0 < pl->prev_len && pl->prev_buf[p0] == b->tok_sep) p0++;
        while (q0 < pl->prev2_len && pl->prev2_buf[q0] == b->tok_sep) q0++;
    } else {
        p0 = pl->prev_len, q0 = pl->prev2_len;
    }
    if (i0 == len && (!multi || (p0 == pl->prev_len && q0 == pl->prev2_len))) return NONE;
    bool ok1 = i0 < len && buf[i0] < j->kinds && b->law_first_sym && b->law_first_sym[buf[i0]];
    bool ok2 = multi && p0 < pl->prev_len && pl->prev_buf[p0] < j->kinds && b->law_first_sym && b->law_first_sym[pl->prev_buf[p0]];
    bool ok3 = multi && q0 < pl->prev2_len && pl->prev2_buf[q0] < j->kinds && b->law_first_sym && b->law_first_sym[pl->prev2_buf[q0]];
    if (!b->law_any_free_first && !ok1 && !ok2 && !ok3) return NONE;
    size_t pred = NONE;
    if (i0 < len && (b->law_any_free_first || ok1)) {
        if (b->n_law_schemas && (b->schema_any_free_first || (buf[i0] < j->kinds && b->schema_first_sym && b->schema_first_sym[buf[i0]]))) {
            bool trailing_sep = buf[len - 1] == b->tok_sep;
            JointSpan sp[J_PLACE_BUF_CAP], ps[J_PLACE_BUF_CAP];
            size_t nt = split_tokens_into(buf, len, b->tok_sep, sp, J_PLACE_BUF_CAP);
            if (nt != NONE && nt) {
                size_t n_complete = trailing_sep ? nt : nt - 1;
                if (n_complete >= b->law_min_pred_slot) {
                const size_t *part = trailing_sep ? NULL : buf + sp[n_complete].off;
                size_t part_len = trailing_sep ? 0 : sp[n_complete].len, out_buf[J_PLACE_BUF_CAP];
                for (size_t li = 0; li < b->n_law_idx && pred == NONE; li++) {
                    const JointSchema *sc = &b->schema[b->law_idx[li]];
                    if (!sc->has_law || sc->first_pred_slot == NONE || n_complete < sc->first_pred_slot ||
                        n_complete > sc->n_toks || sc->n_toks > J_PLACE_BUF_CAP) continue;
                    bool match = true;
                    for (size_t t = 0; t < n_complete && match; t++) {
                        const JointSlot *sl = &sc->slot[t]; const size_t *w = buf + sp[t].off; size_t wl = sp[t].len;
                        if (sl->is_const) match = span_eq(w, wl, sl->pfx, sl->pfx_len), ps[t] = sp[t];
                        else if (sl->is_keyval) match = has_prefix(w, wl, sl->pfx, sl->pfx_len),
                            ps[t] = (JointSpan){sp[t].off + sl->pfx_len, wl >= sl->pfx_len ? wl - sl->pfx_len : 0};
                        else ps[t] = sp[t];
                    }
                    if (!match) continue;
                    if (n_complete == sc->n_toks) { pred = trailing_sep ? NONE : b->rec_sep; continue; }
                    size_t full_len = 0;
                    if (!compute_slot_prediction(j, sc, n_complete, buf, ps, n_complete, out_buf, J_PLACE_BUF_CAP, &full_len)) continue;
                    if (trailing_sep) { if (full_len) pred = out_buf[0]; }
                    else if (part_len < full_len && has_prefix(out_buf, full_len, part, part_len)) pred = out_buf[part_len];
                    else if (part_len == full_len && has_prefix(out_buf, full_len, part, part_len))
                        pred = n_complete + 1 < sc->n_toks ? b->tok_sep : b->rec_sep;
                }
                }
            }
        }
        if (pred == NONE && b->n_tmpl) pred = predict_template_sym(j, buf, len);
    }
    if (pred == NONE && b->tmpl_has_multi && pl->prev_len && pl->prev_len + 1 + len <= J_PLACE_BUF_CAP &&
        (b->tmpl_any_free_first || ok2) && tmpl_first_possible_cached(j, &e33_ptc, place_id, pl->prev_buf, pl->prev_len)) {
        size_t pair[J_PLACE_BUF_CAP], plen = pl->prev_len + 1 + len;
        memcpy(pair, pl->prev_buf, pl->prev_len * sizeof *pair), pair[pl->prev_len] = b->rec_sep;
        if (len) memcpy(pair + pl->prev_len + 1, buf, len * sizeof *pair);
        pred = predict_template_sym(j, pair, plen);
    }
    if (pred == NONE && b->n_tmpl && b->tmpl_has_multi && pl->prev2_len && pl->prev_len &&
        (!len || buf[0] == b->tok_sep) && pl->prev2_len + pl->prev_len + J_TWO + len <= J_PLACE_BUF_CAP &&
        (b->tmpl_any_free_first || ok3) && tmpl_first_possible_cached(j, &e33_ptc2, place_id, pl->prev2_buf, pl->prev2_len)) {
        size_t tri[J_PLACE_BUF_CAP], tlen = pl->prev2_len + 1;
        memcpy(tri, pl->prev2_buf, pl->prev2_len * sizeof *tri), tri[pl->prev2_len] = b->rec_sep;
        memcpy(tri + tlen, pl->prev_buf, pl->prev_len * sizeof *tri), tlen += pl->prev_len, tri[tlen++] = b->rec_sep;
        if (len) memcpy(tri + tlen, buf, len * sizeof *tri), tlen += len;
        pred = predict_template_sym(j, tri, tlen);
    }
    return pred;
}

/* ---- public API & Knower callbacks ---------------------------------------------------------- */

static void reparse_unlawed_schemas(CoupledJoint *j, size_t new_bind_sym) {
    JointBody *b = j->body;
    size_t n_save = 0, save_cap = 0;
    size_t **save_buf = NULL, *save_len = NULL;
    size_t keep = 0;
    for (size_t s = 0; s < b->n_schema; s++) {
        JointSchema *sc = &b->schema[s];
        if (sc->has_law || sc->has_tmpl) {
            if (keep != s) { b->schema[keep] = *sc; *sc = (JointSchema){0}; }
            if (keep < J_SCHEMA_CAP) b->sc_nt[keep] = b->schema[keep].n_toks;
            keep++;
            continue;
        }
        for (size_t r = 0; r < sc->n_rec; r++) {
            const JointRec *rc = &sc->rec[r];
            if (!rc->bytes || !rc->bytes_len) continue;
            if (n_save >= save_cap) {
                size_t nc = save_cap ? (save_cap << 1) : J_SIXTEEN;
                save_buf = resized(save_buf, nc, sizeof *save_buf);
                save_len = resized(save_len, nc, sizeof *save_len);
                save_cap = nc;
            }
            save_buf[n_save] = dup_words(rc->bytes, rc->bytes_len);
            save_len[n_save] = rc->bytes_len;
            n_save++;
        }
        schema_free(sc);
    }
    for (size_t s = keep; s < b->n_schema && s < J_SCHEMA_CAP; s++) b->sc_nt[s] = 0;
    b->n_schema = keep;
    b->bind_sym = new_bind_sym;
    rebuild_law_first_sym(j);
    for (size_t i = 0; i < n_save; i++) {
        if (rec_has_structure_cue(save_buf[i], save_len[i]))
            ingest_record(j, save_buf[i], save_len[i]);
        free(save_buf[i]);
    }
    free(save_buf), free(save_len);
    if (n_save) b->dirty = true;
}

static void ingest_with_prev(CoupledJoint *j, JointPlace *pl, const size_t *buf, size_t len) {
    JointBody *b = j->body;
    ingest_record(j, buf, len);
    if (pl->prev_len && pl->prev_len + 1 + len <= J_PLACE_BUF_CAP) {
        size_t pair[J_PLACE_BUF_CAP], plen = pl->prev_len + 1 + len;
        memcpy(pair, pl->prev_buf, pl->prev_len * sizeof *pair), pair[pl->prev_len] = b->rec_sep;
        memcpy(pair + pl->prev_len + 1, buf, len * sizeof *pair);
        ingest_record(j, pair, plen);
    }
    if (pl->prev2_len && pl->prev_len && buf[0] == b->tok_sep && pl->prev2_len + pl->prev_len + J_TWO + len <= J_PLACE_BUF_CAP) {
        size_t tri[J_PLACE_BUF_CAP], tlen = pl->prev2_len + 1;
        memcpy(tri, pl->prev2_buf, pl->prev2_len * sizeof *tri), tri[pl->prev2_len] = b->rec_sep;
        memcpy(tri + tlen, pl->prev_buf, pl->prev_len * sizeof *tri), tlen += pl->prev_len, tri[tlen++] = b->rec_sep;
        memcpy(tri + tlen, buf, len * sizeof *tri), tlen += len;
        ingest_record(j, tri, tlen);
    }
    if (pl->prev_len && pl->prev_len <= J_PLACE_BUF_CAP) {
        pl->prev2_buf = room_for(pl->prev2_buf, &pl->prev2_cap, pl->prev_len, sizeof *pl->prev2_buf);
        memcpy(pl->prev2_buf, pl->prev_buf, pl->prev_len * sizeof *pl->prev2_buf), pl->prev2_len = pl->prev_len;
    } else pl->prev2_len = 0;
    if (len <= J_PLACE_BUF_CAP) {
        pl->prev_buf = room_for(pl->prev_buf, &pl->prev_cap, len, sizeof *pl->prev_buf);
        memcpy(pl->prev_buf, buf, len * sizeof *pl->prev_buf), pl->prev_len = len;
    } else pl->prev_len = 0;
}

static void clear_place_bufs(JointBody *b) {
    for (size_t p = 0; p < b->n_place; p++) b->place[p].len = b->place[p].prev_len = b->place[p].prev2_len = b->place[p].par_state = 0;
    free(b->raw_ring), b->raw_ring = NULL, b->raw_len = b->raw_cap = 0;
}

static void replay_all_places(CoupledJoint *j, bool force) {
    JointBody *b = j->body;
    if (b->rec_sep == NONE || b->tok_sep == NONE) return;
    size_t n_recs = discover_bind_from_places(j, b, j->kinds);
    size_t need_r = b->n_place > 1 ? (J_BYTE_KINDS >> 1) : J_MIN_SUPPORT;
    if (!force && n_recs < need_r) {
        /* Wait for enough complete un-truncated records before committing bind_sym and raw_done. */
        b->rec_sep = b->tok_sep = b->bind_sym = NONE;
        return;
    }
    b->raw_done = true;
    size_t pcap = b->n_place > 1 ? J_PLACE_BUF_CAP : J_RAW_CAP;
    for (size_t p = 0; p < b->n_place; p++) {
        JointPlace *pl = &b->place[p];
        if (!pl->len) continue;
        bool was_full = pl->len >= pcap;
        size_t st = 0, i = 0;
        if (p > 0) {
            while (i < pl->len && pl_cbuf(pl)[i] != b->rec_sep) i++;
            if (i >= pl->len) { pl->len = 0; continue; }
            st = ++i;
        }
        for (; i < pl->len; i++) {
            if (pl_cbuf(pl)[i] == b->rec_sep) {
                if (i > st && rec_has_structure_cue(pl_cbuf(pl) + st, i - st)) {
                    ingest_with_prev(j, pl, pl_cbuf(pl) + st, i - st);
                    if (b->dirty && !(j->frames & (J_RAW_CAP - 1))) joint_weigh(j);
                } else pl->prev_len = pl->prev2_len = 0;
                st = i + 1;
            }
        }
        size_t rem = (!was_full && pl->len > st) ? pl->len - st : 0;
        if (rem && st) memmove(pl_buf(pl), pl_cbuf(pl) + st, rem * sizeof(size_t));
        pl->len = rem;
    }
    free(b->raw_ring), b->raw_ring = NULL, b->raw_len = b->raw_cap = 0;
}

void joint_weigh(CoupledJoint *j) {
    if (!j || !j->body || !j->enabled) return;
    JointBody *b = j->body;
    if (!b->raw_done && !b->binary_skip) {
        discover_delims(j);
        if (b->binary_skip) clear_place_bufs(b);
        else if (b->rec_sep != NONE && b->tok_sep != NONE) replay_all_places(j, true);
    }
    if (b->bp_dirty) bp_weigh(j);
    if (!b->dirty) return;
    b->dirty = false;
    body_clear_laws(b);

    /* Phase 1: discover atomic 1-byte positional permutations & single-op ALU/group laws (single-line schemas only). */
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) discover_moves_single(b, &b->schema[s], false);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) discover_alu_single(j, &b->schema[s]);

    /* Phase 2: compose 2-move direct/trace permutations & 2-op direct/trace ALU laws, then multi-byte moves. */
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) discover_moves_composed(b, &b->schema[s]);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) discover_moves_single(b, &b->schema[s], true);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) discover_alu_direct_composed(b, &b->schema[s]);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) discover_alu_trace(b, &b->schema[s]);
    discover_templates(j);

    /* Compute earliest predicted slot & update summary counters. */
    size_t lp = 0, la = 0, lac = 0;
    for (size_t s = 0; s < b->n_schema; s++) {
        JointSchema *sc = &b->schema[s];
        if (sc->n_rec >= (J_BYTE_KINDS << 1)) sc->weighed = true;
        if (!sc->has_law) continue;
        size_t first = NONE;
        for (size_t p = 0; p < sc->n_perm; p++) {
            lp++;
            if (sc->perm[p].out_s < first) first = sc->perm[p].out_s;
        }
        for (size_t a = 0; a < sc->n_alu; a++) {
            if (sc->alu[a].out_s < first) first = sc->alu[a].out_s;
        }
        sc->first_pred_slot = first;
    }
    for (size_t o = 0; o < b->n_ops; o++) {
        if (b->ops[o].kind == ALU_ACTION) lac++;
        else if (b->ops[o].kind != ALU_NONE) la++;
    }
    j->laws_perm = lp, j->laws_alu = la, j->laws_action = lac, j->laws_tmpl = b->n_tmpl;
    b->bind_settled = la > 0 || (b->bind_sym != NONE && b->bind_kv_recs[b->bind_sym] >= J_MIN_SUPPORT);
    j->settled = (lp + la + lac + b->n_tmpl + b->bp_n_rules) > 0;
    rebuild_law_first_sym(j);
}

void joint_compact(CoupledJoint *j) {
    if (!j || !j->body) return;
    JointBody *b = j->body;
    size_t r_lim = J_BYTE_KINDS >> J_TWO;
    for (size_t s = 0; s < b->n_schema; s++) {
        JointSchema *sc = &b->schema[s];
        if (sc->has_law || !sc->n_rec) continue;
        if (sc->has_tmpl) {
            if (sc->n_rec > r_lim) {
                size_t drop = sc->n_rec - r_lim;
                for (size_t r = 0; r < drop; r++) rec_free(&sc->rec[r]);
                memmove(sc->rec, sc->rec + drop, r_lim * sizeof *sc->rec);
                sc->n_rec = r_lim;
            }
            continue;
        }
        for (size_t r = 0; r < sc->n_rec; r++) rec_free(&sc->rec[r]);
        free(sc->rec), free(sc->rec_ord);
        sc->rec = NULL, sc->rec_ord = NULL, sc->n_rec = sc->rec_cap = sc->rec_ord_cap = 0;
    }
    if (b->n_place > b->cur_place + 1) {
        for (size_t p = b->cur_place + 1; p < b->n_place; p++) {
            free(b->place[p].buf), free(b->place[p].prev_buf), free(b->place[p].prev2_buf);
            b->place[p] = (JointPlace){0};
        }
        b->n_place = b->cur_place + 1;
    }
}

static void joint_enter_cb(void *self, size_t place) {
    CoupledJoint *j = self; if (!j || !j->body) return;
    j->body->cur_place = place; (void)place_at(j->body, place);
}

static void buffer_sym(CoupledJoint *j, size_t sym, bool learn) {
    if (!learn && j->h && j->h->turn_read && *j->h->turn_read) return;
    JointBody *b = j->body; size_t K = j->kinds;
    JointPlace *pl = place_at(b, b->cur_place);
    bool lane_bin = lane_is_binary_now(b, b->cur_place);
    if (!b->ext_lane_binary || lane_bin) bp_observe(j, pl, sym, learn);
    if (lane_bin) __atomic_store_n(&b->any_lane_binary, true, __ATOMIC_RELAXED);
    if (learn && sym < K) {
        if (!b->ext_lane_binary || lane_bin) {
            bool bp_due = (b->bp_seen < J_RAW_CAP && !(b->bp_seen & (J_BP_CHECK - 1))) ||
                          !(b->bp_seen & (b->bp_seen - 1)) || !(b->bp_seen & (J_RAW_CAP - 1));
            if (b->bp_dirty && b->bp_seen >= J_BP_MIN_TOT && bp_due) bp_weigh(j);
        }
        if (b->pending_pred != NONE) {
            j->tries++; if (b->pending_pred == sym) j->hits++; b->pending_pred = NONE;
        }
        if (b->ext_lane_binary && lane_bin) {
            pl->last_sym = sym, pl->has_last = true;
            return;
        }
        if (!b->sym_cnt[sym]++) b->n_seen++;
        if (pl->has_last && pl->last_sym < K) b->pair[pl->last_sym * K + sym]++;
        j->heard++;
        bool binder_ready = jb_any(j) || jb_was_any(j);
        if (!b->ext_lane_binary) {
            if (b->binary_skip && binder_ready) b->binary_skip = false;
            else if (!b->binary_skip && !binder_ready && !b->n_tmpl && !b->n_law_schemas && b->n_seen > (J_BYTE_KINDS >> 1)) {
                b->binary_skip = true, b->rec_sep = b->tok_sep = b->bind_sym = NONE, b->raw_done = false, b->dirty = false, b->bind_settled = false;
                body_clear_schemas(b), clear_place_bufs(b);
                j->laws_perm = j->laws_alu = j->laws_action = 0, j->settled = b->bp_n_rules > 0;
            }
        }
        if (!b->raw_done && b->rec_sep == NONE && !b->binary_skip) {
            size_t pcap = b->n_place > 1 ? J_PLACE_BUF_CAP : J_RAW_CAP;
            if (pl->len < pcap) pl_buf_push(pl, sym);
            size_t min_h = b->n_place > 1 ? (J_RAW_CAP << 1) : (J_BYTE_KINDS << 1);
            if (!(j->heard & (j->heard - 1)) && j->heard >= min_h) {
                discover_delims(j);
                if (b->binary_skip) clear_place_bufs(b);
                else if (b->rec_sep != NONE && b->tok_sep != NONE) {
                    replay_all_places(j, false); if (b->raw_done && b->dirty) joint_weigh(j);
                }
            }
            pl->last_sym = sym, pl->has_last = true; return;
        }
    }
    pl->last_sym = sym, pl->has_last = true;
    if (lane_bin || b->rec_sep == NONE) return;
    if (sym == b->rec_sep) {
        if (learn && pl->len) {
            if (rec_has_structure_cue(pl_cbuf(pl), pl->len)) {
                if (!b->bind_settled) {
                    JointSpan *bsp = NULL; size_t bcap = 0;
                    observe_bind_record(b, K, pl_cbuf(pl), pl->len, &bsp, &bcap); free(bsp);
                    if (b->bind_sym == NONE || !(j->frames & (J_BYTE_KINDS - 1))) {
                        size_t nb = select_bind_sym(j, b, K);
                        if (nb != NONE && nb != b->bind_sym) reparse_unlawed_schemas(j, nb);
                    }
                }
                ingest_with_prev(j, pl, pl_cbuf(pl), pl->len);
                if (b->dirty && (!(j->frames & (j->frames - 1)) || !(j->frames & (J_RAW_CAP - 1)) ||
                                 (j->frames <= (J_FOUR << J_TWO) && !(j->frames & J_TWO)))) joint_weigh(j);
            } else {
                pl->prev_len = pl->prev2_len = 0;
            }
        } else if (pl->len && pl->len <= J_PLACE_BUF_CAP) {
            if (pl->prev_len && pl->prev_len <= J_PLACE_BUF_CAP) {
                pl->prev2_buf = room_for(pl->prev2_buf, &pl->prev2_cap, pl->prev_len, sizeof *pl->prev2_buf);
                memcpy(pl->prev2_buf, pl->prev_buf, pl->prev_len * sizeof *pl->prev2_buf), pl->prev2_len = pl->prev_len;
            } else pl->prev2_len = 0;
            pl->prev_buf = room_for(pl->prev_buf, &pl->prev_cap, pl->len, sizeof *pl->prev_buf);
            memcpy(pl->prev_buf, pl_cbuf(pl), pl->len * sizeof *pl->prev_buf); pl->prev_len = pl->len;
        } else pl->prev_len = pl->prev2_len = 0;
        pl->len = 0; return;
    }
    if (pl->len < J_PLACE_BUF_CAP) pl_buf_push(pl, sym);
    else pl->len = 0;
}

static void joint_hear_cb(void *self, size_t sym) {
    CoupledJoint *j = self;
    if (j && j->enabled && j->body) buffer_sym(j, sym, !(j->h && j->h->asking));
}
static void joint_follow_cb(void *self, size_t sym) { CoupledJoint *j = self; if (j && j->enabled && j->body) buffer_sym(j, sym, false); }
static void joint_heed_cb(void *self, size_t sym) { CoupledJoint *j = self; if (j && j->enabled && j->body) buffer_sym(j, sym, false); }
static void joint_rest_cb(void *self) { joint_reset(self); }

static bool joint_holds_cb(void *self) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body || !j->settled) return false;
    if (j->h && j->h->turn_read && *j->h->turn_read) return false;
    return predict_next_sym(j, j->body->cur_place) != NONE;
}

static bool joint_says_cb(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body || !j->settled) return false;
    if (j->h && j->h->turn_read && *j->h->turn_read) return false;
    size_t pred = predict_next_sym(j, j->body->cur_place);
    if (pred != NONE && pred < n_sym) {
        size_t peak = (size_t)1 << HOLD_FRACTION << HOLD_FRACTION;
        for (size_t x = 0; x < n_sym; x++) tilt[x] = x == pred ? peak : 0;
        *state = 0;
        if (!j->h || (!j->h->asking && !j->h->rollout_probe)) j->body->pending_pred = pred;
        return true;
    }
    if (bp_predict_tilt(j, j->body->cur_place, tilt, n_sym)) { *state = 0; return true; }
    return false;
}

static bool joint_says_at_cb(void *self, size_t place, size_t *tilt, size_t n_sym, size_t *state) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body || !j->settled) return false;
    if (!tilt && !n_sym) return j->body->n_law_schemas > 0 || j->body->n_tmpl > 0 || j->body->bp_n_rules > 0;
    if (j->h && j->h->asking && j->h->turn_read && *j->h->turn_read) return false;
    size_t pred = predict_next_sym(j, place);
    if (pred != NONE && pred < n_sym) {
        size_t peak = (size_t)1 << HOLD_FRACTION << HOLD_FRACTION;
        for (size_t x = 0; x < n_sym; x++) tilt[x] = x == pred ? peak : 0;
        *state = 0; return true;
    }
    if (bp_predict_tilt(j, place, tilt, n_sym)) { *state = 0; return true; }
    return false;
}

void joint_init(CoupledJoint *j, Holarchy *h, size_t kinds) {
    size_t K = kinds ? kinds : 1;
    *j = (CoupledJoint){.h = h, .kinds = kinds, .enabled = true};
    JointBody *b = nought(1, sizeof *b);
    b->rec_sep = b->tok_sep = b->bind_sym = b->pending_pred = NONE;
    b->sym_cnt = nought(K, sizeof *b->sym_cnt), b->pair = nought(hold_product(K, K, "joint pair"), sizeof *b->pair);
    b->bind_in = nought(K, sizeof *b->bind_in), b->bind_edge = nought(K, sizeof *b->bind_edge);
    b->bind_standalone = nought(K, sizeof *b->bind_standalone), b->bind_kv_recs = nought(K, sizeof *b->bind_kv_recs);
    b->bind_rec_hits = nought(K, sizeof *b->bind_rec_hits), b->guard_law.kind = PRIOR_SINGLE;
    b->law_first_cap = K, b->law_first_sym = nought(K, sizeof *b->law_first_sym);
    b->schema_first_cap = K, b->schema_first_sym = nought(K, sizeof *b->schema_first_sym);
    for (size_t d = 0; d < J_BYTE_KINDS; d++) {
        size_t w = 0;
        for (size_t k = 0; k < CHAR_BIT; k++)
            if ((d >> k) & 1) w |= (size_t)1 << (k * CHAR_BIT);
        b->bp_bit_tbl[d] = w;
    }
    j->body = b;
}

void joint_free(CoupledJoint *j) {
    if (!j) return;
    JointBody *b = j->body;
    if (b) {
        body_clear_schemas(b), bp_free_blocks(b);
        for (size_t p = 0; p < b->n_place; p++) free(b->place[p].buf), free(b->place[p].prev_buf), free(b->place[p].prev2_buf);
        free(b->place), free(b->sym_cnt), free(b->pair), free(b->bind_in), free(b->bind_edge);
        free(b->bind_standalone), free(b->bind_kv_recs), free(b->bind_rec_hits);
        free(b->raw_ring), free(b->law_first_sym), free(b->schema_first_sym), free(b->tmpl_is_multi), free(b->tmpl_sep);
        free(b->tmpl_idx_pool), free(b->tmpl_free_idx), free(b->tmpl_req_mask), free(b->tmpl_op_mask), free(b->tmpl_has_op_wild);
        free(b->tmpl_min_bytes), free(b->tmpl_min_seps);
        for (size_t i = 0; i < b->tmpl_op_trie_n; i++) runs_free(&b->tmpl_op_trie[i]);
        free(b->tmpl_op_trie), free(b->tmpl_op_span), free(b->tmpl_op_hits);
        free(b->tmpl_op_pos), free(b->tmpl_wild_op), free(b->tmpl_multi_late_pool), free(b->tmpl_multi_late_free);
        if (b->par_slots) for (size_t s = 0; s < SPAN_PLACES; s++) free(b->par_slots[s].rec_pos);
        free(b->tmpl_op_first_mask), free(b->tmpl_op_len_mask), free(b->par_slots), free(b->par_rec_pos);
        prerequisites_free(&b->guard_law), recent_free(&b->guard_recent), free(b);
    }
    *j = (CoupledJoint){0};
}
void joint_reset(CoupledJoint *j) {
    if (!j || !j->body) return;
    JointBody *b = j->body; b->pending_pred = NONE;
    if (b->cur_place < b->n_place) {
        JointPlace *pl = &b->place[b->cur_place];
        pl->len = pl->prev_len = pl->prev2_len = pl->bp_len = pl->par_state = 0, pl->has_last = false;
    }
}
static size_t par_slot_take(JointBody *b) {
    if (!b->par_slots) return NONE;
    for (;;) {
        span busy = atomic_load_explicit(&b->par_busy, memory_order_relaxed);
        span avail = ~busy;
        if (!avail) return NONE;
        span bit = avail & (~avail + 1);
        if (!(atomic_fetch_or_explicit(&b->par_busy, bit, memory_order_acquire) & bit)) {
            size_t idx = 0;
            for (span x = bit >> 1; x; x >>= 1) idx++;
            return idx;
        }
    }
}
static void par_slot_release(JointBody *b, size_t idx) {
    atomic_fetch_and_explicit(&b->par_busy, ~((span)1 << idx), memory_order_release);
}
static void par_merge_slots(CoupledJoint *j) {
    JointBody *b = j->body;
    b->par_rec_n = 0, b->par_done_total = 0;
    if (!b->par_slots) return;
    span mask = atomic_exchange_explicit(&b->par_used_mask, 0, memory_order_acq_rel);
    if (!mask) return;
    size_t bit_lanes = ((J_BP_HIST * (J_BP_HIST - 1)) >> 1) + J_BP_HIST;
    size_t nib_lanes = ((J_BP_NIB * (J_BP_NIB - 1)) >> 1) * (J_BP_NIB_OPS + J_TWO);
    size_t m_all = J_BYTE_KINDS - 1;
    while (mask) {
        size_t s = (size_t)__builtin_ctzll(mask);
        mask &= mask - 1;
        JointParSlot *ps = &b->par_slots[s];
        if (!ps->used) continue;
        b->par_done_total += ps->done_cnt, ps->done_cnt = 0;
        j->heard += ps->heard_add, ps->heard_add = 0;
        if (ps->rec_n) {
            b->par_rec_pos = room_for(b->par_rec_pos, &b->par_rec_cap, b->par_rec_n + ps->rec_n, sizeof *b->par_rec_pos);
            memcpy(b->par_rec_pos + b->par_rec_n, ps->rec_pos, ps->rec_n * sizeof *b->par_rec_pos);
            b->par_rec_n += ps->rec_n, ps->rec_n = 0;
        }
        if (ps->bp_dirty) {
            if (ps->bp_pack_cnt) {
                for (size_t l = 0; l < bit_lanes; l++) {
                    size_t w = ps->bp_pack_ne[l];
                    for (size_t k = 0; k < CHAR_BIT; k++) b->bp_fast_ne[l][k] += (w >> (k * CHAR_BIT)) & m_all;
                    ps->bp_pack_ne[l] = 0;
                }
                for (size_t nh = 0; nh < J_TWO; nh++) {
                    size_t nl = 0;
                    for (size_t pr = 0; pr < J_NIB_PAIRS; pr++) {
                        size_t w = ps->bp_pack_nib[nh][pr];
                        for (size_t op = 0; op < J_NIB_OPS_TOT; op++, nl++)
                            b->bp_fast_nib[nh][nl] += (w >> (op * CHAR_BIT)) & m_all;
                        ps->bp_pack_nib[nh][pr] = 0;
                    }
                }
                ps->bp_pack_cnt = 0;
            }
            if (ps->bp_x_pack_cnt) {
                size_t xc = ps->bp_x_pack_cnt;
                for (size_t k = 0; k < CHAR_BIT; k++) {
                    size_t xl = 0;
                    for (size_t d = 0; d < J_FOUR; d++) {
                        size_t w = ps->bp_pack_x[k][d];
                        for (size_t jb = 0; jb < CHAR_BIT; jb++, xl++) {
                            size_t ne = (w >> (jb * CHAR_BIT)) & m_all;
                            b->bp_x_ne_acc[k][xl] += ne, b->bp_x_eq_acc[k][xl] += xc - ne;
                        }
                        ps->bp_pack_x[k][d] = 0;
                    }
                }
                ps->bp_x_pack_cnt = 0;
            }
            if (ps->bp_fast_cnt) {
                for (size_t l = 0; l < bit_lanes; l++) for (size_t k = 0; k < CHAR_BIT; k++) {
                    b->bp_fast_ne[l][k] += ps->bp_fast_ne[l][k];
                    ps->bp_fast_ne[l][k] = 0;
                }
                for (size_t nh = 0; nh < J_TWO; nh++) for (size_t nl = 0; nl < nib_lanes; nl++) {
                    b->bp_fast_nib[nh][nl] += ps->bp_fast_nib[nh][nl];
                    ps->bp_fast_nib[nh][nl] = 0;
                }
                b->bp_fast_cnt += ps->bp_fast_cnt;
                ps->bp_fast_cnt = 0;
            }
            for (size_t k = 0; k < CHAR_BIT; k++) {
                for (size_t l = 0; l < SPAN_PLACES; l++) {
                    b->bp_eq_acc[k][l] += ps->bp_eq_acc[k][l], ps->bp_eq_acc[k][l] = 0;
                    b->bp_ne_acc[k][l] += ps->bp_ne_acc[k][l], ps->bp_ne_acc[k][l] = 0;
                    b->bp_x_eq_acc[k][l] += ps->bp_x_eq_acc[k][l], ps->bp_x_eq_acc[k][l] = 0;
                    b->bp_x_ne_acc[k][l] += ps->bp_x_ne_acc[k][l], ps->bp_x_ne_acc[k][l] = 0;
                }
                b->bp_bit_one[k] += ps->bp_bit_one[k], ps->bp_bit_one[k] = 0;
            }
            for (size_t nh = 0; nh < J_TWO; nh++) for (size_t l = 0; l < SPAN_PLACES; l++) {
                b->bp_nib_hit_acc[nh][l] += ps->bp_nib_hit_acc[nh][l], ps->bp_nib_hit_acc[nh][l] = 0;
                b->bp_nib_miss_acc[nh][l] += ps->bp_nib_miss_acc[nh][l], ps->bp_nib_miss_acc[nh][l] = 0;
            }
            b->bp_seen += ps->bp_seen, ps->bp_seen = 0;
            b->bp_dirty = b->bp_acc_dirty = true;
            ps->bp_dirty = false;
        }
        ps->used = false;
    }
    atomic_store_explicit(&b->par_any_used, false, memory_order_relaxed);
}
static void joint_telling_cb(void *self, bool many) {
    CoupledJoint *j = self;
    if (!many || !j || !j->body || !j->enabled) return;
    if (!j->body->par_slots) j->body->par_slots = nought(SPAN_PLACES, sizeof *j->body->par_slots);
}
static void joint_hear_at_cb(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body || !j->body->raw_done) return;
    if (j->h && j->h->asking) return;
    JointBody *b = j->body;
    if (!b->par_slots || b->pending_pred != NONE) return;
    size_t K = j->kinds;
    bool snap_bin = b->binary_skip;
    size_t snap_rec = b->rec_sep, snap_bp_seen = b->bp_seen;
    if (!snap_bin && snap_rec == NONE) return;
    const bool *cskip = (j->h && j->h->chord_skip && j->h->chord_skip_n >= n) ? j->h->chord_skip : NULL;
    size_t si = par_slot_take(b);
    if (si == NONE) return;
    JointParSlot *ps = &b->par_slots[si];
    ps->used = true;
    ps->done_cnt += (to - from);
    atomic_store_explicit(&b->par_have_state, true, memory_order_relaxed);
    atomic_fetch_or_explicit(&b->par_used_mask, (span)1 << si, memory_order_release);
    atomic_store_explicit(&b->par_any_used, true, memory_order_release);
    size_t lcnt[J_BYTE_KINDS] = {0}, lpair_k[J_BYTE_KINDS], lpair_v[J_BYTE_KINDS] = {0};
    bool batch = K <= J_BYTE_KINDS, has_ext_bin = b->ext_lane_binary != NULL;
    bool skip_pair = b->bind_settled && b->rec_sep != NONE && b->tok_sep != NONE &&
                     j->heard >= ((size_t)1 << (CHAR_BIT + CHAR_BIT + J_TWO));
    bool want_x_global = snap_bin || (!has_ext_bin && b->n_seen > (J_BYTE_KINDS >> 1) && snap_bp_seen < J_RAW_CAP);
    size_t mask = J_BYTE_KINDS - 1, heard_add = 0;
    for (size_t i = from; i < to; i++) {
        size_t pl_id = place[i], sy = sym[i];
        JointPlace *pl = &b->place[pl_id];
        bool lane_bin = has_ext_bin ? (pl_id < b->ext_lane_binary_n && b->ext_lane_binary[pl_id]) : snap_bin;
        if (lane_bin) __atomic_store_n(&b->any_lane_binary, true, __ATOMIC_RELAXED);
        bool skip_bp = has_ext_bin ? !lane_bin : (cskip && cskip[i] && !snap_bin && snap_bp_seen >= J_RAW_CAP);
        if (!skip_bp) {
            bp_observe_into(b, pl, sy, true, lane_bin || want_x_global,
                            ps->bp_eq_acc, ps->bp_ne_acc, ps->bp_x_eq_acc, ps->bp_x_ne_acc,
                            ps->bp_nib_hit_acc, ps->bp_nib_miss_acc,
                            ps->bp_fast_ne, ps->bp_fast_nib, &ps->bp_fast_cnt,
                            ps->bp_pack_ne, &ps->bp_pack_cnt, ps->bp_pack_nib, ps->bp_pack_x, &ps->bp_x_pack_cnt,
                            ps->bp_bit_one, &ps->bp_seen, &ps->bp_dirty);
        }
        if (has_ext_bin && lane_bin) {
            pl->last_sym = sy, pl->has_last = true;
            pl->par_state = 1;
            continue;
        }
        if (sy < K) {
            if (batch) {
                lcnt[sy]++;
                if (!skip_pair && pl->has_last && pl->last_sym < K) {
                    size_t pk = pl->last_sym * K + sy, hs = (pk ^ (pk >> CHAR_BIT)) & mask;
                    if (lpair_v[hs] && lpair_k[hs] != pk) __atomic_fetch_add(&b->pair[lpair_k[hs]], lpair_v[hs], __ATOMIC_RELAXED), lpair_v[hs] = 0;
                    lpair_k[hs] = pk, lpair_v[hs]++;
                }
            } else {
                __atomic_fetch_add(&b->sym_cnt[sy], 1, __ATOMIC_RELAXED);
                if (!skip_pair && pl->has_last && pl->last_sym < K) __atomic_fetch_add(&b->pair[pl->last_sym * K + sy], 1, __ATOMIC_RELAXED);
            }
            heard_add++;
        }
        pl->last_sym = sy, pl->has_last = true;
        if (lane_bin) {
            pl->par_state = 1;
        } else if (sy == snap_rec) {
            if (pl->len && rec_has_structure_cue(pl_cbuf(pl), pl->len)) {
                ps->rec_pos = room_for(ps->rec_pos, &ps->rec_cap, ps->rec_n + 1, sizeof *ps->rec_pos);
                ps->rec_pos[ps->rec_n++] = i;
                pl->par_state = J_TWO;
            } else {
                pl->len = pl->prev_len = pl->prev2_len = 0;
                pl->par_state = 1;
            }
        } else {
            if (pl->len < J_PLACE_BUF_CAP) pl_buf_push(pl, sy);
            else pl->len = 0;
            pl->par_state = 1;
        }
    }
    if (batch) {
        for (size_t q = 0; q < K; q++) if (lcnt[q]) __atomic_fetch_add(&b->sym_cnt[q], lcnt[q], __ATOMIC_RELAXED);
        for (size_t q = 0; q < J_BYTE_KINDS; q++) if (lpair_v[q]) __atomic_fetch_add(&b->pair[lpair_k[q]], lpair_v[q], __ATOMIC_RELAXED);
    }
    if (heard_add) ps->heard_add += heard_add;
    par_slot_release(b, si);
    atomic_store_explicit(&b->par_ran, true, memory_order_release);
}
static void joint_finish_rec(CoupledJoint *j, JointPlace *pl, bool learn) {
    JointBody *b = j->body; size_t K = j->kinds;
    if (learn && pl->len) {
        if (rec_has_structure_cue(pl_cbuf(pl), pl->len)) {
            if (!b->bind_settled) {
                JointSpan *bsp = NULL; size_t bcap = 0;
                observe_bind_record(b, K, pl_cbuf(pl), pl->len, &bsp, &bcap); free(bsp);
                if (b->bind_sym == NONE || !(j->frames & (J_BYTE_KINDS - 1))) {
                    size_t nb = select_bind_sym(j, b, K);
                    if (nb != NONE && nb != b->bind_sym) reparse_unlawed_schemas(j, nb);
                }
            }
            ingest_with_prev(j, pl, pl_cbuf(pl), pl->len);
            size_t wmask = j->frames < (J_RAW_CAP << J_FOUR) ? (J_RAW_CAP - 1) : ((J_RAW_CAP << J_TWO) - 1);
            if (b->dirty && (!(j->frames & (j->frames - 1)) || !(j->frames & wmask) ||
                             (j->frames <= (J_FOUR << J_TWO) && !(j->frames & J_TWO)))) joint_weigh(j);
        } else {
            pl->prev_len = pl->prev2_len = 0;
        }
    } else if (pl->len && pl->len <= J_PLACE_BUF_CAP) {
        if (pl->prev_len && pl->prev_len <= J_PLACE_BUF_CAP) {
            pl->prev2_buf = room_for(pl->prev2_buf, &pl->prev2_cap, pl->prev_len, sizeof *pl->prev2_buf);
            memcpy(pl->prev2_buf, pl->prev_buf, pl->prev_len * sizeof *pl->prev2_buf), pl->prev2_len = pl->prev_len;
        } else pl->prev2_len = 0;
        pl->prev_buf = room_for(pl->prev_buf, &pl->prev_cap, pl->len, sizeof *pl->prev_buf);
        memcpy(pl->prev_buf, pl_cbuf(pl), pl->len * sizeof *pl->prev_buf); pl->prev_len = pl->len;
    } else pl->prev_len = pl->prev2_len = 0;
    pl->len = 0;
}
static void joint_post_par(CoupledJoint *j) {
    JointBody *b = j->body;
    par_merge_slots(j);
    if (!atomic_exchange_explicit(&b->par_ran, false, memory_order_acquire)) return;
    size_t ns = 0;
    for (size_t q = 0; q < j->kinds; q++) ns += b->sym_cnt[q] != 0;
    b->n_seen = ns;
    if (!b->ext_lane_binary) {
        bool binder_ready = jb_any(j) || jb_was_any(j);
        if (b->binary_skip && binder_ready) b->binary_skip = false;
        else if (!b->binary_skip && !binder_ready && !b->n_tmpl && !b->n_law_schemas && b->n_seen > (J_BYTE_KINDS >> 1)) {
            b->binary_skip = true, b->rec_sep = b->tok_sep = b->bind_sym = NONE, b->raw_done = false, b->dirty = false, b->bind_settled = false;
            body_clear_schemas(b), clear_place_bufs(b);
            j->laws_perm = j->laws_alu = j->laws_action = 0, j->settled = b->bp_n_rules > 0;
        }
    }
    if (b->bp_dirty && b->bp_seen >= J_BP_MIN_TOT) {
        bool do_bp = b->bp_seen < J_RAW_CAP
            ? (!b->bp_last_weigh || b->bp_seen >= b->bp_last_weigh + J_BP_CHECK)
            : (b->bp_seen >= (b->bp_last_weigh << 1));
        if (do_bp) {
            b->bp_last_weigh = b->bp_seen;
            bp_weigh(j);
        }
    }
}
static void joint_hear_rest_cb(void *self, size_t sym) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body) return;
    JointBody *b = j->body;
    if (atomic_load_explicit(&b->par_have_state, memory_order_acquire) && b->cur_place < b->n_place) {
        JointPlace *pl = &b->place[b->cur_place];
        size_t st = pl->par_state;
        pl->par_state = 0;
        if (st == 1) return;
        if (st == J_TWO) { joint_finish_rec(j, pl, !(j->h && j->h->asking)); return; }
    }
    buffer_sym(j, sym, !(j->h && j->h->asking));
}
static void joint_hear_rest_all_cb(void *self, size_t n, const size_t *place, const size_t *sym) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body) return;
    JointBody *b = j->body;
    bool learn = !(j->h && j->h->asking);
    joint_post_par(j);
    if (b->par_done_total == n) {
        if (!b->binary_skip && b->par_rec_n) {
            if (b->par_rec_n > 1) {
                for (size_t gap = b->par_rec_n >> 1; gap; gap >>= 1)
                    for (size_t i = gap; i < b->par_rec_n; i++) {
                        size_t key = b->par_rec_pos[i], k = i;
                        while (k >= gap && b->par_rec_pos[k - gap] > key)
                            b->par_rec_pos[k] = b->par_rec_pos[k - gap], k -= gap;
                        b->par_rec_pos[k] = key;
                    }
            }
            for (size_t r = 0; r < b->par_rec_n; r++) {
                size_t pl_id = place[b->par_rec_pos[r]];
                JointPlace *pl = &b->place[pl_id];
                pl->par_state = 0;
                b->cur_place = pl_id;
                joint_finish_rec(j, pl, learn);
            }
        }
        b->par_rec_n = 0, b->par_done_total = 0;
        atomic_store_explicit(&b->par_have_state, false, memory_order_release);
        if (n) b->cur_place = place[n - 1];
        return;
    }
    b->par_rec_n = 0, b->par_done_total = 0;
    if (b->binary_skip && learn) {
        for (size_t i = 0; i < n; i++) {
            size_t pl_id = place[i];
            if (pl_id < b->n_place) {
                size_t st = b->place[pl_id].par_state;
                b->place[pl_id].par_state = 0;
                if (st == 1) continue;
                if (st == J_TWO) continue;
            }
            b->cur_place = pl_id;
            buffer_sym(j, sym[i], learn);
        }
        atomic_store_explicit(&b->par_have_state, false, memory_order_release);
        if (n) b->cur_place = place[n - 1];
        return;
    }
    for (size_t i = 0; i < n; i++) {
        size_t pl_id = place[i];
        if (pl_id < b->n_place) {
            JointPlace *pl = &b->place[pl_id];
            size_t st = pl->par_state;
            pl->par_state = 0;
            if (st == 1) continue;
            if (st == J_TWO) { b->cur_place = pl_id; joint_finish_rec(j, pl, learn); continue; }
        }
        b->cur_place = pl_id;
        buffer_sym(j, sym[i], learn);
    }
    atomic_store_explicit(&b->par_have_state, false, memory_order_release);
    if (n) b->cur_place = place[n - 1];
}
void joint_set_lane_binary(CoupledJoint *j, const bool *lane_binary, size_t n_places) {
    if (!j || !j->body) return;
    j->body->ext_lane_binary = lane_binary;
    j->body->ext_lane_binary_n = lane_binary ? n_places : 0;
}
Knower joint_knower(CoupledJoint *j) {
    return (Knower){.self = j, .hear = joint_hear_cb, .follow = joint_follow_cb, .rest = joint_rest_cb,
                    .says = joint_says_cb, .beside = false, .hers = false, .heed = joint_heed_cb,
                    .enter = joint_enter_cb, .holds = joint_holds_cb, .telling = joint_telling_cb, .says_at = joint_says_at_cb,
                    .hear_at = joint_hear_at_cb, .hear_rest = joint_hear_rest_cb, .hear_rest_all = joint_hear_rest_all_cb};
}
static void io_words(Io *io, size_t **ptr, size_t *n) {
    io_size(io, n); if (!io->out) free(*ptr), *ptr = NULL; if (*n) io_fixed(io, ptr, *n, sizeof **ptr);
}
static void io_block(Io *io, Block *blk) {
    io_size(io, &blk->w);
    if (!io->out) free(blk->plane), blk->plane = NULL, blk->cap = blk->w;
    if (blk->w) io_fixed(io, &blk->plane, blk->w, sizeof *blk->plane);
}
static void joint_io_ext(Io *io, CoupledJoint *j) {
    JointBody *b = j->body;
    if (io->out) {
        bp_flush(b);
        bool any = b->bp_seen > 0 || j->heard > 0;
        for (size_t p = 0; p < b->n_place && !any; p++) any = b->place[p].prev_len > 0 || b->place[p].prev2_len > 0 || b->place[p].bp_len > 0;
        if (!any) return;
        io_word(io, "jext");
    } else {
        fpos_t pos; char peek[sizeof "jext"];
        if (fgetpos(io->file, &pos)) return;
        size_t got = fread(peek, 1, sizeof peek, io->file);
        if (got != sizeof peek || memcmp(peek, "jext", sizeof peek)) { clearerr(io->file), (void)fsetpos(io->file, &pos); return; }
    }
    for (size_t p = 0; p < b->n_place; p++) {
        io_words(io, &b->place[p].prev_buf, &b->place[p].prev_len);
        if (!io->out) b->place[p].prev_cap = b->place[p].prev_len;
        io_size(io, &b->place[p].bp_len);
        io_bytes(io, b->place[p].bp_ring, sizeof b->place[p].bp_ring);
    }
    io_size(io, &b->bp_seen), io_size(io, &b->bp_n_rules), io_bool(io, &b->bp_dirty);
    io_bytes(io, b->bp_bit_one, sizeof b->bp_bit_one);
    io_bytes(io, b->bp_rule, sizeof b->bp_rule), io_bytes(io, b->bp_nib_rule, sizeof b->bp_nib_rule);
    for (size_t k = 0; k < CHAR_BIT; k++) io_block(io, &b->bp_eq[k]), io_block(io, &b->bp_ne[k]);
    for (size_t nh = 0; nh < J_TWO; nh++) io_block(io, &b->bp_nib_hit[nh]), io_block(io, &b->bp_nib_miss[nh]);
    if (io->out) {
        bool any2 = j->heard > 0;
        for (size_t p = 0; p < b->n_place && !any2; p++) any2 = b->place[p].prev2_len > 0;
        for (size_t k = 0; k < CHAR_BIT && !any2; k++) any2 = b->bp_x_eq[k].w > 0 || b->bp_x_ne[k].w > 0 || b->bp_x_rule[k].active;
        if (!any2) return;
        io_word(io, "jex2");
    } else {
        fpos_t pos; char peek[sizeof "jex2"];
        if (fgetpos(io->file, &pos)) return;
        size_t got = fread(peek, 1, sizeof peek, io->file);
        if (got != sizeof peek || memcmp(peek, "jex2", sizeof peek)) { clearerr(io->file), (void)fsetpos(io->file, &pos); return; }
    }
    for (size_t p = 0; p < b->n_place; p++) {
        io_words(io, &b->place[p].prev2_buf, &b->place[p].prev2_len);
        if (!io->out) b->place[p].prev2_cap = b->place[p].prev2_len;
    }
    io_bytes(io, b->bp_x_rule, sizeof b->bp_x_rule);
    for (size_t k = 0; k < CHAR_BIT; k++) io_block(io, &b->bp_x_eq[k]), io_block(io, &b->bp_x_ne[k]);
    if (j->heard > 0) {
        size_t K = j->kinds ? j->kinds : 1;
        if (!io->out) free(b->bind_standalone), free(b->bind_kv_recs), b->bind_standalone = b->bind_kv_recs = NULL;
        io_fixed(io, &b->bind_standalone, K, sizeof *b->bind_standalone);
        io_fixed(io, &b->bind_kv_recs, K, sizeof *b->bind_kv_recs);
    }
    for (size_t s = 0; s < b->n_schema; s++) io_size(io, &b->schema[s].last_frame);
}

void joint_io(Io *io, CoupledJoint *j) {
    io_word(io, "joint");
    io_size(io, &j->kinds), io_size(io, &j->heard), io_size(io, &j->frames);
    io_size(io, &j->laws_perm), io_size(io, &j->laws_alu), io_size(io, &j->laws_action);
    io_size(io, &j->hits), io_size(io, &j->tries), io_bool(io, &j->enabled), io_bool(io, &j->settled);
    if (!j->body) return;
    JointBody *b = j->body;
    size_t K = j->kinds ? j->kinds : 1;
    io_size(io, &b->n_seen);
    io_size(io, &b->rec_sep), io_size(io, &b->tok_sep), io_size(io, &b->bind_sym);
    io_bool(io, &b->binary_skip), io_bool(io, &b->bind_settled), io_bool(io, &b->any_lane_binary), io_bool(io, &b->dirty), io_bool(io, &b->raw_done);
    io_size(io, &b->cur_place), io_size(io, &b->pending_pred);
    bool has_stats = j->heard > 0;
    io_bool(io, &has_stats);
    if (has_stats) {
        if (!io->out) {
            free(b->sym_cnt), free(b->pair), free(b->bind_in), free(b->bind_edge);
            free(b->bind_standalone), free(b->bind_kv_recs), free(b->bind_rec_hits);
            b->sym_cnt = b->pair = b->bind_in = b->bind_edge = NULL;
            b->bind_standalone = nought(K, sizeof *b->bind_standalone);
            b->bind_kv_recs = nought(K, sizeof *b->bind_kv_recs);
            b->bind_rec_hits = nought(K, sizeof *b->bind_rec_hits);
        }
        io_fixed(io, &b->sym_cnt, K, sizeof *b->sym_cnt);
        io_sparse_sizes(io, &b->pair, hold_product(K, K, "joint pair"));
        io_fixed(io, &b->bind_in, K, sizeof *b->bind_in);
        io_fixed(io, &b->bind_edge, K, sizeof *b->bind_edge);
    }
    io_words(io, &b->raw_ring, &b->raw_len);
    if (!io->out) b->raw_cap = b->raw_len;

    size_t np = b->n_place;
    io_size(io, &np);
    if (!io->out) {
        for (size_t p = 0; p < b->n_place; p++) free(b->place[p].buf), free(b->place[p].prev_buf), free(b->place[p].prev2_buf);
        free(b->place), b->place = NULL, b->n_place = b->place_cap = 0;
        if (np) b->place = nought(np, sizeof *b->place), b->n_place = b->place_cap = np;
    }
    for (size_t p = 0; p < b->n_place; p++) {
        if (io->out) {
            size_t len = b->place[p].len;
            io_size(io, &len);
            if (len) io_bytes(io, (void *)pl_cbuf(&b->place[p]), len * sizeof(size_t));
        } else {
            size_t len = 0;
            io_size(io, &len);
            b->place[p].len = len;
            if (len <= J_INLINE_CAP) {
                if (len) io_bytes(io, b->place[p].ibuf, len * sizeof(size_t));
                b->place[p].buf = NULL, b->place[p].cap = 0;
            } else {
                b->place[p].buf = nought(len, sizeof(size_t)), b->place[p].cap = len;
                io_bytes(io, b->place[p].buf, len * sizeof(size_t));
            }
        }
        io_size(io, &b->place[p].last_sym), io_bool(io, &b->place[p].has_last);
    }

    size_t ns = b->n_schema;
    io_size(io, &ns);
    if (!io->out) {
        body_clear_schemas(b);
        if (ns) b->schema = nought(ns, sizeof *b->schema), b->n_schema = b->schema_cap = ns;
    }
    for (size_t s = 0; s < b->n_schema; s++) {
        JointSchema *sc = &b->schema[s];
        io_size(io, &sc->n_toks);
        if (!io->out && sc->n_toks) sc->slot = nought(sc->n_toks, sizeof *sc->slot);
        for (size_t t = 0; t < sc->n_toks; t++) {
            JointSlot *sl = &sc->slot[t];
            io_bool(io, &sl->is_keyval), io_bool(io, &sl->is_const);
            io_words(io, &sl->pfx, &sl->pfx_len);
            io_words(io, &sl->key, &sl->key_len);
            io_size(io, &sl->min_len), io_size(io, &sl->max_len);
        }
        size_t nr = sc->n_rec;
        io_size(io, &nr);
        if (!io->out && nr) {
            sc->rec = nought(nr, sizeof *sc->rec), sc->n_rec = sc->rec_cap = nr;
            sc->rec_ord = nought(nr, sizeof *sc->rec_ord), sc->rec_ord_cap = nr;
        }
        if (s < J_SCHEMA_CAP) b->sc_nt[s] = sc->n_toks;
        for (size_t r = 0; r < sc->n_rec; r++) {
            JointRec *rc = &sc->rec[r];
            io_words(io, &rc->bytes, &rc->bytes_len);
            if (!io->out) rc->tok = NULL;
            io_fixed(io, &rc->tok, sc->n_toks, sizeof *rc->tok);
        }
        if (!io->out) {
            sc->is_multi = false;
            for (size_t r = 0; r < sc->n_rec; r++) {
                bool found = false;
                const JointRec *rc = &sc->rec[r];
                if (!sc->is_multi && buf_has_sym(rc->bytes, rc->bytes_len, b->rec_sep)) sc->is_multi = true;
                size_t lo = 0, hi = r;
                while (lo < hi) {
                    size_t mid = lo + ((hi - lo) >> 1);
                    size_t c = rec_cmp_buf(&sc->rec[sc->rec_ord[mid]], rc->bytes, rc->bytes_len);
                    if (!c) { found = true; lo = mid; break; }
                    if (c == 1) lo = mid + 1;
                    else hi = mid;
                }
                (void)found;
                if (lo < r) memmove(sc->rec_ord + lo + 1, sc->rec_ord + lo, (r - lo) * sizeof *sc->rec_ord);
                sc->rec_ord[lo] = r;
            }
        }
    }
    if (!io->out) bp_free_blocks(b);
    joint_io_ext(io, j);
    if (!io->out) b->bp_weigh_gen = ++e33_bp_uid;
    if (!io->out && b->raw_done && b->n_schema) {
        bool was_dirty = b->dirty, was_bp_dirty = b->bp_dirty, was_settled = j->settled, was_bind_settled = b->bind_settled;
        size_t lp = j->laws_perm, la = j->laws_alu, lac = j->laws_action;
        b->dirty = true, b->bp_dirty = false;
        joint_weigh(j);
        b->dirty = was_dirty, b->bp_dirty = was_bp_dirty, j->settled = was_settled, b->bind_settled = was_bind_settled;
        j->laws_perm = lp, j->laws_alu = la, j->laws_action = lac, j->laws_tmpl = b->n_tmpl;
    }
    if (!io->out) rebuild_law_first_sym(j);
}

void joint_snap_take(const CoupledJoint *j, JointSnap *snap) {
    *snap = (JointSnap){0}; if (!j || !j->body) return;
    const JointBody *b = j->body; JointSnapBody *sb = nought(1, sizeof *sb);
    sb->cur_place = b->cur_place, sb->pending_pred = b->pending_pred, sb->hits = j->hits, sb->tries = j->tries;
    if (b->cur_place < b->n_place) {
        const JointPlace *pl = &b->place[b->cur_place];
        sb->active_len = pl->len, sb->active_buf = dup_words(pl_cbuf(pl), pl->len);
        sb->prev_len = pl->prev_len, sb->prev_buf = dup_words(pl->prev_buf, pl->prev_len);
        sb->prev2_len = pl->prev2_len, sb->prev2_buf = dup_words(pl->prev2_buf, pl->prev2_len);
        sb->last_sym = pl->last_sym, sb->has_last = pl->has_last, sb->bp_len = pl->bp_len;
        memcpy(sb->bp_ring, pl->bp_ring, sizeof sb->bp_ring);
    }
    snap->body = sb;
}
void joint_snap_restore(CoupledJoint *j, const JointSnap *snap) {
    if (!j || !j->body || !snap || !snap->body) return;
    JointBody *b = j->body; const JointSnapBody *sb = snap->body;
    b->cur_place = sb->cur_place, b->pending_pred = sb->pending_pred, j->hits = sb->hits, j->tries = sb->tries;
    JointPlace *pl = place_at(b, sb->cur_place);
    if (sb->active_len) pl_buf_copy_in(pl, sb->active_buf, sb->active_len);
    if (sb->prev_len) pl->prev_buf = room_for(pl->prev_buf, &pl->prev_cap, sb->prev_len, sizeof *pl->prev_buf), memcpy(pl->prev_buf, sb->prev_buf, sb->prev_len * sizeof *pl->prev_buf);
    if (sb->prev2_len) pl->prev2_buf = room_for(pl->prev2_buf, &pl->prev2_cap, sb->prev2_len, sizeof *pl->prev2_buf), memcpy(pl->prev2_buf, sb->prev2_buf, sb->prev2_len * sizeof *pl->prev2_buf);
    pl->len = sb->active_len, pl->prev_len = sb->prev_len, pl->prev2_len = sb->prev2_len, pl->last_sym = sb->last_sym, pl->has_last = sb->has_last, pl->bp_len = sb->bp_len;
    memcpy(pl->bp_ring, sb->bp_ring, sizeof pl->bp_ring);
}
void joint_snap_free(JointSnap *snap) {
    if (!snap) return;
    if (snap->body) free(snap->body->active_buf), free(snap->body->prev_buf), free(snap->body->prev2_buf), free(snap->body);
    *snap = (JointSnap){0};
}
