/* joint.c: Coupled-Joint Cayley Action, Chart-Equivariant Positional Move, and Bit-Plane/Linear
 * Algebra Organ (Epoch 2: Holon/Cayley, HNN/GroupKeys, NormalPhases, Mathematics/Unfolding).
 *
 * Modality-agnostic, zero-hardcode (no ASCII delimiters, opcodes, or digit ranges), zero floats,
 * zero signed types, zero bare literals > 1, deterministic io, leak-free snapshots, and exact
 * BoundaryDuality (clamped == free across hear/ask/say).
 */
#include "holarchy/joint.h"
#include "holarchy/actions.h"
#include "holarchy/prerequisites.h"
#include "planes/planes.h"
#include "transport/relation.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

enum : size_t {
    J_TWO = 1 << 1,
    J_FOUR = J_TWO << 1,
    J_BYTE_KINDS = (size_t)1 << CHAR_BIT,
    J_REC_CAP = (size_t)1 << (HOLD_FRACTION - (J_TWO << 1)),
    J_SCHEMA_CAP = J_BYTE_KINDS,
    J_RAW_CAP = J_BYTE_KINDS << J_FOUR,
    J_PLACE_BUF_CAP = J_BYTE_KINDS << J_TWO,
    J_MIN_SUPPORT = J_FOUR
};

enum AluKind { ALU_NONE = 0, ALU_ADD, ALU_SUB, ALU_XOR, ALU_AFFINE, ALU_ACTION, ALU_COMP_ZB, ALU_COMP_ZA, ALU_COMP_AZ, ALU_COMP_BZ };
enum PermKind { PERM_NONE = 0, PERM_SINGLE, PERM_COMP_LR, PERM_COMP_RL, PERM_SPLIT_FIRST, PERM_SPLIT_SECOND };
typedef struct { size_t *buf, len, cap, last_sym; bool has_last; } JointPlace;
typedef struct { size_t off, len; } JointSpan;
typedef struct { bool is_keyval, is_const; size_t *pfx, pfx_len, *key, key_len, min_len, max_len; } JointSlot;
typedef struct { size_t *bytes, bytes_len; JointSpan *tok; } JointRec;
typedef struct { size_t *sel, sel_len, width, *pi, support; } MoveMap;
typedef struct { size_t *name, name_len, alpha_id, kind, comp1, comp2, support; Relation rel; bool rel_ok; Actions act; bool act_ok; } OpLaw;
typedef struct { size_t alpha_len, *sym, *val, *inv, *sym_to_val, *sym_to_idx, id_idx; bool has_ring, has_xor_only; } AlphaChart;
typedef struct { size_t kind, out_s, in_s, sel1_s, sel2_s, width; bool split_sel; } PermLaw;
typedef struct { size_t out_s, op_s, a_s, b_s, dst_s, arg1_s, arg2_s, a_src_s, b_src_s, alpha_id, fixed_comp, fixed_op; bool has_fixed_op, is_composed; size_t support; } AluBinding;
typedef struct { size_t n_toks; JointSlot *slot; JointRec *rec; size_t n_rec, rec_cap; PermLaw *perm; size_t n_perm, perm_cap; AluBinding *alu; size_t n_alu, alu_cap, first_pred_slot, last_frame; bool has_law, has_tmpl; } JointSchema;
typedef struct { size_t kind, arg_idx, *bytes, len; } TmplPiece;
typedef struct { size_t *op, op_len; TmplPiece *tail; size_t n_tail; } TmplBranch;
typedef struct { bool *is_arg, *is_op; size_t **lit, *lit_len, n_pfx, op_idx, *arg_pos, n_args; TmplBranch *br; size_t n_br, br_cap; } TemplateLaw;
typedef struct { const size_t *bytes; size_t bytes_len, na, sc_idx; JointSpan *a; bool *is_sep; } TmplRec;
enum { TMPL_LIT = 0, TMPL_ARG };

typedef struct JointBody JointBody;
typedef struct JointSnapBody JointSnapBody;
struct JointBody {
    size_t *sym_cnt;
    size_t *pair;
    size_t *bind_in;
    size_t *bind_edge;
    size_t *bind_standalone;
    size_t *bind_kv_recs;
    size_t *bind_rec_hits;
    size_t n_seen;
    size_t rec_sep, tok_sep, bind_sym;
    bool binary_skip;
    bool dirty;
    size_t cur_place;
    JointPlace *place;
    size_t n_place, place_cap;
    size_t *raw_ring;
    size_t raw_len, raw_cap;
    bool raw_done;
    size_t pending_pred;
    bool *law_first_sym;
    size_t law_first_cap;
    bool law_any_free_first;
    JointSchema *schema;
    size_t n_schema, schema_cap;
    TemplateLaw *tmpl;
    size_t n_tmpl, tmpl_cap;
    bool *tmpl_sep;
    size_t tmpl_sep_cap;
    MoveMap *moves;
    size_t n_moves, moves_cap;
    AlphaChart *alpha;
    size_t n_alpha, alpha_cap;
    OpLaw *ops;
    size_t n_ops, ops_cap;
    Prerequisites guard_law;
    Recent guard_recent;
    size_t prev_op_hash;
};

struct JointSnapBody {
    size_t cur_place;
    size_t active_len;
    size_t *active_buf;
    size_t last_sym;
    bool has_last;
    size_t pending_pred;
    size_t hits;
    size_t tries;
};

/* ---- helpers -------------------------------------------------------------------------------- */

static bool span_eq(const size_t *a, size_t al, const size_t *b, size_t bl) {
    if (al != bl) return false;
    return !al || !memcmp(a, b, al * sizeof *a);
}

static size_t *dup_words(const size_t *src, size_t n) {
    if (!n) return NULL;
    size_t *p = nought(n, sizeof *p);
    memcpy(p, src, n * sizeof *p);
    return p;
}

static size_t hash_span(const size_t *a, size_t n) {
    size_t h = 1;
    for (size_t i = 0; i < n; i++) h = (h * (J_BYTE_KINDS + 1)) ^ (a[i] + 1);
    return h;
}

static bool has_prefix(const size_t *tok, size_t tlen, const size_t *pfx, size_t plen) {
    return tlen >= plen && (!plen || !memcmp(tok, pfx, plen * sizeof *tok));
}

static void slot_free(JointSlot *sl) {
    free(sl->pfx), free(sl->key);
    *sl = (JointSlot){0};
}

static void rec_free(JointRec *r) {
    free(r->bytes), free(r->tok);
    *r = (JointRec){0};
}

static void schema_free(JointSchema *sc) {
    for (size_t i = 0; i < sc->n_toks; i++) slot_free(&sc->slot[i]);
    free(sc->slot);
    for (size_t i = 0; i < sc->n_rec; i++) rec_free(&sc->rec[i]);
    free(sc->rec), free(sc->perm), free(sc->alu);
    *sc = (JointSchema){0};
}

static void alpha_free(AlphaChart *a) {
    free(a->sym), free(a->val), free(a->inv), free(a->sym_to_val), free(a->sym_to_idx);
    *a = (AlphaChart){0};
}

static void op_free(OpLaw *op) {
    free(op->name);
    if (op->rel_ok) relation_free(&op->rel);
    if (op->act_ok) actions_free(&op->act);
    *op = (OpLaw){0};
}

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
    for (size_t i = 0; i < b->n_schema; i++) {
        b->schema[i].n_perm = b->schema[i].n_alu = 0;
        b->schema[i].has_law = b->schema[i].has_tmpl = false;
        b->schema[i].first_pred_slot = NONE;
    }
    prerequisites_free(&b->guard_law);
    b->guard_law.kind = PRIOR_SINGLE;
    recent_free(&b->guard_recent);
    b->prev_op_hash = 0;
    if (b->law_first_sym && b->law_first_cap) memset(b->law_first_sym, 0, b->law_first_cap * sizeof *b->law_first_sym);
    b->law_any_free_first = false;
}

static void body_clear_schemas(JointBody *b) {
    body_clear_laws(b);
    for (size_t i = 0; i < b->n_schema; i++) schema_free(&b->schema[i]);
    free(b->schema), b->schema = NULL, b->n_schema = b->schema_cap = 0;
}

static JointPlace *place_at(JointBody *b, size_t p) {
    if (p >= b->n_place) {
        size_t need = p + 1;
        b->place = nought_for(b->place, &b->place_cap, need, sizeof *b->place);
        b->n_place = need;
    }
    return &b->place[p];
}

static size_t split_tokens(const size_t *buf, size_t len, size_t tok_sep, JointSpan **out, size_t *cap) {
    size_t n = 0, i = 0;
    while (i < len) {
        while (i < len && buf[i] == tok_sep) i++;
        if (i == len) break;
        size_t st = i;
        while (i < len && buf[i] != tok_sep) i++;
        *out = room_for(*out, cap, n + 1, sizeof **out);
        (*out)[n++] = (JointSpan){st, i - st};
    }
    return n;
}

static size_t split_tokens_into(const size_t *buf, size_t len, size_t tok_sep, JointSpan *out, size_t max_out) {
    size_t n = 0, i = 0;
    while (i < len) {
        while (i < len && buf[i] == tok_sep) i++;
        if (i == len) break;
        size_t st = i;
        while (i < len && buf[i] != tok_sep) i++;
        if (n >= max_out) return NONE;
        out[n++] = (JointSpan){st, i - st};
    }
    return n;
}

static void rebuild_law_first_sym(CoupledJoint *j) {
    JointBody *b = j->body;
    size_t K = j->kinds ? j->kinds : 1;
    if (b->law_first_cap != K || !b->law_first_sym)
        free(b->law_first_sym), b->law_first_sym = nought(K, sizeof *b->law_first_sym), b->law_first_cap = K;
    else memset(b->law_first_sym, 0, K * sizeof *b->law_first_sym);
    b->law_any_free_first = false;
    for (size_t s = 0; s < b->n_schema; s++) {
        const JointSchema *sc = &b->schema[s];
        if (!sc->has_law || sc->first_pred_slot == NONE || !sc->n_toks) continue;
        const JointSlot *s0 = &sc->slot[0];
        if ((s0->is_const || s0->is_keyval) && s0->pfx_len > 0 && s0->pfx[0] < j->kinds)
            b->law_first_sym[s0->pfx[0]] = true;
        else b->law_any_free_first = true;
    }
    for (size_t i = 0; i < b->n_tmpl; i++) {
        const TemplateLaw *tl = &b->tmpl[i];
        if (!tl->n_br || !tl->n_pfx) continue;
        if (!tl->is_op[0] && !tl->is_arg[0] && tl->lit_len[0] && tl->lit[0][0] < j->kinds)
            b->law_first_sym[tl->lit[0][0]] = true;
        else b->law_any_free_first = true;
    }
}

/* ---- codec-agnostic delimiter discovery (zero ASCII) ---------------------------------------- */

static void discover_delims(CoupledJoint *j) {
    JointBody *b = j->body;
    size_t K = j->kinds;
    if (!K || b->n_seen < J_TWO || j->heard < (b->n_seen * J_FOUR)) return;

    size_t best_rec = NONE, best_tok = NONE;
    /* 1. Multi-domain agreed binder: once two Holarchy cuts agree on primary rest & space, adopt
     * them directly (immune to rare UTF-8 lead octets like 0xF0 that have 100% follower concentration). */
    if (j->h && j->h->binder && j->h->binder->any && j->h->binder->rest &&
        j->h->binder->space != NONE && j->h->binder->space < K) {
        const Registers *reg = j->h->binder;
        size_t sp = reg->space;
        size_t rk = reg->kinds < K ? reg->kinds : K;
        size_t best_rc = 0;
        for (size_t s = 0; s < rk; s++) {
            if (s == sp || !reg->rest[s]) continue;
            size_t c = b->sym_cnt[s];
            if (c >= J_FOUR && c > best_rc) best_rec = s, best_rc = c;
        }
        if (best_rec != NONE && b->sym_cnt[sp] >= J_FOUR) best_tok = sp;
        else best_rec = NONE;
    }

    /* 2. Exact single-domain record terminator: frequent (>= 1 per 128 bytes), high left diversity,
     * concentrated NON-SPACE right follower (>= 50%), non-self-repeating. */
    if (best_rec == NONE) {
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
            size_t bwd_d = 0, fwd_d = 0, max_fwd = 0, max_sym = NONE;
            for (size_t x = 0; x < K; x++) {
                size_t lc = b->pair[x * K + s], rc = b->pair[s * K + x];
                bwd_d += lc != 0;
                fwd_d += rc != 0;
                if (rc > max_fwd) max_fwd = rc, max_sym = x;
            }
            if (bwd_d < J_TWO || !fwd_d || bwd_d < fwd_d || (max_fwd << 1) < c || max_sym == dom_tok) continue;
            unsigned __int128 num = (unsigned __int128)bwd_d * max_fwd * max_fwd * (c - bb);
            unsigned __int128 den = (unsigned __int128)fwd_d * c * c * c;
            bool tie_rest = j->h && j->h->binder && j->h->binder->rest && s < j->h->binder->kinds && j->h->binder->rest[s];
            if (best_rec == NONE || num * best_rd > best_rn * den || (num * best_rd == best_rn * den && tie_rest)) {
                best_rec = s, best_rn = num, best_rd = den;
            }
        }
        if (best_rec != NONE && dom_tok != NONE) best_tok = dom_tok;
        else best_rec = NONE;
    }

    /* 3. Early single-cut binder fallback for multi-domain streams before two cuts agree. */
    if (best_rec == NONE && j->h && j->h->binder && j->h->binder->was_any && j->h->binder->was_rest &&
        j->h->binder->was_space != NONE && j->h->binder->was_space < K) {
        const Registers *reg = j->h->binder;
        size_t sp = reg->was_space;
        size_t rk = reg->kinds < K ? reg->kinds : K;
        size_t best_rc = 0;
        for (size_t s = 0; s < rk; s++) {
            if (s == sp || !reg->was_rest[s]) continue;
            size_t c = b->sym_cnt[s];
            if (c >= J_FOUR && c > best_rc) best_rec = s, best_rc = c;
        }
        if (best_rec != NONE && b->sym_cnt[sp] >= J_FOUR) best_tok = sp;
        else best_rec = NONE;
    }

    if (best_rec == NONE) {
        if (b->n_seen > (J_BYTE_KINDS >> 1) && b->rec_sep == NONE && j->heard >= (J_RAW_CAP << J_TWO) &&
            (!j->h || !j->h->binder || (!j->h->binder->any && !j->h->binder->was_any)))
            b->binary_skip = true;
        return;
    }

    bool changed = b->rec_sep != best_rec || b->tok_sep != best_tok;
    b->rec_sep = best_rec;
    b->tok_sep = best_tok;
    if (changed && b->n_schema) body_clear_schemas(b);
}

static void observe_bind_record(JointBody *b, size_t K, const size_t *buf, size_t len, JointSpan **sp, size_t *cap) {
    if (len < J_FOUR || b->tok_sep == NONE) return;
    size_t nt = split_tokens(buf, len, b->tok_sep, sp, cap);
    for (size_t t = 0; t < nt; t++) {
        const size_t *w = buf + (*sp)[t].off;
        size_t wl = (*sp)[t].len;
        if (!wl) continue;
        if (wl == 1 && w[0] < K) b->bind_standalone[w[0]]++;
        if (w[0] < K) b->bind_edge[w[0]]++;
        if (wl > 1 && w[wl - 1] < K) b->bind_edge[w[wl - 1]]++;
        for (size_t k = 1; k + 1 < wl; k++) {
            size_t sym = w[k];
            if (sym < K) {
                b->bind_in[sym]++;
                if (wl - 1 - k <= J_FOUR) {
                    bool dup = false;
                    for (size_t q = 0; q < wl && !dup; q++)
                        if (q != k && w[q] == sym) dup = true;
                    if (!dup) b->bind_rec_hits[sym]++;
                }
            }
        }
    }
    for (size_t t = 0; t < nt; t++) {
        const size_t *w = buf + (*sp)[t].off;
        size_t wl = (*sp)[t].len;
        for (size_t k = 1; k + 1 < wl; k++) {
            size_t sym = w[k];
            if (sym < K && b->bind_rec_hits[sym]) {
                if (b->bind_rec_hits[sym] >= J_TWO) b->bind_kv_recs[sym]++;
                b->bind_rec_hits[sym] = 0;
            }
        }
    }
}

static size_t select_bind_sym(const CoupledJoint *j, const JointBody *b, size_t K) {
    /* Unified single-domain & multi-domain key-value binder selection (zero ASCII):
     * Admit symbols that either never appear at token edges (pure single-domain binder) OR appear
     * standalone in prose/code/math (multi-domain operator), never a binder separator, ranked by
     * multi-key-val record count * prefix diversity. */
    const Registers *reg = j->h ? j->h->binder : NULL;
    size_t best = NONE, best_sc = 0;
    for (size_t s = 0; s < K; s++) {
        if (s == b->rec_sep || s == b->tok_sep || b->bind_kv_recs[s] < J_TWO) continue;
        bool pure = !b->bind_edge[s];
        bool is_reg_sep = reg && reg->sep && s < reg->kinds && reg->sep[s];
        bool multi = !is_reg_sep && b->bind_kv_recs[s] >= J_FOUR && b->bind_standalone[s] >= J_TWO &&
                     b->bind_standalone[s] * (J_FOUR << J_TWO) >= b->bind_in[s];
        if (!pure && !multi) continue;
        size_t pfx_d = 0;
        for (size_t x = 0; x < K; x++) pfx_d += b->pair[x * K + s] != 0;
        if (pfx_d < J_TWO) continue;
        size_t sc = b->bind_kv_recs[s] * pfx_d;
        if (best == NONE || sc > best_sc) best = s, best_sc = sc;
    }
    return best;
}

static size_t discover_bind_from_places(CoupledJoint *j, JointBody *b, size_t K) {
    if (b->rec_sep == NONE || b->tok_sep == NONE) return 0;
    memset(b->bind_in, 0, K * sizeof *b->bind_in);
    memset(b->bind_edge, 0, K * sizeof *b->bind_edge);
    memset(b->bind_standalone, 0, K * sizeof *b->bind_standalone);
    memset(b->bind_kv_recs, 0, K * sizeof *b->bind_kv_recs);
    memset(b->bind_rec_hits, 0, K * sizeof *b->bind_rec_hits);
    JointSpan *sp = NULL;
    size_t cap = 0, n_recs = 0;
    for (size_t p = 0; p < b->n_place; p++) {
        const JointPlace *pl = &b->place[p];
        if (!pl->len) continue;
        size_t st = 0, i = 0;
        if (p > 0) {
            while (i < pl->len && pl->buf[i] != b->rec_sep) i++;
            if (i >= pl->len) continue;
            st = ++i;
        }
        for (; i < pl->len; i++) {
            if (pl->buf[i] != b->rec_sep) continue;
            size_t len = i - st;
            if (len >= J_FOUR) {
                n_recs++;
                observe_bind_record(b, K, pl->buf + st, len, &sp, &cap);
            }
            st = i + 1;
        }
    }
    free(sp);
    b->bind_sym = select_bind_sym(j, b, K);
    return n_recs;
}

static size_t find_bind_pos(const size_t *tok, size_t tlen, size_t bind_sym) {
    if (bind_sym == NONE || tlen <= J_TWO) {
        if (bind_sym == NONE || tlen < J_TWO) return NONE;
    }
    size_t pos = NONE;
    for (size_t i = 1; i + 1 < tlen; i++) {
        if (tok[i] == bind_sym) {
            if (pos != NONE) return NONE;
            pos = i;
        }
    }
    return pos;
}

/* ---- record ingestion & schema discovery ---------------------------------------------------- */

static bool schema_match_record(const JointSchema *sc, const size_t *buf, const JointSpan *sp, size_t nt,
                                size_t bind_sym, bool *flip_const) {
    if (sc->n_toks != nt) return false;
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

static bool schema_has_rec(const JointSchema *sc, const size_t *buf, size_t len) {
    for (size_t i = 0; i < sc->n_rec; i++)
        if (span_eq(sc->rec[i].bytes, sc->rec[i].bytes_len, buf, len)) return true;
    return false;
}

static void ingest_record(CoupledJoint *j, const size_t *buf, size_t len) {
    JointBody *b = j->body;
    if (len < J_FOUR || b->rec_sep == NONE || b->tok_sep == NONE) return;
    JointSpan *sp = NULL;
    size_t cap = 0, nt = split_tokens(buf, len, b->tok_sep, &sp, &cap);
    if (nt < J_SCHEMA_CAP && nt >= J_TWO) {
        size_t match = NONE;
        bool flip = false;
        for (size_t s = 0; s < b->n_schema; s++) {
            bool fl = false;
            if (schema_match_record(&b->schema[s], buf, sp, nt, b->bind_sym, &fl)) {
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
             * and dissolve transient non-law scaffolds (singletons first, then oldest LRU frame). */
            if (b->n_schema >= J_SCHEMA_CAP) {
                size_t vic = NONE;
                for (size_t s = 0; s < b->n_schema; s++) {
                    if (b->schema[s].has_law || b->schema[s].has_tmpl) continue;
                    bool v_low = vic != NONE && b->schema[vic].n_rec < J_MIN_SUPPORT;
                    bool s_low = b->schema[s].n_rec < J_MIN_SUPPORT;
                    if (vic == NONE || (s_low && !v_low) ||
                        (s_low == v_low && b->schema[s].last_frame < b->schema[vic].last_frame))
                        vic = s;
                }
                if (vic == NONE) { free(sp); return; }
                schema_free(&b->schema[vic]);
                match = vic;
            } else {
                b->schema = nought_for(b->schema, &b->schema_cap, b->n_schema + 1, sizeof *b->schema);
                match = b->n_schema++;
            }
            JointSchema *sc = &b->schema[match];
            sc->n_toks = nt;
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
        sc->last_frame = j->frames;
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
        if (sc->n_rec < J_REC_CAP && !schema_has_rec(sc, buf, len)) {
            sc->rec = room_for(sc->rec, &sc->rec_cap, sc->n_rec + 1, sizeof *sc->rec);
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
    free(sp);
}

/* ---- Sub-Engine A: chart-equivariant positional permutations (helical.move-is-identity) ----- */

static bool add_or_verify_move(JointBody *b, const size_t *sel, size_t sel_len, size_t width,
                               const size_t *pi, size_t support) {
    for (size_t i = 0; i < b->n_moves; i++) {
        MoveMap *m = &b->moves[i];
        if (m->width == width && span_eq(m->sel, m->sel_len, sel, sel_len)) {
            if (!memcmp(m->pi, pi, width * sizeof *pi)) {
                m->support += support;
                return true;
            }
            return false;
        }
    }
    b->moves = room_for(b->moves, &b->moves_cap, b->n_moves + 1, sizeof *b->moves);
    b->moves[b->n_moves++] = (MoveMap){dup_words(sel, sel_len), sel_len, width, dup_words(pi, width), support};
    return true;
}

static const MoveMap *find_move(const JointBody *b, const size_t *sel, size_t sel_len, size_t width) {
    for (size_t i = 0; i < b->n_moves; i++)
        if (b->moves[i].width == width && span_eq(b->moves[i].sel, b->moves[i].sel_len, sel, sel_len))
            return &b->moves[i];
    return NULL;
}

static bool slot_is_fixed_var(const JointSchema *sc, size_t s, size_t min_w) {
    const JointSlot *sl = &sc->slot[s];
    return !sl->is_const && sl->min_len == sl->max_len && sl->min_len >= min_w;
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
            for (size_t sel_s = 0; sel_s < out_s; sel_s++) {
                if (sel_s == in_s || sc->slot[sel_s].is_const || !sc->slot[sel_s].max_len) continue;
                if (!multi_byte && sc->slot[sel_s].max_len > 1) continue;
                if (multi_byte && sc->slot[sel_s].max_len == 1) continue;
                /* Collect distinct selector values. */
                size_t **sels = NULL, *sellens = NULL, ns = 0, scap = 0;
                for (size_t r = 0; r < sc->n_rec; r++) {
                    const JointRec *rc = &sc->rec[r];
                    const size_t *sp = rc->bytes + rc->tok[sel_s].off;
                    size_t sl = rc->tok[sel_s].len;
                    bool found = false;
                    for (size_t k = 0; k < ns && !found; k++) found = span_eq(sels[k], sellens[k], sp, sl);
                    if (!found) {
                        sels = room_for(sels, &scap, ns + 1, sizeof *sels);
                        sellens = resized(sellens, scap, sizeof *sellens);
                        sels[ns] = dup_words(sp, sl), sellens[ns++] = sl;
                    }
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
    size_t wa = hold_places(a ? a : 1);
    size_t wb = hold_places(b ? b : 1);
    size_t wz = (wa > wb ? wa : wb) + 1;
    span pa[SPAN_PLACES], pb[SPAN_PLACES], pz[SPAN_PLACES + 1];
    for (size_t k = 0; k < wa; k++) pa[k] = (span)((a >> k) & 1);
    for (size_t k = 0; k < wb; k++) pb[k] = (span)((b >> k) & 1);
    planes_add(pz, wz, pa, wa, pb, wb, 1);
    size_t s = 0;
    for (size_t k = 0; k < wz; k++)
        if (pz[k] & 1) s |= (size_t)1 << k;
    return s >= mod ? s - mod : s;
}

static size_t bp_sub_mod(size_t a, size_t b, size_t mod) {
    if (!mod) return 0;
    return bp_add_mod(a, b ? mod - b : 0, mod);
}

/* Bit-plane XOR via plane_add with zero carry propagation (planes.h). */
static size_t bp_xor(size_t a, size_t b) {
    size_t w = hold_places((a | b) ? (a | b) : 1), out = 0;
    for (size_t k = 0; k < w; k++) {
        span carry = 0;
        span d = plane_add((span)((a >> k) & 1), (span)((b >> k) & 1), &carry);
        if (d & 1) out |= (size_t)1 << k;
    }
    return out;
}

static size_t eval_single_op(const JointBody *b, size_t op_id, size_t va, size_t vb) {
    if (op_id == NONE || op_id >= b->n_ops) return NONE;
    const OpLaw *op = &b->ops[op_id];
    const AlphaChart *ac = &b->alpha[op->alpha_id];
    size_t R = ac->alpha_len;
    if (va >= R || vb >= R) return NONE;
    switch (op->kind) {
    case ALU_ADD: return bp_add_mod(va, vb, R);
    case ALU_SUB: return bp_sub_mod(va, vb, R);
    case ALU_XOR: return bp_xor(va, vb);
    case ALU_AFFINE:
        if (op->rel_ok) {
            size_t y[1 + J_TWO] = {1, va, vb}, out[1] = {0};
            if (relation_ports(&op->rel, y, NULL, out) && out[0] < R) return out[0];
        }
        return NONE;
    case ALU_ACTION:
        if (op->act_ok) {
            size_t ia = ac->inv[va], ib = ac->inv[vb];
            size_t x[J_TWO] = {ac->sym_to_idx[ia], ac->sym_to_idx[ib]};
            ActionReading rd = actions_read((Actions *)&op->act, x, NONE);
            if (rd.state != NONE && rd.state < R) return ac->val[rd.state];
        }
        return NONE;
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
    if (op->kind >= ALU_COMP_ZB && op->kind <= ALU_COMP_BZ)
        return eval_comp_op(b, op->kind, op->comp1, op->comp2, va, vb);
    return eval_single_op(b, op_id, va, vb);
}

static size_t find_op_by_name(const JointBody *b, const size_t *name, size_t nlen) {
    for (size_t i = 0; i < b->n_ops; i++)
        if (b->ops[i].kind != ALU_NONE && span_eq(b->ops[i].name, b->ops[i].name_len, name, nlen))
            return i;
    return NONE;
}

static size_t find_keyval_slot_by_key(const JointSchema *sc, const size_t *key, size_t klen, size_t before) {
    for (size_t t = before; t-- > 0;)
        if (sc->slot[t].is_keyval && span_eq(sc->slot[t].key, sc->slot[t].key_len, key, klen))
            return t;
    return NONE;
}

/* Discover identity element of a partial Cayley table tbl[R*R]. */
static size_t table_identity(const size_t *tbl, size_t R) {
    size_t best = NONE, best_hits = 0;
    for (size_t e = 0; e < R; e++) {
        size_t hits = 0;
        bool ok = true;
        for (size_t a = 0; a < R && ok; a++) {
            size_t r1 = tbl[a * R + e], r2 = tbl[e * R + a];
            if (r1 != NONE) { if (r1 != a) ok = false; else hits++; }
            if (r2 != NONE) { if (r2 != a) ok = false; else hits++; }
        }
        if (ok && hits >= J_TWO && hits > best_hits) best = e, best_hits = hits;
    }
    return best;
}

/* Recover a Z/R isomorphism from partial Cayley table tbl[R*R] with identity e and generator g
 * via 3-way equation propagation (handles missing entries from held-out pairs or multi-place splits). */
static bool try_cyclic_chart(const size_t *tbl, size_t R, size_t e, size_t g, size_t *idx_to_val) {
    bool *known = nought(R, sizeof *known);
    bool *used_v = nought(R, sizeof *used_v);
    known[e] = true, idx_to_val[e] = 0, used_v[0] = true;
    known[g] = true, idx_to_val[g] = 1, used_v[1] = true;
    size_t n_known = J_TWO;
    bool ok = true, prog = true;
    while (prog && ok && n_known < R) {
        prog = false;
        for (size_t a = 0; a < R && ok; a++) {
            for (size_t c = 0; c < R && ok; c++) {
                size_t z = tbl[a * R + c];
                if (z == NONE || z >= R) continue;
                size_t nk = (size_t)known[a] + (size_t)known[c] + (size_t)known[z];
                if (nk != J_TWO) continue;
                size_t target = NONE, v = 0;
                if (known[a] && known[c]) target = z, v = bp_add_mod(idx_to_val[a], idx_to_val[c], R);
                else if (known[a] && known[z]) target = c, v = bp_sub_mod(idx_to_val[z], idx_to_val[a], R);
                else target = a, v = bp_sub_mod(idx_to_val[z], idx_to_val[c], R);
                if (v >= R || used_v[v]) { ok = false; break; }
                known[target] = true, idx_to_val[target] = v, used_v[v] = true;
                n_known++, prog = true;
            }
        }
    }
    free(known), free(used_v);
    if (!ok || n_known != R) return false;
    size_t verified = 0;
    for (size_t a = 0; a < R; a++)
        for (size_t c = 0; c < R; c++) {
            size_t z = tbl[a * R + c];
            if (z == NONE) continue;
            if (bp_add_mod(idx_to_val[a], idx_to_val[c], R) != idx_to_val[z]) return false;
            verified++;
        }
    return verified >= J_MIN_SUPPORT;
}

static size_t verify_xor_chart(const size_t *tbl, size_t R, const size_t *idx_to_val) {
    if (R & (R - 1)) return 0;
    size_t verified = 0;
    for (size_t a = 0; a < R; a++)
        for (size_t c = 0; c < R; c++) {
            size_t z = tbl[a * R + c];
            if (z == NONE) continue;
            if (bp_xor(idx_to_val[a], idx_to_val[c]) != idx_to_val[z]) return 0;
            verified++;
        }
    return verified;
}

static size_t verify_sub_chart(const size_t *tbl, size_t R, const size_t *idx_to_val) {
    size_t verified = 0;
    for (size_t a = 0; a < R; a++)
        for (size_t c = 0; c < R; c++) {
            size_t z = tbl[a * R + c];
            if (z == NONE) continue;
            if (bp_sub_mod(idx_to_val[a], idx_to_val[c], R) != idx_to_val[z]) return 0;
            verified++;
        }
    return verified;
}

/* Discover elementary Abelian 2-group (Z/2)^k chart from an involution table alone. */
static bool try_xor_only_chart(const size_t *tbl, size_t R, size_t e, size_t *idx_to_val) {
    if (R < J_TWO || (R & (R - 1))) return false;
    bool *in_span = nought(R, sizeof *in_span);
    size_t *members = nought(R, sizeof *members), nm = 0;
    in_span[e] = true, idx_to_val[e] = 0, members[nm++] = e;
    size_t bit = 1;
    while (nm < R) {
        size_t g = NONE;
        for (size_t x = 0; x < R; x++)
            if (!in_span[x] && tbl[x * R + x] == e) { g = x; break; }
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

static size_t gcd_sz(size_t a, size_t b) {
    while (b) { size_t t = a % b; a = b, b = t; }
    return a;
}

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
    if (j->h && j->h->binder && j->h->binder->sep)
        for (size_t s = 0; s < j->h->binder->kinds && s < K; s++) if (j->h->binder->sep[s]) seps[s] = true, learned_seps = true;
    if (learned_seps) return;
    size_t *flank = nought(K, sizeof *flank);
    JointSpan sp[J_PLACE_BUF_CAP];
    for (size_t s = 0; s < b->n_schema; s++) {
        if (b->schema[s].has_law) continue;
        for (size_t r = 0; r < b->schema[s].n_rec; r++) {
            const JointRec *rc = &b->schema[s].rec[r];
            size_t nt = split_tokens_into(rc->bytes, rc->bytes_len, b->tok_sep, sp, J_PLACE_BUF_CAP);
            if (nt == NONE || nt < J_FOUR) continue;
            for (size_t t = 1; t < nt; t++) {
                size_t tl = sp[t].len;
                if (!tl || tl > J_FOUR) continue;
                const size_t *tw = rc->bytes + sp[t].off;
                for (size_t q = 0; q < nt; q++) {
                    if (q == t || sp[q].len <= tl) continue;
                    const size_t *qw = rc->bytes + sp[q].off;
                    for (size_t p = 0; p + tl <= sp[q].len; p++) {
                        if (memcmp(qw + p, tw, tl * sizeof *tw)) continue;
                        if (p && qw[p - 1] < K && qw[p - 1] != b->tok_sep) flank[qw[p - 1]]++;
                        if (p + tl < sp[q].len && qw[p + tl] < K && qw[p + tl] != b->tok_sep) flank[qw[p + tl]]++;
                    }
                }
            }
        }
    }
    for (size_t s = 0; s < K; s++) if (flank[s] >= J_TWO && s != b->tok_sep && s != b->rec_sep) seps[s] = true;
    free(flank);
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
            pool = room_for(pool, &pcap, npool + 1, sizeof *pool);
            TmplRec *tr = &pool[npool++];
            *tr = (TmplRec){rc->bytes, rc->bytes_len, na, s, nought(na, sizeof *tr->a), nought(na, sizeof *tr->is_sep)};
            memcpy(tr->a, tmp_a, na * sizeof *tr->a), memcpy(tr->is_sep, tmp_s, na * sizeof *tr->is_sep);
        }
    }
    bool *used = npool ? nought(npool, sizeof *used) : NULL, *tried = npool ? nought(npool, sizeof *tried) : NULL;
    for (size_t pass = 0; pass < J_TWO; pass++) {
        if (npool) memset(tried, 0, npool * sizeof *tried);
        for (size_t g0 = npool; g0-- > 0; ) {
            if (used[g0] || tried[g0]) continue;
            size_t *grp = nought(g_lim, sizeof *grp), ng = 0;
            for (size_t i = g0 + 1; i-- > 0; )
                if (!used[i] && !tried[i] && tmpl_atom_eq(&pool[g0], 0, &pool[i], 0) &&
                    (pass || tmpl_atom_eq(&pool[g0], 1, &pool[i], 1))) {
                    tried[i] = true;
                    if (ng < g_lim) grp[ng++] = i;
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
            bool *var_pos = nought(min_na, sizeof *var_pos);
            for (; n_pfx < min_na; n_pfx++) {
                bool stop = false, varies = false;
                for (size_t i = 0; i < ng && !stop; i++) {
                    const TmplRec *ri = &pool[grp[i]];
                    if (!ri->is_sep[n_pfx])
                        for (size_t q = 0; q < n_pfx; q++)
                            if (q != op_idx && !ri->is_sep[q] && tmpl_atom_eq(ri, q, ri, n_pfx)) { stop = true; break; }
                }
                for (size_t i = 1; i < ng && !stop; i++) if (!tmpl_atom_eq(&pool[grp[0]], n_pfx, &pool[grp[i]], n_pfx)) varies = true;
                if (!stop && varies)
                    for (size_t i = 0; i < ng && !stop; i++)
                        for (size_t j2 = i + 1; j2 < ng && !stop; j2++) {
                            if (tmpl_atom_eq(&pool[grp[i]], op_idx, &pool[grp[j2]], op_idx)) continue;
                            bool same_a = true;
                            for (size_t q = op_idx + 1; q < n_pfx && same_a; q++)
                                if (var_pos[q]) same_a = tmpl_atom_eq(&pool[grp[i]], q, &pool[grp[j2]], q);
                            if (same_a && !tmpl_atom_eq(&pool[grp[i]], n_pfx, &pool[grp[j2]], n_pfx)) stop = true;
                        }
                if (stop) break;
                if (varies) var_pos[n_pfx] = true;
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
            free(var_pos);
            if (!n_args) { free(is_arg), free(grp); continue; }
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
            size_t chk_buf[J_PLACE_BUF_CAP];
            for (size_t i = 0; i < ng; i++) {
                const TmplRec *r0 = &pool[grp[i]];
                bool dup = false;
                for (size_t k = 0; k < i && !dup; k++) dup = tmpl_atom_eq(r0, op_idx, &pool[grp[k]], op_idx);
                if (dup) continue;
                size_t cur = r0->a[n_pfx - 1].off + r0->a[n_pfx - 1].len, npc = 0, pcc = 0;
                TmplPiece *pcs = NULL;
                for (size_t t = n_pfx; t < r0->na; t++) {
                    size_t ma = NONE;
                    if (!r0->is_sep[t])
                        for (size_t k = 0; k < n_args; k++) if (tmpl_atom_eq(r0, tl.arg_pos[k], r0, t)) { ma = k; break; }
                    if (ma == NONE) continue;
                    if (r0->a[t].off > cur) tmpl_push_pc(&pcs, &npc, &pcc, TMPL_LIT, 0, r0->bytes + cur, r0->a[t].off - cur);
                    tmpl_push_pc(&pcs, &npc, &pcc, TMPL_ARG, ma, NULL, 0);
                    cur = r0->a[t].off + r0->a[t].len;
                }
                if (r0->bytes_len > cur) tmpl_push_pc(&pcs, &npc, &pcc, TMPL_LIT, 0, r0->bytes + cur, r0->bytes_len - cur);
                TmplBranch br = {dup_words(r0->bytes + r0->a[op_idx].off, r0->a[op_idx].len), r0->a[op_idx].len, pcs, npc};
                bool br_ok = npc > 0;
                for (size_t k = 0; k < ng && br_ok; k++) {
                    const TmplRec *rk = &pool[grp[k]];
                    if (!tmpl_atom_eq(r0, op_idx, rk, op_idx)) continue;
                    JointSpan args[J_PLACE_BUF_CAP];
                    for (size_t a2 = 0; a2 < n_args; a2++) args[a2] = rk->a[tl.arg_pos[a2]];
                    size_t tst = rk->a[n_pfx - 1].off + rk->a[n_pfx - 1].len, clen = 0;
                    br_ok = tmpl_instantiate(&br, args, rk->bytes, chk_buf, J_PLACE_BUF_CAP, &clen) &&
                            span_eq(chk_buf, clen, rk->bytes + tst, rk->bytes_len - tst);
                }
                if (br_ok) tl.br = room_for(tl.br, &tl.br_cap, tl.n_br + 1, sizeof *tl.br), tl.br[tl.n_br++] = br;
                else { free(br.op); for (size_t k = 0; k < br.n_tail; k++) free(br.tail[k].bytes); free(br.tail); }
            }
            if (tl.n_br >= J_TWO) {
                for (size_t i = 0; i < ng; i++) used[grp[i]] = true, b->schema[pool[grp[i]].sc_idx].has_tmpl = true;
                b->tmpl = room_for(b->tmpl, &b->tmpl_cap, b->n_tmpl + 1, sizeof *b->tmpl), b->tmpl[b->n_tmpl++] = tl;
            } else tmpl_free(&tl);
            free(grp);
        }
    }
    free(tried), free(used);
    for (size_t i = 0; i < npool; i++) free(pool[i].a), free(pool[i].is_sep);
    free(pool);
}
static size_t predict_template_sym(const CoupledJoint *j, const size_t *buf, size_t len) {
    const JointBody *b = j->body;
    if (!b->n_tmpl || !b->tmpl_sep || b->tmpl_sep_cap != j->kinds) return NONE;
    JointSpan pa[J_PLACE_BUF_CAP], args[J_PLACE_BUF_CAP];
    bool ps[J_PLACE_BUF_CAP];
    size_t npa = tmpl_subtok(buf, len, b->tok_sep, b->tmpl_sep, j->kinds, pa, ps, J_PLACE_BUF_CAP), out_buf[J_PLACE_BUF_CAP];
    if (npa == NONE) return NONE;
    for (size_t i = 0; i < b->n_tmpl; i++) {
        const TemplateLaw *tl = &b->tmpl[i];
        if (npa < tl->n_pfx || tl->n_args > J_PLACE_BUF_CAP) continue;
        bool ok = true;
        for (size_t q = 0, ai = 0; q < tl->n_pfx && ok; q++) {
            if (tl->is_op[q]) continue;
            if (tl->is_arg[q]) { if (ps[q]) ok = false; else args[ai++] = pa[q]; continue; }
            ok = span_eq(buf + pa[q].off, pa[q].len, tl->lit[q], tl->lit_len[q]);
        }
        if (!ok) continue;
        const TmplBranch *br = NULL;
        for (size_t k = 0; k < tl->n_br && !br; k++)
            if (span_eq(buf + pa[tl->op_idx].off, pa[tl->op_idx].len, tl->br[k].op, tl->br[k].op_len)) br = &tl->br[k];
        size_t full_len = 0, tst = pa[tl->n_pfx - 1].off + pa[tl->n_pfx - 1].len, tlen = len >= tst ? len - tst : 0;
        if (!br || !tmpl_instantiate(br, args, buf, out_buf, J_PLACE_BUF_CAP, &full_len)) continue;
        if (tlen < full_len && has_prefix(out_buf, full_len, buf + tst, tlen)) return out_buf[tlen];
        if (tlen == full_len && has_prefix(out_buf, full_len, buf + tst, tlen)) return b->rec_sep;
    }
    return NONE;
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
    const JointPlace *pl = &b->place[place_id];
    const size_t *buf = pl->buf;
    size_t len = pl->len, i0 = 0;
    if (!len) return NONE;
    while (i0 < len && buf[i0] == b->tok_sep) i0++;
    if (i0 == len) return NONE;
    if (!b->law_any_free_first && (buf[i0] >= j->kinds || !b->law_first_sym || !b->law_first_sym[buf[i0]])) return NONE;
    bool trailing_sep = buf[len - 1] == b->tok_sep;
    JointSpan sp[J_PLACE_BUF_CAP], ps[J_PLACE_BUF_CAP];
    size_t nt = split_tokens_into(buf, len, b->tok_sep, sp, J_PLACE_BUF_CAP);
    if (nt == NONE || !nt) return NONE;
    size_t n_complete = trailing_sep ? nt : nt - 1;
    const size_t *part = trailing_sep ? NULL : buf + sp[n_complete].off;
    size_t part_len = trailing_sep ? 0 : sp[n_complete].len, pred = NONE, out_buf[J_PLACE_BUF_CAP];
    for (size_t s = 0; s < b->n_schema && pred == NONE; s++) {
        const JointSchema *sc = &b->schema[s];
        if (!sc->has_law || sc->first_pred_slot == NONE || n_complete < sc->first_pred_slot ||
            n_complete > sc->n_toks || sc->n_toks > J_PLACE_BUF_CAP) continue;
        bool match = true;
        for (size_t t = 0; t < n_complete && match; t++) {
            const JointSlot *sl = &sc->slot[t];
            const size_t *w = buf + sp[t].off;
            size_t wl = sp[t].len;
            if (sl->is_const) match = span_eq(w, wl, sl->pfx, sl->pfx_len), ps[t] = sp[t];
            else if (sl->is_keyval)
                match = has_prefix(w, wl, sl->pfx, sl->pfx_len),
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
    if (pred == NONE && b->n_tmpl) pred = predict_template_sym(j, buf, len);
    return pred;
}

/* ---- public API & Knower callbacks ---------------------------------------------------------- */

static void clear_place_bufs(JointBody *b) {
    for (size_t p = 0; p < b->n_place; p++) b->place[p].len = 0;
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
            while (i < pl->len && pl->buf[i] != b->rec_sep) i++;
            if (i >= pl->len) { pl->len = 0; continue; }
            st = ++i;
        }
        for (; i < pl->len; i++) {
            if (pl->buf[i] == b->rec_sep) {
                if (i > st) ingest_record(j, pl->buf + st, i - st);
                st = i + 1;
            }
        }
        size_t rem = (!was_full && pl->len > st) ? pl->len - st : 0;
        if (rem && st) memmove(pl->buf, pl->buf + st, rem * sizeof *pl->buf);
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
    if (!b->dirty) return;
    b->dirty = false;
    body_clear_laws(b);

    /* Phase 1: discover atomic 1-byte positional permutations & single-op ALU/group laws. */
    for (size_t s = 0; s < b->n_schema; s++) discover_moves_single(b, &b->schema[s], false);
    for (size_t s = 0; s < b->n_schema; s++) discover_alu_single(j, &b->schema[s]);

    /* Phase 2: compose 2-move direct/trace permutations & 2-op direct/trace ALU laws, then multi-byte moves. */
    for (size_t s = 0; s < b->n_schema; s++) discover_moves_composed(b, &b->schema[s]);
    for (size_t s = 0; s < b->n_schema; s++) discover_moves_single(b, &b->schema[s], true);
    for (size_t s = 0; s < b->n_schema; s++) discover_alu_direct_composed(b, &b->schema[s]);
    for (size_t s = 0; s < b->n_schema; s++) discover_alu_trace(b, &b->schema[s]);
    discover_templates(j);

    /* Compute earliest predicted slot & update summary counters. */
    size_t lp = 0, la = 0, lac = 0;
    for (size_t s = 0; s < b->n_schema; s++) {
        JointSchema *sc = &b->schema[s];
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
    j->laws_perm = lp, j->laws_alu = la, j->laws_action = lac, j->settled = (lp + la + lac + b->n_tmpl) > 0;
    rebuild_law_first_sym(j);
}

static void joint_enter_cb(void *self, size_t place) {
    CoupledJoint *j = self;
    if (!j || !j->body) return;
    j->body->cur_place = place;
    (void)place_at(j->body, place);
}

static void buffer_sym(CoupledJoint *j, size_t sym, bool learn) {
    if (!learn && j->h && j->h->turn_read && *j->h->turn_read) return;
    JointBody *b = j->body;
    size_t K = j->kinds;
    JointPlace *pl = place_at(b, b->cur_place);
    if (learn && sym < K) {
        if (b->pending_pred != NONE) {
            j->tries++;
            if (b->pending_pred == sym) j->hits++;
            b->pending_pred = NONE;
        }
        if (!b->sym_cnt[sym]++) b->n_seen++;
        if (pl->has_last && pl->last_sym < K) b->pair[pl->last_sym * K + sym]++;
        j->heard++;
        bool binder_ready = j->h && j->h->binder &&
            ((j->h->binder->any && j->h->binder->rest) || (j->h->binder->was_any && j->h->binder->was_rest));
        if (b->binary_skip && binder_ready) b->binary_skip = false;
        if (!b->raw_done && b->rec_sep == NONE && !b->binary_skip) {
            size_t pcap = b->n_place > 1 ? J_PLACE_BUF_CAP : J_RAW_CAP;
            if (pl->len < pcap) {
                pl->buf = room_for(pl->buf, &pl->cap, pl->len + 1, sizeof *pl->buf);
                pl->buf[pl->len++] = sym;
            }
            size_t min_h = b->n_place > 1 ? (J_RAW_CAP << 1) : (J_BYTE_KINDS << 1);
            if (!(j->heard & (j->heard - 1)) && j->heard >= min_h) {
                discover_delims(j);
                if (b->binary_skip) clear_place_bufs(b);
                else if (b->rec_sep != NONE && b->tok_sep != NONE) {
                    replay_all_places(j, false);
                    if (b->raw_done && b->dirty) joint_weigh(j);
                }
            }
            pl->last_sym = sym, pl->has_last = true;
            return;
        }
    }
    pl->last_sym = sym, pl->has_last = true;
    if (b->binary_skip || b->rec_sep == NONE) return;
    if (sym == b->rec_sep) {
        if (learn && pl->len) {
            if (!j->settled) {
                JointSpan *bsp = NULL;
                size_t bcap = 0;
                observe_bind_record(b, K, pl->buf, pl->len, &bsp, &bcap);
                free(bsp);
                if (b->bind_sym == NONE || !(j->frames & (J_BYTE_KINDS - 1))) {
                    size_t nb = select_bind_sym(j, b, K);
                    if (nb != NONE && nb != b->bind_sym) {
                        b->bind_sym = nb;
                        body_clear_schemas(b);
                    }
                }
            }
            ingest_record(j, pl->buf, pl->len);
            if (b->dirty && (!(j->frames & (j->frames - 1)) || !(j->frames & (J_RAW_CAP - 1)) ||
                             (j->frames <= (J_FOUR << J_TWO) && !(j->frames & J_TWO))))
                joint_weigh(j);
        }
        pl->len = 0;
        return;
    }
    if (pl->len < J_PLACE_BUF_CAP) {
        pl->buf = room_for(pl->buf, &pl->cap, pl->len + 1, sizeof *pl->buf);
        pl->buf[pl->len++] = sym;
    } else {
        pl->len = 0;
    }
}

static void joint_hear_cb(void *self, size_t sym) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body) return;
    buffer_sym(j, sym, true);
}

static void joint_follow_cb(void *self, size_t sym) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body) return;
    buffer_sym(j, sym, false);
}

static void joint_heed_cb(void *self, size_t sym) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body) return;
    buffer_sym(j, sym, false);
}

static void joint_rest_cb(void *self) {
    CoupledJoint *j = self;
    joint_reset(j);
}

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
    if (pred == NONE || pred >= n_sym) return false;
    /* Symmetric sharp deterministic tilt (identical across hear/ask/say — BoundaryDuality). */
    size_t peak = (size_t)1 << HOLD_FRACTION << HOLD_FRACTION;
    for (size_t x = 0; x < n_sym; x++) tilt[x] = x == pred ? peak : 0;
    *state = 0;
    if (!j->h || (!j->h->asking && !j->h->rollout_probe)) j->body->pending_pred = pred;
    return true;
}

static bool joint_says_at_cb(void *self, size_t place, size_t *tilt, size_t n_sym, size_t *state) {
    CoupledJoint *j = self;
    if (!j || !j->enabled || !j->body || !j->settled) return false;
    if (j->h && j->h->asking && j->h->turn_read && *j->h->turn_read) return false;
    size_t pred = predict_next_sym(j, place);
    if (pred == NONE || pred >= n_sym) return false;
    size_t peak = (size_t)1 << HOLD_FRACTION << HOLD_FRACTION;
    for (size_t x = 0; x < n_sym; x++) tilt[x] = x == pred ? peak : 0;
    *state = 0;
    return true;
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
    j->body = b;
}

void joint_free(CoupledJoint *j) {
    if (!j) return;
    JointBody *b = j->body;
    if (b) {
        body_clear_schemas(b);
        for (size_t p = 0; p < b->n_place; p++) free(b->place[p].buf);
        free(b->place);
        free(b->sym_cnt), free(b->pair), free(b->bind_in), free(b->bind_edge);
        free(b->bind_standalone), free(b->bind_kv_recs), free(b->bind_rec_hits);
        free(b->raw_ring), free(b->law_first_sym), free(b->tmpl_sep);
        prerequisites_free(&b->guard_law);
        recent_free(&b->guard_recent);
        free(b);
    }
    *j = (CoupledJoint){0};
}

void joint_reset(CoupledJoint *j) {
    if (!j || !j->body) return;
    JointBody *b = j->body;
    b->pending_pred = NONE;
    if (b->cur_place < b->n_place) b->place[b->cur_place].len = 0, b->place[b->cur_place].has_last = false;
}

Knower joint_knower(CoupledJoint *j) {
    return (Knower){.self = j, .hear = joint_hear_cb, .follow = joint_follow_cb, .rest = joint_rest_cb,
                    .says = joint_says_cb, .beside = false, .hers = true, .heed = joint_heed_cb,
                    .enter = joint_enter_cb, .holds = joint_holds_cb, .says_at = joint_says_at_cb};
}

static void io_words(Io *io, size_t **ptr, size_t *n) {
    io_size(io, n);
    if (!io->out) free(*ptr), *ptr = NULL;
    if (*n) io_fixed(io, ptr, *n, sizeof **ptr);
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
    io_bool(io, &b->binary_skip), io_bool(io, &b->dirty), io_bool(io, &b->raw_done);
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
        io_fixed(io, &b->pair, hold_product(K, K, "joint pair"), sizeof *b->pair);
        io_fixed(io, &b->bind_in, K, sizeof *b->bind_in);
        io_fixed(io, &b->bind_edge, K, sizeof *b->bind_edge);
    }
    io_words(io, &b->raw_ring, &b->raw_len);
    if (!io->out) b->raw_cap = b->raw_len;

    size_t np = b->n_place;
    io_size(io, &np);
    if (!io->out) {
        for (size_t p = 0; p < b->n_place; p++) free(b->place[p].buf);
        free(b->place), b->place = NULL, b->n_place = b->place_cap = 0;
        if (np) b->place = nought(np, sizeof *b->place), b->n_place = b->place_cap = np;
    }
    for (size_t p = 0; p < b->n_place; p++) {
        io_words(io, &b->place[p].buf, &b->place[p].len);
        if (!io->out) b->place[p].cap = b->place[p].len;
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
        if (!io->out && nr) sc->rec = nought(nr, sizeof *sc->rec), sc->n_rec = sc->rec_cap = nr;
        for (size_t r = 0; r < sc->n_rec; r++) {
            JointRec *rc = &sc->rec[r];
            io_words(io, &rc->bytes, &rc->bytes_len);
            if (!io->out) rc->tok = NULL;
            io_fixed(io, &rc->tok, sc->n_toks, sizeof *rc->tok);
        }
    }
    if (!io->out && b->raw_done && b->n_schema) {
        bool was_dirty = b->dirty, was_settled = j->settled;
        size_t lp = j->laws_perm, la = j->laws_alu, lac = j->laws_action;
        b->dirty = true;
        joint_weigh(j);
        b->dirty = was_dirty, j->settled = was_settled || b->n_tmpl > 0;
        j->laws_perm = lp, j->laws_alu = la, j->laws_action = lac;
    }
    if (!io->out) rebuild_law_first_sym(j);
}

void joint_snap_take(const CoupledJoint *j, JointSnap *snap) {
    *snap = (JointSnap){0};
    if (!j || !j->body) return;
    const JointBody *b = j->body;
    JointSnapBody *sb = nought(1, sizeof *sb);
    sb->cur_place = b->cur_place;
    sb->pending_pred = b->pending_pred;
    sb->hits = j->hits;
    sb->tries = j->tries;
    if (b->cur_place < b->n_place) {
        const JointPlace *pl = &b->place[b->cur_place];
        sb->active_len = pl->len;
        sb->active_buf = dup_words(pl->buf, pl->len);
        sb->last_sym = pl->last_sym;
        sb->has_last = pl->has_last;
    }
    snap->body = sb;
}

void joint_snap_restore(CoupledJoint *j, const JointSnap *snap) {
    if (!j || !j->body || !snap || !snap->body) return;
    JointBody *b = j->body;
    const JointSnapBody *sb = snap->body;
    b->cur_place = sb->cur_place;
    b->pending_pred = sb->pending_pred;
    j->hits = sb->hits;
    j->tries = sb->tries;
    JointPlace *pl = place_at(b, sb->cur_place);
    if (sb->active_len) {
        pl->buf = room_for(pl->buf, &pl->cap, sb->active_len, sizeof *pl->buf);
        memcpy(pl->buf, sb->active_buf, sb->active_len * sizeof *pl->buf);
    }
    pl->len = sb->active_len;
    pl->last_sym = sb->last_sym;
    pl->has_last = sb->has_last;
}

void joint_snap_free(JointSnap *snap) {
    if (!snap) return;
    if (snap->body) {
        free(snap->body->active_buf);
        free(snap->body);
    }
    *snap = (JointSnap){0};
}
