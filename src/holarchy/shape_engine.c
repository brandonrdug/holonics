/* shape_engine.c: Lifecycle, multi-rec_sep zero-ASCII discovery, parallel/serial Knower callbacks,
 * CutSR feedback, schema ingestion, compaction, byte-exact holon-state-2 IO, and snapshots.
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#include "holarchy/shape_internal.h"

bool sh_slot_is_fixed_var(const ShSchema *sc, size_t s, size_t min_w) {
    const ShSlot *sl = &sc->slot[s]; return !sl->is_const && sl->min_len == sl->max_len && sl->min_len >= min_w; }
size_t sh_split_tokens(const size_t *buf, size_t len, size_t sep1, size_t sep2, ShSpan *out, size_t max_out) {
    size_t n = 0, i = 0;
    while (i < len) { while (i < len && (buf[i] == sep1 || buf[i] == sep2)) i++; if (i == len) break; size_t st = i; while (i < len && buf[i] != sep1 && buf[i] != sep2) i++; if (n >= max_out) return NONE; out[n++] = (ShSpan){st, i - st}; }
    return n; }
size_t sh_split_tokens_dyn(const size_t *buf, size_t len, size_t sep1, size_t sep2, ShSpan **out, size_t *cap) {
    size_t n = 0, i = 0; if (!*cap) *out = NULL;
    while (i < len) { while (i < len && (buf[i] == sep1 || buf[i] == sep2)) i++; if (i == len) break; size_t st = i; while (i < len && buf[i] != sep1 && buf[i] != sep2) i++; *out = room_for(*out, cap, n + 1, sizeof **out), (*out)[n++] = (ShSpan){st, i - st}; }
    return n; }
bool sh_jb_any(const ShapeEngine *se) { return se->h && (se->h->binder_snap.live ? se->h->binder_snap.any : (se->h->binder && se->h->binder->any && se->h->binder->rest)); }
static bool jb_was_any(const ShapeEngine *se) { return se->h && (se->h->binder_snap.live ? se->h->binder_snap.was_any : (se->h->binder && se->h->binder->was_any && se->h->binder->was_rest)); }
size_t sh_jb_kinds(const ShapeEngine *se) { return !se->h ? 0 : (se->h->binder_snap.live ? se->h->binder_snap.kinds : (se->h->binder ? se->h->binder->kinds : 0)); }
static size_t jb_space(const ShapeEngine *se) { return !se->h ? NONE : (se->h->binder_snap.live ? se->h->binder_snap.space : (se->h->binder ? se->h->binder->space : NONE)); }
static bool jb_rest(const ShapeEngine *se, size_t s) { return se->h && (se->h->binder_snap.live ? (s < se->h->binder_snap.kinds && se->h->binder_snap.rest[s]) : (se->h->binder && se->h->binder->rest && s < se->h->binder->kinds && se->h->binder->rest[s])); }
bool sh_jb_sep(const ShapeEngine *se, size_t s) { return se->h && (se->h->binder_snap.live ? (s < se->h->binder_snap.kinds && se->h->binder_snap.sep[s]) : (se->h->binder && se->h->binder->sep && s < se->h->binder->kinds && se->h->binder->sep[s])); }
size_t sh_jb_bracket(const ShapeEngine *se, size_t s) { return !se->h ? 0 : (se->h->binder_snap.live ? (s < se->h->binder_snap.kinds ? se->h->binder_snap.bracket[s] : 0) : ((se->h->binder && se->h->binder->bracket && s < se->h->binder->kinds) ? se->h->binder->bracket(se->h->binder->bracket_of, s) : 0)); }
bool sh_is_rsep(const ShapeBody *b, size_t sym) { if (sym == NONE) return false; if (sym == b->rec_sep) return true; for (size_t i = 0; i < b->n_extra_rsep; i++) if (b->extra_rsep[i] == sym) return true; return false; }
static void slot_free(ShSlot *sl) { free(sl->pfx), free(sl->key), *sl = (ShSlot){0}; }
static void rec_free(ShRec *r) { free(r->bytes), free(r->tok), *r = (ShRec){0}; }
static void schema_free(ShSchema *sc) { for (size_t i = 0; i < sc->n_toks; i++) slot_free(&sc->slot[i]); for (size_t i = 0; i < sc->n_rec; i++) rec_free(&sc->rec[i]); free(sc->slot), free(sc->rec), free(sc->rec_ord), free(sc->perm), free(sc->alu), *sc = (ShSchema){0}; }
static void calls_free(ShapeBody *b) { for (size_t i = 0; i < b->n_calls; i++) free(b->calls[i].bytes), free(b->calls[i].prev_bytes), free(b->calls[i].prev2_bytes); free(b->calls), b->calls = NULL, b->n_calls = b->calls_cap = b->calls_seen = 0; if (b->call_pair_cnt) memset(b->call_pair_cnt, 0, SH_BYTE * SH_BYTE * sizeof *b->call_pair_cnt); }
static void body_clear_laws(ShapeBody *b) {
    for (size_t i = 0; i < b->n_tmpl; i++) sh_tmpl_free(&b->tmpl[i]); free(b->tmpl), b->tmpl = NULL, b->n_tmpl = b->tmpl_cap = 0;
    for (size_t i = 0; i < b->n_moves; i++) free(b->moves[i].sel), free(b->moves[i].pi); free(b->moves), b->moves = NULL, b->n_moves = b->moves_cap = 0;
    for (size_t i = 0; i < b->n_alpha; i++) sh_alpha_free(&b->alpha[i]); free(b->alpha), b->alpha = NULL, b->n_alpha = b->alpha_cap = 0;
    for (size_t i = 0; i < b->n_canon; i++) sh_canon_free(&b->canon[i]); free(b->canon), b->canon = NULL, b->n_canon = b->canon_cap = 0;
    for (size_t i = 0; i < b->n_ops; i++) sh_op_free(&b->ops[i]); free(b->ops), b->ops = NULL, b->n_ops = b->ops_cap = 0;
    for (size_t i = 0; i < b->n_defs; i++) sh_def_free(&b->defs[i]); free(b->defs), b->defs = NULL, b->n_defs = b->defs_cap = 0;
    for (size_t i = 0; i < b->n_schema; i++)
        b->schema[i].n_perm = b->schema[i].n_alu = 0, b->schema[i].has_law = b->schema[i].has_tmpl = false, b->schema[i].first_pred_slot = NONE;
    prerequisites_free(&b->guard_law), b->guard_law.kind = PRIOR_SINGLE; recent_free(&b->guard_recent), b->prev_op_hash = 0, b->law_any_free_first = false, b->n_law_schemas = b->n_law_idx = 0; }
static void body_clear_schemas(ShapeBody *b) {
    body_clear_laws(b); for (size_t i = 0; i < b->n_schema; i++) schema_free(&b->schema[i]);
    free(b->schema), b->schema = NULL, b->n_schema = b->schema_cap = 0, memset(b->sc_nt, 0, sizeof b->sc_nt); }
static inline void pl_mask_add(span m[BC_MASK_W], size_t sym) { if (sym < SH_BYTE) m[sym / SPAN_PLACES] |= (span)1 << (sym % SPAN_PLACES); }
static inline void pl_mask_rebuild(span m[BC_MASK_W], const size_t *buf, size_t len) {
    memset(m, 0, BC_MASK_W * sizeof *m); for (size_t i = 0; i < len; i++) pl_mask_add(m, buf[i]); }
static inline void pl_clear_cur(ShapePlace *pl) { pl->len = 0, memset(pl->sym_mask, 0, sizeof pl->sym_mask); }
static inline void pl_clear_prev(ShapePlace *pl) { pl->prev_len = pl->prev2_len = 0, pl->paired_miss_gen = 0, memset(pl->prev_mask, 0, sizeof pl->prev_mask); }
static inline void pl_push(ShapePlace *pl, size_t sym) {
    pl_mask_add(pl->sym_mask, sym);
    if (!pl->buf && pl->len < SH_INLINE_CAP) { pl->ibuf[pl->len++] = sym; return; }
    if (!pl->buf) { pl->buf = room_for(pl->buf, &pl->cap, pl->len + 1, sizeof *pl->buf); if (pl->len) memcpy(pl->buf, pl->ibuf, pl->len * sizeof *pl->buf); }
    else pl->buf = room_for(pl->buf, &pl->cap, pl->len + 1, sizeof *pl->buf); pl->buf[pl->len++] = sym;
}
static inline void pl_copy_in(ShapePlace *pl, const size_t *src, size_t len) {
    if (!len) { pl_clear_cur(pl); return; }
    pl_mask_rebuild(pl->sym_mask, src, len);
    if (len <= SH_INLINE_CAP && !pl->buf) { memcpy(pl->ibuf, src, len * sizeof *src); pl->len = len; return; }
    pl->buf = room_for(pl->buf, &pl->cap, len, sizeof *pl->buf), memcpy(pl->buf, src, len * sizeof *src), pl->len = len; }
static ShapePlace *place_at(ShapeBody *b, size_t p) {
    if (p >= b->n_place) b->place = nought_for(b->place, &b->place_cap, p + 1, sizeof *b->place), b->n_place = p + 1; return &b->place[p];
}
static bool buf_has_sym(const size_t *buf, size_t len, size_t sym) {
    if (sym == NONE) return false; for (size_t i = 0; i < len; i++) if (buf[i] == sym) return true;
    return false; }

/* ---- Zero-ASCII delimiter, multi-rec_sep, and binder discovery ------------------------------ */
static size_t pick_tok_sep(const ShapeEngine *se, size_t K, size_t rsep, size_t *out_sc) {
    const ShapeBody *b = se->body; if (out_sc) *out_sc = 0;
    if (rsep == NONE) return NONE;
    /* Per-record multiplicity from buffered calls or place[0] so mixed corpora still find ' '! */
    size_t in_rec[SH_BYTE] = {0}, multi_rec[SH_BYTE] = {0};
    for (size_t i = 0; i < b->n_calls; i++) {
        size_t rc[SH_BYTE] = {0};
        for (size_t k = 0; k < b->calls[i].len; k++) if (b->calls[i].bytes[k] < SH_BYTE) rc[b->calls[i].bytes[k]]++;
        for (size_t s = 0; s < SH_BYTE; s++) if (rc[s]) { in_rec[s]++; if (rc[s] >= SH_TWO) multi_rec[s]++; }
    }
    if (!b->n_calls && b->n_place) {
        for (size_t p = 0; p < b->n_place; p++) {
            const size_t *bf = sh_pl_cbuf(&b->place[p]); size_t ln = b->place[p].len, rc[SH_BYTE] = {0};
            for (size_t i = 0; i <= ln; i++) {
                if (i == ln || bf[i] == rsep) {
                    for (size_t s = 0; s < SH_BYTE; s++) if (rc[s]) { in_rec[s]++; if (rc[s] >= SH_TWO) multi_rec[s]++; rc[s] = 0; }
                } else if (bf[i] < SH_BYTE) rc[bf[i]]++;
            }
        }
    }
    size_t best = NONE, best_sc = 0;
    for (size_t s = 0; s < K && s < SH_BYTE; s++) {
        size_t c = b->sym_cnt[s]; if (s == rsep || c < SH_FOUR || b->pair[s * K + s] * SH_FOUR >= c) continue;
        if (multi_rec[s] < SH_TWO || multi_rec[s] * SH_TWO < in_rec[s]) continue; size_t bd = 0, fd = 0;
        for (size_t x = 0; x < K; x++) if (x != s) { if (b->pair[x * K + s]) bd++; if (b->pair[s * K + x]) fd++; }
        if (bd < SH_TWO || fd < SH_TWO) continue; size_t sc = multi_rec[s] * bd * fd;
        if (sc > best_sc) best = s, best_sc = sc; }
    if (out_sc) *out_sc = best_sc; return best;
}
static void find_br_mask(const ShapePlace *pls, size_t np, bool in_br[SH_BYTE], size_t *bo_out, size_t *bc_out) {
    size_t cnt[SH_BYTE] = {0}, bo = NONE, bc = NONE; FieldWide bh = 0;
    for (size_t p = 0; p < np; p++) {
        const size_t *buf = sh_pl_cbuf(&pls[p]); for (size_t i = 0; i < pls[p].len; i++) if (buf[i] < SH_BYTE) cnt[buf[i]]++;
    }
    for (size_t o = 0; o < SH_BYTE; o++) if (cnt[o] >= SH_FOUR)
        for (size_t c = 0; c < SH_BYTE; c++) if (c != o && cnt[c] >= SH_FOUR && cnt[o] * SH_FOUR >= cnt[c] * SH_THREE && cnt[c] * SH_FOUR >= cnt[o] * SH_THREE) {
            size_t sin = 0, sout = 0, ic[SH_BYTE] = {0}, in_all[SH_BYTE] = {0}, out_cnt[SH_BYTE] = {0}, ok_c = 0, act_c = 0, tot_o = 0; bool out_s[SH_BYTE] = {0};
            for (size_t p = 0; p < np; p++) {
                const size_t *buf = sh_pl_cbuf(&pls[p]); size_t len = pls[p].len, d = 0, ps = 0, po = 0, pic[SH_BYTE] = {0}, pia[SH_BYTE] = {0}, poc[SH_BYTE] = {0}, po_c = 0;
                bool ok = true, saw = false, seen_o = false, pos[SH_BYTE] = {0};
                for (size_t i = 0; i < len && ok; i++) {
                    size_t x = buf[i];
                    if (x == o) d++, po_c++, saw = seen_o = true;
                    else if (x == c) { saw = true; if (!seen_o) continue; if (!d) ok = false; else d--; }
                    else if (seen_o && d) {
                        ps++; if (d == 1 && x < SH_BYTE) pia[x]++;
                        if (d == 1 && x < SH_BYTE && (!i || buf[i - 1] != o) && (i + 1 >= len || buf[i + 1] != c) && (!i || buf[i - 1] != x) && (i + 1 >= len || buf[i + 1] != x)) pic[x]++;
                    } else if (seen_o) { po++; if (x < SH_BYTE) pos[x] = true, poc[x]++; }
                }
                if (saw) act_c++;
                if (saw && ok) {
                    ok_c++, sin += ps, sout += po, tot_o += po_c;
                    for (size_t x = 0; x < SH_BYTE; x++) { ic[x] += pic[x], in_all[x] += pia[x], out_cnt[x] += poc[x]; if (pos[x]) out_s[x] = true; }
                }
            }
            if (!ok_c || ok_c * SH_FOUR < act_c * SH_THREE || sin * SH_TWO >= sout) continue; size_t best_in = 0; bool bad_ov = false;
            for (size_t x = 0; x < SH_BYTE; x++) {
                if (!out_s[x] && ic[x] > best_in) best_in = ic[x];
                if (out_cnt[x] * SH_TWO >= tot_o && in_all[x] * SH_FOUR >= tot_o * SH_THREE) bad_ov = true; }
            if (bad_ov) continue;
            if (best_in >= SH_TWO && best_in * SH_FOUR >= tot_o * SH_THREE) {
                FieldWide sc = (FieldWide)(best_in * SH_FOUR + tot_o); if (sc > bh) bo = o, bc = c, bh = sc;
            }
        }
    *bo_out = bo, *bc_out = bc;
    if (bo != NONE) {
        size_t ic[SH_BYTE] = {0}, oc[SH_BYTE] = {0}; in_br[bo] = in_br[bc] = true;
        for (size_t p = 0; p < np; p++) { const size_t *buf = sh_pl_cbuf(&pls[p]); size_t len = pls[p].len, d = 0; bool seen_o = false;
            for (size_t i = 0; i < len; i++) {
                if (buf[i] == bo) d++, seen_o = true; else if (buf[i] == bc) { if (seen_o && d) d--; }
                else if (buf[i] < SH_BYTE) { if (seen_o && d) ic[buf[i]]++; else oc[buf[i]]++; } } }
        for (size_t x = 0; x < SH_BYTE; x++) if (ic[x] > oc[x]) in_br[x] = true; }
}
static size_t score_rsep_struct(const ShapePlace *pls, size_t np, size_t s, size_t tsep, size_t K, const size_t *pair, const bool in_br[SH_BYTE], size_t bo, size_t bc, size_t *fp_out) {
    if (!np || s >= SH_BYTE || in_br[s] || (pls[0].len && sh_pl_cbuf(&pls[0])[0] == s)) return 0;
    size_t cnt = 0, max_r = 0, sa_c = 0, tot_len = 0, min_na = NONE, max_na = 0, fpos = NONE, bd = 0, nr = 0; const size_t *rp[SH_BYTE]; size_t rl[SH_BYTE];
    for (size_t p = 0; p < np; p++) {
        const size_t *buf = sh_pl_cbuf(&pls[p]); size_t len = pls[p].len, run = 0, prev_p = NONE, st = p ? NONE : 0; tot_len += len;
        for (size_t i = 0; i < len; i++) {
            if (buf[i] == s) {
                if (p == 0 && fpos == NONE) fpos = i;
                if (prev_p != NONE) {
                    size_t g = i - prev_p; if (g == 1) sa_c++;
                    else { if (min_na == NONE || g < min_na) min_na = g; if (g > max_na) max_na = g; }
                }
                if (st != NONE && i > st && nr < SH_BYTE) rp[nr] = buf + st, rl[nr++] = i - st; st = i + 1, prev_p = i, cnt++, run++; if (run > max_r) max_r = run;
            } else run = 0;
        }
        if (p + 1 == np && st != NONE && len > st && nr < SH_BYTE) rp[nr] = buf + st, rl[nr++] = len - st; }
    if (!tot_len || cnt < SH_FOUR || sa_c * SH_TWO >= cnt || cnt * SH_BYTE < tot_len || nr < SH_THREE) return 0;
    for (size_t x = 0; x < K; x++) if (x != s && pair[x * K + s]) bd++; if (bd < SH_TWO) return 0;
    if (fp_out) *fp_out = fpos == NONE ? tot_len : fpos;
    size_t rc[SH_BYTE] = {0}, oc[SH_BYTE] = {0}, ec[SH_BYTE] = {0}, sa[SH_BYTE] = {0}, ll[SH_BYTE] = {0}, rln[SH_BYTE] = {0};
    for (size_t r = 0; r < nr; r++) {
        size_t cr[SH_BYTE] = {0}, lp[SH_BYTE] = {0}, ln = rl[r]; const size_t *rb = rp[r];
        for (size_t i = 0; i < ln; i++) {
            size_t x = rb[i]; if (x >= SH_BYTE || x == tsep || x == bo || x == bc || in_br[x]) continue; cr[x]++, lp[x] = i; if (!i || i + 1 == ln) ec[x]++; if (i && rb[i - 1] == x) sa[x]++;
        }
        for (size_t x = 0; x < SH_BYTE; x++) if (cr[x]) { rc[x]++; if (cr[x] == 1) oc[x]++, ll[x] += lp[x], rln[x] += ln > lp[x] + 1 ? ln - lp[x] - 1 : 0; }
    }
    size_t t1 = 0, t2 = 0;
    for (size_t x = 0; x < SH_BYTE; x++) {
        bool rat = oc[x] * SH_FOUR >= rc[x] * SH_THREE || (oc[x] * SH_TWO >= rc[x] && oc[x] * SH_FOUR >= nr);
        if (oc[x] < SH_TWO || ec[x] * SH_SIXTEEN > rc[x] || sa[x] * SH_SIXTEEN > rc[x] || !rat || oc[x] * SH_EIGHT < nr || ll[x] * SH_TWO < rln[x] * SH_THREE) continue;
        if (oc[x] > t1) t2 = t1, t1 = oc[x]; else if (oc[x] > t2) t2 = oc[x]; }
    size_t trig_h = t1 + t2, ph = 0, br_ok = 0;
    if (max_r == SH_TWO && bo != NONE && bc != NONE) for (size_t r = 0; r + 1 < nr; r++) {
        size_t l0 = rl[r], l1 = rl[r + 1]; if (l0 < SH_THREE || !l1 || l1 * SH_TWO > l0) continue; size_t po = NONE, pc = NONE;
        for (size_t i = 0; i < l0; i++) { if (rp[r][i] == bo && po == NONE) po = i; else if (rp[r][i] == bc) pc = i; }
        if (po != NONE && pc != NONE && po > 0 && pc > po + 1 && pc + 1 == l0) br_ok++; }
    if (br_ok >= SH_FOUR || (br_ok >= SH_TWO && br_ok * SH_FOUR >= nr)) ph = br_ok * SH_TWO; size_t sc = trig_h + ph;
    if (!sc) return 0;
    if (max_na && min_na != NONE && max_na <= min_na * SH_TWO) sc <<= 1;
    size_t llast = pls[np - 1].len ? sh_pl_cbuf(&pls[np - 1])[pls[np - 1].len - 1] : NONE; return sc * SH_SIXTEEN + (llast == s ? SH_EIGHT : 0) + (bd > SH_EIGHT ? SH_EIGHT : bd); }
static size_t pick_tok_sep_buf(const ShapePlace *pls, size_t np, size_t K, size_t rsep, const size_t *sym_cnt, const size_t *pair) {
    size_t in_rec[SH_BYTE] = {0}, multi_rec[SH_BYTE] = {0};
    for (size_t p = 0; p < np; p++) {
        const size_t *bf = sh_pl_cbuf(&pls[p]); size_t ln = pls[p].len, rc[SH_BYTE] = {0};
        for (size_t i = 0; i <= ln; i++) {
            if (i == ln || bf[i] == rsep) {
                for (size_t s = 0; s < SH_BYTE; s++) if (rc[s]) { in_rec[s]++; if (rc[s] >= SH_TWO) multi_rec[s]++; rc[s] = 0; }
            } else if (bf[i] < SH_BYTE) rc[bf[i]]++;
        }
    }
    size_t best = NONE, bsc = 0;
    for (size_t s = 0; s < K && s < SH_BYTE; s++) {
        if (s == rsep || pair[s * K + s] * SH_FOUR >= sym_cnt[s] || multi_rec[s] < SH_TWO || multi_rec[s] * SH_TWO < in_rec[s]) continue; size_t bd = 0, fd = 0;
        for (size_t x = 0; x < K; x++) if (x != s) { if (pair[x * K + s]) bd++; if (pair[s * K + x]) fd++; }
        if (bd < SH_TWO || fd < SH_TWO) continue; size_t sc = multi_rec[s] * bd * fd; if (sc > bsc) best = s, bsc = sc;
    }
    return best; }
static void discover_delims(ShapeEngine *se) {
    ShapeBody *b = se->body; size_t K = se->kinds; if (!K || b->n_seen < SH_TWO || se->heard < (b->n_seen * SH_FOUR)) return;
    size_t active_seen = 0, act_div = SH_BYTE << SH_TWO;
    for (size_t s = 0; s < K; s++)
        if (b->sym_cnt[s] >= SH_FOUR && (se->heard < SH_RAW_CAP || b->sym_cnt[s] * act_div >= se->heard)) active_seen++;
    size_t min_rc = se->heard / act_div; if (min_rc < SH_FOUR) min_rc = SH_FOUR; size_t best_rec = NONE, best_tok = NONE, sp_now = jb_space(se);
    if (se->line_hint != NONE && se->line_hint < K && b->sym_cnt[se->line_hint] >= SH_FOUR) best_rec = se->line_hint, best_tok = pick_tok_sep(se, K, best_rec, NULL);
    else if ((b->n_seen <= (SH_BYTE >> 1) || active_seen <= (SH_BYTE >> 1)) && b->n_place) {
        size_t slen = 0; for (size_t p = 0; p < b->n_place; p++) slen += b->place[p].len;
        if (slen >= SH_SIXTEEN) {
            size_t bsc = 0, bfp = 0, bo = NONE, bc = NONE; bool in_br[SH_BYTE] = {0};
            find_br_mask(b->place, b->n_place, in_br, &bo, &bc);
            for (size_t s = 0; s < K && s < SH_BYTE; s++) {
                if (b->sym_cnt[s] < SH_FOUR || in_br[s]) continue;
                size_t fp = 0, tcand = pick_tok_sep_buf(b->place, b->n_place, K, s, b->sym_cnt, b->pair); size_t sc = score_rsep_struct(b->place, b->n_place, s, tcand, K, b->pair, in_br, bo, bc, &fp);
                if (sc > bsc || (sc && sc == bsc && fp > bfp)) best_rec = s, best_tok = tcand, bsc = sc, bfp = fp; }
        }
    }
    if (best_rec == NONE && (sh_jb_any(se) || jb_was_any(se)) && sp_now != NONE && sp_now < K) {
        size_t rk = sh_jb_kinds(se) < K ? sh_jb_kinds(se) : K, best_c = 0;
        for (size_t s = 0; s < rk; s++)
            if (s != sp_now && jb_rest(se, s) && b->sym_cnt[s] >= min_rc && b->sym_cnt[s] > best_c) best_rec = s, best_c = b->sym_cnt[s];
        if (best_rec != NONE && b->sym_cnt[sp_now] >= min_rc) best_tok = sp_now; else best_rec = NONE; }
    if (best_rec == NONE && (b->n_seen <= (SH_BYTE >> 1) || active_seen <= (SH_BYTE >> 1))) {
        size_t dom_tok = NONE, dom_tc = 0;
        for (size_t s = 0; s < K; s++) {
            if (!b->sym_cnt[s] || b->pair[s * K + s] * SH_TWO >= b->sym_cnt[s]) continue; size_t bd = 0, fd = 0;
            for (size_t x = 0; x < K; x++) if (x != s) { if (b->pair[x * K + s]) bd++; if (b->pair[s * K + x]) fd++; }
            if (bd >= SH_TWO && fd >= SH_TWO && (dom_tok == NONE || b->sym_cnt[s] > dom_tc)) dom_tok = s, dom_tc = b->sym_cnt[s]; }
        if (dom_tok != NONE && b->n_place) {
            size_t alt_sc = 0, back_sc = 0, alt = pick_tok_sep(se, K, dom_tok, &alt_sc);
            if (alt != NONE) { (void)pick_tok_sep(se, K, alt, &back_sc); if (alt_sc > back_sc) dom_tok = alt; }
        }
        FieldWide best_rn = 0, best_rd = 1;
        for (size_t s = 0; s < K; s++) {
            size_t c = b->sym_cnt[s]; if (s == dom_tok || c < SH_FOUR || c * (SH_BYTE >> 1) < se->heard) continue; size_t bb = b->pair[s * K + s]; if ((bb << 1) >= c) continue;
            size_t bd = 0, fd = 0, mb = 0, mf = 0, cn = c - bb; FieldWide p_rev = 0;
            for (size_t x = 0; x < K; x++) if (x != s) {
                size_t lc = b->pair[x * K + s], rc = b->pair[s * K + x]; if (lc) bd++; if (rc) fd++; if (lc > mb) mb = lc; if (rc > mf) mf = rc;
                if (rc && x != dom_tok && b->sym_cnt[x]) p_rev += (((FieldWide)rc * rc) << HOLD_FRACTION) / b->sym_cnt[x]; }
            if (bd < SH_TWO || !p_rev || bd < fd || (dom_tok != NONE && (b->pair[s * K + dom_tok] << 1) >= cn) || (mf << SH_TWO) < cn) continue;
            if (fd < SH_TWO) {
                size_t pf = NONE, pfc = 0, pbd = 0, pfd = 0; for (size_t x = 0; x < K; x++) if (x != s && x != dom_tok && b->pair[s * K + x] > pfc) pfc = b->pair[s * K + x], pf = x;
                if (pf == NONE || (pfc << SH_TWO) < cn * SH_THREE || b->sym_cnt[pf] < c || b->pair[pf * K + pf] * SH_TWO >= b->sym_cnt[pf]) continue;
                for (size_t x = 0; x < K; x++) if (x != pf) { if (b->pair[x * K + pf]) pbd++; if (b->pair[pf * K + x]) pfd++; }
                if (pbd < SH_TWO || pfd < SH_TWO || (dom_tok != NONE && (b->pair[pf * K + dom_tok] << 1) >= b->sym_cnt[pf] - b->pair[pf * K + pf])) continue; }
            size_t bsp_q = (size_t)(((FieldWide)(cn > mb ? cn - mb : 1) << HOLD_FRACTION) / cn);
            size_t mf_q = (size_t)(((FieldWide)mf << HOLD_FRACTION) / cn), freq_q = (size_t)(((FieldWide)c << HOLD_FRACTION) / (se->heard ? se->heard : 1)); size_t rtp_q = (size_t)(p_rev / cn);
            FieldWide num = (((FieldWide)bd * bd * bsp_q * mf_q * freq_q) >> HOLD_FRACTION) * rtp_q * rtp_q, den = (FieldWide)fd * fd;
            if (best_rec == NONE || num * best_rd > best_rn * den) best_rec = s, best_rn = num, best_rd = den; }
        if (best_rec != NONE) best_tok = pick_tok_sep(se, K, best_rec, NULL); }
    if (best_rec == NONE) {
        if (active_seen > (SH_BYTE >> 1) && b->rec_sep == NONE && se->heard >= (SH_RAW_CAP << SH_TWO) && !sh_jb_any(se)) b->binary_skip = true; return;
    }
    bool changed = b->rec_sep != best_rec || b->tok_sep != best_tok; b->rec_sep = best_rec, b->tok_sep = best_tok; if (b->bc.primary_rec_sep == NONE) b->bc.primary_rec_sep = best_rec;
    if (b->bc.primary_tok_sep == NONE) b->bc.primary_tok_sep = best_tok;
    if (changed) { b->bind_settled = false; if (b->n_schema) body_clear_schemas(b); }
}
static void record_call_tsep(ShapeBody *b, size_t heard, const size_t *prev2, size_t p2len, const size_t *prev, size_t plen, const size_t *buf, size_t len, size_t rsep, size_t tsep_hint);
static void ingest_with_prev_tsep(ShapeEngine *se, ShapePlace *pl, const size_t *buf, size_t len, size_t rsep, size_t tsep_hint);
static size_t rsep_tok_sep(const ShapeBody *b, size_t rsep) {
    if (rsep == b->rec_sep) return b->tok_sep;
    for (size_t i = 0; i < b->n_calls; i++) if (b->calls[i].rec_sep == rsep) return b->calls[i].tok_sep;
    return NONE; }
static bool is_primary_trig(const ShapeBody *b, size_t x) {
    if (x == b->bind_sym || x == b->tok_sep || sh_is_rsep(b, x)) return true;
    for (size_t c = 0; c < b->bc.n_codecs; c++) { const CodecEntry *cd = &b->bc.codec[c]; if (cd->rec_sep != b->rec_sep) continue;
        if (cd->bind_sym == x || cd->open_br == x || cd->close_br == x || cd->pipe_sep == x || cd->step_sep == x) return true;
        for (size_t t = 0; t < cd->n_trig; t++) if (cd->trig[t].len == 1 && cd->trig[t].bytes[0] == x) return true; }
    return false; }
static size_t score_local_trig(const ShapeBody *b, const size_t *buf, size_t len, size_t sep, size_t lt, bool eof) {
    size_t oc[SH_BYTE] = {0}, rc[SH_BYTE] = {0}, ec[SH_BYTE] = {0}, sa[SH_BYTE] = {0}, ll[SH_BYTE] = {0}, rl[SH_BYTE] = {0}, rd[SH_BYTE][SH_EIGHT] = {{0}};
    size_t xr1[SH_BYTE], cr[SH_BYTE] = {0}, lp[SH_BYTE] = {0}, ru[SH_BYTE], n_long = 0, st = 0; bool xr2[SH_BYTE] = {0}, is_tr[SH_BYTE] = {0};
    for (size_t x = 0; x < SH_BYTE; x++) xr1[x] = NONE;
    for (size_t i = 0; i <= len; i++) {
        if (i < len && buf[i] != sep) continue;
        if (i == len && !eof) break;
        if (i > st && i - st >= SH_THREE) {
            size_t rlen = i - st, nru = 0; n_long++;
            for (size_t k = 0; k < rlen; k++) {
                size_t x = buf[st + k]; if (x >= SH_BYTE) continue;
                if (!cr[x]++) ru[nru++] = x; lp[x] = k; if (!k || k + 1 == rlen) ec[x]++; if (k && buf[st + k - 1] == x) sa[x]++; }
            for (size_t j = 0; j < nru; j++) {
                size_t x = ru[j]; rc[x]++;
                if (cr[x] == 1) {
                    size_t p = lp[x], d = rlen - 1 - p; oc[x]++, ll[x] += p, rl[x] += d; if (d < SH_EIGHT) rd[x][d]++;
                    if (p + 1 < rlen) { size_t rb = buf[st + p + 1]; if ((rb == lt || rb == b->tok_sep) && p + SH_TWO < rlen) rb = buf[st + p + SH_TWO]; if (rb < SH_BYTE) { if (xr1[x] == NONE) xr1[x] = rb; else if (xr1[x] != rb) xr2[x] = true; } } }
                cr[x] = 0; } }
        st = i + 1; }
    if (!n_long) return 0; bool any = false;
    for (size_t x = 0; x < SH_BYTE; x++) {
        if (x == sep || !xr2[x] || is_primary_trig(b, x) || oc[x] < SH_TWO || ec[x] || sa[x] || oc[x] * SH_TWO < rc[x] || ll[x] * SH_TWO < rl[x] * SH_THREE) continue;
        size_t t1 = 0, t2 = 0;
        for (size_t q = 0; q < SH_EIGHT; q++) { if (rd[x][q] > t1) t2 = t1, t1 = rd[x][q]; else if (rd[x][q] > t2) t2 = rd[x][q]; }
        if ((t1 + t2) * SH_FOUR >= oc[x] * SH_THREE && (oc[x] >= SH_FOUR || t1 == oc[x])) is_tr[x] = any = true; }
    if (!any) return 0; size_t cov = 0; st = 0;
    for (size_t i = 0; i <= len; i++) {
        if (i < len && buf[i] != sep) continue;
        if (i == len && !eof) break;
        if (i > st && i - st >= SH_THREE) {
            size_t rlen = i - st, nru = 0;
            for (size_t k = 0; k < rlen; k++) { size_t x = buf[st + k]; if (x < SH_BYTE) { if (!cr[x]++) ru[nru++] = x; lp[x] = k; } }
            for (size_t k = 1; k + 1 < rlen; k++) { size_t x = buf[st + k]; if (x < SH_BYTE && is_tr[x] && cr[x] == 1 && rlen - 1 - lp[x] < SH_EIGHT) { cov++; break; } }
            for (size_t j = 0; j < nru; j++) cr[ru[j]] = 0; }
        st = i + 1; }
    return cov * SH_FOUR >= n_long * SH_THREE ? cov : 0; }
static size_t pick_tok_sep_span(const size_t *buf, size_t len, size_t rsep) {
    size_t cnt[SH_BYTE] = {0}, sa[SH_BYTE] = {0}, in_r[SH_BYTE] = {0}, mu_r[SH_BYTE] = {0}, rc[SH_BYTE] = {0}, ru[SH_BYTE], nru = 0, best = NONE, bsc = 0;
    bool prev_b[SH_BYTE][SH_BYTE] = {{0}}, next_b[SH_BYTE][SH_BYTE] = {{0}};
    for (size_t i = 0; i <= len; i++) {
        if (i == len || buf[i] == rsep) { for (size_t j = 0; j < nru; j++) { size_t s = ru[j]; in_r[s]++; if (rc[s] >= SH_TWO) mu_r[s]++; rc[s] = 0; } nru = 0; }
        else if (buf[i] < SH_BYTE) {
            size_t x = buf[i]; cnt[x]++; if (!rc[x]++) ru[nru++] = x;
            if (i && buf[i - 1] != rsep && buf[i - 1] < SH_BYTE) { if (buf[i - 1] == x) sa[x]++; else prev_b[x][buf[i - 1]] = next_b[buf[i - 1]][x] = true; } } }
    for (size_t s = 0; s < SH_BYTE; s++) {
        if (s == rsep || cnt[s] < SH_FOUR || sa[s] * SH_FOUR >= cnt[s] || mu_r[s] < SH_TWO || mu_r[s] * SH_TWO < in_r[s]) continue;
        size_t bd = 0, fd = 0; for (size_t x = 0; x < SH_BYTE; x++) { if (prev_b[s][x]) bd++; if (next_b[s][x]) fd++; }
        if (bd >= SH_TWO && fd >= SH_TWO && mu_r[s] * bd * fd > bsc) best = s, bsc = mu_r[s] * bd * fd; }
    return best; }
/* Detect a ciphered/secondary rec_sep inside an unsplit buffer (e.g. S_256 block after ASCII block). */
static bool discover_extra_rsep(ShapeEngine *se, ShapePlace *pl, bool eof) {
    ShapeBody *b = se->body; size_t len = pl->len, min_len = eof ? (SH_FOUR * SH_THREE) : SH_BYTE;
    bool small_eof = eof && len < (SH_BYTE >> 1);
    size_t min_c = small_eof ? SH_TWO : SH_MIN_SUP, min_nl = small_eof ? SH_TWO : SH_EIGHT;
    size_t call_lim = hold_product(hold_places(se->heard + 1), SH_BYTE << 1, "shape calls"); if (call_lim < (SH_RAW_CAP >> 1)) call_lim = SH_RAW_CAP >> 1;
    if (len < min_len || b->n_extra_rsep >= SH_MAX_RSEPS || b->n_calls >= call_lim) return false;
    const size_t *buf = sh_pl_cbuf(pl); size_t scan = len < (SH_BYTE << 1) ? len : (SH_BYTE << 1); bool seof = eof && scan == len;
    if (buf_has_sym(buf, scan, b->rec_sep)) return false;
    bool in_br[SH_BYTE] = {0}; size_t bo = NONE, bc = NONE;
    ShapePlace tmp_pl = *pl; tmp_pl.len = scan;
    find_br_mask(&tmp_pl, 1, in_br, &bo, &bc);
    size_t cnt[SH_BYTE] = {0}, sadj[SH_BYTE] = {0}, fpos[SH_BYTE], best = NONE, best_sc = 0, best_fp = 0, top1 = NONE, top2 = NONE;
    for (size_t i = 0; i < SH_BYTE; i++) fpos[i] = NONE;
    for (size_t i = 0; i < scan; i++) { size_t x = buf[i]; if (x >= SH_BYTE) continue; if (!cnt[x]++) fpos[x] = i; if (i && buf[i] == buf[i - 1]) sadj[x]++; }
    for (size_t x = 0; x < SH_BYTE; x++) if (cnt[x]) { if (top1 == NONE || cnt[x] > cnt[top1]) top2 = top1, top1 = x; else if (top2 == NONE || cnt[x] > cnt[top2]) top2 = x; }
    for (size_t s = 0; s < SH_BYTE; s++) {
        if (sh_is_rsep(b, s) || s == bo || s == bc || in_br[s] || cnt[s] < min_c || sadj[s] * SH_TWO >= cnt[s] || buf[0] == s || (small_eof && buf[len - 1] != s)) continue;
        bool ls[SH_BYTE] = {0}, rs[SH_BYTE] = {0}; size_t ld = 0, rd = 0, st = 0, nr = 0, ns = 0, nl = 0, min_lg = scan, max_g = 0;
        for (size_t i = 0; i <= scan; i++) {
            if (i < scan && buf[i] != s) continue;
            if (i == scan && !seof) break;
            if (i > st) { size_t g = i - st; nr++; if (g < SH_THREE) ns++; else { nl++; if (g < min_lg) min_lg = g; } if (g > max_g) max_g = g; }
            if (i < scan) {
                if (i && buf[i - 1] != s && buf[i - 1] < SH_BYTE && !ls[buf[i - 1]]) ls[buf[i - 1]] = true, ld++;
                if (i + 1 < scan && buf[i + 1] != s && buf[i + 1] < SH_BYTE && !rs[buf[i + 1]]) rs[buf[i + 1]] = true, rd++; }
            st = i + 1; }
        if (nl < min_nl || ns * SH_TWO > nr || (ns && min_lg < SH_FOUR) || max_g > (min_lg << SH_THREE) || max_g > (SH_BYTE >> 1)) continue;
        if (!ld || (cnt[s] >= SH_MIN_SUP && (!rd || ld + rd < SH_THREE))) continue;
        size_t cov = score_local_trig(b, buf, scan, s, s == top1 ? top2 : top1, seof); if (!cov) continue;
        size_t sc = cov * SH_SIXTEEN + (buf[len - 1] == s ? SH_EIGHT : 0) + (ld > SH_EIGHT ? SH_EIGHT : ld);
        if (sc > best_sc || (sc == best_sc && fpos[s] > best_fp)) best = s, best_sc = sc, best_fp = fpos[s]; }
    if (best == NONE) return false;
    size_t lt = pick_tok_sep_span(buf, scan, best), st = 0;
    size_t prior = (best < se->kinds && b->sym_cnt[best] > cnt[best]) ? b->sym_cnt[best] - cnt[best] : 0;
    if (best != b->tok_sep && prior <= SH_FOUR) b->extra_rsep[b->n_extra_rsep++] = best;
    for (size_t i = 0; i < len; i++) if (buf[i] == best) {
        if (i > st) ingest_with_prev_tsep(se, pl, buf + st, i - st, best, lt); else pl_clear_prev(pl); st = i + 1; }
    if (st < len) memmove(sh_pl_buf(pl), buf + st, (len - st) * sizeof(size_t));
    pl->len = len - st, pl_mask_rebuild(pl->sym_mask, sh_pl_cbuf(pl), pl->len); return true; }
static size_t find_bind_pos(const size_t *tok, size_t tlen, size_t bind_sym) {
    if (bind_sym == NONE || tlen < SH_TWO) return NONE; size_t pos = NONE;
    for (size_t i = 1; i + 1 < tlen; i++) if (tok[i] == bind_sym) { if (pos != NONE) return NONE; pos = i; }
    return pos; }
static bool observe_bind_rec(ShapeBody *b, size_t K, const size_t *buf, size_t len) {
    if (len < SH_FOUR || b->tok_sep == NONE) return false;
    bool changed = false; ShSpan sp_stk[SH_PLACE_BUF], *sp = sp_stk; size_t cap = 0;
    size_t nt = sh_split_tokens(buf, len, b->tok_sep, b->tok_sep, sp_stk, SH_PLACE_BUF);
    if (nt == NONE) sp = NULL, nt = sh_split_tokens_dyn(buf, len, b->tok_sep, b->tok_sep, &sp, &cap);
    for (size_t t = 0; t < nt; t++) {
        const size_t *w = buf + sp[t].off; size_t wl = sp[t].len; if (!wl) continue; if (wl == 1 && w[0] < K) b->bind_standalone[w[0]]++;
        if (w[0] < K) b->bind_edge[w[0]]++; if (wl > 1 && w[wl - 1] < K) b->bind_edge[w[wl - 1]]++;
        for (size_t k = 1; k + 1 < wl; k++) if (w[k] < K) {
            size_t sy = w[k]; b->bind_in[sy]++;
            if (wl - 1 - k <= SH_FOUR) { bool dup = false; for (size_t q = 0; q < wl && !dup; q++) if (q != k && w[q] == sy) dup = true; if (!dup) b->bind_rec_hits[sy]++; }
        }
    }
    for (size_t t = 0; t < nt; t++) for (size_t k = 1; k + 1 < sp[t].len; k++) {
        size_t sy = buf[sp[t].off + k]; if (sy < K && b->bind_rec_hits[sy]) { if (b->bind_rec_hits[sy] >= SH_TWO) b->bind_kv_recs[sy]++, changed = true; b->bind_rec_hits[sy] = 0; }
    }
    if (sp != sp_stk) free(sp); return changed; }
static size_t select_bind_sym(const ShapeEngine *se, const ShapeBody *b, size_t K) {
    size_t best = NONE, best_sc = 0;
    for (size_t s = 0; s < K; s++) {
        if (sh_is_rsep(b, s) || s == b->tok_sep || b->bind_kv_recs[s] < SH_TWO) continue; size_t nse = b->bind_edge[s] > b->bind_standalone[s] ? b->bind_edge[s] - b->bind_standalone[s] : 0;
        bool pure = !nse, multi = !sh_jb_sep(se, s) && b->bind_kv_recs[s] >= SH_FOUR && b->bind_standalone[s] >= SH_TWO &&
                                  b->bind_standalone[s] * SH_SIXTEEN >= b->bind_in[s] && (nse << SH_TWO) <= b->bind_in[s];
        if (!pure && !multi) continue; size_t pfx_d = 0; for (size_t x = 0; x < K; x++) if (b->pair[x * K + s]) pfx_d++;
        if (pfx_d < SH_TWO) continue; size_t sc = b->bind_kv_recs[s] * pfx_d;
        if (best == NONE || sc > best_sc) best = s, best_sc = sc; }
    return best; }
static void call_pair_touch(size_t *pcnt, const size_t *prev, size_t plen, const size_t *buf, size_t len, bool add) {
    if (!pcnt || !len) return;
    size_t n = 0, pairs_stk[SH_BYTE];
    if (plen && prev[plen - 1] < SH_BYTE && buf[0] < SH_BYTE) pairs_stk[n++] = prev[plen - 1] * SH_BYTE + buf[0];
    for (size_t i = 0; i + 1 < len && n < SH_BYTE; i++) {
        size_t a = buf[i], c = buf[i + 1];
        if (a >= SH_BYTE || c >= SH_BYTE) continue;
        size_t k = a * SH_BYTE + c; bool dup = false;
        for (size_t j = 0; j < n && !dup; j++) dup = pairs_stk[j] == k;
        if (!dup) pairs_stk[n++] = k;
    }
    for (size_t j = 0; j < n; j++) { if (add) pcnt[pairs_stk[j]]++; else if (pcnt[pairs_stk[j]]) pcnt[pairs_stk[j]]--; }
}
static size_t call_pair_min(const size_t *pcnt, const size_t *prev, size_t plen, const size_t *buf, size_t len) {
    if (!pcnt || !len) return NONE;
    size_t mn = NONE;
    if (plen && prev[plen - 1] < SH_BYTE && buf[0] < SH_BYTE) mn = pcnt[prev[plen - 1] * SH_BYTE + buf[0]];
    for (size_t i = 0; i + 1 < len; i++) {
        size_t a = buf[i], c = buf[i + 1];
        if (a < SH_BYTE && c < SH_BYTE && pcnt[a * SH_BYTE + c] < mn) mn = pcnt[a * SH_BYTE + c];
    }
    return mn;
}
static void record_call_tsep(ShapeBody *b, size_t heard, const size_t *prev2, size_t p2len, const size_t *prev, size_t plen, const size_t *buf, size_t len, size_t rsep, size_t tsep_hint) {
    size_t call_lim = hold_product(hold_places(heard + 1), SH_BYTE << 1, "shape calls");
    if (call_lim < (SH_RAW_CAP >> 1)) call_lim = SH_RAW_CAP >> 1;
    if (!len) return;
    b->calls_seen++;
    bool full = b->n_calls >= call_lim;
    bool short_rec = len <= (SH_BYTE >> SH_TWO);
    size_t rare_thr = call_lim >> CHAR_BIT;
    if (rare_thr < (SH_BYTE >> SH_TWO)) rare_thr = SH_BYTE >> SH_TWO;
    size_t in_min = full ? call_pair_min(b->call_pair_cnt, prev, plen, buf, len) : 0;
    bool rare_in = in_min < rare_thr;
    if (full && !rare_in) {
        size_t stride = (b->calls_seen / call_lim) + 1;
        if (b->calls_seen % stride) return;
    }
    bool keep_p2 = p2len >= SH_EIGHT && plen >= SH_FOUR;
    for (size_t i = 0; i < b->n_calls; i++)
        if (b->calls[i].rec_sep == rsep && sh_span_eq(b->calls[i].bytes, b->calls[i].len, buf, len) && sh_span_eq(b->calls[i].prev_bytes, b->calls[i].prev_len, prev, plen) &&
            (!keep_p2 || sh_span_eq(b->calls[i].prev2_bytes, b->calls[i].prev2_len, prev2, p2len))) return;
    size_t tsep = (tsep_hint != NONE && tsep_hint != rsep && buf_has_sym(buf, len, tsep_hint)) ? tsep_hint : NONE;
    if (full) {
        size_t lim_s = SH_BYTE >> SH_TWO;
        if (!short_rec) return;
        size_t start = b->calls_seen % b->n_calls, vic = NONE, fb = NONE;
        for (size_t q = 0; q < b->n_calls; q++) {
            size_t i = (start + q) % b->n_calls;
            if (b->calls[i].len > lim_s && b->calls[i].rec_sep == b->rec_sep) { vic = i; break; }
            size_t vm = call_pair_min(b->call_pair_cnt, b->calls[i].prev_bytes, b->calls[i].prev_len, b->calls[i].bytes, b->calls[i].len);
            if (vm >= rare_thr && vm > (in_min << 1) && fb == NONE) fb = i;
        }
        if (vic == NONE) vic = fb;
        if (vic == NONE) return;
        call_pair_touch(b->call_pair_cnt, b->calls[vic].prev_bytes, b->calls[vic].prev_len, b->calls[vic].bytes, b->calls[vic].len, false);
        free(b->calls[vic].bytes), free(b->calls[vic].prev_bytes), free(b->calls[vic].prev2_bytes);
        b->calls[vic] = (RawCallRec){.bytes = sh_dup_words(buf, len), .len = len, .prev_bytes = plen ? sh_dup_words(prev, plen) : NULL,
                                     .prev_len = plen, .prev2_bytes = keep_p2 ? sh_dup_words(prev2, p2len) : NULL, .prev2_len = keep_p2 ? p2len : 0, .rec_sep = rsep, .tok_sep = tsep};
        call_pair_touch(b->call_pair_cnt, prev, plen, buf, len, true);
        b->dirty = true; return;
    }
    b->calls = room_for(b->calls, &b->calls_cap, b->n_calls + 1, sizeof *b->calls);
    b->calls[b->n_calls++] = (RawCallRec){.bytes = sh_dup_words(buf, len), .len = len, .prev_bytes = plen ? sh_dup_words(prev, plen) : NULL,
                                          .prev_len = plen, .prev2_bytes = keep_p2 ? sh_dup_words(prev2, p2len) : NULL, .prev2_len = keep_p2 ? p2len : 0, .rec_sep = rsep, .tok_sep = tsep};
    call_pair_touch(b->call_pair_cnt, prev, plen, buf, len, true);
    b->dirty = true; }
static size_t rec_cmp_buf(const ShRec *rc, const size_t *buf, size_t len) {
    if (rc->bytes_len != len) return rc->bytes_len < len ? 1 : SH_TWO; for (size_t i = 0; i < len; i++) if (rc->bytes[i] != buf[i]) return rc->bytes[i] < buf[i] ? 1 : SH_TWO;
    return 0; }
static size_t schema_find_rec(const ShSchema *sc, const size_t *buf, size_t len, bool *found) {
    size_t lo = 0, hi = sc->n_rec;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1), c = rec_cmp_buf(&sc->rec[sc->rec_ord[mid]], buf, len);
        if (!c) { *found = true; return mid; }
        if (c == 1) lo = mid + 1; else hi = mid; }
    return *found = false, lo; }
static bool schema_match(const ShSchema *sc, const size_t *buf, const ShSpan *sp, size_t nt, size_t bind_sym, bool multi, bool *flip_out) {
    if (sc->n_toks != nt || sc->is_multi != multi) return false; size_t diff = 0, exact = 0;
    for (size_t t = 0; t < nt; t++) {
        const ShSlot *sl = &sc->slot[t]; const size_t *w = buf + sp[t].off; size_t wl = sp[t].len, bp = find_bind_pos(w, wl, bind_sym); bool is_kv = bp != NONE; if (sl->is_keyval != is_kv) return false;
        if (is_kv) { if (!sh_span_eq(w, bp + 1, sl->pfx, sl->pfx_len)) return false; exact++; }
        else if (sl->is_const) { if (sh_span_eq(w, wl, sl->pfx, sl->pfx_len)) exact++; else diff++; }
    }
    if (!diff) { if (flip_out) *flip_out = false; return true; }
    if ((sc->n_rec == 1 && diff <= SH_TWO && exact > diff) || (sc->n_rec > 1 && diff == 1 && exact > SH_TWO)) { if (flip_out) *flip_out = true; return true; }
    return false; }
static void ingest_record(ShapeEngine *se, const size_t *buf, size_t len) {
    ShapeBody *b = se->body; if (len < SH_TWO || b->rec_sep == NONE || b->tok_sep == NONE) return;
    bool multi = buf_has_sym(buf, len, b->rec_sep); ShSpan sp_stk[SH_PLACE_BUF], *sp = sp_stk; size_t cap = 0;
    size_t nt = sh_split_tokens(buf, len, b->tok_sep, multi ? b->rec_sep : b->tok_sep, sp_stk, SH_PLACE_BUF);
    if (nt == NONE) sp = NULL, nt = sh_split_tokens_dyn(buf, len, b->tok_sep, multi ? b->rec_sep : b->tok_sep, &sp, &cap);
    if (nt >= SH_TWO && nt < SH_SCHEMA_CAP) {
        size_t match = NONE; bool flip = false;
        for (size_t s = 0; s < b->n_schema; s++) {
            if (b->sc_nt[s] != nt || b->schema[s].is_multi != multi) continue; bool fl = false;
            if (schema_match(&b->schema[s], buf, sp, nt, b->bind_sym, multi, &fl)) {
                if (!fl) { match = s, flip = false; break; }
                if (match == NONE) match = s, flip = true; }
        }
        if (match == NONE) {
            if (b->n_schema >= SH_SCHEMA_CAP) {
                size_t vic = NONE;
                for (size_t s = 0; s < b->n_schema; s++)
                    if (!b->schema[s].has_law && !b->schema[s].has_tmpl && (vic == NONE || b->schema[s].last_frame < b->schema[vic].last_frame)) vic = s;
                if (vic == NONE) { if (sp != sp_stk) free(sp); return; }
                schema_free(&b->schema[vic]), match = vic;
            } else b->schema = nought_for(b->schema, &b->schema_cap, b->n_schema + 1, sizeof *b->schema), match = b->n_schema++;
            ShSchema *sc = &b->schema[match]; b->sc_nt[match] = nt, sc->n_toks = nt, sc->is_multi = multi, sc->slot = nought(nt, sizeof *sc->slot); sc->first_pred_slot = NONE, sc->last_frame = se->frames;
            for (size_t t = 0; t < nt; t++) {
                const size_t *w = buf + sp[t].off; size_t wl = sp[t].len, bp = find_bind_pos(w, wl, b->bind_sym); ShSlot *sl = &sc->slot[t];
                if (bp != NONE) sl->is_keyval = true, sl->pfx_len = bp + 1, sl->pfx = sh_dup_words(w, sl->pfx_len), sl->key_len = bp, sl->key = sh_dup_words(w, bp), sl->min_len = sl->max_len = wl - bp - 1;
                else sl->is_const = true, sl->pfx_len = wl, sl->pfx = sh_dup_words(w, wl), sl->min_len = sl->max_len = wl; }
        }
        ShSchema *sc = &b->schema[match]; se->frames++, sc->last_frame = se->frames, sc->hits++;
        for (size_t t = 0; t < nt; t++) {
            ShSlot *sl = &sc->slot[t]; const size_t *w = buf + sp[t].off; size_t wl = sp[t].len;
            if (flip && !sl->is_keyval && sl->is_const && !sh_span_eq(w, wl, sl->pfx, sl->pfx_len))
                sl->is_const = false, free(sl->pfx), sl->pfx = NULL, sl->pfx_len = 0;
            size_t pl = sl->is_keyval ? wl - sl->pfx_len : wl; if (pl < sl->min_len) sl->min_len = pl; if (pl > sl->max_len) sl->max_len = pl;
        }
        size_t lim = (sc->has_law || sc->has_tmpl || sc->weighed) ? (SH_BYTE << 1) : SH_REC_CAP;
        if (sc->n_rec < lim) {
            bool found = false; size_t ins = schema_find_rec(sc, buf, len, &found);
            if (!found) {
                size_t idx = sc->n_rec; sc->rec = room_for(sc->rec, &sc->rec_cap, sc->n_rec + 1, sizeof *sc->rec); sc->rec_ord = room_for(sc->rec_ord, &sc->rec_ord_cap, sc->n_rec + 1, sizeof *sc->rec_ord);
                if (ins < idx) memmove(sc->rec_ord + ins + 1, sc->rec_ord + ins, (idx - ins) * sizeof *sc->rec_ord);
                sc->rec_ord[ins] = idx; ShRec *rc = &sc->rec[sc->n_rec++]; rc->bytes = sh_dup_words(buf, len), rc->bytes_len = len, rc->tok = nought(nt, sizeof *rc->tok);
                for (size_t t = 0; t < nt; t++) {
                    size_t pf = sc->slot[t].is_keyval ? sc->slot[t].pfx_len : 0;
                    rc->tok[t] = (ShSpan){sp[t].off + pf, sp[t].len - pf};
                }
                b->dirty = true; }
        }
    }
    if (sp != sp_stk) free(sp); }
static void ingest_with_prev_tsep(ShapeEngine *se, ShapePlace *pl, const size_t *buf, size_t len, size_t rsep, size_t tsep_hint) {
    ShapeBody *b = se->body; record_call_tsep(b, se->heard, pl->prev2_buf, pl->prev2_len, pl->prev_buf, pl->prev_len, buf, len, rsep, tsep_hint); if (rsep == b->rec_sep) ingest_record(se, buf, len);
    if (pl->prev_len && rsep == b->rec_sep) {
        size_t pair_stk[SH_PLACE_BUF], plen = pl->prev_len + 1 + len;
        size_t *pair = plen <= SH_PLACE_BUF ? pair_stk : nought(plen, sizeof *pair);
        memcpy(pair, pl->prev_buf, pl->prev_len * sizeof *pair), pair[pl->prev_len] = rsep;
        memcpy(pair + pl->prev_len + 1, buf, len * sizeof *pair), ingest_record(se, pair, plen);
        if (pair != pair_stk) free(pair);
    }
    if (pl->prev_len)
        pl->prev2_buf = room_for(pl->prev2_buf, &pl->prev2_cap, pl->prev_len, sizeof *pl->prev2_buf), memcpy(pl->prev2_buf, pl->prev_buf, pl->prev_len * sizeof *pl->prev2_buf), pl->prev2_len = pl->prev_len;
    else pl->prev2_len = 0;
    if (len)
        pl->prev_buf = room_for(pl->prev_buf, &pl->prev_cap, len, sizeof *pl->prev_buf), memcpy(pl->prev_buf, buf, len * sizeof *pl->prev_buf), pl->prev_len = len, pl_mask_rebuild(pl->prev_mask, buf, len), pl->paired_miss_gen = 0;
    else pl->prev_len = 0, pl->paired_miss_gen = 0, memset(pl->prev_mask, 0, sizeof pl->prev_mask); }
static void ingest_with_prev(ShapeEngine *se, ShapePlace *pl, const size_t *buf, size_t len, size_t rsep) { ingest_with_prev_tsep(se, pl, buf, len, rsep, rsep_tok_sep(se->body, rsep)); }
static void clear_place_bufs(ShapeBody *b) {
    for (size_t p = 0; p < b->n_place; p++) pl_clear_cur(&b->place[p]), pl_clear_prev(&b->place[p]), b->place[p].par_state = 0; free(b->raw_ring), b->raw_ring = NULL, b->raw_len = b->raw_cap = 0;
}
static void replay_all_places(ShapeEngine *se, bool force) {
    ShapeBody *b = se->body; if (b->rec_sep == NONE) return; size_t K = se->kinds, n_recs = 0; memset(b->bind_in, 0, K * sizeof *b->bind_in), memset(b->bind_edge, 0, K * sizeof *b->bind_edge);
    memset(b->bind_standalone, 0, K * sizeof *b->bind_standalone), memset(b->bind_kv_recs, 0, K * sizeof *b->bind_kv_recs); memset(b->bind_rec_hits, 0, K * sizeof *b->bind_rec_hits);
    for (size_t p = 0; p < b->n_place; p++) {
        const ShapePlace *pl = &b->place[p]; size_t st = 0, i = 0;
        if (p > 0) { while (i < pl->len && !sh_is_rsep(b, sh_pl_cbuf(pl)[i])) i++; if (i >= pl->len) continue; st = ++i; }
        for (; i < pl->len; i++) if (sh_is_rsep(b, sh_pl_cbuf(pl)[i])) {
            if (i - st >= SH_TWO) n_recs++, observe_bind_rec(b, K, sh_pl_cbuf(pl) + st, i - st); st = i + 1;
        }
    }
    b->bind_sym = select_bind_sym(se, b, K); size_t act_p = 0; for (size_t p = 0; p < b->n_place && act_p < SH_TWO; p++) if (b->place[p].len) act_p++; size_t need = act_p > 1 ? (SH_BYTE >> 1) : SH_MIN_SUP;
    if (!force && n_recs < need) { b->rec_sep = b->tok_sep = b->bind_sym = NONE; return; }
    b->raw_done = true; size_t pcap = act_p > 1 ? SH_PLACE_BUF : SH_RAW_CAP;
    for (size_t p = 0; p < b->n_place; p++) {
        ShapePlace *pl = &b->place[p]; if (!pl->len) continue; bool was_full = pl->len >= pcap; size_t st = 0, i = 0;
        if (p > 0) { while (i < pl->len && !sh_is_rsep(b, sh_pl_cbuf(pl)[i])) i++; if (i >= pl->len) { pl_clear_cur(pl); continue; } st = ++i; }
        for (; i < pl->len; i++) if (sh_is_rsep(b, sh_pl_cbuf(pl)[i])) {
            if (i > st) ingest_with_prev(se, pl, sh_pl_cbuf(pl) + st, i - st, sh_pl_cbuf(pl)[i]);
            else pl_clear_prev(pl); st = i + 1;
        }
        size_t rem = (!was_full && pl->len > st) ? pl->len - st : 0; if (rem && st) memmove(sh_pl_buf(pl), sh_pl_cbuf(pl) + st, rem * sizeof(size_t));
        pl->len = rem, pl_mask_rebuild(pl->sym_mask, sh_pl_cbuf(pl), pl->len); }
}
typedef struct { PermLaw *perm; size_t n_perm, perm_cap; AluBinding *alu; size_t n_alu, alu_cap, first_pred_slot; bool has_law, has_tmpl; } ShScLawSnap;
typedef struct {
    BoundaryCodec bc;
    TemplateLaw *tmpl; size_t n_tmpl, tmpl_cap; MoveMap *moves; size_t n_moves, moves_cap;
    AlphaChart *alpha; size_t n_alpha, alpha_cap; CanonLaw *canon; size_t n_canon, canon_cap;
    CodecOpMap *ops; size_t n_ops, ops_cap; DefLaw *defs; size_t n_defs, defs_cap;
    ShScLawSnap *sc; size_t n_sc, laws_perm, laws_alu, laws_action, laws_mul, laws_tmpl, laws_dag, bound_c;
    bool settled, bind_settled; ShapeTelemetry tel;
} ShLawSnap;
static size_t count_bound_codecs(const ShapeBody *b) {
    size_t n = 0; for (size_t ci = 0; ci < b->bc.n_codecs; ci++) for (size_t i = 0; i < b->n_ops; i++) if (b->ops[i].codec_id == ci && b->ops[i].kind != ALU_NONE) { n++; break; }
    return n; }
static void law_snap_take(ShLawSnap *sn, ShapeEngine *se) {
    ShapeBody *b = se->body; *sn = (ShLawSnap){.bc = b->bc, .tmpl = b->tmpl, .n_tmpl = b->n_tmpl, .tmpl_cap = b->tmpl_cap, .moves = b->moves, .n_moves = b->n_moves, .moves_cap = b->moves_cap,
        .alpha = b->alpha, .n_alpha = b->n_alpha, .alpha_cap = b->alpha_cap, .canon = b->canon, .n_canon = b->n_canon, .canon_cap = b->canon_cap, .ops = b->ops, .n_ops = b->n_ops, .ops_cap = b->ops_cap,
        .defs = b->defs, .n_defs = b->n_defs, .defs_cap = b->defs_cap, .laws_perm = se->laws_perm, .laws_alu = se->laws_alu, .laws_action = se->laws_action, .laws_mul = se->laws_mul,
        .laws_tmpl = se->laws_tmpl, .laws_dag = se->laws_dag, .settled = se->settled, .bind_settled = b->bind_settled, .tel = se->tel};
    b->tmpl = NULL, b->n_tmpl = b->tmpl_cap = 0, b->moves = NULL, b->n_moves = b->moves_cap = 0, b->alpha = NULL, b->n_alpha = b->alpha_cap = 0, b->canon = NULL, b->n_canon = b->canon_cap = 0, b->ops = NULL, b->n_ops = b->ops_cap = 0, b->defs = NULL, b->n_defs = b->defs_cap = 0;
    if (b->n_schema) {
        sn->n_sc = b->n_schema, sn->sc = nought(b->n_schema, sizeof *sn->sc);
        for (size_t s = 0; s < b->n_schema; s++) {
            ShSchema *sc = &b->schema[s]; sn->sc[s] = (ShScLawSnap){sc->perm, sc->n_perm, sc->perm_cap, sc->alu, sc->n_alu, sc->alu_cap, sc->first_pred_slot, sc->has_law, sc->has_tmpl};
            sc->perm = NULL, sc->n_perm = sc->perm_cap = 0, sc->alu = NULL, sc->n_alu = sc->alu_cap = 0, sc->has_law = sc->has_tmpl = false, sc->first_pred_slot = NONE; } }
    sn->bound_c = count_bound_codecs(b); }
static void law_snap_free(ShLawSnap *sn) {
    for (size_t i = 0; i < sn->n_tmpl; i++) sh_tmpl_free(&sn->tmpl[i]); for (size_t i = 0; i < sn->n_moves; i++) free(sn->moves[i].sel), free(sn->moves[i].pi);
    for (size_t i = 0; i < sn->n_alpha; i++) sh_alpha_free(&sn->alpha[i]); for (size_t i = 0; i < sn->n_canon; i++) sh_canon_free(&sn->canon[i]);
    for (size_t i = 0; i < sn->n_ops; i++) sh_op_free(&sn->ops[i]); for (size_t i = 0; i < sn->n_defs; i++) sh_def_free(&sn->defs[i]);
    for (size_t s = 0; s < sn->n_sc; s++) free(sn->sc[s].perm), free(sn->sc[s].alu);
    free(sn->tmpl), free(sn->moves), free(sn->alpha), free(sn->canon), free(sn->ops), free(sn->defs), free(sn->sc), *sn = (ShLawSnap){0}; }
static void law_snap_restore(ShLawSnap *sn, ShapeEngine *se) {
    ShapeBody *b = se->body; ShapeTelemetry live = se->tel; body_clear_laws(b);
    b->bc = sn->bc, b->tmpl = sn->tmpl, b->n_tmpl = sn->n_tmpl, b->tmpl_cap = sn->tmpl_cap, b->moves = sn->moves, b->n_moves = sn->n_moves, b->moves_cap = sn->moves_cap;
    b->alpha = sn->alpha, b->n_alpha = sn->n_alpha, b->alpha_cap = sn->alpha_cap, b->canon = sn->canon, b->n_canon = sn->n_canon, b->canon_cap = sn->canon_cap;
    b->ops = sn->ops, b->n_ops = sn->n_ops, b->ops_cap = sn->ops_cap, b->defs = sn->defs, b->n_defs = sn->n_defs, b->defs_cap = sn->defs_cap;
    for (size_t s = 0; s < sn->n_sc && s < b->n_schema; s++) {
        ShSchema *sc = &b->schema[s]; free(sc->perm), free(sc->alu);
        sc->perm = sn->sc[s].perm, sc->n_perm = sn->sc[s].n_perm, sc->perm_cap = sn->sc[s].perm_cap, sc->alu = sn->sc[s].alu, sc->n_alu = sn->sc[s].n_alu, sc->alu_cap = sn->sc[s].alu_cap, sc->first_pred_slot = sn->sc[s].first_pred_slot, sc->has_law = sn->sc[s].has_law, sc->has_tmpl = sn->sc[s].has_tmpl; }
    free(sn->sc), se->laws_perm = sn->laws_perm, se->laws_alu = sn->laws_alu, se->laws_action = sn->laws_action, se->laws_mul = sn->laws_mul, se->laws_tmpl = sn->laws_tmpl, se->laws_dag = sn->laws_dag, se->settled = sn->settled, b->bind_settled = sn->bind_settled, se->tel = sn->tel;
    se->tel.cut_open_hit = live.cut_open_hit, se->tel.cut_open_try = live.cut_open_try, se->tel.cut_echo_hit = live.cut_echo_hit, se->tel.cut_echo_try = live.cut_echo_try, se->tel.cut_trig_hit = live.cut_trig_hit, se->tel.cut_trig_try = live.cut_trig_try, se->tel.cut_false_echo = live.cut_false_echo, se->tel.causal_nll_gain_q16 = live.causal_nll_gain_q16, *sn = (ShLawSnap){0}; }
static void sh_rebuild_laws(ShapeEngine *se, bool discover_bc, bool rebuild_tmpl) {
    ShapeBody *b = se->body; ShLawSnap snap = {0};
    bool keep_old = discover_bc && (b->n_canon || b->n_ops || b->n_tmpl || b->n_defs);
    if (keep_old) law_snap_take(&snap, se);
    if (discover_bc) {
        se->laws_dag = 0; body_clear_laws(b);
        se->tel.sq_total = se->tel.sq_nonzero = se->tel.sq_defect_q16 = se->tel.wiggles_separated = se->tel.smith_minor_gcd = 0;
        se->tel.n_equiv_probes = se->tel.n_merged_pairs = se->tel.shape_id_match_q16 = 0, se->tel.grok_closed = false; }
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) sh_discover_moves_single(b, &b->schema[s], false);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) sh_discover_alu_single(se, &b->schema[s]); sh_discover_codec_laws(se, discover_bc);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) sh_discover_moves_composed(b, &b->schema[s]);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) sh_discover_moves_single(b, &b->schema[s], true);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) sh_discover_alu_direct_composed(b, &b->schema[s]);
    for (size_t s = 0; s < b->n_schema; s++) if (!b->schema[s].is_multi) sh_discover_alu_trace(se, &b->schema[s]); if (rebuild_tmpl) sh_discover_templates(se);
    if (discover_bc) sh_measure_wiggle_ops(se); size_t lp = 0, la = 0, lac = 0, lmul = 0;
    for (size_t s = 0; s < b->n_schema; s++) {
        ShSchema *sc = &b->schema[s]; if (sc->n_rec >= (SH_BYTE << 1)) sc->weighed = true; if (!sc->has_law) continue;
        size_t first = NONE;
        for (size_t p = 0; p < sc->n_perm; p++) { lp++; if (sc->perm[p].out_s < first) first = sc->perm[p].out_s; }
        for (size_t a = 0; a < sc->n_alu; a++) if (sc->alu[a].out_s < first) first = sc->alu[a].out_s; sc->first_pred_slot = first;
    }
    for (size_t o = 0; o < b->n_ops; o++) {
        AluKind ak = b->ops[o].kind;
        if (ak == ALU_ACTION) lac++;
        else if (ak == ALU_MUL || ak == ALU_DIV || ak == ALU_MOD) lmul++;
        else if (ak != ALU_NONE) la++; }
    if (discover_bc) {
        se->laws_perm = lp, se->laws_alu = la, se->laws_action = lac, se->laws_mul = lmul, se->laws_tmpl = b->n_tmpl;
        b->bind_settled = la > 0 || (b->bind_sym != NONE && b->bind_kv_recs[b->bind_sym] >= SH_MIN_SUP); se->settled = (lp + la + lac + lmul + b->n_tmpl + b->bp_n_rules + b->n_canon) > 0;
        se->tel.n_canon_laws = b->n_canon;
        if (keep_old) {
            size_t nb = count_bound_codecs(b), nm = se->tel.n_merged_pairs;
            bool better = nb > snap.bound_c || (nb == snap.bound_c && b->n_ops > snap.n_ops) ||
                          (nb == snap.bound_c && b->n_ops == snap.n_ops && nm > snap.tel.n_merged_pairs) ||
                          (nb == snap.bound_c && b->n_ops == snap.n_ops && nm == snap.tel.n_merged_pairs &&
                           b->n_canon >= snap.n_canon && b->n_tmpl >= snap.n_tmpl && b->n_defs >= snap.n_defs);
            if (better) {
                for (size_t i = 0; i < b->n_ops; i++) for (size_t j = 0; j < snap.n_ops; j++)
                    if (b->ops[i].codec_id == snap.ops[j].codec_id && sh_span_eq(b->ops[i].op_name, b->ops[i].op_len, snap.ops[j].op_name, snap.ops[j].op_len)) { b->ops[i].ev.carried += snap.ops[j].ev.carried, b->ops[i].ev.missed += snap.ops[j].ev.missed; break; }
                law_snap_free(&snap); } else law_snap_restore(&snap, se);
        }
    }
    sh_rebuild_first_sym(se); }
void shape_weigh(ShapeEngine *se) {
    if (!se || !se->body || !se->enabled) return; ShapeBody *b = se->body;
    if (!b->raw_done && !b->binary_skip) {
        discover_delims(se);
        if (b->binary_skip) clear_place_bufs(b);
        else if (b->rec_sep != NONE) replay_all_places(se, true); }
    if (b->raw_done && !b->binary_skip) {
        for (size_t p = 0; p < b->n_place; p++) if (b->place[p].len >= SH_FOUR * SH_THREE) discover_extra_rsep(se, &b->place[p], true);
        if (!b->bind_settled) { size_t nb = select_bind_sym(se, b, se->kinds); if (nb != NONE) b->bind_sym = nb; }
        if (b->tok_sep == NONE && b->rec_sep != NONE) {
            size_t nt = pick_tok_sep(se, se->kinds, b->rec_sep, NULL);
            if (nt != NONE) {
                b->tok_sep = nt; if (b->bc.primary_tok_sep == NONE) b->bc.primary_tok_sep = nt;
                for (size_t i = 0; i < b->n_calls; i++)
                    if (b->calls[i].tok_sep == NONE && b->calls[i].rec_sep != nt && buf_has_sym(b->calls[i].bytes, b->calls[i].len, nt))
                        b->calls[i].tok_sep = nt, b->dirty = true; }
        }
    }
    if (b->bp_dirty) sh_bp_weigh(se);
    if (!b->dirty) return; b->dirty = false, sh_rebuild_laws(se, true, true);
}
void shape_compact(ShapeEngine *se) {
    if (!se || !se->body) return; ShapeBody *b = se->body; size_t r_lim = SH_BYTE >> SH_TWO;
    for (size_t s = 0; s < b->n_schema; s++) {
        ShSchema *sc = &b->schema[s]; if (sc->has_law || !sc->n_rec) continue;
        if (sc->has_tmpl && sc->n_rec > r_lim) {
            size_t drop = sc->n_rec - r_lim; for (size_t r = 0; r < drop; r++) rec_free(&sc->rec[r]);
            memmove(sc->rec, sc->rec + drop, r_lim * sizeof *sc->rec), sc->n_rec = r_lim;
        } else if (!sc->has_tmpl) {
            for (size_t r = 0; r < sc->n_rec; r++) rec_free(&sc->rec[r]); free(sc->rec), free(sc->rec_ord), sc->rec = NULL, sc->rec_ord = NULL, sc->n_rec = sc->rec_cap = sc->rec_ord_cap = 0;
        }
    }
    if (b->n_place > b->cur_place + 1) {
        for (size_t p = b->cur_place + 1; p < b->n_place; p++)
            free(b->place[p].buf), free(b->place[p].prev_buf), free(b->place[p].prev2_buf), b->place[p] = (ShapePlace){0};
        b->n_place = b->cur_place + 1; }
}

/* ---- Knower callbacks & parallel ingestion -------------------------------------------------- */
static void sync_cut_to_resonance(ShapeEngine *se, CutSRState st, bool is_echo, size_t op_i) {
    if (!se->h) return; CutSRMachine *cm = &se->body->bc.cut; cm->state = st;
    if (st == CUT_OPEN_TRIG && !is_echo && !se->ablate_shape) {
        size_t damp = cut_sr_echo_damp_q16(cm);
        if (op_i != NONE && op_i < se->body->n_ops && se->body->ops[op_i].support) {
            size_t od = (size_t)(((FieldWide)1 << HOLD_FRACTION) / (se->body->ops[op_i].support + SH_TWO));
            if (od < damp) damp = od ? od : 1;
        }
        se->h->res.cut_sr_open_trig = true, se->h->res.cut_sr_echo_damp_q16 = damp;
    } else se->h->res.cut_sr_open_trig = false, se->h->res.cut_sr_echo_damp_q16 = 0;
}
static void shape_finish_rec(ShapeEngine *se, ShapePlace *pl, size_t rsep, bool learn) {
    ShapeBody *b = se->body; size_t K = se->kinds;
    if (learn && pl->len) {
        if (rsep == b->rec_sep && (pl->len >= (SH_BYTE >> 1) || (pl->len >= (SH_FOUR * SH_THREE) && b->tok_sep != NONE && sh_pl_cbuf(pl)[pl->len - 1] == b->tok_sep)) && discover_extra_rsep(se, pl, true)) { pl_clear_cur(pl); return; }
        size_t f0 = se->frames;
        if (!b->bind_settled && observe_bind_rec(b, K, sh_pl_cbuf(pl), pl->len)) {
            size_t nb = select_bind_sym(se, b, K); if (nb != NONE) b->bind_sym = nb;
        }
        ingest_with_prev(se, pl, sh_pl_cbuf(pl), pl->len, rsep);
        if (b->dirty && se->frames != f0 && (!(se->frames & (se->frames - 1)) ||
                         (se->frames <= (SH_FOUR << SH_TWO) && !(se->frames & SH_TWO)))) shape_weigh(se);
    } else if (pl->len) {
        if (pl->prev_len)
            pl->prev2_buf = room_for(pl->prev2_buf, &pl->prev2_cap, pl->prev_len, sizeof *pl->prev2_buf), memcpy(pl->prev2_buf, pl->prev_buf, pl->prev_len * sizeof *pl->prev2_buf), pl->prev2_len = pl->prev_len;
        else pl->prev2_len = 0;
        pl->prev_buf = room_for(pl->prev_buf, &pl->prev_cap, pl->len, sizeof *pl->prev_buf), memcpy(pl->prev_buf, sh_pl_cbuf(pl), pl->len * sizeof *pl->prev_buf), pl->prev_len = pl->len, memcpy(pl->prev_mask, pl->sym_mask, sizeof pl->prev_mask), pl->paired_miss_gen = 0;
    } else pl_clear_prev(pl);
    pl_clear_cur(pl);
}
static void score_pred(ShapeEngine *se, size_t pred, CutSRState cut, bool is_echo, size_t op_i, size_t sym) {
    ShapeBody *b = se->body; bool hit = (pred == sym); se->tries++; if (hit) se->hits++, se->tel.causal_nll_gain_q16 += hold_lg(se->kinds);
    if (cut == CUT_OPEN_TRIG) { se->tel.cut_open_try++; if (hit) se->tel.cut_open_hit++; cut_sr_record_outcome(&b->bc.cut, true, hit); }
    else if (is_echo) { se->tel.cut_echo_try++; if (hit) se->tel.cut_echo_hit++; else se->tel.cut_false_echo++; cut_sr_record_outcome(&b->bc.cut, false, !hit); }
    else { se->tel.cut_trig_try++; if (hit) se->tel.cut_trig_hit++; }
    if (op_i != NONE && op_i < b->n_ops) { if (hit) b->ops[op_i].ev.carried++; else b->ops[op_i].ev.missed++; } }
static void score_place_live(ShapeEngine *se, size_t pid, size_t sym, size_t par_st) {
    ShapeBody *b = se->body; if (!se->settled || se->ablate_shape || !b->n_ops || pid >= b->n_place || sym >= se->kinds || (b->ext_lane_binary && pid < b->ext_lane_binary_n && b->ext_lane_binary[pid]) || (se->h && se->h->turn_read && *se->h->turn_read)) return;
    ShapePlace *pl = &b->place[pid]; bool pop = false; if (par_st == 1) { if (!pl->len || sh_pl_cbuf(pl)[pl->len - 1] != sym) return; pl->len--, pop = true; }
    CutSRState st = CUT_IDLE; bool is_echo = false; size_t op_i = NONE, pred = sh_predict_next_sym(se, pid, &st, &is_echo, &op_i);
    if (pop) pl->len++; if (pred != NONE) score_pred(se, pred, st, is_echo, op_i, sym); }
static void buffer_sym(ShapeEngine *se, size_t sym, bool learn) {
    if (!learn && se->h && se->h->turn_read && *se->h->turn_read) return;
    ShapeBody *b = se->body; size_t K = se->kinds; ShapePlace *pl = place_at(b, b->cur_place); bool lane_bin = b->binary_skip;
    if (b->ext_lane_binary) lane_bin = b->cur_place < b->ext_lane_binary_n && b->ext_lane_binary[b->cur_place];
    if (!b->ext_lane_binary || lane_bin) {
        bool want_x = lane_bin || b->binary_skip || b->any_lane_binary || (b->n_seen > (SH_BYTE >> 1) && b->bp_seen < SH_RAW_CAP), dirty = false;
        sh_bp_observe_into(b, pl, sym, learn, want_x, b->bp_eq_acc, b->bp_ne_acc, b->bp_x_eq_acc, b->bp_x_ne_acc, b->bp_nib_hit_acc, b->bp_nib_miss_acc, b->bp_fast_ne, b->bp_fast_nib, &b->bp_fast_cnt,
                           b->bp_pack_ne, &b->bp_pack_cnt, b->bp_pack_nib, b->bp_pack_x, &b->bp_x_pack_cnt, b->bp_bit_one, &b->bp_seen, &dirty);
        if (dirty) b->bp_dirty = b->bp_acc_dirty = true;
    }
    if (lane_bin) __atomic_store_n(&b->any_lane_binary, true, __ATOMIC_RELAXED);
    if (learn && sym < K) {
        if ((!b->ext_lane_binary || lane_bin) && b->bp_dirty && b->bp_seen >= SH_BP_MIN_TOT &&
            (!(b->bp_seen & (SH_BP_CHECK - 1)) || !(b->bp_seen & (b->bp_seen - 1)))) sh_bp_weigh(se);
        if (b->pending_pred != NONE) score_pred(se, b->pending_pred, b->pending_cut, b->pending_is_echo, b->pending_op_idx, sym), b->pending_pred = b->pending_op_idx = NONE;
        if (b->ext_lane_binary && lane_bin) { pl->last_sym = sym, pl->has_last = true; return; }
        if (!b->sym_cnt[sym]++) b->n_seen++;
        if (pl->has_last && pl->last_sym < K) b->pair[pl->last_sym * K + sym]++;
        se->heard++;
        if (!b->raw_done && b->rec_sep == NONE && !b->binary_skip) {
            size_t act_p = 0; for (size_t p = 0; p < b->n_place && act_p < SH_TWO; p++) if (b->place[p].len || p == b->cur_place) act_p++;
            size_t pcap = act_p > 1 ? SH_PLACE_BUF : SH_RAW_CAP, min_h = act_p > 1 ? (SH_RAW_CAP << 1) : (SH_BYTE << 1);
            if (pl->len < pcap) pl_push(pl, sym);
            if (!(se->heard & (se->heard - 1)) && se->heard >= min_h && pl->len >= (SH_BYTE >> 1)) {
                discover_delims(se);
                if (b->binary_skip) clear_place_bufs(b);
                else if (b->rec_sep != NONE) { replay_all_places(se, false); if (b->raw_done && b->dirty) shape_weigh(se); }
            }
            pl->last_sym = sym, pl->has_last = true; return;
        }
    }
    pl->last_sym = sym, pl->has_last = true;
    if (lane_bin || b->rec_sep == NONE) return;
    if (sh_is_rsep(b, sym)) { shape_finish_rec(se, pl, sym, learn); return; }
    pl_push(pl, sym);
    if (learn && pl->len == SH_BYTE) (void)discover_extra_rsep(se, pl, false);
}
static size_t par_slot_take(ShapeBody *b) {
    if (!b->par_slots) return NONE;
    for (;;) {
        span busy = atomic_load_explicit(&b->par_busy, memory_order_relaxed), avail = ~busy; if (!avail) return NONE; span bit = avail & (~avail + 1);
        if (!(atomic_fetch_or_explicit(&b->par_busy, bit, memory_order_acquire) & bit)) { size_t idx = 0; for (span x = bit >> 1; x; x >>= 1) idx++; return idx; } } }
static void par_merge_slots(ShapeEngine *se) {
    ShapeBody *b = se->body; b->par_rec_n = b->par_done_total = 0; if (!b->par_slots) return;
    span mask = atomic_exchange_explicit(&b->par_used_mask, 0, memory_order_acq_rel);
    while (mask) {
        size_t s = (size_t)__builtin_ctzll(mask); mask &= mask - 1; ShapeParSlot *ps = &b->par_slots[s]; if (!ps->used) continue;
        b->par_done_total += ps->done_cnt, ps->done_cnt = 0, se->heard += ps->heard_add, ps->heard_add = 0;
        if (ps->rec_n) { b->par_rec_pos = room_for(b->par_rec_pos, &b->par_rec_cap, b->par_rec_n + ps->rec_n, sizeof *b->par_rec_pos); memcpy(b->par_rec_pos + b->par_rec_n, ps->rec_pos, ps->rec_n * sizeof *b->par_rec_pos); b->par_rec_n += ps->rec_n, ps->rec_n = 0; }
        if (ps->bp_dirty) {
            sh_bp_flush_packed(ps->bp_fast_ne, ps->bp_fast_nib, &ps->bp_fast_cnt, ps->bp_pack_ne, &ps->bp_pack_cnt, ps->bp_pack_nib, ps->bp_pack_x, &ps->bp_x_pack_cnt, b->bp_x_eq_acc, b->bp_x_ne_acc, false, b->bp_eq_acc, b->bp_ne_acc, b->bp_nib_hit_acc, b->bp_nib_miss_acc, b->bp_fast_ne, b->bp_fast_nib, &b->bp_fast_cnt);
            for (size_t k = 0; k < CHAR_BIT; k++) {
                for (size_t l = 0; l < SPAN_PLACES; l++) { b->bp_eq_acc[k][l] += ps->bp_eq_acc[k][l], ps->bp_eq_acc[k][l] = 0, b->bp_ne_acc[k][l] += ps->bp_ne_acc[k][l], ps->bp_ne_acc[k][l] = 0, b->bp_x_eq_acc[k][l] += ps->bp_x_eq_acc[k][l], ps->bp_x_eq_acc[k][l] = 0, b->bp_x_ne_acc[k][l] += ps->bp_x_ne_acc[k][l], ps->bp_x_ne_acc[k][l] = 0; }
                b->bp_bit_one[k] += ps->bp_bit_one[k], ps->bp_bit_one[k] = 0; }
            for (size_t nh = 0; nh < SH_TWO; nh++) for (size_t l = 0; l < SPAN_PLACES; l++) b->bp_nib_hit_acc[nh][l] += ps->bp_nib_hit_acc[nh][l], ps->bp_nib_hit_acc[nh][l] = 0, b->bp_nib_miss_acc[nh][l] += ps->bp_nib_miss_acc[nh][l], ps->bp_nib_miss_acc[nh][l] = 0;
            b->bp_seen += ps->bp_seen, ps->bp_seen = 0, b->bp_dirty = b->bp_acc_dirty = true, ps->bp_dirty = false; }
        ps->used = false; }
    atomic_store_explicit(&b->par_any_used, false, memory_order_relaxed); }
static void shape_enter_cb(void *self, size_t place) { ShapeEngine *se = self; if (se && se->body) se->body->cur_place = place, (void)place_at(se->body, place); }
static void shape_hear_cb(void *self, size_t sym) { ShapeEngine *se = self; if (se && se->enabled && se->body) buffer_sym(se, sym, !(se->h && se->h->asking)); }
static void shape_follow_cb(void *self, size_t sym) { ShapeEngine *se = self; if (se && se->enabled && se->body) buffer_sym(se, sym, false); }
static void shape_heed_cb(void *self, size_t sym) { ShapeEngine *se = self; if (se && se->enabled && se->body) buffer_sym(se, sym, false); }
static void shape_rest_cb(void *self) { shape_reset(self); }
static bool shape_holds_cb(void *self) {
    ShapeEngine *se = self;
    if (!se || !se->enabled || !se->body || !se->settled || se->ablate_shape || (se->h && se->h->turn_read && *se->h->turn_read)) return false;
    CutSRState st = CUT_IDLE; bool is_echo = false; size_t op_i = NONE; size_t pred = sh_predict_next_sym(se, se->body->cur_place, &st, &is_echo, &op_i);
    return sync_cut_to_resonance(se, st, is_echo, op_i), pred != NONE;
}
static bool shape_says_common(ShapeEngine *se, size_t place, size_t *tilt, size_t n_sym, size_t *state, bool record_pending) {
    if (!se || !se->enabled || !se->body || !se->settled || se->ablate_shape) return false;
    if (!tilt && !n_sym) return se->body->n_law_schemas > 0 || se->body->n_tmpl > 0 || se->body->bp_n_rules > 0 || se->body->n_canon > 0 || se->body->carrier.kind != CAR_NONE;
    if ((record_pending || (se->h && se->h->asking)) && se->h && se->h->turn_read && *se->h->turn_read) return false;
    CutSRState st = CUT_IDLE; bool is_echo = false; size_t op_i = NONE; size_t pred = sh_predict_next_sym(se, place, &st, &is_echo, &op_i);
    if (record_pending) sync_cut_to_resonance(se, st, is_echo, op_i);
    if (pred != NONE && pred < n_sym) {
        sh_calibrated_tilt(se, pred, is_echo, op_i, tilt, n_sym), *state = 0;
        if (record_pending && (!se->h || (!se->h->asking && !se->h->rollout_probe)))
            se->body->pending_pred = pred, se->body->pending_cut = st, se->body->pending_is_echo = is_echo, se->body->pending_op_idx = op_i;
        return true;
    }
    return sh_bp_predict_tilt(se, place, tilt, n_sym) ? (*state = 0, true) : false;
}
static bool shape_says_cb(void *self, size_t *tilt, size_t n_sym, size_t *state) { ShapeEngine *se = self; return se && se->body && shape_says_common(se, se->body->cur_place, tilt, n_sym, state, true); }
static bool shape_says_at_cb(void *self, size_t place, size_t *tilt, size_t n_sym, size_t *state) { return shape_says_common(self, place, tilt, n_sym, state, false); }
static void shape_telling_cb(void *self, bool many) { ShapeEngine *se = self; if (many && se && se->body && se->enabled && !se->body->par_slots) se->body->par_slots = nought(SPAN_PLACES, sizeof *se->body->par_slots); }
static void shape_hear_at_cb(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to) {
    ShapeEngine *se = self; (void)n;
    if (!se || !se->enabled || !se->body || (se->h && se->h->asking)) return;
    ShapeBody *b = se->body; bool has_ext = b->ext_lane_binary != NULL, sym_ok = b->raw_done && (b->binary_skip || b->rec_sep != NONE);
    if (!b->par_slots || b->pending_pred != NONE || b->n_place <= 1) return;
    if (to > from + 1 && place[from] == place[from + 1]) return;
    if (!sym_ok) {
        bool any_bin = b->binary_skip;
        if (!any_bin && has_ext) for (size_t i = from; i < to && !any_bin; i++)
            if (place[i] < b->ext_lane_binary_n && b->ext_lane_binary[place[i]]) any_bin = true;
        if (!any_bin) return;
    }
    size_t K = se->kinds, si = par_slot_take(b);
    if (si == NONE) return;
    ShapeParSlot *ps = &b->par_slots[si]; ps->used = true; atomic_store_explicit(&b->par_have_state, true, memory_order_relaxed);
    atomic_fetch_or_explicit(&b->par_used_mask, (span)1 << si, memory_order_release); atomic_store_explicit(&b->par_any_used, true, memory_order_release);
    bool bp_need = b->bp_seen < (SH_RAW_CAP << SH_THREE), want_xg = b->binary_skip || (!has_ext && b->bp_seen < SH_RAW_CAP);
    for (size_t i = from; i < to; i++) {
        size_t pl_id = place[i], sy = sym[i]; ShapePlace *pl = &b->place[pl_id]; bool lane_bin = b->binary_skip;
        if (has_ext) lane_bin = pl_id < b->ext_lane_binary_n && b->ext_lane_binary[pl_id];
        if (!lane_bin && !sym_ok) continue;
        ps->done_cnt++;
        if (lane_bin) __atomic_store_n(&b->any_lane_binary, true, __ATOMIC_RELAXED);
        if ((!has_ext || lane_bin) && bp_need)
            sh_bp_observe_into(b, pl, sy, true, lane_bin || want_xg, ps->bp_eq_acc, ps->bp_ne_acc, ps->bp_x_eq_acc, ps->bp_x_ne_acc,
                               ps->bp_nib_hit_acc, ps->bp_nib_miss_acc, ps->bp_fast_ne, ps->bp_fast_nib, &ps->bp_fast_cnt, ps->bp_pack_ne, &ps->bp_pack_cnt, ps->bp_pack_nib, ps->bp_pack_x, &ps->bp_x_pack_cnt,
                               ps->bp_bit_one, &ps->bp_seen, &ps->bp_dirty);
        if (has_ext && lane_bin) { pl->last_sym = sy, pl->has_last = true, pl->par_state = 1; continue; }
        if (sy < K) {
            __atomic_fetch_add(&b->sym_cnt[sy], 1, __ATOMIC_RELAXED);
            if (pl->has_last && pl->last_sym < K) __atomic_fetch_add(&b->pair[pl->last_sym * K + sy], 1, __ATOMIC_RELAXED);
            ps->heard_add++;
        }
        pl->last_sym = sy, pl->has_last = true;
        if (lane_bin) { pl->par_state = 1; continue; }
        if (sh_is_rsep(b, sy)) {
            if (pl->len) ps->rec_pos = room_for(ps->rec_pos, &ps->rec_cap, ps->rec_n + 1, sizeof *ps->rec_pos), ps->rec_pos[ps->rec_n++] = i, pl->par_state = SH_TWO;
            else pl_clear_prev(pl), pl->par_state = 1;
        } else pl_push(pl, sy), pl->par_state = 1;
    }
    atomic_fetch_and_explicit(&b->par_busy, ~((span)1 << si), memory_order_release); atomic_store_explicit(&b->par_ran, true, memory_order_release);
}
static void shape_hear_rest_cb(void *self, size_t sym) {
    ShapeEngine *se = self; if (!se || !se->enabled || !se->body) return;
    ShapeBody *b = se->body;
    if (atomic_load_explicit(&b->par_have_state, memory_order_acquire) && b->cur_place < b->n_place) {
        ShapePlace *pl = &b->place[b->cur_place]; size_t st = pl->par_state; pl->par_state = 0;
        if (st == 1) return;
        if (st == SH_TWO) { shape_finish_rec(se, pl, sym, !(se->h && se->h->asking)); return; }
    }
    buffer_sym(se, sym, !(se->h && se->h->asking));
}
static void shape_hear_rest_all_cb(void *self, size_t n, const size_t *place, const size_t *sym) {
    ShapeEngine *se = self; if (!se || !se->enabled || !se->body) return;
    ShapeBody *b = se->body; bool learn = !(se->h && se->h->asking); par_merge_slots(se);
    if (atomic_exchange_explicit(&b->par_ran, false, memory_order_acquire)) {
        size_t ns = 0; for (size_t q = 0; q < se->kinds; q++) if (b->sym_cnt[q]) ns++;
        b->n_seen = ns;
        if (b->bp_dirty && b->bp_seen >= SH_BP_MIN_TOT && (!b->bp_last_weigh || b->bp_seen >= b->bp_last_weigh + SH_BP_CHECK))
            b->bp_last_weigh = b->bp_seen, sh_bp_weigh(se);
    }
    for (size_t r = 1; r < b->par_rec_n; r++) {
        size_t key = b->par_rec_pos[r], j = r;
        while (j && b->par_rec_pos[j - 1] > key) b->par_rec_pos[j] = b->par_rec_pos[j - 1], j--;
        b->par_rec_pos[j] = key;
    }
    if (learn && se->settled && !se->ablate_shape && b->n_ops && b->par_done_total == n)
        for (size_t i = 0; i < n; i++) if (place[i] < b->n_place && (size_t)b->place[place[i]].par_state) score_place_live(se, place[i], sym[i], (size_t)b->place[place[i]].par_state);
    for (size_t r = 0; r < b->par_rec_n; r++) {
        size_t idx = b->par_rec_pos[r], pid = place[idx]; ShapePlace *pl = &b->place[pid];
        if (learn && b->par_done_total != n) score_place_live(se, pid, sym[idx], SH_TWO);
        pl->par_state = 0, b->cur_place = pid, shape_finish_rec(se, pl, sym[idx], learn);
    }
    if (b->par_done_total != n) for (size_t i = 0, rp = 0; i < n; i++) {
        if (rp < b->par_rec_n && b->par_rec_pos[rp] == i) { rp++; continue; }
        size_t pid = place[i];
        if (pid < b->n_place && (size_t)b->place[pid].par_state != 0) {
            size_t st = b->place[pid].par_state; b->place[pid].par_state = 0;
            if (st == 1) { if (learn) score_place_live(se, pid, sym[i], 1); continue; }
            if (st == SH_TWO) { if (learn) score_place_live(se, pid, sym[i], SH_TWO); b->cur_place = pid, shape_finish_rec(se, &b->place[pid], sym[i], learn); continue; }
        }
        if (learn && b->pending_pred == NONE) score_place_live(se, pid, sym[i], 0);
        b->cur_place = pid, buffer_sym(se, sym[i], learn);
    }
    b->par_rec_n = b->par_done_total = 0, atomic_store_explicit(&b->par_have_state, false, memory_order_release);
    if (b->raw_done && !b->binary_skip && learn && b->n_extra_rsep < SH_MAX_RSEPS)
        for (size_t i = 0; i < n; i++) if (place[i] < b->n_place && b->place[place[i]].len == SH_BYTE)
            (void)discover_extra_rsep(se, &b->place[place[i]], false);
    if (n) b->cur_place = place[n - 1];
}

/* ---- Public API, byte-exact IO (zero struct padding!), and snapshots ------------------------ */
void shape_init(ShapeEngine *se, Holarchy *h, size_t kinds) {
    size_t K = kinds ? kinds : 1; *se = (ShapeEngine){.h = h, .kinds = kinds, .line_hint = NONE, .enabled = true};
    ShapeBody *b = nought(1, sizeof *b); boundary_codec_init(&b->bc);
    b->rec_sep = b->tok_sep = b->bind_sym = b->pending_pred = b->pending_op_idx = NONE; b->sym_cnt = nought(K, sizeof *b->sym_cnt), b->pair = nought(hold_product(K, K, "shape pair"), sizeof *b->pair);
    b->bind_in = nought(K, sizeof *b->bind_in), b->bind_edge = nought(K, sizeof *b->bind_edge), b->bind_standalone = nought(K, sizeof *b->bind_standalone), b->bind_kv_recs = nought(K, sizeof *b->bind_kv_recs), b->bind_rec_hits = nought(K, sizeof *b->bind_rec_hits), b->call_pair_cnt = nought(SH_BYTE * SH_BYTE, sizeof *b->call_pair_cnt), b->guard_law.kind = PRIOR_SINGLE, b->law_first_cap = K, b->law_first_sym = nought(K, sizeof *b->law_first_sym);
    for (size_t d = 0; d < SH_BYTE; d++) { size_t w = 0; for (size_t k = 0; k < CHAR_BIT; k++) if ((d >> k) & 1) w |= (size_t)1 << (k * CHAR_BIT); b->bp_bit_tbl[d] = w; }
    se->body = b; }
void shape_free(ShapeEngine *se) {
    if (!se) return; ShapeBody *b = se->body;
    if (b) {
        body_clear_schemas(b), calls_free(b), sh_bp_free_blocks(b);
        for (size_t p = 0; p < b->n_place; p++) free(b->place[p].buf), free(b->place[p].prev_buf), free(b->place[p].prev2_buf);
        free(b->place), free(b->sym_cnt), free(b->pair), free(b->bind_in), free(b->bind_edge), free(b->bind_standalone), free(b->bind_kv_recs), free(b->bind_rec_hits), free(b->call_pair_cnt), free(b->raw_ring), free(b->law_first_sym), free(b->tmpl_sep), free(b->carrier.vig_hist);
        if (b->par_slots) for (size_t s = 0; s < SPAN_PLACES; s++) free(b->par_slots[s].rec_pos);
        free(b->par_slots), free(b->par_rec_pos), prerequisites_free(&b->guard_law), recent_free(&b->guard_recent), free(b); }
    *se = (ShapeEngine){0}; }
void shape_reset_place(ShapeEngine *se, size_t place) {
    if (!se || !se->body || place >= se->body->n_place || !se->body->raw_done) return; ShapePlace *pl = &se->body->place[place];
    if (!se->body->binary_skip && pl->len >= SH_FOUR * SH_THREE) discover_extra_rsep(se, pl, true);
    pl_clear_cur(pl), pl_clear_prev(pl), pl->bp_len = pl->car_len = pl->car_pos = pl->par_state = 0, pl->has_last = false; }
void shape_reset(ShapeEngine *se) {
    if (!se || !se->body) return; ShapeBody *b = se->body; b->pending_pred = b->pending_op_idx = NONE, b->pending_cut = CUT_IDLE, b->pending_is_echo = false; boundary_codec_reset_cut(&b->bc);
    if (se->h) se->h->res.cut_sr_open_trig = false, se->h->res.cut_sr_echo_damp_q16 = 0;
    if (b->cur_place < b->n_place) { ShapePlace *pl = &b->place[b->cur_place]; pl_clear_cur(pl), pl_clear_prev(pl), pl->bp_len = pl->car_len = pl->car_pos = pl->par_state = 0, pl->has_last = false; } }
void shape_set_lane_binary(ShapeEngine *se, const bool *lane_binary, size_t n_places) { if (se && se->body) se->body->ext_lane_binary = lane_binary, se->body->ext_lane_binary_n = lane_binary ? n_places : 0; }
void shape_observe_binary(ShapeEngine *se, const unsigned char *buf, size_t len) {
    if (!se || !se->enabled || !se->body || !buf || !len) return; ShapeBody *b = se->body; ShapePlace *pl = place_at(b, 0); bool dirty = false;
    pl->bp_len = 0, __atomic_store_n(&b->any_lane_binary, true, __ATOMIC_RELAXED);
    for (size_t i = 0; i < len; i++)
        sh_bp_observe_into(b, pl, (size_t)buf[i], true, true, b->bp_eq_acc, b->bp_ne_acc, b->bp_x_eq_acc, b->bp_x_ne_acc, b->bp_nib_hit_acc, b->bp_nib_miss_acc, b->bp_fast_ne, b->bp_fast_nib, &b->bp_fast_cnt, b->bp_pack_ne, &b->bp_pack_cnt, b->bp_pack_nib, b->bp_pack_x, &b->bp_x_pack_cnt, b->bp_bit_one, &b->bp_seen, &dirty);
    pl->bp_len = 0; if (dirty) b->bp_dirty = b->bp_acc_dirty = true; if (b->bp_dirty && b->bp_seen >= SH_BP_MIN_TOT) sh_bp_weigh(se); }
static size_t sh_ca_edge_hit_q16(const unsigned char *buf, size_t len, size_t R, size_t tbl) {
    size_t lim = len < (SH_BYTE << SH_FOUR) ? len : (SH_BYTE << SH_FOUR), ok = 0, tot = 0, q16 = (size_t)1 << HOLD_FRACTION;
    if (lim <= R + 1) return q16 >> 1;
    for (size_t i = R + 1; i + 1 < lim; i++) {
        size_t P = (size_t)buf[i - R], Pp = (size_t)buf[i - R - 1], Pn = (R >= SH_TWO) ? (size_t)buf[i - R + 1] : 0, Q = (size_t)buf[i];
        size_t m0 = (((Pp >> (CHAR_BIT - 1)) & 1) << SH_TWO) | ((P & 1) << 1) | ((P >> 1) & 1);
        size_t m7 = (((P >> (CHAR_BIT - SH_TWO)) & 1) << SH_TWO) | (((P >> (CHAR_BIT - 1)) & 1) << 1) | (Pn & 1);
        if (((tbl >> m0) & 1) == (Q & 1)) ok++;
        if (((tbl >> m7) & 1) == ((Q >> (CHAR_BIT - 1)) & 1)) ok++;
        tot += SH_TWO;
    }
    return tot ? (size_t)(((FieldWide)ok << HOLD_FRACTION) / tot) : (q16 >> 1);
}
static bool sh_vig_mdl_gain(const unsigned char *buf, size_t len, size_t L, size_t *gain_out) {
    size_t lim = len < (SH_BYTE << SH_SIX) ? len : (SH_BYTE << SH_SIX);
    if (L < SH_TWO || L > (SPAN_PLACES >> 1) || lim < (L << SH_FOUR)) return false;
    size_t marg[SH_BYTE] = {0}, *ch = nought(L * SH_BYTE, sizeof *ch), *cn = nought(L, sizeof *cn), n_act = 0;
    for (size_t i = 0; i < lim; i++) { size_t r = i % L, v = (size_t)buf[i]; marg[v]++, ch[r * SH_BYTE + v]++, cn[r]++; }
    size_t ln = hold_lg(lim); FieldWide hm = 0, hc = 0;
    for (size_t v = 0; v < SH_BYTE; v++) if (marg[v]) hm += (FieldWide)marg[v] * (ln - hold_lg(marg[v])), n_act++;
    for (size_t r = 0; r < L; r++) if (cn[r]) {
        size_t lr = hold_lg(cn[r]);
        for (size_t v = 0; v < SH_BYTE; v++) { size_t c = ch[r * SH_BYTE + v]; if (c) hc += (FieldWide)c * (lr - hold_lg(c)); }
    }
    free(ch), free(cn);
    size_t dof = n_act > 1 ? (L - 1) * (n_act - 1) : 1;
    FieldWide pen = (((FieldWide)dof * ln) >> 1) + ((FieldWide)(SPAN_PLACES >> 1) << HOLD_FRACTION);
    if (hm <= hc + pen) return false;
    if (gain_out) *gain_out = (size_t)((hm - hc - pen) / lim);
    return true;
}
void shape_observe_tower(ShapeEngine *se, const PlanesTowerReport *tower, const unsigned char *buf, size_t len) {
    if (!se || !se->enabled || !se->body || !tower || !buf || !len || tower->otp_refused || !tower->n_cells || !tower->deg_q16) return;
    ShapeBody *b = se->body; ShapeCarrier *c = &b->carrier; size_t q16 = (size_t)1 << HOLD_FRACTION;
    if (tower->w_star == 1 || tower->i3_q16 || tower->w_star == SH_SIXTEEN) { size_t cap = SH_BYTE << SH_EIGHT; shape_observe_binary(se, buf, len < cap ? len : cap); }
    if (tower->w_star == 1 && tower->lfsr_deg && tower->lfsr_taps && (c->kind == CAR_NONE || c->kind == CAR_LFSR || q16 > c->hit_q16)) {
        free(c->vig_hist); *c = (ShapeCarrier){.kind = CAR_LFSR, .stride = tower->lfsr_deg, .aux = tower->lfsr_taps, .aux2 = tower->lfsr_rev, .hit_q16 = q16};
        se->settled = true; return;
    }
    if (tower->w_star == 1 && tower->ca_bytes && tower->ca_bytes < SPAN_PLACES && tower->ca_hit_q16 > (q16 >> 1) + (q16 >> SH_TWO) &&
        (c->kind == CAR_NONE || c->kind == CAR_CA || tower->ca_hit_q16 > c->hit_q16)) {
        size_t eh = sh_ca_edge_hit_q16(buf, len, tower->ca_bytes, tower->ca_table);
        free(c->vig_hist); *c = (ShapeCarrier){.kind = CAR_CA, .stride = tower->ca_bytes, .aux = tower->ca_table, .hit_q16 = tower->ca_hit_q16, .edge_hit_q16 = eh};
        se->settled = true; return;
    }
    if (tower->w_star == SH_SIXTEEN && tower->pcm_mode && tower->pcm_hit_q16 > (q16 >> SH_TWO) &&
        (c->kind == CAR_NONE || c->kind == CAR_PCM16 || tower->pcm_hit_q16 > c->hit_q16)) {
        free(c->vig_hist); *c = (ShapeCarrier){.kind = CAR_PCM16, .stride = tower->pcm_lag, .aux = tower->pcm_mode, .err_q16 = tower->pcm_err, .hit_q16 = tower->pcm_hit_q16};
        se->settled = true; return;
    }
    size_t vig_g = 0;
    bool vig_ok = tower->vig_lag >= SH_TWO && tower->vig_lag <= (SPAN_PLACES >> 1) && tower->vig_hit_q16 &&
                  sh_vig_mdl_gain(buf, len, tower->vig_lag, &vig_g) && vig_g >= tower->deg_q16;
    if (vig_ok) {
        size_t L = tower->vig_lag, lim = len < (SH_BYTE << SH_EIGHT) ? len : (SH_BYTE << SH_EIGHT);
        if (c->kind != CAR_VIG || c->vig_lag != L) {
            free(c->vig_hist); *c = (ShapeCarrier){.kind = CAR_VIG, .stride = L, .hit_q16 = vig_g, .vig_lag = L, .vig_hist = nought(L * SH_BYTE, sizeof *c->vig_hist)};
        } else if (vig_g > c->hit_q16) c->hit_q16 = vig_g;
        for (size_t i = 0; i < lim; i++) c->vig_hist[(i % L) * SH_BYTE + (size_t)buf[i]]++, c->vig_tot++;
        se->settled = true; return;
    }
    if (tower->arch8_lag && tower->arch8_lag <= SPAN_PLACES && tower->arch8_hit_q16 >= tower->deg_q16 && tower->arch_q16 >= tower->padic_q16 &&
        (c->kind == CAR_NONE || c->kind == CAR_ARCH8 || tower->arch8_hit_q16 > c->hit_q16)) {
        free(c->vig_hist); *c = (ShapeCarrier){.kind = CAR_ARCH8, .stride = tower->arch8_lag, .err_q16 = tower->arch8_err, .hit_q16 = tower->arch8_hit_q16};
        se->settled = true; return;
    }
}
void shape_observe_spans(ShapeEngine *se, const unsigned char *buf, const PortCodecSpans *cs) {
    if (!se || !se->enabled || !se->body || !buf || !cs) return;
    ShapeBody *b = se->body; const bool *pe = b->ext_lane_binary; size_t pen = b->ext_lane_binary_n, pp = b->cur_place, prev_end = NONE; static const bool sym_only = false;
    for (size_t k = 0; k < cs->n; k++) if (cs->span[k].kind == CODEC_BINARY && !cs->span[k].is_otp) shape_observe_binary(se, buf + cs->span[k].start, cs->span[k].len);
    shape_set_lane_binary(se, cs->binary_bytes ? &sym_only : NULL, cs->binary_bytes ? 1 : 0); b->cur_place = 0, (void)place_at(b, 0);
    for (size_t k = 0; k < cs->n; k++) if (cs->span[k].kind == CODEC_SYMBOLIC) {
        if (prev_end != NONE && cs->span[k].start != prev_end) { if (b->raw_done) shape_reset_place(se, 0); else b->place[0].has_last = false; }
        for (size_t i = cs->span[k].start, e = i + cs->span[k].len; i < e; i++) buffer_sym(se, (size_t)buf[i], true); prev_end = cs->span[k].start + cs->span[k].len; }
    b->ext_lane_binary = pe, b->ext_lane_binary_n = pen, b->cur_place = pp; }
bool shape_byte_is_cue(const ShapeEngine *se, size_t sym) { return se && se->body && boundary_codec_is_cue(&se->body->bc, sym); }
size_t shape_primary_rec_sep(const ShapeEngine *se) { return (se && se->body) ? (se->body->bc.primary_rec_sep != NONE ? se->body->bc.primary_rec_sep : se->body->rec_sep) : NONE; }
size_t shape_primary_tok_sep(const ShapeEngine *se) { return (se && se->body) ? (se->body->bc.primary_tok_sep != NONE ? se->body->bc.primary_tok_sep : se->body->tok_sep) : NONE; }
Knower shape_knower(ShapeEngine *se) {
    return (Knower){.self = se, .hear = shape_hear_cb, .follow = shape_follow_cb, .rest = shape_rest_cb, .says = shape_says_cb, .beside = false, .hers = false, .heed = shape_heed_cb,
                    .enter = shape_enter_cb, .holds = shape_holds_cb, .telling = shape_telling_cb, .says_at = shape_says_at_cb, .hear_at = shape_hear_at_cb,
                    .hear_rest = shape_hear_rest_cb, .hear_rest_all = shape_hear_rest_all_cb};
}
static void io_words(Io *io, size_t **ptr, size_t *n) { io_size(io, n); if (!io->out) free(*ptr), *ptr = NULL; if (*n) io_fixed(io, ptr, *n, sizeof **ptr); }
static void io_block(Io *io, Block *blk) { io_size(io, &blk->w); if (!io->out) free(blk->plane), blk->plane = NULL, blk->cap = blk->w; if (blk->w) io_fixed(io, &blk->plane, blk->w, sizeof *blk->plane); }
static void io_tel(Io *io, ShapeTelemetry *t) {
    io_size(io, &t->n_codecs_bound), io_size(io, &t->n_canon_laws), io_size(io, &t->n_equiv_probes), io_size(io, &t->n_merged_pairs);
    io_size(io, &t->shape_id_match_q16), io_size(io, &t->sq_total), io_size(io, &t->sq_nonzero), io_size(io, &t->sq_defect_q16); io_bool(io, &t->grok_closed);
    for (size_t i = 0; i < SH_THREE; i++) io_size(io, &t->smith_rank_p[i]);
    io_size(io, &t->smith_minor_gcd), io_size(io, &t->cut_open_hit), io_size(io, &t->cut_open_try);
    io_size(io, &t->cut_echo_hit), io_size(io, &t->cut_echo_try), io_size(io, &t->cut_trig_hit), io_size(io, &t->cut_trig_try);
    io_size(io, &t->cut_false_echo), io_size(io, &t->wiggles_separated), io_size(io, &t->causal_nll_gain_q16);
}
void shape_codec_io(Io *io, ShapeEngine *se) {
    if (io->out && se && se->body && se->body->raw_done && se->body->dirty) shape_weigh(se);
    if (se && se->body) boundary_codec_io(io, &se->body->bc);
}
void shape_io(Io *io, ShapeEngine *se) {
    io_word(io, "shapes"); io_size(io, &se->kinds), io_size(io, &se->heard), io_size(io, &se->frames);
    io_size(io, &se->laws_perm), io_size(io, &se->laws_alu), io_size(io, &se->laws_action); io_size(io, &se->laws_tmpl), io_size(io, &se->laws_mul), io_size(io, &se->laws_dag);
    io_size(io, &se->hits), io_size(io, &se->tries), io_bool(io, &se->enabled), io_bool(io, &se->settled); io_tel(io, &se->tel);
    if (!se->body) return;
    ShapeBody *b = se->body; if (io->out) sh_bp_flush(b);
    size_t K = se->kinds ? se->kinds : 1, pc = (size_t)b->pending_cut; io_size(io, &b->n_seen), io_size(io, &b->rec_sep), io_size(io, &b->tok_sep), io_size(io, &b->bind_sym);
    io_size(io, &b->n_extra_rsep); if (b->n_extra_rsep > SH_MAX_RSEPS) refuse("too many rec_seps");
    for (size_t i = 0; i < b->n_extra_rsep; i++) io_size(io, &b->extra_rsep[i]);
    io_bool(io, &b->binary_skip), io_bool(io, &b->bind_settled), io_bool(io, &b->any_lane_binary); io_bool(io, &b->dirty), io_bool(io, &b->raw_done), io_size(io, &b->cur_place);
    io_size(io, &b->pending_pred), io_size(io, &b->pending_op_idx), io_size(io, &pc), io_bool(io, &b->pending_is_echo); b->pending_cut = (CutSRState)pc;
    io_words(io, &b->raw_ring, &b->raw_len); if (!io->out) b->raw_cap = b->raw_len;
    bool has_stats = se->heard > 0; io_bool(io, &has_stats);
    if (has_stats) {
        if (!io->out) {
            free(b->sym_cnt), free(b->pair), free(b->bind_in), free(b->bind_edge), free(b->bind_standalone), free(b->bind_kv_recs), free(b->bind_rec_hits);
            b->sym_cnt = b->pair = b->bind_in = b->bind_edge = b->bind_standalone = b->bind_kv_recs = NULL, b->bind_rec_hits = nought(K, sizeof *b->bind_rec_hits);
        }
        io_fixed(io, &b->sym_cnt, K, sizeof *b->sym_cnt); io_sparse_sizes(io, &b->pair, hold_product(K, K, "shape pair"));
        io_fixed(io, &b->bind_in, K, sizeof *b->bind_in), io_fixed(io, &b->bind_edge, K, sizeof *b->bind_edge);
        io_fixed(io, &b->bind_standalone, K, sizeof *b->bind_standalone), io_fixed(io, &b->bind_kv_recs, K, sizeof *b->bind_kv_recs);
    }
    size_t np = b->n_place; io_size(io, &np);
    if (!io->out) { for (size_t p = 0; p < b->n_place; p++) free(b->place[p].buf), free(b->place[p].prev_buf), free(b->place[p].prev2_buf); free(b->place), b->place = np ? nought(np, sizeof *b->place) : NULL, b->n_place = b->place_cap = np; }
    for (size_t p = 0; p < b->n_place; p++) {
        ShapePlace *pl = &b->place[p];
        if (io->out) { size_t len = pl->len; io_size(io, &len); if (len) io_bytes(io, (void *)sh_pl_cbuf(pl), len * sizeof(size_t)); }
        else { size_t len = 0; io_size(io, &len), pl->len = len; if (len <= SH_INLINE_CAP) { if (len) io_bytes(io, pl->ibuf, len * sizeof(size_t)); pl->buf = NULL, pl->cap = 0; } else pl->buf = nought(len, sizeof(size_t)), pl->cap = len, io_bytes(io, pl->buf, len * sizeof(size_t)); }
        io_words(io, &pl->prev_buf, &pl->prev_len), io_words(io, &pl->prev2_buf, &pl->prev2_len);
        if (!io->out) pl->prev_cap = pl->prev_len, pl->prev2_cap = pl->prev2_len, pl_mask_rebuild(pl->sym_mask, sh_pl_cbuf(pl), pl->len), pl_mask_rebuild(pl->prev_mask, pl->prev_buf, pl->prev_len), pl->paired_miss_gen = 0;
        io_size(io, &pl->last_sym), io_bool(io, &pl->has_last), io_size(io, &pl->bp_len), io_bytes(io, pl->bp_ring, sizeof pl->bp_ring);
        io_size(io, &pl->car_len), io_size(io, &pl->car_pos), io_bytes(io, pl->car_ring, sizeof pl->car_ring); }
    size_t nc = b->n_calls; io_size(io, &nc); if (!io->out) calls_free(b), b->calls = nc ? nought(nc, sizeof *b->calls) : NULL, b->n_calls = b->calls_cap = nc;
    for (size_t i = 0; i < b->n_calls; i++) {
        io_words(io, &b->calls[i].bytes, &b->calls[i].len), io_words(io, &b->calls[i].prev_bytes, &b->calls[i].prev_len), io_words(io, &b->calls[i].prev2_bytes, &b->calls[i].prev2_len), io_size(io, &b->calls[i].rec_sep), io_size(io, &b->calls[i].tok_sep);
        if (!io->out) call_pair_touch(b->call_pair_cnt, b->calls[i].prev_bytes, b->calls[i].prev_len, b->calls[i].bytes, b->calls[i].len, true);
    }
    size_t ns = b->n_schema; io_size(io, &ns); if (!io->out) body_clear_schemas(b), b->schema = ns ? nought(ns, sizeof *b->schema) : NULL, b->n_schema = b->schema_cap = ns;
    for (size_t s = 0; s < b->n_schema; s++) {
        ShSchema *sc = &b->schema[s]; io_size(io, &sc->n_toks); if (!io->out && sc->n_toks) sc->slot = nought(sc->n_toks, sizeof *sc->slot);
        for (size_t t = 0; t < sc->n_toks; t++) { ShSlot *sl = &sc->slot[t]; io_bool(io, &sl->is_keyval), io_bool(io, &sl->is_const); io_words(io, &sl->pfx, &sl->pfx_len), io_words(io, &sl->key, &sl->key_len); io_size(io, &sl->min_len), io_size(io, &sl->max_len); }
        size_t nr = sc->n_rec; io_size(io, &nr); if (!io->out && nr) sc->rec = nought(nr, sizeof *sc->rec), sc->n_rec = sc->rec_cap = nr, sc->rec_ord = nought(nr, sizeof *sc->rec_ord), sc->rec_ord_cap = nr; if (s < SH_SCHEMA_CAP) b->sc_nt[s] = sc->n_toks;
        for (size_t r = 0; r < sc->n_rec; r++) { io_words(io, &sc->rec[r].bytes, &sc->rec[r].bytes_len); if (!io->out) sc->rec[r].tok = NULL; io_fixed(io, &sc->rec[r].tok, sc->n_toks, sizeof *sc->rec[r].tok); }
        io_size(io, &sc->last_frame);
        if (!io->out) {
            sc->first_pred_slot = NONE, sc->is_multi = false;
            for (size_t r = 0; r < sc->n_rec; r++) {
                if (!sc->is_multi && buf_has_sym(sc->rec[r].bytes, sc->rec[r].bytes_len, b->rec_sep)) sc->is_multi = true;
                size_t lo = 0, hi = r; while (lo < hi) { size_t mid = lo + ((hi - lo) >> 1); if (rec_cmp_buf(&sc->rec[sc->rec_ord[mid]], sc->rec[r].bytes, sc->rec[r].bytes_len) == 1) lo = mid + 1; else hi = mid; }
                if (lo < r) memmove(sc->rec_ord + lo + 1, sc->rec_ord + lo, (r - lo) * sizeof *sc->rec_ord); sc->rec_ord[lo] = r; } } }
    if (!io->out) sh_bp_free_blocks(b);
    io_size(io, &b->bp_seen), io_size(io, &b->bp_n_rules), io_size(io, &b->bp_last_weigh), io_bool(io, &b->bp_dirty); io_bytes(io, b->bp_bit_one, sizeof b->bp_bit_one);
    for (size_t k = 0; k < CHAR_BIT; k++) { io_bool(io, &b->bp_rule[k].active), io_bool(io, &b->bp_rule[k].inv); io_size(io, &b->bp_rule[k].d1), io_size(io, &b->bp_rule[k].d2), io_size(io, &b->bp_rule[k].hit), io_size(io, &b->bp_rule[k].miss); io_bool(io, &b->bp_x_rule[k].active), io_bool(io, &b->bp_x_rule[k].inv); io_size(io, &b->bp_x_rule[k].d), io_size(io, &b->bp_x_rule[k].j), io_size(io, &b->bp_x_rule[k].hit), io_size(io, &b->bp_x_rule[k].miss); }
    for (size_t nh = 0; nh < SH_TWO; nh++) { io_bool(io, &b->bp_nib_rule[nh].active), io_bool(io, &b->bp_nib_rule[nh].cross); io_size(io, &b->bp_nib_rule[nh].op), io_size(io, &b->bp_nib_rule[nh].d1), io_size(io, &b->bp_nib_rule[nh].d2), io_size(io, &b->bp_nib_rule[nh].hit), io_size(io, &b->bp_nib_rule[nh].miss); }
    for (size_t k = 0; k < CHAR_BIT; k++) io_block(io, &b->bp_eq[k]), io_block(io, &b->bp_ne[k]), io_block(io, &b->bp_x_eq[k]), io_block(io, &b->bp_x_ne[k]);
    for (size_t nh = 0; nh < SH_TWO; nh++) io_block(io, &b->bp_nib_hit[nh]), io_block(io, &b->bp_nib_miss[nh]);
    io_size(io, &b->tmpl_sep_cap); if (!io->out) free(b->tmpl_sep), b->tmpl_sep = b->tmpl_sep_cap ? nought(b->tmpl_sep_cap, sizeof *b->tmpl_sep) : NULL; if (b->tmpl_sep_cap) io_bytes(io, b->tmpl_sep, b->tmpl_sep_cap * sizeof *b->tmpl_sep);
    size_t nt = b->n_tmpl; io_size(io, &nt); if (!io->out) { for (size_t i = 0; i < b->n_tmpl; i++) sh_tmpl_free(&b->tmpl[i]); free(b->tmpl), b->tmpl = nt ? nought(nt, sizeof *b->tmpl) : NULL, b->n_tmpl = b->tmpl_cap = nt; }
    for (size_t i = 0; i < b->n_tmpl; i++) {
        TemplateLaw *tl = &b->tmpl[i]; io_size(io, &tl->n_pfx), io_size(io, &tl->op_idx), io_size(io, &tl->n_args);
        if (!io->out) tl->is_arg = NULL, tl->is_op = NULL, tl->lit = tl->n_pfx ? nought(tl->n_pfx, sizeof *tl->lit) : NULL, tl->lit_len = NULL, tl->arg_pos = NULL;
        if (tl->n_pfx) { io_fixed(io, &tl->is_arg, tl->n_pfx, sizeof *tl->is_arg); io_fixed(io, &tl->is_op, tl->n_pfx, sizeof *tl->is_op); io_fixed(io, &tl->lit_len, tl->n_pfx, sizeof *tl->lit_len); }
        for (size_t q = 0; q < tl->n_pfx; q++) { if (tl->lit_len[q]) { if (!io->out) tl->lit[q] = NULL; io_fixed(io, &tl->lit[q], tl->lit_len[q], sizeof *tl->lit[q]); } }
        if (tl->n_args) io_fixed(io, &tl->arg_pos, tl->n_args, sizeof *tl->arg_pos);
        size_t nb = tl->n_br; io_size(io, &nb); if (!io->out) tl->br = nb ? nought(nb, sizeof *tl->br) : NULL, tl->n_br = tl->br_cap = nb;
        for (size_t bi = 0; bi < tl->n_br; bi++) {
            TmplBranch *br = &tl->br[bi]; io_words(io, &br->op, &br->op_len); size_t npc = br->n_tail; io_size(io, &npc); if (!io->out) br->tail = npc ? nought(npc, sizeof *br->tail) : NULL, br->n_tail = npc;
            for (size_t k = 0; k < br->n_tail; k++) io_size(io, &br->tail[k].kind), io_size(io, &br->tail[k].arg_idx), io_words(io, &br->tail[k].bytes, &br->tail[k].len); } }
    for (size_t s = 0; s < b->n_schema; s++) io_bool(io, &b->schema[s].has_tmpl), io_bool(io, &b->schema[s].weighed), io_size(io, &b->schema[s].hits);
    {
        ShapeCarrier *c = &b->carrier;
        if (!io->out) free(c->vig_hist), *c = (ShapeCarrier){0};
        io_size(io, &c->kind), io_size(io, &c->stride), io_size(io, &c->aux), io_size(io, &c->aux2), io_size(io, &c->err_q16), io_size(io, &c->hit_q16), io_size(io, &c->edge_hit_q16), io_size(io, &c->vig_lag), io_size(io, &c->vig_tot);
        size_t vn = (c->kind == CAR_VIG && c->vig_lag && c->vig_lag <= (SPAN_PLACES >> 1)) ? c->vig_lag * SH_BYTE : 0;
        if (vn) io_fixed(io, &c->vig_hist, vn, sizeof *c->vig_hist);
    }
    if (!io->out && b->raw_done && (b->n_schema || b->n_calls)) { ShapeTelemetry st = se->tel; sh_rebuild_laws(se, false, false), se->tel = st; } else if (!io->out) sh_rebuild_first_sym(se); }
void shape_snap_take(const ShapeEngine *se, ShapeSnap *snap) {
    *snap = (ShapeSnap){0}; if (!se || !se->body) return;
    const ShapeBody *b = se->body; struct ShapeSnapBody *sb = nought(1, sizeof *sb); sb->cur_place = b->cur_place, sb->pending_pred = b->pending_pred, sb->pending_cut = b->pending_cut, sb->pending_is_echo = b->pending_is_echo, sb->hits = se->hits, sb->tries = se->tries;
    if (b->cur_place < b->n_place) { const ShapePlace *pl = &b->place[b->cur_place]; sb->active_len = pl->len, sb->active_buf = sh_dup_words(sh_pl_cbuf(pl), pl->len), sb->prev_len = pl->prev_len, sb->prev_buf = sh_dup_words(pl->prev_buf, pl->prev_len), sb->prev2_len = pl->prev2_len, sb->prev2_buf = sh_dup_words(pl->prev2_buf, pl->prev2_len), sb->last_sym = pl->last_sym, sb->has_last = pl->has_last, sb->bp_len = pl->bp_len, sb->car_len = pl->car_len, sb->car_pos = pl->car_pos; memcpy(sb->bp_ring, pl->bp_ring, sizeof sb->bp_ring); memcpy(sb->car_ring, pl->car_ring, sizeof sb->car_ring); }
    snap->body = sb; }
void shape_snap_restore(ShapeEngine *se, const ShapeSnap *snap) {
    if (!se || !se->body || !snap || !snap->body) return;
    ShapeBody *b = se->body; const struct ShapeSnapBody *sb = snap->body; b->cur_place = sb->cur_place, b->pending_pred = sb->pending_pred, b->pending_cut = sb->pending_cut, b->pending_is_echo = sb->pending_is_echo, se->hits = sb->hits, se->tries = sb->tries; ShapePlace *pl = place_at(b, sb->cur_place);
    if (sb->active_len) pl_copy_in(pl, sb->active_buf, sb->active_len); else pl_clear_cur(pl);
    if (sb->prev_len) pl->prev_buf = room_for(pl->prev_buf, &pl->prev_cap, sb->prev_len, sizeof *pl->prev_buf), memcpy(pl->prev_buf, sb->prev_buf, sb->prev_len * sizeof *pl->prev_buf), pl_mask_rebuild(pl->prev_mask, sb->prev_buf, sb->prev_len);
    else memset(pl->prev_mask, 0, sizeof pl->prev_mask);
    if (sb->prev2_len) pl->prev2_buf = room_for(pl->prev2_buf, &pl->prev2_cap, sb->prev2_len, sizeof *pl->prev2_buf), memcpy(pl->prev2_buf, sb->prev2_buf, sb->prev2_len * sizeof *pl->prev2_buf);
    pl->len = sb->active_len, pl->prev_len = sb->prev_len, pl->prev2_len = sb->prev2_len, pl->paired_miss_gen = 0, pl->last_sym = sb->last_sym, pl->has_last = sb->has_last, pl->bp_len = sb->bp_len, pl->car_len = sb->car_len, pl->car_pos = sb->car_pos; memcpy(pl->bp_ring, sb->bp_ring, sizeof pl->bp_ring); memcpy(pl->car_ring, sb->car_ring, sizeof pl->car_ring); }
void shape_snap_free(ShapeSnap *snap) { if (snap && snap->body) free(snap->body->active_buf), free(snap->body->prev_buf), free(snap->body->prev2_buf), free(snap->body); if (snap) *snap = (ShapeSnap){0}; }
