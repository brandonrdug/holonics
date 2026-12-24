/* causal.c: Level-2 Open Causal Faces organ (zero floats, zero literals > 1, zero hashes). */
#include "holarchy/holarchy.h"
#include <stdlib.h>
#include <string.h>

typedef unsigned _BitInt(SPAN_PLACES << 1) CausalWide;
typedef unsigned _BitInt(SPAN_PLACES << (1 + 1)) CausalQuad;

static size_t delay_bin(size_t dt) {
    if (!dt) return 0;
    size_t b = hold_places(dt);
    return b < CF_DELAY_BINS ? b : CF_DELAY_BINS - 1;
}

static size_t neg_exp2_q16(size_t deficit_q16) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t top = (size_t)HOLD_FRACTION << HOLD_FRACTION;
    if (deficit_q16 >= top) return 0;
    size_t lo = 0, hi = one;
    while (hi > lo) {
        size_t mid = lo + ((hi - lo + 1) >> 1);
        if (deficit_q16 <= top - hold_lg(mid)) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}

size_t causal_gate_theta(const CausalGate *g) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    CausalWide num = 0, den = 0;
    for (size_t j = 0; j <= CF_GRID_M; j++) {
        size_t w = neg_exp2_q16(g->deficit[j]);
        den += w;
        num += (CausalWide)j * w;
    }
    if (!den) return one >> 1;
    return (size_t)(num * one / (den * CF_GRID_M));
}

void causal_gate_observe(CausalGate *g, size_t p_num, size_t q_num, size_t scale, bool censored) {
    size_t lg_ms = hold_lg(hold_product(CF_GRID_M, scale, "a causal gate scale"));
    size_t best = NONE;
    for (size_t j = 0; j <= CF_GRID_M; j++) {
        size_t f = (CF_GRID_M - j) * p_num + j * q_num;
        if (!f) f = 1;
        g->deficit[j] = hold_sum(g->deficit[j], lg_ms - hold_lg(f), "a causal gate deficit");
        if (g->deficit[j] < best) best = g->deficit[j];
    }
    for (size_t j = 0; j <= CF_GRID_M; j++) g->deficit[j] -= best;
    g->episodes++;
    if (censored) g->censored++;
}

static bool has_live_open(const CausalPlace *p) {
    for (size_t i = 0; i < p->n_open; i++)
        if (p->open[i].live && !p->open[i].discharged) return true;
    return false;
}

static bool open_id_has_live(const CausalPlace *p, size_t oid) {
    for (size_t i = 0; i < p->n_open; i++)
        if (p->open[i].live && !p->open[i].discharged && p->open[i].open_id == oid) return true;
    return false;
}

/* Explicit right-censored exposure at a boundary where unresolved openings retire
 * (one censored count per unique open_id; BoundedAdmission.lean). */
static void causal_censor_place(CausalFaces *cf, const CausalPlace *p, bool learn) {
    if (!learn || !has_live_open(p)) return;
    size_t seen[CF_MAX_OPEN], n_seen = 0;
    for (size_t i = 0; i < p->n_open; i++) {
        const CausalFace *f = p->open + i;
        if (!f->live || f->discharged) continue;
        bool dup = false;
        for (size_t k = 0; k < n_seen; k++)
            if (seen[k] == f->open_id) { dup = true; break; }
        if (dup) continue;
        if (n_seen < CF_MAX_OPEN) seen[n_seen++] = f->open_id;
        size_t dt = p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0;
        cf->surv_censored[delay_bin(dt)]++;
    }
    size_t one = (size_t)1 << HOLD_FRACTION;
    causal_gate_observe(&cf->gate, one, one, one, true);
    causal_gate_observe(&cf->cont_gate, one, one, one, true);
}

static size_t sep_end_kind(const Registers *r, size_t sym) {
    if (r->rest && r->rest[sym]) return CF_END_REST;
    if (sym == r->space) return CF_END_SPACE;
    return CF_END_MARK;
}

bool causal_is_boundary_prefix(const CausalFaces *cf, size_t sym) {
    if (!cf || sym >= CF_BYTES) return false;
    size_t min_var = 1 + 1 + 1;
    return cf->lead_var[sym] >= min_var &&
           cf->lead_var[sym] > cf->lead_miss[sym] &&
           cf->lead_hit[sym] > cf->mid_seen[sym];
}

static size_t exit_sym_kind(const CausalFaces *cf, const Registers *r, size_t sym) {
    if (sym == r->space) return CF_EXIT_SPACE;
    if ((sym < r->kinds && r->sep && r->sep[sym]) || causal_is_boundary_prefix(cf, sym)) return CF_EXIT_BREAK;
    return CF_EXIT_OTHER;
}

static void place_reset(CausalPlace *p) {
    if (p->open && p->open_cap) memset(p->open, 0, p->open_cap * sizeof *p->open);
    p->n_open = p->clause_tick = p->next_open_id = p->n_clause = p->n_regs = p->rbytes_n = p->word_len = p->open_brk = 0;
    p->apart = p->prev_rest = p->word_after_rest = p->exit_armed = false;
    p->active_reg = NONE;
    p->active_pos = p->remaining = p->n_exit_pend = 0;
    memset(p->active_end, 0, sizeof p->active_end);
    memset(p->active_exit, 0, sizeof p->active_exit);
    p->prev_clause_op = NONE;
    p->prev_clause_returned = p->cur_clause_returned = false;
    p->n_dis = 0;
    p->snap_valid = p->snap_post_ret = false;
    p->snap_prev_op = NONE;
    p->snap_n_cand = 0;
    p->snap_actor_reg = p->snap_op_id = p->snap_dest_reg = NONE;
    p->snap_actor_end = p->snap_op_end = p->snap_dest_end = 0;
    p->cont_phase = CF_CONT_IDLE;
    p->cont_origin = p->cont_actor = p->cont_op = p->cont_dest = NONE;
    p->cont_pos = p->cont_rem = p->n_cont_exit = 0;
    memset(p->cont_actor_end, 0, sizeof p->cont_actor_end);
    memset(p->cont_op_end, 0, sizeof p->cont_op_end);
    memset(p->cont_end, 0, sizeof p->cont_end);
    memset(p->cont_exit, 0, sizeof p->cont_exit);
}

static void place_free(CausalPlace *p) {
    free(p->open), free(p->clause), free(p->rbytes), free(p->rmid), free(p->roff), free(p->rlen);
    memset(p, 0, sizeof *p);
}

static CausalPlace *place_at(CausalFaces *cf, size_t k) {
    if (k >= cf->n_places) {
        size_t was = cf->n_places;
        cf->places = nought_for(cf->places, &cf->places_cap, k + 1, sizeof *cf->places);
        for (size_t i = was; i <= k; i++) {
            cf->places[i].active_reg = NONE;
            cf->places[i].prev_clause_op = NONE;
            cf->places[i].snap_prev_op = NONE;
            cf->places[i].snap_actor_reg = cf->places[i].snap_op_id = cf->places[i].snap_dest_reg = NONE;
            cf->places[i].cont_origin = cf->places[i].cont_actor = cf->places[i].cont_op = cf->places[i].cont_dest = NONE;
        }
        cf->n_places = k + 1;
    }
    return cf->places + k;
}

static size_t frame_lookup(CausalFaces *cf, const size_t *seq, size_t len, bool create) {
    if (!len) return NONE;
    size_t lim = cf->max_laws ? cf->max_laws << 1 : 0;
    size_t at = 0;
    for (size_t i = 0; i < len; i++) {
        size_t next = runs_find(&cf->frames, at, seq[i]);
        if (next == NONE) {
            if (!create || (lim && cf->n_frames >= lim)) return NONE;
            next = runs_child(&cf->frames, at, seq[i], NONE);
        }
        at = next;
    }
    if (cf->frames.node[at].n == NONE) {
        if (!create || (lim && cf->n_frames >= lim)) return NONE;
        cf->frames.node[at].n = cf->n_frames++;
    }
    return cf->frames.node[at].n;
}

void causal_init(CausalFaces *cf, Holarchy *h, Registers *reg) {
    memset(cf, 0, sizeof *cf);
    cf->h = h, cf->reg = reg;
    if (h) h->causal = cf;
    runs_init(&cf->lex, NONE);
    runs_init(&cf->op_trie, NONE);
    runs_init(&cf->frames, NONE);
    runs_init(&cf->law_idx, NONE);
    runs_init(&cf->cont_idx, NONE);
    size_t any_seq[1] = {CF_TAG_BIN_ANY};
    cf->any_bin_sig = frame_lookup(cf, any_seq, 1, true);
    (void)place_at(cf, 0);
}

void causal_reset(CausalFaces *cf) {
    if (cf->here < cf->n_places) place_reset(&cf->places[cf->here]);
}

void causal_partition(CausalFaces *cf, bool learn) {
    for (size_t k = 0; k < cf->n_places; k++) {
        causal_censor_place(cf, cf->places + k, learn);
        place_reset(cf->places + k);
    }
}

void causal_free(CausalFaces *cf) {
    if (cf->h && cf->h->causal == cf) cf->h->causal = NULL;
    runs_free(&cf->lex), runs_free(&cf->op_trie), runs_free(&cf->frames), runs_free(&cf->law_idx), runs_free(&cf->cont_idx);
    free(cf->lex_n), free(cf->lex_mark), free(cf->lex_miss_sym);
    free(cf->op_bytes), free(cf->op_off), free(cf->op_len);
    free(cf->laws), free(cf->cont_laws);
    for (size_t k = 0; k < cf->n_places; k++) place_free(&cf->places[k]);
    free(cf->places);
    memset(cf, 0, sizeof *cf);
}

static size_t law_total(const CausalLaw *law) {
    size_t tot = 0;
    for (size_t s = 0; s <= 1; s++)
        for (size_t b = 0; b < CF_DELAY_BINS; b++)
            for (size_t o = 0; o < CF_OUTCOMES; o++)
                tot += law->counts[s][b][o];
    return tot;
}

static void copy_frames_dfs(const Runs *src, size_t u, size_t *seq, size_t depth,
                            const bool *keep_f, Runs *dst, size_t *f_map, size_t *n_out) {
    const Spelling *sp = src->node + u;
    if (sp->n != NONE && keep_f[sp->n]) {
        size_t at = 0;
        for (size_t i = 0; i < depth; i++) at = runs_child(dst, at, seq[i], NONE);
        f_map[sp->n] = *n_out;
        dst->node[at].n = (*n_out)++;
    }
    if (depth >= CF_MAX_OPENER + 1 + 1) return;
    for (size_t c = 0; c < sp->kid_len; c++) {
        size_t v = src->kid[sp->kid_off + c];
        seq[depth] = src->node[v].sym;
        copy_frames_dfs(src, v, seq, depth + 1, keep_f, dst, f_map, n_out);
    }
}

static void copy_lex_dfs(const Runs *src, size_t u, unsigned char *path, size_t depth,
                         const size_t *old_n, const unsigned char *old_mark, const unsigned char *old_msym,
                         size_t cutoff, Runs *dst, size_t **new_n, unsigned char **new_mark,
                         unsigned char **new_msym, size_t *new_cap, size_t *n_out) {
    const Spelling *sp = src->node + u;
    if (sp->n != NONE && old_n[sp->n] > cutoff) {
        size_t at = 0;
        for (size_t i = 0; i < depth; i++) at = runs_child(dst, at, path[i], NONE);
        size_t id = (*n_out)++;
        dst->node[at].n = id;
        size_t was = *new_cap;
        *new_n = nought_for(*new_n, new_cap, *n_out, sizeof **new_n);
        if (*new_cap != was) {
            *new_mark = resized(*new_mark, *new_cap, sizeof **new_mark);
            *new_msym = resized(*new_msym, *new_cap, sizeof **new_msym);
            memset(*new_mark + was, 0, *new_cap - was);
            memset(*new_msym + was, 0, *new_cap - was);
        }
        (*new_n)[id] = old_n[sp->n];
        if (old_mark) (*new_mark)[id] = old_mark[sp->n];
        if (old_msym) (*new_msym)[id] = old_msym[sp->n];
    }
    if (depth >= CF_MAX_WORD) return;
    for (size_t c = 0; c < sp->kid_len; c++) {
        size_t v = src->kid[sp->kid_off + c];
        path[depth] = (unsigned char)src->node[v].sym;
        copy_lex_dfs(src, v, path, depth + 1, old_n, old_mark, old_msym, cutoff, dst, new_n, new_mark, new_msym, new_cap, n_out);
    }
}

static void compact_laws(CausalFaces *cf) {
    if (!cf->n_laws && !cf->n_frames) return;
    size_t cutoff = 1;
    size_t target = cf->max_laws ? cf->max_laws - (cf->max_laws >> 1 >> 1) : NONE;
    size_t kept = 0;
    for (;;) {
        kept = 0;
        for (size_t i = 0; i < cf->n_laws; i++)
            if (law_total(cf->laws + i) > cutoff) kept++;
        if (kept <= target || cutoff >= (NONE >> 1)) break;
        cutoff <<= 1;
    }
    bool *keep_f = cf->n_frames ? nought(cf->n_frames, sizeof *keep_f) : NULL;
    if (keep_f && cf->any_bin_sig != NONE && cf->any_bin_sig < cf->n_frames)
        keep_f[cf->any_bin_sig] = true;
    const Spelling *root = cf->law_idx.node;
    if (keep_f && cf->law_idx.n_nodes) {
        for (size_t i = 0; i < root->kid_len; i++) {
            size_t a = cf->law_idx.kid[root->kid_off + i];
            size_t old_op = cf->law_idx.node[a].sym;
            const Spelling *pa = cf->law_idx.node + a;
            for (size_t j = 0; j < pa->kid_len; j++) {
                size_t b = cf->law_idx.kid[pa->kid_off + j];
                size_t old_q = cf->law_idx.node[b].sym;
                size_t id = cf->law_idx.node[b].n;
                if (id != NONE && id < cf->n_laws && law_total(cf->laws + id) > cutoff) {
                    if (old_op < cf->n_frames) keep_f[old_op] = true;
                    if (old_q < cf->n_frames) keep_f[old_q] = true;
                }
            }
        }
    }
    size_t *f_map = cf->n_frames ? resized(NULL, cf->n_frames, sizeof *f_map) : NULL;
    for (size_t i = 0; i < cf->n_frames; i++) f_map[i] = NONE;
    Runs new_frames;
    runs_init(&new_frames, NONE);
    size_t new_n_frames = 0;
    if (keep_f && cf->frames.n_nodes) {
        size_t seq[CF_MAX_OPENER + 1 + 1];
        copy_frames_dfs(&cf->frames, 0, seq, 0, keep_f, &new_frames, f_map, &new_n_frames);
    }
    size_t new_any = (cf->any_bin_sig != NONE && cf->any_bin_sig < cf->n_frames) ? f_map[cf->any_bin_sig] : NONE;
    if (new_any == NONE) {
        size_t any_seq[1] = {CF_TAG_BIN_ANY};
        size_t at = runs_child(&new_frames, 0, any_seq[0], NONE);
        new_any = new_n_frames++;
        new_frames.node[at].n = new_any;
    }

    Runs new_idx;
    runs_init(&new_idx, NONE);
    CausalLaw *new_laws = kept ? nought(kept, sizeof *new_laws) : NULL;
    size_t new_laws_cap = kept, new_n_laws = 0;
    if (f_map && cf->law_idx.n_nodes && new_laws) {
        for (size_t i = 0; i < root->kid_len; i++) {
            size_t a = cf->law_idx.kid[root->kid_off + i];
            size_t old_op = cf->law_idx.node[a].sym;
            size_t nop = old_op < cf->n_frames ? f_map[old_op] : NONE;
            if (nop == NONE) continue;
            const Spelling *pa = cf->law_idx.node + a;
            for (size_t j = 0; j < pa->kid_len; j++) {
                size_t b = cf->law_idx.kid[pa->kid_off + j];
                size_t old_q = cf->law_idx.node[b].sym;
                size_t id = cf->law_idx.node[b].n;
                if (id == NONE || id >= cf->n_laws || law_total(cf->laws + id) <= cutoff) continue;
                size_t nq = old_q < cf->n_frames ? f_map[old_q] : NONE;
                if (nq == NONE) continue;
                size_t na = runs_child(&new_idx, 0, nop, NONE);
                size_t nb = runs_child(&new_idx, na, nq, NONE);
                size_t nid = new_n_laws++;
                new_idx.node[nb].n = nid;
                new_laws[nid] = cf->laws[id];
            }
        }
    }
    runs_free(&cf->frames), runs_free(&cf->law_idx), free(cf->laws), free(keep_f), free(f_map);
    cf->frames = new_frames, cf->n_frames = new_n_frames, cf->any_bin_sig = new_any;
    cf->law_idx = new_idx, cf->laws = new_laws, cf->n_laws = new_n_laws, cf->laws_cap = new_laws_cap;
    for (size_t k = 0; k < cf->n_places; k++) cf->places[k].n_exit_pend = 0;
}

static void compact_lex(CausalFaces *cf) {
    if (!cf->n_lex) return;
    size_t cutoff = 1;
    size_t target = cf->max_vocab ? cf->max_vocab - (cf->max_vocab >> 1 >> 1) : NONE;
    size_t kept = 0;
    for (;;) {
        kept = 0;
        for (size_t i = 0; i < cf->n_lex; i++)
            if (cf->lex_n[i] > cutoff) kept++;
        if (kept <= target || cutoff >= (NONE >> 1)) break;
        cutoff <<= 1;
    }
    Runs new_lex;
    runs_init(&new_lex, NONE);
    size_t *new_n = NULL, new_cap = 0, new_cnt = 0;
    unsigned char *new_mark = NULL, *new_msym = NULL;
    unsigned char path[CF_MAX_WORD];
    if (cf->lex.n_nodes)
        copy_lex_dfs(&cf->lex, 0, path, 0, cf->lex_n, cf->lex_mark, cf->lex_miss_sym, cutoff,
                     &new_lex, &new_n, &new_mark, &new_msym, &new_cap, &new_cnt);
    runs_free(&cf->lex), free(cf->lex_n), free(cf->lex_mark), free(cf->lex_miss_sym);
    cf->lex = new_lex, cf->lex_n = new_n, cf->lex_mark = new_mark, cf->lex_miss_sym = new_msym;
    cf->lex_cap = new_cap, cf->n_lex = new_cnt;
}

void causal_compact(CausalFaces *cf) {
    if (cf->n_laws && (!cf->max_laws || cf->n_laws >= cf->max_laws - (cf->max_laws >> 1 >> 1) ||
                       cf->n_frames >= (cf->max_laws << 1) - (cf->max_laws >> 1)))
        compact_laws(cf);
    if (cf->n_lex && (!cf->max_vocab || cf->n_lex >= cf->max_vocab - (cf->max_vocab >> 1 >> 1)))
        compact_lex(cf);
}

static void op_record_bytes(CausalFaces *cf, size_t id, const unsigned char *w, size_t len) {
    if (id >= cf->op_cap) {
        size_t was = cf->op_cap;
        cf->op_off = nought_for(cf->op_off, &cf->op_cap, id + 1, sizeof *cf->op_off);
        cf->op_len = resized(cf->op_len, cf->op_cap, sizeof *cf->op_len);
        memset(cf->op_len + was, 0, (cf->op_cap - was) * sizeof *cf->op_len);
    }
    cf->op_bytes = room_for(cf->op_bytes, &cf->op_bytes_cap, cf->op_bytes_n + len + 1, sizeof *cf->op_bytes);
    cf->op_off[id] = cf->op_bytes_n;
    cf->op_len[id] = len;
    if (len) memcpy(cf->op_bytes + cf->op_bytes_n, w, len);
    cf->op_bytes_n += len;
}

static void rebuild_op_bytes_dfs(CausalFaces *cf, size_t u, unsigned char *path, size_t depth) {
    const Spelling *sp = cf->op_trie.node + u;
    if (sp->n != NONE && sp->n < cf->n_ops) op_record_bytes(cf, sp->n, path, depth);
    if (depth >= CF_MAX_WORD) return;
    for (size_t c = 0; c < sp->kid_len; c++) {
        size_t v = cf->op_trie.kid[sp->kid_off + c];
        path[depth] = (unsigned char)cf->op_trie.node[v].sym;
        rebuild_op_bytes_dfs(cf, v, path, depth + 1);
    }
}

static void rebuild_op_bytes(CausalFaces *cf) {
    free(cf->op_bytes), free(cf->op_off), free(cf->op_len);
    cf->op_bytes = NULL, cf->op_off = cf->op_len = NULL;
    cf->op_bytes_n = cf->op_bytes_cap = cf->op_cap = 0;
    if (!cf->n_ops || !cf->op_trie.n_nodes) return;
    unsigned char path[CF_MAX_WORD];
    rebuild_op_bytes_dfs(cf, 0, path, 0);
}

static void io_runs_cf(Io *io, Runs *R) {
    if (!io->out) runs_drop_column(R);
    io_run(io, &R->node, &R->n_nodes, &R->node_cap, sizeof *R->node);
    io_run(io, &R->kid, &R->n_kid, &R->kid_cap, sizeof *R->kid);
    io_run(io, &R->gone, &R->n_gone, &R->gone_cap, sizeof *R->gone);
}

static void io_place_cf(Io *io, CausalPlace *p, size_t ver) {
    io_size(io, &p->n_open);
    if (!io->out && p->n_open) p->open = nought_for(p->open, &p->open_cap, p->n_open, sizeof *p->open);
    for (size_t i = 0; i < p->n_open; i++) {
        CausalFace *f = p->open + i;
        io_bool(io, &f->live), io_bool(io, &f->discharged), io_bool(io, &f->is_unary);
        io_size(io, &f->seq_len), io_size(io, &f->span_len);
        for (size_t j = 0; j < CF_MAX_OPENER + 1 + 1; j++) io_size(io, &f->fine_seq[j]);
        io_size(io, &f->role_a), io_size(io, &f->role_b), io_size(io, &f->open_clause);
        if (ver >= 1 + 1 + 1) io_size(io, &f->open_id);
        else if (!io->out) f->open_id = f->open_clause;
        if (ver >= (1 << (1 + 1))) io_size(io, &f->clause_id), io_bool(io, &f->from_return);
        else if (!io->out) f->clause_id = f->open_clause, f->from_return = false;
    }
    io_size(io, &p->clause_tick);
    if (ver >= 1 + 1 + 1) io_size(io, &p->next_open_id);
    else if (!io->out) p->next_open_id = p->clause_tick;
    io_size(io, &p->n_clause);
    if (!io->out && p->n_clause) p->clause = nought_for(p->clause, &p->clause_cap, p->n_clause, sizeof *p->clause);
    for (size_t i = 0; i < p->n_clause; i++) {
        CausalTok *t = p->clause + i;
        io_size(io, &t->reg_id), io_size(io, &t->op_id);
        io_bool(io, &t->is_carrier), io_bool(io, &t->is_op), io_bool(io, &t->is_glue);
    }
    io_run(io, &p->rbytes, &p->rbytes_n, &p->rbytes_cap, sizeof *p->rbytes);
    io_size(io, &p->n_regs);
    if (!io->out && p->n_regs) {
        p->roff = nought_for(p->roff, &p->regs_cap, p->n_regs, sizeof *p->roff);
        p->rlen = resized(p->rlen, p->regs_cap, sizeof *p->rlen);
        p->rmid = resized(p->rmid, p->regs_cap, sizeof *p->rmid);
        memset(p->rmid, 0, p->regs_cap * sizeof *p->rmid);
    }
    for (size_t i = 0; i < p->n_regs; i++) io_size(io, &p->roff[i]), io_size(io, &p->rlen[i]);
    if (ver >= (1 << (1 + 1)) && p->n_regs) io_bytes(io, p->rmid, p->n_regs);
    io_size(io, &p->word_len);
    if (p->word_len > CF_MAX_WORD) refuse("a causal word longer than its room");
    io_bytes(io, p->word, p->word_len);
    io_size(io, &p->open_brk);
    io_bool(io, &p->apart), io_bool(io, &p->prev_rest);
    if (ver >= 1 + 1 + 1) io_bool(io, &p->word_after_rest), io_bool(io, &p->exit_armed);
    else if (!io->out) p->word_after_rest = p->exit_armed = false;
    io_size(io, &p->active_reg), io_size(io, &p->active_pos), io_size(io, &p->remaining);
    if (ver >= 1 + 1) for (size_t i = 0; i < CF_END_KINDS; i++) io_size(io, &p->active_end[i]);
    else if (!io->out) memset(p->active_end, 0, sizeof p->active_end);
    if (ver >= 1 + 1 + 1) {
        for (size_t i = 0; i < CF_EXIT_KINDS; i++) io_size(io, &p->active_exit[i]);
        io_size(io, &p->n_exit_pend);
        if (p->n_exit_pend > CF_MAX_OPEN) refuse("causal exit pending beyond room");
        for (size_t i = 0; i < p->n_exit_pend; i++) io_size(io, &p->exit_law[i]), io_size(io, &p->exit_side[i]);
    } else if (!io->out) {
        memset(p->active_exit, 0, sizeof p->active_exit);
        p->n_exit_pend = 0;
    }
    if (ver >= (1 << (1 + 1))) {
        io_size(io, &p->prev_clause_op);
        io_bool(io, &p->prev_clause_returned), io_bool(io, &p->cur_clause_returned);
        io_size(io, &p->n_dis);
        if (p->n_dis > CF_MAX_OPEN) refuse("causal discharged pairs beyond room");
        for (size_t i = 0; i < p->n_dis; i++) io_size(io, &p->dis_a[i]), io_size(io, &p->dis_b[i]);
        io_bool(io, &p->snap_valid), io_bool(io, &p->snap_post_ret);
        io_size(io, &p->snap_prev_op), io_size(io, &p->snap_n_cand);
        if (p->snap_n_cand > CF_MAX_OPEN) refuse("causal snap cand beyond room");
        for (size_t i = 0; i < p->snap_n_cand; i++) io_bytes(io, &p->snap_cand[i], sizeof p->snap_cand[i]);
        io_size(io, &p->snap_actor_reg), io_size(io, &p->snap_actor_end);
        io_size(io, &p->snap_op_id), io_size(io, &p->snap_op_end);
        io_size(io, &p->snap_dest_reg), io_size(io, &p->snap_dest_end);
        io_size(io, &p->cont_phase), io_size(io, &p->cont_origin), io_size(io, &p->cont_actor);
        io_size(io, &p->cont_op), io_size(io, &p->cont_dest), io_size(io, &p->cont_pos), io_size(io, &p->cont_rem);
        for (size_t i = 0; i < CF_END_KINDS; i++)
            io_size(io, &p->cont_actor_end[i]), io_size(io, &p->cont_op_end[i]), io_size(io, &p->cont_end[i]);
        for (size_t i = 0; i < CF_EXIT_KINDS; i++) io_size(io, &p->cont_exit[i]);
        io_size(io, &p->n_cont_exit);
        if (p->n_cont_exit > CF_CONT_EXIT_MAX) refuse("causal cont exit beyond room");
        for (size_t i = 0; i < p->n_cont_exit; i++)
            io_size(io, &p->cont_exit_law[i]), io_size(io, &p->cont_exit_side[i]), io_size(io, &p->cont_exit_slot[i]);
    } else if (!io->out) {
        p->prev_clause_op = NONE;
        p->prev_clause_returned = p->cur_clause_returned = p->snap_valid = p->snap_post_ret = false;
        p->n_dis = 0;
        p->snap_prev_op = p->snap_actor_reg = p->snap_op_id = p->snap_dest_reg = NONE;
        p->snap_n_cand = p->snap_actor_end = p->snap_op_end = p->snap_dest_end = 0;
        p->cont_phase = CF_CONT_IDLE;
        p->cont_origin = p->cont_actor = p->cont_op = p->cont_dest = NONE;
        p->cont_pos = p->cont_rem = p->n_cont_exit = 0;
        memset(p->cont_actor_end, 0, sizeof p->cont_actor_end);
        memset(p->cont_op_end, 0, sizeof p->cont_op_end);
        memset(p->cont_end, 0, sizeof p->cont_end);
        memset(p->cont_exit, 0, sizeof p->cont_exit);
    }
}

void causal_io(Io *io, CausalFaces *cf) {
    static const char tag1[] = "causal", tag2[] = "causa2", tag3[] = "causa3", tag4[] = "causa4";
    static_assert(sizeof tag1 == sizeof tag2 && sizeof tag2 == sizeof tag3 && sizeof tag3 == sizeof tag4);
    char tag[sizeof tag4];
    if (io->out) memcpy(tag, tag4, sizeof tag);
    io_bytes(io, tag, sizeof tag);
    size_t ver = !memcmp(tag, tag4, sizeof tag) ? ((size_t)1 << (1 + 1)) :
                 !memcmp(tag, tag3, sizeof tag) ? (1 + 1 + 1) :
                 !memcmp(tag, tag2, sizeof tag) ? (1 + 1) :
                 !memcmp(tag, tag1, sizeof tag) ? 1 : 0;
    if (!ver) refuse("a causal organ of another kind");
    io_bool(io, &cf->enabled);
    io_runs_cf(io, &cf->lex);
    io_runs_cf(io, &cf->op_trie);
    io_runs_cf(io, &cf->frames);
    io_runs_cf(io, &cf->law_idx);
    io_run(io, &cf->lex_n, &cf->n_lex, &cf->lex_cap, sizeof *cf->lex_n);
    if (!io->out) {
        free(cf->lex_mark), free(cf->lex_miss_sym);
        cf->lex_mark = cf->lex_cap ? nought(cf->lex_cap, sizeof *cf->lex_mark) : NULL;
        cf->lex_miss_sym = cf->lex_cap ? nought(cf->lex_cap, sizeof *cf->lex_miss_sym) : NULL;
    }
    if (ver >= 1 + 1 + 1 && cf->n_lex) {
        io_bytes(io, cf->lex_mark, cf->n_lex);
        io_bytes(io, cf->lex_miss_sym, cf->n_lex);
    }
    io_size(io, &cf->total_words);
    io_size(io, &cf->n_ops), io_size(io, &cf->n_frames), io_size(io, &cf->any_bin_sig);
    if (ver >= 1 + 1 + 1) {
        io_run(io, &cf->laws, &cf->n_laws, &cf->laws_cap, sizeof *cf->laws);
        for (size_t i = 0; i < CF_BYTES; i++)
            io_size(io, &cf->lead_hit[i]), io_size(io, &cf->lead_miss[i]),
            io_size(io, &cf->lead_var[i]), io_size(io, &cf->mid_seen[i]);
        for (size_t b = 0; b < CF_DELAY_BINS; b++)
            io_size(io, &cf->surv_returned[b]), io_size(io, &cf->surv_displaced[b]),
            io_size(io, &cf->surv_censored[b]);
    } else if (ver == 1 + 1) {
        typedef struct {
            size_t counts[1 + 1][CF_DELAY_BINS][CF_OUTCOMES];
            size_t end_counts[1 + 1][CF_END_KINDS];
        } LawV2;
        size_t n = 0;
        io_size(io, &n);
        free(cf->laws);
        cf->n_laws = n, cf->laws_cap = n + 1;
        cf->laws = nought(cf->laws_cap, sizeof *cf->laws);
        for (size_t i = 0; i < n; i++) {
            LawV2 old = {0};
            io_bytes(io, &old, sizeof old);
            memcpy(cf->laws[i].counts, old.counts, sizeof old.counts);
            memcpy(cf->laws[i].end_counts, old.end_counts, sizeof old.end_counts);
        }
        memset(cf->lead_hit, 0, sizeof cf->lead_hit);
        memset(cf->lead_miss, 0, sizeof cf->lead_miss);
        memset(cf->lead_var, 0, sizeof cf->lead_var);
        memset(cf->mid_seen, 0, sizeof cf->mid_seen);
        memset(cf->surv_returned, 0, sizeof cf->surv_returned);
        memset(cf->surv_displaced, 0, sizeof cf->surv_displaced);
        memset(cf->surv_censored, 0, sizeof cf->surv_censored);
    } else {
        typedef struct { size_t counts[1 + 1][CF_DELAY_BINS][CF_OUTCOMES]; } LegacyLaw;
        size_t n = 0;
        io_size(io, &n);
        free(cf->laws);
        cf->n_laws = n, cf->laws_cap = n + 1;
        cf->laws = nought(cf->laws_cap, sizeof *cf->laws);
        for (size_t i = 0; i < n; i++) {
            LegacyLaw old = {0};
            io_bytes(io, &old, sizeof old);
            memcpy(cf->laws[i].counts, old.counts, sizeof old.counts);
        }
        memset(cf->lead_hit, 0, sizeof cf->lead_hit);
        memset(cf->lead_miss, 0, sizeof cf->lead_miss);
        memset(cf->lead_var, 0, sizeof cf->lead_var);
        memset(cf->mid_seen, 0, sizeof cf->mid_seen);
        memset(cf->surv_returned, 0, sizeof cf->surv_returned);
        memset(cf->surv_displaced, 0, sizeof cf->surv_displaced);
        memset(cf->surv_censored, 0, sizeof cf->surv_censored);
    }
    for (size_t j = 0; j <= CF_GRID_M; j++) io_size(io, &cf->gate.deficit[j]);
    io_size(io, &cf->gate.episodes), io_size(io, &cf->gate.censored);
    if (ver >= (1 << (1 + 1))) {
        io_runs_cf(io, &cf->cont_idx);
        io_run(io, &cf->cont_laws, &cf->n_cont_laws, &cf->cont_laws_cap, sizeof *cf->cont_laws);
        io_run(io, &cf->op_bytes, &cf->op_bytes_n, &cf->op_bytes_cap, sizeof *cf->op_bytes);
        size_t n_op_meta = cf->n_ops;
        io_size(io, &n_op_meta);
        if (!io->out) {
            free(cf->op_off), free(cf->op_len);
            cf->op_cap = n_op_meta + 1;
            cf->op_off = nought(cf->op_cap, sizeof *cf->op_off);
            cf->op_len = nought(cf->op_cap, sizeof *cf->op_len);
        }
        for (size_t i = 0; i < n_op_meta; i++) io_size(io, &cf->op_off[i]), io_size(io, &cf->op_len[i]);
        io_size(io, &cf->surv_opened);
        for (size_t b = 0; b < CF_DELAY_BINS; b++) io_size(io, &cf->surv_superseded[b]);
        io_size(io, &cf->bytes_seen), io_size(io, &cf->bytes_eligible);
        io_size(io, &cf->words_seen), io_size(io, &cf->words_eligible);
        io_size(io, &cf->cont_attempts), io_size(io, &cf->cont_admitted), io_size(io, &cf->cont_declined);
        io_size(io, &cf->cont_mode);
        for (size_t j = 0; j <= CF_GRID_M; j++) io_size(io, &cf->cont_gate.deficit[j]);
        io_size(io, &cf->cont_gate.episodes), io_size(io, &cf->cont_gate.censored);
    } else if (!io->out) {
        runs_free(&cf->cont_idx), runs_init(&cf->cont_idx, NONE);
        free(cf->cont_laws), cf->cont_laws = NULL, cf->n_cont_laws = cf->cont_laws_cap = 0;
        cf->surv_opened = 0;
        memset(cf->surv_superseded, 0, sizeof cf->surv_superseded);
        cf->bytes_seen = cf->bytes_eligible = cf->words_seen = cf->words_eligible = 0;
        cf->cont_attempts = cf->cont_admitted = cf->cont_declined = cf->cont_mode = 0;
        memset(&cf->cont_gate, 0, sizeof cf->cont_gate);
        rebuild_op_bytes(cf);
    }
    size_t np = cf->n_places;
    io_size(io, &np);
    if (!io->out) {
        for (size_t k = 0; k < cf->n_places; k++) place_free(&cf->places[k]);
        free(cf->places);
        cf->places = NULL, cf->n_places = cf->places_cap = 0;
        if (np) (void)place_at(cf, np - 1);
    }
    for (size_t k = 0; k < np; k++) io_place_cf(io, &cf->places[k], ver);
    io_size(io, &cf->here);
}

static size_t lex_find_id(const CausalFaces *cf, const unsigned char *w, size_t len) {
    if (!len || !cf->lex.n_nodes) return NONE;
    size_t at = 0;
    for (size_t i = 0; i < len; i++) {
        size_t next = runs_find(&cf->lex, at, w[i]);
        if (next == NONE) return NONE;
        at = next;
    }
    return cf->lex.node[at].n;
}

static size_t lex_count(CausalFaces *cf, const unsigned char *w, size_t len, bool learn) {
    size_t at = 0;
    for (size_t i = 0; i < len; i++) {
        size_t next = runs_find(&cf->lex, at, w[i]);
        if (next == NONE) {
            if (!learn || (cf->max_vocab && cf->n_lex >= cf->max_vocab)) {
                if (learn) cf->total_words++;
                return 0;
            }
            next = runs_child(&cf->lex, at, w[i], NONE);
        }
        at = next;
    }
    size_t id = cf->lex.node[at].n;
    if (id == NONE) {
        if (!learn || (cf->max_vocab && cf->n_lex >= cf->max_vocab)) {
            if (learn) cf->total_words++;
            return 0;
        }
        id = cf->n_lex++;
        cf->lex.node[at].n = id;
        size_t was = cf->lex_cap;
        cf->lex_n = nought_for(cf->lex_n, &cf->lex_cap, cf->n_lex, sizeof *cf->lex_n);
        if (cf->lex_cap != was) {
            cf->lex_mark = resized(cf->lex_mark, cf->lex_cap, sizeof *cf->lex_mark);
            cf->lex_miss_sym = resized(cf->lex_miss_sym, cf->lex_cap, sizeof *cf->lex_miss_sym);
            memset(cf->lex_mark + was, 0, cf->lex_cap - was);
            memset(cf->lex_miss_sym + was, 0, cf->lex_cap - was);
        }
    }
    if (learn) cf->lex_n[id]++, cf->total_words++;
    return cf->lex_n[id];
}

static void classify_word(CausalFaces *cf, const unsigned char *w, size_t len, bool learn,
                          bool *is_carrier, bool *is_op, bool *is_glue) {
    *is_carrier = true, *is_op = false, *is_glue = false;
    const Registers *r = cf->reg;
    if (!r || !len) { *is_carrier = false; return; }
    if (len == 1 && w[0] < r->kinds && r->sep && r->sep[w[0]]) {
        *is_carrier = false, *is_op = true, *is_glue = true;
        return;
    }
    size_t c = lex_count(cf, w, len, learn);
    size_t N = cf->total_words;
    if (!c || !N) return;
    if ((CausalWide)c * ((size_t)1 << (HOLD_FRACTION >> 1)) >= N) {
        *is_carrier = false, *is_op = true, *is_glue = true;
        return;
    }
    if ((CausalWide)c * c * c >= N) *is_op = true;
}

static size_t op_intern(CausalFaces *cf, const unsigned char *w, size_t len, bool create) {
    size_t at = 0;
    for (size_t i = 0; i < len; i++) {
        size_t next = runs_find(&cf->op_trie, at, w[i]);
        if (next == NONE) {
            if (!create || (cf->max_vocab && cf->n_ops >= cf->max_vocab)) return NONE;
            next = runs_child(&cf->op_trie, at, w[i], NONE);
        }
        at = next;
    }
    if (cf->op_trie.node[at].n == NONE) {
        if (!create || (cf->max_vocab && cf->n_ops >= cf->max_vocab)) return NONE;
        size_t id = cf->n_ops++;
        cf->op_trie.node[at].n = id;
        op_record_bytes(cf, id, w, len);
    }
    return cf->op_trie.node[at].n;
}

static size_t reg_find(const CausalPlace *p, const unsigned char *w, size_t len) {
    for (size_t i = 0; i < p->n_regs; i++)
        if (p->rlen[i] == len && !memcmp(p->rbytes + p->roff[i], w, len)) return i;
    return NONE;
}

static size_t reg_intern(CausalPlace *p, const unsigned char *w, size_t len) {
    size_t found = reg_find(p, w, len);
    if (found != NONE) return found;
    size_t id = p->n_regs++, was = p->regs_cap;
    p->roff = room_for(p->roff, &p->regs_cap, p->n_regs, sizeof *p->roff);
    p->rlen = resized(p->rlen, p->regs_cap, sizeof *p->rlen);
    p->rmid = resized(p->rmid, p->regs_cap, sizeof *p->rmid);
    if (p->regs_cap > was) memset(p->rmid + was, 0, (p->regs_cap - was) * sizeof *p->rmid);
    p->rbytes = room_for(p->rbytes, &p->rbytes_cap, p->rbytes_n + len + 1, sizeof *p->rbytes);
    p->roff[id] = p->rbytes_n, p->rlen[id] = len, p->rmid[id] = 0;
    memcpy(p->rbytes + p->rbytes_n, w, len);
    p->rbytes_n += len;
    return id;
}

static size_t law_lookup_id(CausalFaces *cf, size_t opener, size_t query, bool create) {
    if (opener == NONE || query == NONE) return NONE;
    size_t a = runs_find(&cf->law_idx, 0, opener);
    if (a == NONE) {
        if (!create || (cf->max_laws && cf->n_laws >= cf->max_laws)) return NONE;
        a = runs_child(&cf->law_idx, 0, opener, NONE);
    }
    size_t b = runs_find(&cf->law_idx, a, query);
    if (b == NONE) {
        if (!create || (cf->max_laws && cf->n_laws >= cf->max_laws)) return NONE;
        b = runs_child(&cf->law_idx, a, query, NONE);
    }
    size_t id = cf->law_idx.node[b].n;
    if (id == NONE) {
        if (!create || (cf->max_laws && cf->n_laws >= cf->max_laws)) return NONE;
        id = cf->n_laws++;
        cf->law_idx.node[b].n = id;
        cf->laws = nought_for(cf->laws, &cf->laws_cap, cf->n_laws, sizeof *cf->laws);
    }
    return id;
}

static size_t fill_span_seq(const CausalPlace *p, size_t lo, size_t hi, size_t max_span, size_t tag, size_t *out) {
    if (hi <= lo || hi > lo + max_span) return 0;
    size_t k = 0;
    out[k++] = tag;
    for (size_t i = lo; i < hi; i++)
        out[k++] = p->clause[i].is_op ? p->clause[i].op_id + CF_HUB_OFFSET : CF_SLOT_GAP;
    return k;
}

static size_t fill_head_seq(const CausalPlace *p, size_t lo, size_t hi, size_t *out) {
    if (hi <= lo || hi > lo + CF_MAX_QUERY) return 0;
    size_t fallback = NONE;
    for (size_t i = lo; i < hi; i++) {
        if (!p->clause[i].is_op) continue;
        if (!p->clause[i].is_glue) {
            out[0] = CF_TAG_HEAD;
            out[1] = p->clause[i].op_id + CF_HUB_OFFSET;
            return 1 + 1;
        }
        fallback = p->clause[i].op_id;
    }
    if (fallback != NONE) {
        out[0] = CF_TAG_HEAD;
        out[1] = fallback + CF_HUB_OFFSET;
        return 1 + 1;
    }
    return 0;
}

static void push_face_inline(CausalFaces *cf, CausalPlace *p, bool is_unary, bool from_return, const size_t *fseq,
                             size_t slen, size_t span_len, size_t a, size_t b, size_t open_id, size_t clause_id, bool learn) {
    if (!slen) return;
    if (p->open_cap < CF_MAX_OPEN) p->open = nought_for(p->open, &p->open_cap, CF_MAX_OPEN, sizeof *p->open);
    bool new_oid = !open_id_has_live(p, open_id);
    size_t slot = NONE, oldest = 0;
    for (size_t i = 0; i < CF_MAX_OPEN; i++) {
        if (p->open[i].live && p->open[i].is_unary == is_unary && p->open[i].seq_len == slen &&
            p->open[i].role_a == a && p->open[i].role_b == b &&
            !memcmp(p->open[i].fine_seq, fseq, slen * sizeof *fseq)) {
            bool was_live = !p->open[i].discharged;
            size_t old_oid = p->open[i].open_id;
            size_t old_dt = p->clause_tick >= p->open[i].open_clause ? p->clause_tick - p->open[i].open_clause : 0;
            p->open[i].open_clause = p->clause_tick;
            p->open[i].open_id = open_id;
            p->open[i].clause_id = clause_id;
            p->open[i].from_return = from_return;
            p->open[i].discharged = false;
            if (learn) {
                if (was_live && old_oid != open_id && !open_id_has_live(p, old_oid))
                    cf->surv_superseded[delay_bin(old_dt)]++;
                if (new_oid && old_oid != open_id) cf->surv_opened++;
            }
            return;
        }
        if (!p->open[i].live && slot == NONE) slot = i;
        if (p->open[i].live && p->open[i].open_clause < p->open[oldest].open_clause) oldest = i;
    }
    bool evicted = false;
    size_t ev_oid = NONE, ev_dt = 0;
    if (slot == NONE) {
        slot = oldest;
        if (p->open[slot].live && !p->open[slot].discharged) {
            evicted = true;
            ev_oid = p->open[slot].open_id;
            ev_dt = p->clause_tick >= p->open[slot].open_clause ? p->clause_tick - p->open[slot].open_clause : 0;
        }
    }
    CausalFace *f = p->open + slot;
    memset(f, 0, sizeof *f);
    f->live = true, f->discharged = false, f->is_unary = is_unary, f->from_return = from_return;
    f->seq_len = slen, f->span_len = span_len ? span_len : 1;
    memcpy(f->fine_seq, fseq, slen * sizeof *fseq);
    f->role_a = a, f->role_b = b, f->open_clause = p->clause_tick, f->open_id = open_id, f->clause_id = clause_id;
    if (slot >= p->n_open) p->n_open = slot + 1;
    if (learn) {
        if (evicted && ev_oid != open_id && !open_id_has_live(p, ev_oid))
            cf->surv_displaced[delay_bin(ev_dt)]++;
        if (new_oid) cf->surv_opened++;
    }
}

static size_t recency_weight(size_t dt) {
    if (!dt) return (size_t)1 << (1 << 1 << 1);
    if (dt == 1) return (size_t)1 << (1 + 1 + 1);
    if (dt <= 1 + 1 + 1) return (size_t)1 << (1 + 1);
    return 1;
}

static bool read_law(const CausalLaw *law, size_t side, size_t dbin, bool unary, size_t *cc_out, size_t *cs_out, size_t *ct_out) {
    if (!law) return false;
    size_t cc = law->counts[side][dbin][CF_OUT_CONJ];
    size_t cs = unary ? 0 : law->counts[side][dbin][CF_OUT_SAME];
    size_t ct = cc + cs + law->counts[side][dbin][CF_OUT_OTHER];
    if (ct < CF_MIN_OBS) {
        cc = cs = ct = 0;
        for (size_t b = 0; b < CF_DELAY_BINS; b++) {
            cc += law->counts[side][b][CF_OUT_CONJ];
            if (!unary) cs += law->counts[side][b][CF_OUT_SAME];
            ct += law->counts[side][b][CF_OUT_CONJ] + (unary ? 0 : law->counts[side][b][CF_OUT_SAME]) + law->counts[side][b][CF_OUT_OTHER];
        }
    }
    if (ct < CF_MIN_OBS) return false;
    *cc_out = cc, *cs_out = cs, *ct_out = ct;
    return true;
}

static void add_end_vote(CausalWide *end_scores, CausalWide *exit_scores, size_t reg,
                         const CausalLaw *law, size_t side, CausalWide w) {
    if (!law || !w) return;
    if (end_scores) {
        size_t et = 0;
        for (size_t k = 0; k < CF_END_KINDS; k++) et += law->end_counts[side][k];
        if (et >= CF_MIN_OBS)
            for (size_t k = 0; k < CF_END_KINDS; k++)
                end_scores[reg * CF_END_KINDS + k] += w * law->end_counts[side][k] / et;
    }
    if (exit_scores) {
        size_t xt = 0;
        for (size_t k = 0; k < CF_EXIT_KINDS; k++) xt += law->exit_counts[side][k];
        if (xt >= CF_MIN_OBS)
            for (size_t k = 0; k < CF_EXIT_KINDS; k++)
                exit_scores[reg * CF_EXIT_KINDS + k] += w * law->exit_counts[side][k] / xt;
    }
}

/* Preserve how a unary candidate meets the carriers in the current clause prefix,
 * anchored to the exact opening generation open_id (computed identically pre-arrival and at query). */
static size_t contact_tag(const CausalPlace *p, const CausalFace *f, const size_t *rpos, size_t nr) {
    size_t tag = CF_TAG_EMP_F;
    for (size_t j = 0; j < nr; j++) {
        size_t a = p->clause[rpos[j]].reg_id;
        if (a == f->role_a) return CF_TAG_REPEAT;
        if (tag == CF_TAG_SHARED) continue;
        tag = CF_TAG_SEPARATE;
        for (size_t k = 0; k < p->n_open; k++) {
            const CausalFace *g = p->open + k;
            if (g->is_unary || !g->live || g->discharged || g->clause_id != f->clause_id) continue;
            if ((g->role_a == a && g->role_b == f->role_a) || (g->role_b == a && g->role_a == f->role_a)) {
                tag = CF_TAG_SHARED;
                break;
            }
        }
    }
    return tag;
}

typedef struct { size_t idx; CausalWide rem; } LrEntry;

static bool lr_better(LrEntry a, LrEntry b) {
    return a.rem != b.rem ? a.rem > b.rem : a.idx < b.idx;
}

static void lr_sort(LrEntry *a, LrEntry *tmp, size_t n) {
    for (size_t w = 1; w < n; w <<= 1) {
        for (size_t lo = 0; lo < n; lo += w << 1) {
            size_t mid = lo + w < n ? lo + w : n;
            size_t hi = mid + w < n ? mid + w : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) tmp[k++] = lr_better(a[i], a[j]) ? a[i++] : a[j++];
            while (i < mid) tmp[k++] = a[i++];
            while (j < hi) tmp[k++] = a[j++];
        }
        memcpy(a, tmp, n * sizeof *a);
    }
}

/* Exact order-independent Hamilton / largest-remainder allocation:
 * divides `budget` across `n` nonnegative weights w[0..n-1] summing to `tot > 0`,
 * breaking remainder ties by canonical ascending index. Guarantees exact mass
 * conservation (sum(out) == budget), zero allocation to zero-weight slots, and
 * minimum L2 squared allocation error (Stage9BProofs.lean). */
static void alloc_largest_remainder(size_t *out, size_t n, const CausalWide *w, size_t budget, CausalWide tot) {
    if (!n) return;
    memset(out, 0, n * sizeof *out);
    if (!budget || !tot) return;
    LrEntry *ord = nought(n, sizeof *ord), *tmp = nought(n, sizeof *tmp);
    size_t used = 0;
    for (size_t i = 0; i < n; i++) {
        CausalWide num = w[i] * budget;
        out[i] = (size_t)(num / tot);
        used += out[i];
        ord[i] = (LrEntry){i, num % tot};
    }
    size_t left = budget - used;
    if (left) {
        if (n > 1) lr_sort(ord, tmp, n);
        for (size_t i = 0; i < left && i < n; i++) out[ord[i].idx]++;
    }
    free(tmp), free(ord);
}

typedef struct {
    CausalWide w;
    const CausalLaw *law;
    size_t law_id, side;
    bool is_binary;
} WitnessCell;

static void record_witness(WitnessCell *cell, CausalWide w, const CausalLaw *law,
                           size_t law_id, size_t side, bool is_binary) {
    if (!w) return;
    bool take = false;
    if (w > cell->w) take = true;
    else if (w == cell->w) {
        if (is_binary != cell->is_binary) take = is_binary;
        else if (law_id != cell->law_id) take = law_id < cell->law_id;
        else take = side < cell->side;
    }
    if (take) *cell = (WitnessCell){w, law, law_id, side, is_binary};
}

/* Witness-indexed commuting candidate pricing over pre-arrival identities [0..nc-1]
 * plus common novelty escape [nc]. Deduplicates binary & unary projections within each
 * opening (open_id, candidate), pools mutually exclusive openings by commutative sum,
 * and allocates by canonical largest-remainder rounding: invariant to p->open[] order,
 * exact sum(p_rel) == sum(q_pre) == sum(mix) == one with strict >= 1 cell support. */
static size_t score_place_dist(CausalFaces *cf, const CausalPlace *p, size_t *best_reg,
                               size_t *p_rel_target, size_t *p_pre_target, size_t target_reg,
                               bool *voted_out, size_t *rel_all, size_t *pre_all, size_t *mix_all,
                               size_t cap, size_t *best_end, size_t *best_exit) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t nc = p->n_regs;
    if (voted_out) *voted_out = false;
    if (best_end) memset(best_end, 0, CF_END_KINDS * sizeof *best_end);
    if (best_exit) memset(best_exit, 0, CF_EXIT_KINDS * sizeof *best_exit);
    if (!nc || !p->n_open || !p->n_clause || nc + 1 >= one) {
        if (best_reg) *best_reg = NONE;
        if (p_rel_target) *p_rel_target = one;
        if (p_pre_target) *p_pre_target = one;
        return 0;
    }
    size_t rpos[CF_MAX_OPEN], nr = 0;
    for (size_t j = 0; j < p->n_clause && nr < CF_MAX_OPEN; j++)
        if (p->clause[j].is_carrier) rpos[nr++] = j;

    size_t oids[CF_MAX_OPEN], n_oid = 0;
    for (size_t fi = 0; fi < p->n_open && n_oid < CF_MAX_OPEN; fi++) {
        const CausalFace *f = p->open + fi;
        if (!f->live || f->discharged) continue;
        size_t oid = f->open_id, at = 0;
        while (at < n_oid && oids[at] < oid) at++;
        if (at < n_oid && oids[at] == oid) continue;
        for (size_t k = n_oid; k > at; k--) oids[k] = oids[k - 1];
        oids[at] = oid, n_oid++;
    }
    if (!n_oid) {
        if (best_reg) *best_reg = NONE;
        if (p_rel_target) *p_rel_target = one;
        if (p_pre_target) *p_pre_target = one;
        return 0;
    }

    WitnessCell *wit = nought(n_oid * nc, sizeof *wit);
    CausalWide *scores = nought(nc + 1, sizeof *scores);
    CausalWide *end_scores = best_end ? nought((nc + 1) * CF_END_KINDS, sizeof *end_scores) : NULL;
    CausalWide *exit_scores = best_exit ? nought((nc + 1) * CF_EXIT_KINDS, sizeof *exit_scores) : NULL;
    for (size_t i = 0; i <= nc; i++) scores[i] = 1;
    bool any = false;

    size_t qf_seq[CF_MAX_QUERY + 1 + 1];
    size_t qf_len = fill_span_seq(p, 0, p->n_clause, CF_MAX_QUERY, CF_TAG_EMP_F, qf_seq);

    size_t af_sig[CF_MAX_OPEN], ah_sig[CF_MAX_OPEN];
    for (size_t r = 0; r < nr; r++) {
        size_t s1[CF_MAX_QUERY + 1 + 1], s3[1 + 1];
        size_t l1 = fill_span_seq(p, rpos[r] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, s1);
        size_t l3 = fill_head_seq(p, rpos[r] + 1, p->n_clause, s3);
        af_sig[r] = frame_lookup(cf, s1, l1, false);
        ah_sig[r] = frame_lookup(cf, s3, l3, false);
    }

    size_t gain_scale = (size_t)1 << (HOLD_FRACTION >> 1);
    size_t boost_fine = (size_t)1 << (1 << 1 << 1);
    size_t boost_mid  = (size_t)1 << (1 + 1 + 1);
    size_t boost_uf   = (size_t)1 << (1 + 1);
    size_t boost_ub   = (size_t)1 << 1;
    size_t third = 1 + 1 + 1, quarter = (size_t)1 << (1 + 1);
    for (size_t fi = 0; fi < p->n_open; fi++) {
        const CausalFace *f = p->open + fi;
        if (!f->live || f->discharged) continue;
        size_t oi = 0;
        while (oi < n_oid && oids[oi] != f->open_id) oi++;
        if (oi >= n_oid) continue;
        size_t dt = p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0;
        size_t dbin = delay_bin(dt);
        size_t of_sig = frame_lookup(cf, f->fine_seq, f->seq_len, false);
        if (!f->is_unary && nr) {
            size_t oh_sig = NONE;
            if (f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET) {
                size_t oh_seq[1 + 1] = {CF_TAG_OP_HEAD, f->fine_seq[1]};
                oh_sig = frame_lookup(cf, oh_seq, 1 + 1, false);
            }
            for (size_t a = 0; a < nr; a++) {
                if (rpos[a] + 1 >= p->n_clause) continue;
                size_t anc = p->clause[rpos[a]].reg_id;
                if (anc != f->role_a && anc != f->role_b) continue;
                size_t side = anc == f->role_a ? 0 : 1;
                size_t conj = side ? f->role_a : f->role_b;
                size_t cc = 0, cs = 0, ct = 0;
                size_t tier = boost_fine;
                size_t lid = law_lookup_id(cf, of_sig, af_sig[a], false);
                const CausalLaw *law = lid == NONE ? NULL : cf->laws + lid;
                bool ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                if (!ok && oh_sig != NONE) {
                    tier = boost_mid;
                    lid = law_lookup_id(cf, oh_sig, ah_sig[a], false);
                    law = lid == NONE ? NULL : cf->laws + lid;
                    ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                }
                if (!ok) {
                    tier = 1;
                    lid = law_lookup_id(cf, cf->any_bin_sig, ah_sig[a], false);
                    law = lid == NONE ? NULL : cf->laws + lid;
                    ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                }
                if (!ok) continue;
                if (cc * third <= ct && cs * third <= ct) continue;
                any = true;
                size_t direct = CF_MAX_OPENER + 1 - (f->span_len <= CF_MAX_OPENER ? f->span_len : CF_MAX_OPENER);
                size_t rec = recency_weight(dt) * tier * direct;
                if (cc && conj < nc) {
                    CausalWide w = (CausalWide)cc * gain_scale * rec / (ct + 1);
                    record_witness(wit + oi * nc + conj, w, law, lid, side, true);
                }
                if (cs && anc < nc) {
                    CausalWide w = (CausalWide)cs * gain_scale * rec / (ct + 1);
                    record_witness(wit + oi * nc + anc, w, law, lid, side, true);
                }
            }
        } else if (f->is_unary && f->role_a < nc) {
            size_t ctag = contact_tag(p, f, rpos, nr);
            qf_seq[0] = ctag;
            size_t qf_sig = frame_lookup(cf, qf_seq, qf_len, false);
            size_t cc = 0, cs = 0, ct = 0;
            size_t tier = boost_uf;
            size_t lid = law_lookup_id(cf, of_sig, qf_sig, false);
            const CausalLaw *law = lid == NONE ? NULL : cf->laws + lid;
            bool ok = read_law(law, 0, dbin, true, &cc, &cs, &ct);
            if (!ok && f->seq_len > (1 << 1 << 1)) {
                tier = boost_ub;
                size_t base_sig = frame_lookup(cf, f->fine_seq, 1 << 1 << 1, false);
                lid = law_lookup_id(cf, base_sig, qf_sig, false);
                law = lid == NONE ? NULL : cf->laws + lid;
                ok = read_law(law, 0, dbin, true, &cc, &cs, &ct);
            }
            /* Fallback to separate unconditioned unary prior (preserves legacy causa1/causa2 counts
             * and early cold-start evidence without duplicating votes when conditional evidence exists). */
            if (!ok && ctag != CF_TAG_EMP_F) {
                qf_seq[0] = CF_TAG_EMP_F;
                size_t emp_sig = frame_lookup(cf, qf_seq, qf_len, false);
                tier = boost_ub;
                lid = law_lookup_id(cf, of_sig, emp_sig, false);
                law = lid == NONE ? NULL : cf->laws + lid;
                ok = read_law(law, 0, dbin, true, &cc, &cs, &ct);
                if (!ok && f->seq_len > (1 << 1 << 1)) {
                    tier = 1;
                    size_t base_sig = frame_lookup(cf, f->fine_seq, 1 << 1 << 1, false);
                    lid = law_lookup_id(cf, base_sig, emp_sig, false);
                    law = lid == NONE ? NULL : cf->laws + lid;
                    ok = read_law(law, 0, dbin, true, &cc, &cs, &ct);
                }
            }
            if (!ok || cc < third || cc * quarter < ct) continue;
            any = true;
            size_t rec = recency_weight(dt) * tier;
            CausalWide w = (CausalWide)cc * gain_scale * rec / (ct + 1);
            record_witness(wit + oi * nc + f->role_a, w, law, lid, 0, false);
        }
    }

    for (size_t oi = 0; oi < n_oid; oi++) {
        for (size_t r = 0; r < nc; r++) {
            const WitnessCell *wc = wit + oi * nc + r;
            if (!wc->w) continue;
            scores[r] += wc->w;
            if (wc->law) add_end_vote(end_scores, exit_scores, r, wc->law, wc->side, wc->w);
        }
    }
    free(wit);

    size_t slots = nc + 1, budget = one - slots;
    size_t t_idx = target_reg < nc ? target_reg : nc;
    CausalWide tot = 0, best_s = 0;
    size_t best_i = 0, ties = 0;
    for (size_t i = 0; i <= nc; i++) tot += scores[i];
    for (size_t i = 0; i < nc; i++) {
        if (scores[i] > best_s) best_s = scores[i], best_i = i, ties = 1;
        else if (scores[i] == best_s) ties++;
    }
    size_t theta = causal_gate_theta(&cf->gate);
    size_t *rel_v = nought(slots, sizeof *rel_v);
    size_t *pre_v = nought(slots, sizeof *pre_v);
    size_t *mix_v = nought(slots, sizeof *mix_v);
    CausalWide *mnum = nought(slots, sizeof *mnum);
    size_t uq = budget / slots, ur = budget % slots;
    for (size_t i = 0; i < slots; i++) rel_v[i] = 1 + uq + (i < ur ? 1 : 0);
    if (any) {
        alloc_largest_remainder(pre_v, slots, scores, budget, tot);
        for (size_t i = 0; i < slots; i++) pre_v[i]++;
    } else {
        memcpy(pre_v, rel_v, slots * sizeof *pre_v);
    }
    for (size_t i = 0; i < slots; i++)
        mnum[i] = (CausalWide)(one - theta) * rel_v[i] + (CausalWide)theta * pre_v[i];
    alloc_largest_remainder(mix_v, slots, mnum, one, (CausalWide)one * one);

    for (size_t i = 0; i < slots; i++) {
        if (rel_all && i < cap) rel_all[i] = rel_v[i];
        if (pre_all && i < cap) pre_all[i] = pre_v[i];
        if (mix_all && i < cap) mix_all[i] = mix_v[i];
    }
    size_t r_target = rel_v[t_idx], q_target = pre_v[t_idx], m_best = mix_v[best_i];
    free(mnum), free(mix_v), free(pre_v), free(rel_v);

    if (any && ties == 1 && best_end && end_scores) {
        CausalWide esum = 0;
        for (size_t k = 0; k < CF_END_KINDS; k++) esum += end_scores[best_i * CF_END_KINDS + k];
        if (esum) alloc_largest_remainder(best_end, CF_END_KINDS, end_scores + best_i * CF_END_KINDS, one, esum);
    }
    if (any && ties == 1 && best_exit && exit_scores) {
        CausalWide xsum = 0;
        for (size_t k = 0; k < CF_EXIT_KINDS; k++) xsum += exit_scores[best_i * CF_EXIT_KINDS + k];
        if (xsum) alloc_largest_remainder(best_exit, CF_EXIT_KINDS, exit_scores + best_i * CF_EXIT_KINDS, one, xsum);
    }
    free(exit_scores);
    free(end_scores);
    free(scores);

    if (p_rel_target) *p_rel_target = r_target;
    if (p_pre_target) *p_pre_target = q_target;
    if (voted_out) *voted_out = any;
    if (!any) {
        if (best_reg) *best_reg = NONE;
        return 0;
    }
    if (best_reg) *best_reg = ties == 1 ? best_i : NONE;
    return ties == 1 ? m_best : 0;
}

static size_t score_place(CausalFaces *cf, const CausalPlace *p, size_t *best_reg,
                          size_t *p_rel_target, size_t *p_pre_target, size_t target_reg, bool *voted_out) {
    return score_place_dist(cf, p, best_reg, p_rel_target, p_pre_target, target_reg, voted_out, NULL, NULL, NULL, 0, NULL, NULL);
}

static void arm_exit_pend(CausalPlace *p, size_t law_id, size_t side) {
    if (law_id == NONE || p->n_exit_pend >= CF_MAX_OPEN) return;
    for (size_t i = 0; i < p->n_exit_pend; i++)
        if (p->exit_law[i] == law_id && p->exit_side[i] == side) return;
    p->exit_law[p->n_exit_pend] = law_id;
    p->exit_side[p->n_exit_pend] = side;
    p->n_exit_pend++;
}

static void record_obs_sig(CausalFaces *cf, CausalPlace *p, size_t osig, const size_t *qseq, size_t qlen,
                           size_t side, size_t dbin, size_t out, size_t end_kind, bool born) {
    if (osig == NONE || !qlen) return;
    size_t qsig = frame_lookup(cf, qseq, qlen, born);
    if (qsig == NONE) return;
    size_t id = law_lookup_id(cf, osig, qsig, born);
    if (id != NONE) {
        CausalLaw *law = cf->laws + id;
        law->counts[side][dbin][out]++;
        if (out != CF_OUT_OTHER && end_kind < CF_END_KINDS) {
            law->end_counts[side][end_kind]++;
            if (p && end_kind == CF_END_REST) arm_exit_pend(p, id, side);
        }
    }
}

static void record_obs(CausalFaces *cf, CausalPlace *p, const size_t *oseq, size_t olen, const size_t *qseq, size_t qlen,
                       size_t side, size_t dbin, size_t out, size_t end_kind, bool born) {
    if (!olen || !qlen) return;
    size_t osig = frame_lookup(cf, oseq, olen, born);
    if (osig == NONE) return;
    record_obs_sig(cf, p, osig, qseq, qlen, side, dbin, out, end_kind, born);
}

/* Prospective pre-observation update: price pre_reg (or escape when NONE) against
 * existing local history and record law outcomes and closing boundary class BEFORE interning any novel word. */
static void observe_arrival(CausalFaces *cf, CausalPlace *p, size_t pre_reg, size_t end_kind) {
    size_t p_rel = 0, p_pre = 0;
    bool voted = false;
    (void)score_place(cf, p, NULL, &p_rel, &p_pre, pre_reg, &voted);
    if (voted) causal_gate_observe(&cf->gate, p_rel, p_pre, (size_t)1 << HOLD_FRACTION, false);

    size_t rpos[CF_MAX_OPEN], nr = 0;
    for (size_t j = 0; j < p->n_clause && nr < CF_MAX_OPEN; j++)
        if (p->clause[j].is_carrier) rpos[nr++] = j;

    size_t qf_seq[CF_MAX_QUERY + 1 + 1];
    size_t qf_len = fill_span_seq(p, 0, p->n_clause, CF_MAX_QUERY, CF_TAG_EMP_F, qf_seq);

    for (size_t fi = 0; fi < p->n_open; fi++) {
        const CausalFace *f = p->open + fi;
        if (!f->live || f->discharged) continue;
        size_t dt = p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0;
        size_t dbin = delay_bin(dt);
        if (!f->is_unary && nr) {
            for (size_t a = 0; a < nr; a++) {
                if (rpos[a] + 1 >= p->n_clause) continue;
                size_t anc = p->clause[rpos[a]].reg_id;
                if (anc != f->role_a && anc != f->role_b) continue;
                size_t side = anc == f->role_a ? 0 : 1;
                size_t conj = side ? f->role_a : f->role_b;
                size_t out = pre_reg == conj ? CF_OUT_CONJ : (pre_reg == anc ? CF_OUT_SAME : CF_OUT_OTHER);
                bool born = out != CF_OUT_OTHER;
                size_t af_seq[CF_MAX_QUERY + 1 + 1], ah_seq[1 + 1];
                size_t af_len = fill_span_seq(p, rpos[a] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, af_seq);
                size_t ah_len = fill_head_seq(p, rpos[a] + 1, p->n_clause, ah_seq);
                record_obs(cf, p, f->fine_seq, f->seq_len, af_seq, af_len, side, dbin, out, end_kind, born);
                if (f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET) {
                    size_t oh_seq[1 + 1] = {CF_TAG_OP_HEAD, f->fine_seq[1]};
                    record_obs(cf, p, oh_seq, 1 + 1, ah_seq, ah_len, side, dbin, out, end_kind, born);
                }
                if (f->span_len <= CF_MAX_OPENER)
                    record_obs_sig(cf, p, cf->any_bin_sig, ah_seq, ah_len, side, dbin, out, end_kind, born);
            }
        } else if (f->is_unary) {
            size_t ctag = contact_tag(p, f, rpos, nr);
            qf_seq[0] = ctag;
            size_t out = pre_reg == f->role_a ? CF_OUT_CONJ : CF_OUT_OTHER;
            bool born = out == CF_OUT_CONJ;
            record_obs(cf, p, f->fine_seq, f->seq_len, qf_seq, qf_len, 0, dbin, out, end_kind, born);
            if (f->seq_len > (1 << 1 << 1))
                record_obs(cf, p, f->fine_seq, 1 << 1 << 1, qf_seq, qf_len, 0, dbin, out, end_kind, born);
            if (ctag != CF_TAG_EMP_F) {
                qf_seq[0] = CF_TAG_EMP_F;
                record_obs(cf, p, f->fine_seq, f->seq_len, qf_seq, qf_len, 0, dbin, out, end_kind, born);
                if (f->seq_len > (1 << 1 << 1))
                    record_obs(cf, p, f->fine_seq, 1 << 1 << 1, qf_seq, qf_len, 0, dbin, out, end_kind, born);
            }
        }
    }
}

static size_t cont_lookup_id(CausalFaces *cf, const size_t *seq, size_t len, bool create) {
    if (!len) return NONE;
    size_t lim = cf->max_laws ? cf->max_laws : 0;
    size_t at = 0;
    for (size_t i = 0; i < len; i++) {
        size_t next = runs_find(&cf->cont_idx, at, seq[i]);
        if (next == NONE) {
            if (!create || (lim && cf->n_cont_laws >= lim)) return NONE;
            next = runs_child(&cf->cont_idx, at, seq[i], NONE);
        }
        at = next;
    }
    if (cf->cont_idx.node[at].n == NONE) {
        if (!create || (lim && cf->n_cont_laws >= lim)) return NONE;
        size_t id = cf->n_cont_laws++;
        cf->cont_idx.node[at].n = id;
        cf->cont_laws = nought_for(cf->cont_laws, &cf->cont_laws_cap, cf->n_cont_laws, sizeof *cf->cont_laws);
        for (size_t s = 0; s <= 1; s++)
            for (size_t k = 0; k < CF_CONT_OPS; k++) cf->cont_laws[id].op_id[s][k] = NONE;
    }
    return cf->cont_idx.node[at].n;
}

/* Collect all recent live non-discharged, non-closure binary openings sorted canonically by ascending open_id
 * (oldest first, newest last; independent of p->open[] permutation and not capped at 2). */
static size_t collect_live_binary(const CausalPlace *p, ContSnapCand *out) {
    size_t n = 0;
    for (size_t fi = 0; fi < p->n_open; fi++) {
        const CausalFace *f = p->open + fi;
        if (f->is_unary || f->from_return || !f->live || f->discharged) continue;
        size_t dt = p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0;
        if (dt > CF_MAX_CONT_AGE) continue;
        size_t oop = (f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET) ? f->fine_seq[1] : 0;
        ContSnapCand c = {f->open_id, f->role_a, f->role_b, dt, f->span_len, oop};
        size_t pos = 0;
        while (pos < n && out[pos].open_id < c.open_id) pos++;
        if (pos < n && out[pos].open_id == c.open_id) {
            if (c.span_len < out[pos].span_len) out[pos] = c;
            continue;
        }
        if (n >= CF_MAX_OPEN) continue;
        for (size_t k = n; k > pos; k--) out[k] = out[k - 1];
        out[pos] = c;
        n++;
    }
    return n;
}

static void cont_fill_keys(size_t live_cnt, bool post_ret, size_t prev_op, size_t idx,
                           const ContSnapCand *c, bool no_origin,
                           size_t kf[], size_t *lf, size_t kp[], size_t *lp, size_t ks[], size_t *ls) {
    size_t three = 1 + 1 + 1;
    size_t live_bin = live_cnt <= three ? live_cnt : (1 << (1 + 1));
    size_t r_old = idx < three ? idx : three;
    size_t r_new = (live_cnt - 1 - idx) < three ? (live_cnt - 1 - idx) : three;
    size_t pr = post_ret ? 1 : 0;
    size_t po = prev_op != NONE ? prev_op + CF_HUB_OFFSET : 0;
    size_t age = c->age_bin, span = c->span_len, oop = c->open_op;
    if (no_origin) r_old = r_new = age = span = oop = 0;

    size_t nf = 0;
    kf[nf++] = CF_TAG_CONT_FULL;
    kf[nf++] = live_bin;
    kf[nf++] = pr;
    kf[nf++] = po;
    kf[nf++] = r_old;
    kf[nf++] = r_new;
    kf[nf++] = age;
    kf[nf++] = span;
    kf[nf++] = oop;
    *lf = nf;

    size_t np = 0;
    kp[np++] = CF_TAG_CONT_PREV;
    kp[np++] = live_bin;
    kp[np++] = pr;
    kp[np++] = po;
    kp[np++] = r_old;
    kp[np++] = r_new;
    kp[np++] = age;
    kp[np++] = span;
    *lp = np;

    size_t ns = 0;
    ks[ns++] = CF_TAG_CONT_STRUCT;
    ks[ns++] = live_bin;
    ks[ns++] = pr;
    ks[ns++] = r_old;
    ks[ns++] = r_new;
    ks[ns++] = age;
    ks[ns++] = span;
    *ls = ns;
}

static size_t cont_lookup_best(CausalFaces *cf, size_t live_cnt, bool post_ret, size_t prev_op,
                               size_t idx, const ContSnapCand *c, size_t *tier_out) {
    size_t kf[(1 << (1 + 1 + 1)) | 1], kp[1 << (1 + 1 + 1)], ks[1 << (1 + 1 + 1)];
    size_t lf = 0, lp = 0, ls = 0;
    bool no_origin = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN;
    cont_fill_keys(live_cnt, post_ret, prev_op, idx, c, no_origin, kf, &lf, kp, &lp, ks, &ls);
    size_t id = cont_lookup_id(cf, kf, lf, false);
    if (id != NONE && cf->cont_laws[id].obs >= CF_MIN_OBS) {
        if (tier_out) *tier_out = 1 << (1 + 1);
        return id;
    }
    id = cont_lookup_id(cf, kp, lp, false);
    if (id != NONE && cf->cont_laws[id].obs >= CF_MIN_OBS) {
        if (tier_out) *tier_out = 1 << 1;
        return id;
    }
    id = cont_lookup_id(cf, ks, ls, false);
    if (id != NONE && cf->cont_laws[id].obs >= CF_MIN_OBS) {
        if (tier_out) *tier_out = 1;
        return id;
    }
    return NONE;
}

static void cont_norm_counts(size_t *out, size_t n, const size_t *cnt, size_t scale) {
    memset(out, 0, n * sizeof *out);
    CausalWide w[CF_END_KINDS + CF_EXIT_KINDS] = {0}, tot = 0;
    for (size_t i = 0; i < n; i++) w[i] = cnt[i], tot += cnt[i];
    if (tot) alloc_largest_remainder(out, n, w, scale, tot);
}

static bool cont_extract_joint(const CausalFaces *cf, const CausalContLaw *law, const ContSnapCand *cand,
                               size_t side, size_t *op_out, size_t *dest_out,
                               size_t actor_end[CF_END_KINDS], size_t op_end[CF_END_KINDS],
                               size_t dest_end[CF_END_KINDS], size_t dest_exit[CF_EXIT_KINDS]) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    *op_out = NONE, *dest_out = NONE;
    cont_norm_counts(actor_end, CF_END_KINDS, law->actor_end[side], one);
    memset(op_end, 0, CF_END_KINDS * sizeof *op_end);
    memset(dest_end, 0, CF_END_KINDS * sizeof *dest_end);
    memset(dest_exit, 0, CF_EXIT_KINDS * sizeof *dest_exit);
    if (cf->cont_mode == CF_CONT_MODE_ACTOR) return false;
    size_t tot = 0, best_k = NONE, best_c = 0;
    for (size_t k = 0; k < CF_CONT_OPS; k++) {
        size_t oid = law->op_id[side][k], c = law->op_cnt[side][k];
        if (oid == NONE || !c) continue;
        tot += c;
        if (best_k == NONE || c > best_c || (c == best_c && oid < law->op_id[side][best_k]))
            best_k = k, best_c = c;
    }
    if (best_k == NONE || best_c < CF_MIN_OBS || best_c * (1 + 1) <= tot) return false;
    size_t oid = law->op_id[side][best_k];
    if (oid >= cf->op_cap || !cf->op_len[oid]) return false;
    *op_out = oid;
    size_t cc = law->op_conj[side][best_k], cs = law->op_same[side][best_k];
    size_t three = 1 + 1 + 1;
    if (cc * three > best_c && cc >= cs) *dest_out = side ? cand->role_a : cand->role_b;
    else if (cs * three > best_c && cs > cc) *dest_out = side ? cand->role_b : cand->role_a;
    cont_norm_counts(op_end, CF_END_KINDS, law->op_end[side][best_k], one);
    cont_norm_counts(dest_end, CF_END_KINDS, law->dest_end[side][best_k], one);
    cont_norm_counts(dest_exit, CF_EXIT_KINDS, law->dest_exit[side][best_k], one);
    return true;
}

/* Score all 2*m candidate (origin, side) initiations jointly against explicit OUTSIDE (slot 2*m).
 * Exact simplex normalization: sum_i (hit_i(0)+hit_i(1))/obs_i + mean_i(outside_i/obs_i) == 1. */
static size_t score_cont_frontier(CausalFaces *cf, const ContSnapCand *cand, size_t m,
                                  bool post_ret, size_t prev_op, size_t target_slot,
                                  size_t *best_slot, size_t *best_law_id,
                                  size_t *p_rel_out, size_t *q_pre_out, bool *voted_out) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (voted_out) *voted_out = false;
    if (best_slot) *best_slot = NONE;
    if (best_law_id) *best_law_id = NONE;
    if (!m || cf->cont_mode == CF_CONT_MODE_OFF) {
        if (p_rel_out) *p_rel_out = one;
        if (q_pre_out) *q_pre_out = one;
        return 0;
    }
    size_t slots = (m << 1) + 1;
    if (slots >= one) {
        if (p_rel_out) *p_rel_out = one;
        if (q_pre_out) *q_pre_out = one;
        return 0;
    }
    CausalWide *scores = nought(slots, sizeof *scores);
    size_t *lid_of = nought(m, sizeof *lid_of);
    for (size_t i = 0; i < slots; i++) scores[i] = 1;
    size_t gain = (size_t)1 << (HOLD_FRACTION >> 1);
    CausalWide out_sum = 0;
    size_t n_matched = 0;
    for (size_t i = 0; i < m; i++) {
        size_t tier = 0;
        size_t id = cont_lookup_best(cf, m, post_ret, prev_op, i, cand + i, &tier);
        lid_of[i] = id;
        if (id == NONE) continue;
        const CausalContLaw *law = cf->cont_laws + id;
        n_matched++;
        scores[i << 1] += (CausalWide)law->hit[0] * gain / law->obs;
        scores[(i << 1) | 1] += (CausalWide)law->hit[1] * gain / law->obs;
        out_sum += (CausalWide)law->outside * gain / law->obs;
    }
    if (!n_matched) {
        free(lid_of), free(scores);
        if (p_rel_out) *p_rel_out = one;
        if (q_pre_out) *q_pre_out = one;
        return 0;
    }
    scores[m << 1] += out_sum / n_matched;

    size_t budget = one - slots;
    CausalWide tot = 0, best_s = 0;
    size_t best_i = 0, ties = 0;
    for (size_t i = 0; i < slots; i++) {
        tot += scores[i];
        if (scores[i] > best_s) best_s = scores[i], best_i = i, ties = 1;
        else if (scores[i] == best_s) ties++;
    }
    size_t theta = causal_gate_theta(&cf->cont_gate);
    size_t *rel_v = nought(slots, sizeof *rel_v);
    size_t *pre_v = nought(slots, sizeof *pre_v);
    size_t *mix_v = nought(slots, sizeof *mix_v);
    CausalWide *mnum = nought(slots, sizeof *mnum);
    size_t uq = budget / slots, ur = budget % slots;
    for (size_t i = 0; i < slots; i++) rel_v[i] = 1 + uq + (i < ur ? 1 : 0);
    alloc_largest_remainder(pre_v, slots, scores, budget, tot);
    for (size_t i = 0; i < slots; i++) pre_v[i]++;
    for (size_t i = 0; i < slots; i++)
        mnum[i] = (CausalWide)(one - theta) * rel_v[i] + (CausalWide)theta * pre_v[i];
    alloc_largest_remainder(mix_v, slots, mnum, one, (CausalWide)one * one);

    size_t t_idx = target_slot < slots ? target_slot : (m << 1);
    if (p_rel_out) *p_rel_out = rel_v[t_idx];
    if (q_pre_out) *q_pre_out = pre_v[t_idx];
    if (voted_out) *voted_out = true;

    size_t conf = 0;
    if (ties == 1 && best_i < (m << 1)) {
        conf = mix_v[best_i];
        if (best_slot) *best_slot = best_i;
        if (best_law_id) *best_law_id = lid_of[best_i >> 1];
    }
    free(mnum), free(mix_v), free(pre_v), free(rel_v), free(lid_of), free(scores);
    return conf;
}

static size_t cont_op_slot(CausalContLaw *law, size_t side, size_t oid) {
    size_t empty = NONE, low = 0;
    for (size_t k = 0; k < CF_CONT_OPS; k++) {
        if (law->op_id[side][k] == oid) return k;
        if (law->op_id[side][k] == NONE && empty == NONE) empty = k;
        if (law->op_cnt[side][k] < law->op_cnt[side][low]) low = k;
    }
    size_t s = empty != NONE ? empty : low;
    if (empty == NONE && law->op_cnt[side][s] > 1) return NONE;
    law->op_id[side][s] = oid;
    law->op_cnt[side][s] = law->op_conj[side][s] = law->op_same[side][s] = 0;
    memset(law->op_end[side][s], 0, sizeof law->op_end[side][s]);
    memset(law->dest_end[side][s], 0, sizeof law->dest_end[side][s]);
    memset(law->dest_exit[side][s], 0, sizeof law->dest_exit[side][s]);
    return s;
}

static void record_cont_one(CausalFaces *cf, CausalPlace *p, const size_t *seq, size_t len,
                            bool is_hit, bool is_outside, size_t side,
                            const ContSnapCand *c, size_t actor_end, size_t op_id, size_t op_end,
                            size_t dest_reg, size_t dest_end) {
    size_t id = cont_lookup_id(cf, seq, len, is_hit);
    if (id == NONE) return;
    CausalContLaw *law = cf->cont_laws + id;
    law->obs++;
    if (is_outside) {
        law->outside++;
        return;
    }
    if (!is_hit) return;
    law->hit[side]++;
    if (actor_end < CF_END_KINDS) law->actor_end[side][actor_end]++;
    if (op_id == NONE) return;
    size_t slot = cont_op_slot(law, side, op_id);
    if (slot == NONE) return;
    law->op_cnt[side][slot]++;
    if (op_end < CF_END_KINDS) law->op_end[side][slot][op_end]++;
    size_t partner = side ? c->role_a : c->role_b;
    size_t actor = side ? c->role_b : c->role_a;
    if (dest_reg == partner) law->op_conj[side][slot]++;
    else if (dest_reg == actor) law->op_same[side][slot]++;
    if (dest_reg != NONE && dest_end < CF_END_KINDS) {
        law->dest_end[side][slot][dest_end]++;
        if (dest_end == CF_END_REST && p->n_cont_exit < CF_CONT_EXIT_MAX) {
            p->cont_exit_law[p->n_cont_exit] = id;
            p->cont_exit_side[p->n_cont_exit] = side;
            p->cont_exit_slot[p->n_cont_exit] = slot;
            p->n_cont_exit++;
        }
    }
}

static void observe_cont_clause(CausalFaces *cf, CausalPlace *p) {
    if (!p->snap_valid || !p->snap_n_cand || cf->cont_mode == CF_CONT_MODE_OFF) return;
    size_t m = p->snap_n_cand;
    size_t match_i = NONE, match_side = 0;
    if (p->snap_actor_reg != NONE) {
        size_t hits = 0;
        for (size_t i = 0; i < m; i++) {
            const ContSnapCand *c = p->snap_cand + i;
            if (p->snap_actor_reg == c->role_a && p->snap_actor_reg != c->role_b)
                match_i = i, match_side = 0, hits++;
            else if (p->snap_actor_reg == c->role_b && p->snap_actor_reg != c->role_a)
                match_i = i, match_side = 1, hits++;
        }
        if (hits != 1) match_i = NONE;
    }
    size_t target_slot = match_i != NONE ? ((match_i << 1) | match_side) : (m << 1);
    size_t p_rel = 0, q_pre = 0;
    bool voted = false;
    (void)score_cont_frontier(cf, p->snap_cand, m, p->snap_post_ret, p->snap_prev_op,
                              target_slot, NULL, NULL, &p_rel, &q_pre, &voted);
    if (voted) causal_gate_observe(&cf->cont_gate, p_rel, q_pre, (size_t)1 << HOLD_FRACTION, false);

    bool is_outside = match_i == NONE;
    bool no_origin = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN;
    for (size_t i = 0; i < m; i++) {
        size_t kf[(1 << (1 + 1 + 1)) | 1], kp[1 << (1 + 1 + 1)], ks[1 << (1 + 1 + 1)];
        size_t lf = 0, lp = 0, ls = 0;
        cont_fill_keys(m, p->snap_post_ret, p->snap_prev_op, i, p->snap_cand + i, no_origin,
                       kf, &lf, kp, &lp, ks, &ls);
        bool hit = match_i == i;
        record_cont_one(cf, p, kf, lf, hit, is_outside, match_side, p->snap_cand + i,
                        p->snap_actor_end, p->snap_op_id, p->snap_op_end, p->snap_dest_reg, p->snap_dest_end);
        record_cont_one(cf, p, kp, lp, hit, is_outside, match_side, p->snap_cand + i,
                        p->snap_actor_end, p->snap_op_id, p->snap_op_end, p->snap_dest_reg, p->snap_dest_end);
        record_cont_one(cf, p, ks, ls, hit, is_outside, match_side, p->snap_cand + i,
                        p->snap_actor_end, p->snap_op_id, p->snap_op_end, p->snap_dest_reg, p->snap_dest_end);
        if (hit && !no_origin) {
            size_t po = p->snap_prev_op != NONE ? p->snap_prev_op + CF_HUB_OFFSET : 0;
            size_t kr[1 << (1 + 1)] = {
                CF_TAG_CONT_RECOND, p->snap_post_ret ? 1 : 0, po, p->snap_cand[i].span_len
            };
            record_cont_one(cf, p, kr, 1 << (1 + 1), true, false, match_side, p->snap_cand + i,
                            p->snap_actor_end, p->snap_op_id, p->snap_op_end, p->snap_dest_reg, p->snap_dest_end);
        }
    }
}

static bool only_boundary_prefix(const CausalFaces *cf, const CausalPlace *p) {
    for (size_t i = 0; i < p->word_len; i++)
        if (!causal_is_boundary_prefix(cf, p->word[i])) return false;
    return true;
}

static bool cont_extract_joint_tiered(CausalFaces *cf, size_t m, bool post_ret, size_t prev_op,
                                      size_t ci, const ContSnapCand *cand, size_t side, size_t first_lid,
                                      size_t *op_out, size_t *dest_out,
                                      size_t actor_end[CF_END_KINDS], size_t op_end[CF_END_KINDS],
                                      size_t dest_end[CF_END_KINDS], size_t dest_exit[CF_EXIT_KINDS]) {
    if (first_lid != NONE && cont_extract_joint(cf, cf->cont_laws + first_lid, cand, side, op_out, dest_out,
                                                actor_end, op_end, dest_end, dest_exit))
        return true;
    if (cf->cont_mode == CF_CONT_MODE_ACTOR) return false;
    bool no_origin = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN;
    size_t kf[(1 << (1 + 1 + 1)) | 1], kp[1 << (1 + 1 + 1)], ks[1 << (1 + 1 + 1)];
    size_t lf = 0, lp = 0, ls = 0;
    cont_fill_keys(m, post_ret, prev_op, ci, cand, no_origin, kf, &lf, kp, &lp, ks, &ls);
    size_t po = prev_op != NONE ? prev_op + CF_HUB_OFFSET : 0;
    size_t kr[1 << (1 + 1)] = {CF_TAG_CONT_RECOND, post_ret ? 1 : 0, po, cand->span_len};
    size_t ids[1 + 1 + 1] = {
        cont_lookup_id(cf, kp, lp, false),
        no_origin ? NONE : cont_lookup_id(cf, kr, 1 << (1 + 1), false),
        cont_lookup_id(cf, ks, ls, false)
    };
    size_t tmp_ae[CF_END_KINDS];
    for (size_t t = 0; t < 1 + 1 + 1; t++) {
        if (ids[t] == NONE || ids[t] == first_lid) continue;
        if (cont_extract_joint(cf, cf->cont_laws + ids[t], cand, side, op_out, dest_out,
                               first_lid != NONE ? tmp_ae : actor_end, op_end, dest_end, dest_exit))
            return true;
    }
    return false;
}

static bool propose_continuation(CausalFaces *cf, CausalPlace *p) {
    if (cf->cont_mode == CF_CONT_MODE_OFF || p->n_clause || !only_boundary_prefix(cf, p)) return false;
    ContSnapCand cand[CF_MAX_OPEN];
    size_t m = collect_live_binary(p, cand);
    if (!m) return false;
    cf->cont_attempts++;
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t best_slot = NONE, best_lid = NONE;
    size_t conf = score_cont_frontier(cf, cand, m, p->prev_clause_returned, p->prev_clause_op,
                                      NONE, &best_slot, &best_lid, NULL, NULL, NULL);
    if (best_slot == NONE || best_lid == NONE || conf <= (one >> 1)) {
        cf->cont_declined++;
        return false;
    }
    size_t ci = best_slot >> 1, side = best_slot & 1;
    const ContSnapCand *c = cand + ci;
    size_t actor = side ? c->role_b : c->role_a;
    if (actor >= p->n_regs || !p->rlen[actor]) {
        cf->cont_declined++;
        return false;
    }
    size_t next_op = NONE, next_dest = NONE;
    (void)cont_extract_joint_tiered(cf, m, p->prev_clause_returned, p->prev_clause_op, ci, c, side, best_lid,
                                    &next_op, &next_dest, p->cont_actor_end, p->cont_op_end, p->cont_end, p->cont_exit);
    cf->cont_admitted++;
    p->cont_phase = CF_CONT_ACTOR;
    p->cont_origin = c->open_id;
    p->cont_actor = actor;
    p->cont_op = next_op;
    p->cont_dest = next_dest;
    p->cont_pos = 0;
    p->cont_rem = conf;
    p->active_reg = actor;
    p->active_pos = 0;
    p->remaining = conf;
    memcpy(p->active_end, p->cont_actor_end, sizeof p->active_end);
    memset(p->active_exit, 0, sizeof p->active_exit);
    return true;
}

static bool recondition_cont_on_actor(CausalFaces *cf, CausalPlace *p, size_t actor_reg) {
    if (cf->cont_mode != CF_CONT_MODE_JOINT || !p->snap_valid || !p->snap_n_cand || actor_reg == NONE) return false;
    size_t m = p->snap_n_cand, match_i = NONE, match_side = 0, hits = 0;
    for (size_t i = 0; i < m; i++) {
        const ContSnapCand *c = p->snap_cand + i;
        if (!open_id_has_live(p, c->open_id)) continue;
        if (actor_reg == c->role_a && actor_reg != c->role_b) match_i = i, match_side = 0, hits++;
        else if (actor_reg == c->role_b && actor_reg != c->role_a) match_i = i, match_side = 1, hits++;
    }
    if (hits != 1) return false;
    size_t tier = 0;
    size_t lid = cont_lookup_best(cf, m, p->snap_post_ret, p->snap_prev_op, match_i, p->snap_cand + match_i, &tier);
    size_t next_op = NONE, next_dest = NONE;
    if (!cont_extract_joint_tiered(cf, m, p->snap_post_ret, p->snap_prev_op, match_i, p->snap_cand + match_i,
                                   match_side, lid, &next_op, &next_dest,
                                   p->cont_actor_end, p->cont_op_end, p->cont_end, p->cont_exit))
        return false;
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t theta = causal_gate_theta(&cf->cont_gate);
    size_t conf = (one >> 1) + (theta >> 1);
    if (conf >= one) conf = one - 1;
    p->cont_phase = CF_CONT_OP;
    p->cont_origin = p->snap_cand[match_i].open_id;
    p->cont_actor = actor_reg;
    p->cont_op = next_op;
    p->cont_dest = next_dest;
    p->cont_pos = 0;
    p->cont_rem = conf;
    return true;
}

static void step_token(CausalFaces *cf, CausalPlace *p, CausalTok tok, bool clause_end, bool learn) {
    if (!clause_end) {
        /* Two-phase order-independent reunion discharge:
         * Phase 1 collects all simultaneous hits and binary->sibling closures read-only;
         * Phase 2 discharges them and records surv_returned EXACTLY ONCE per unique open_id
         * that loses its last live non-discharged face (invariant to p->open[] permutation). */
        if (tok.is_carrier && p->n_open && p->n_clause) {
            bool hit_face[CF_MAX_OPEN] = {0};
            bool any_hit = false;
            for (size_t fi = 0; fi < p->n_open; fi++) {
                const CausalFace *f = p->open + fi;
                if (!f->live || f->discharged || f->open_clause >= p->clause_tick) continue;
                bool hit = false;
                if (f->is_unary) {
                    if (tok.reg_id == f->role_a) hit = true;
                } else if (tok.reg_id == f->role_a || tok.reg_id == f->role_b) {
                    size_t other = tok.reg_id == f->role_a ? f->role_b : f->role_a;
                    for (size_t j = 0; j < p->n_clause; j++)
                        if (p->clause[j].is_carrier && p->clause[j].reg_id == other) {
                            hit = true;
                            break;
                        }
                }
                if (hit) hit_face[fi] = true, any_hit = true;
            }
            if (any_hit) {
                for (size_t fi = 0; fi < p->n_open; fi++) {
                    if (!hit_face[fi] || p->open[fi].is_unary) continue;
                    const CausalFace *f = p->open + fi;
                    for (size_t ui = 0; ui < p->n_open; ui++) {
                        const CausalFace *u = p->open + ui;
                        if (u->live && !u->discharged && u->is_unary && u->clause_id == f->clause_id &&
                            (u->role_a == f->role_a || u->role_a == f->role_b))
                            hit_face[ui] = true;
                    }
                }
                size_t cand_oid[CF_MAX_OPEN], cand_oc[CF_MAX_OPEN], n_cand = 0;
                for (size_t fi = 0; fi < p->n_open; fi++) {
                    if (!hit_face[fi]) continue;
                    size_t oid = p->open[fi].open_id;
                    bool dup = false;
                    for (size_t k = 0; k < n_cand; k++)
                        if (cand_oid[k] == oid) { dup = true; break; }
                    if (!dup && n_cand < CF_MAX_OPEN) {
                        cand_oid[n_cand] = oid;
                        cand_oc[n_cand] = p->open[fi].open_clause;
                        n_cand++;
                    }
                }
                for (size_t fi = 0; fi < p->n_open; fi++) {
                    if (!hit_face[fi]) continue;
                    p->open[fi].discharged = true;
                    if (!p->open[fi].is_unary && p->n_dis < CF_MAX_OPEN) {
                        p->dis_a[p->n_dis] = p->open[fi].role_a;
                        p->dis_b[p->n_dis] = p->open[fi].role_b;
                        p->n_dis++;
                    }
                }
                for (size_t k = 0; k < n_cand; k++) {
                    if (!open_id_has_live(p, cand_oid[k])) {
                        p->cur_clause_returned = true;
                        if (learn) {
                            size_t dt = p->clause_tick >= cand_oc[k] ? p->clause_tick - cand_oc[k] : 0;
                            cf->surv_returned[delay_bin(dt)]++;
                        }
                    }
                }
            }
        }
        size_t max_clause = CF_MAX_OPEN << (1 + 1);
        if (p->n_clause < max_clause) {
            p->clause = room_for(p->clause, &p->clause_cap, p->n_clause + 1, sizeof *p->clause);
            p->clause[p->n_clause++] = tok;
        }
        return;
    }

    size_t clause_op = NONE, clause_op_glue = NONE, clause_op_fb = NONE;
    for (size_t j = 0; j < p->n_clause; j++) {
        if (!p->clause[j].is_op) continue;
        if (!p->clause[j].is_carrier) {
            if (!p->clause[j].is_glue && clause_op == NONE) clause_op = p->clause[j].op_id;
            if (clause_op_glue == NONE) clause_op_glue = p->clause[j].op_id;
        }
        if (clause_op_fb == NONE) clause_op_fb = p->clause[j].op_id;
    }
    if (clause_op == NONE) clause_op = clause_op_glue != NONE ? clause_op_glue : clause_op_fb;
    if (learn) observe_cont_clause(cf, p);

    size_t rpos[CF_MAX_OPEN], nr = 0;
    for (size_t j = 0; j < p->n_clause && nr < CF_MAX_OPEN; j++)
        if (p->clause[j].is_carrier) rpos[nr++] = j;

    size_t cid = p->clause_tick;
    size_t lim_u = (size_t)1 << (1 + 1);
    size_t lim_b = (size_t)(1 << (1 + 1)) + 1 + 1;
    size_t n_pairs = 0;
    for (size_t a = 0; a < nr && a < lim_b; a++)
        for (size_t b = a + 1; b < nr && b < lim_b; b++)
            if (rpos[b] > rpos[a] + 1 && rpos[b] <= rpos[a] + 1 + CF_MAX_OPENER) n_pairs++;
    size_t shared_oid = n_pairs == 1 ? p->next_open_id++ : NONE;
    for (size_t r = 0; r < nr && r < lim_u; r++) {
        size_t rl = rpos[r] && p->clause[rpos[r] - 1].is_op ? p->clause[rpos[r] - 1].op_id + CF_HUB_OFFSET : 0;
        size_t rr = rpos[r] + 1 < p->n_clause && p->clause[rpos[r] + 1].is_op ? p->clause[rpos[r] + 1].op_id + CF_HUB_OFFSET : 0;
        if (!rl && !rr) continue;
        size_t head = 0;
        for (size_t j = 0; j < rpos[r]; j++) {
            if (p->clause[j].is_op && !p->clause[j].is_glue) {
                head = p->clause[j].op_id + CF_HUB_OFFSET;
                break;
            }
        }
        size_t fseq[(1 << 1 << 1) + 1] = {CF_TAG_PAR_F, rl, rr, r, head};
        size_t flen = head ? (1 << 1 << 1) + 1 : 1 << 1 << 1;
        size_t u_oid = shared_oid != NONE ? shared_oid : p->next_open_id++;
        push_face_inline(cf, p, true, false, fseq, flen, 1, p->clause[rpos[r]].reg_id, NONE, u_oid, cid, learn);
    }
    for (size_t a = 0; a < nr && a < lim_b; a++) {
        for (size_t b = a + 1; b < nr && b < lim_b; b++) {
            size_t fseq[CF_MAX_OPENER + 1 + 1];
            size_t span = rpos[b] - rpos[a] - 1;
            size_t fl = fill_span_seq(p, rpos[a] + 1, rpos[b], CF_MAX_OPENER, CF_TAG_BIN_F, fseq);
            if (fl) {
                size_t ra = p->clause[rpos[a]].reg_id, rb = p->clause[rpos[b]].reg_id;
                bool from_ret = false;
                for (size_t d = 0; d < p->n_dis; d++)
                    if ((p->dis_a[d] == ra && p->dis_b[d] == rb) || (p->dis_a[d] == rb && p->dis_b[d] == ra)) {
                        from_ret = true;
                        break;
                    }
                size_t b_oid = shared_oid != NONE ? shared_oid : p->next_open_id++;
                push_face_inline(cf, p, false, from_ret, fseq, fl, span, ra, rb, b_oid, cid, learn);
            }
        }
    }
    if (p->n_clause) {
        p->prev_clause_op = clause_op;
        p->prev_clause_returned = p->cur_clause_returned;
    }
    p->cur_clause_returned = false;
    p->n_dis = 0;
    p->snap_valid = false;
    p->snap_n_cand = 0;
    p->snap_actor_reg = p->snap_op_id = p->snap_dest_reg = NONE;
    p->cont_phase = CF_CONT_IDLE;
    p->clause_tick++;
    p->n_clause = 0;
}

static void update_prefix_stats(CausalFaces *cf, const unsigned char *w, size_t wlen,
                                bool after_rest, size_t skip, size_t lead_end,
                                size_t sid_pre, size_t sid2_pre) {
    if (wlen <= 1) return;
    size_t c0 = w[0];
    if (!skip) {
        size_t wid = lex_find_id(cf, w, wlen);
        if (after_rest) {
            if (sid_pre != NONE && (!cf->lex_mark || (size_t)cf->lex_mark[sid_pre] != CF_MARK_MISS_STRIP)) {
                cf->lead_hit[c0]++;
                for (size_t i = 1; i < lead_end; i++)
                    if (w[i] != c0) cf->lead_hit[w[i]]++;
                if (wid != NONE && cf->lex_mark && (size_t)cf->lex_mark[wid] != CF_MARK_HIT) {
                    if ((size_t)cf->lex_mark[wid] == CF_MARK_MISS_RAW && cf->lead_miss[c0]) cf->lead_miss[c0]--;
                    cf->lex_mark[wid] = CF_MARK_HIT;
                    cf->lead_var[c0]++;
                    for (size_t i = 1; i < lead_end; i++)
                        if (w[i] != c0) cf->lead_var[w[i]]++;
                }
            } else if (sid2_pre != NONE && (!cf->lex_mark || (size_t)cf->lex_mark[sid2_pre] != CF_MARK_MISS_STRIP)) {
                size_t c1 = w[1];
                cf->lead_hit[c0]++, cf->lead_hit[c1]++;
                if (wid != NONE && cf->lex_mark && (size_t)cf->lex_mark[wid] != CF_MARK_HIT) {
                    if ((size_t)cf->lex_mark[wid] == CF_MARK_MISS_RAW && cf->lead_miss[c0]) cf->lead_miss[c0]--;
                    cf->lex_mark[wid] = CF_MARK_HIT;
                    cf->lead_var[c0]++, cf->lead_var[c1]++;
                }
            } else if (wid != NONE && cf->lex_mark && !cf->lex_mark[wid]) {
                cf->lex_mark[wid] = CF_MARK_MISS_RAW;
                cf->lead_miss[c0]++;
            }
        } else {
            cf->mid_seen[c0]++;
            if (wid != NONE && cf->lex_mark && (size_t)cf->lex_mark[wid] == CF_MARK_MISS_STRIP) {
                size_t pc = cf->lex_miss_sym[wid];
                if (cf->lead_miss[pc]) cf->lead_miss[pc]--;
                cf->lex_mark[wid] = CF_MARK_HIT;
                cf->lead_var[pc]++, cf->lead_hit[pc]++;
            }
        }
    } else {
        size_t cid = lex_find_id(cf, w + skip, wlen - skip);
        if (after_rest) {
            if (sid_pre != NONE) {
                if (!cf->lex_mark || (size_t)cf->lex_mark[sid_pre] != CF_MARK_MISS_STRIP) {
                    cf->lead_hit[c0]++;
                    for (size_t i = 1; i < lead_end; i++)
                        if (w[i] != c0) cf->lead_hit[w[i]]++;
                    if (cf->lex_mark && (size_t)cf->lex_mark[sid_pre] != CF_MARK_HIT) {
                        cf->lex_mark[sid_pre] = CF_MARK_HIT;
                        cf->lead_var[c0]++;
                        for (size_t i = 1; i < lead_end; i++)
                            if (w[i] != c0) cf->lead_var[w[i]]++;
                    }
                }
            } else if (cid != NONE && cf->lex_mark && !cf->lex_mark[cid]) {
                cf->lex_mark[cid] = CF_MARK_MISS_STRIP;
                cf->lex_miss_sym[cid] = (unsigned char)c0;
                cf->lead_miss[c0]++;
            }
        } else {
            cf->mid_seen[c0]++;
        }
    }
    size_t tail = wlen;
    while (tail > lead_end && causal_is_boundary_prefix(cf, w[tail - 1])) tail--;
    for (size_t i = lead_end; i + 1 < tail; i++) cf->mid_seen[w[i]]++;
}

static void flush_word(CausalFaces *cf, CausalPlace *p, size_t end_kind, bool learn) {
    if (!p->word_len) return;
    unsigned char w[CF_MAX_WORD];
    size_t wlen = p->word_len;
    bool after_rest = p->word_after_rest;
    p->word_len = 0, p->word_after_rest = false;
    memcpy(w, p->word, wlen);

    if (learn) cf->words_seen++, cf->words_eligible++;
    bool at_boundary = after_rest || (!p->n_clause && !p->clause_tick);
    size_t skip = 0;
    if (at_boundary)
        while (skip + 1 < wlen && causal_is_boundary_prefix(cf, w[skip])) skip++;
    const unsigned char *cw = w + skip;
    size_t clen = wlen - skip;

    size_t lead_end = 1;
    while (lead_end < wlen && ((size_t)w[lead_end] == (size_t)w[0] || causal_is_boundary_prefix(cf, w[lead_end]))) lead_end++;
    size_t sid_pre = (learn && after_rest && wlen > 1 && lead_end < wlen)
        ? lex_find_id(cf, w + lead_end, wlen - lead_end) : NONE;
    size_t sid2_pre = (learn && after_rest && lead_end == 1 && wlen > 1 + 1 && sid_pre == NONE &&
                       !cf->mid_seen[w[0]] && !cf->mid_seen[w[1]])
        ? lex_find_id(cf, w + 1 + 1, wlen - (1 + 1)) : NONE;

    /* Exact literal identity takes precedence over boundary-prefix projection
     * (ReceiverWitness.lean: literal_precedence): non-boundary tokens are always literal,
     * and boundary tokens project only if the full spelling is not already a confirmed
     * non-boundary literal identity in this passage. */
    size_t lit_reg = reg_find(p, w, wlen);
    bool lit_confirmed = lit_reg != NONE && p->rmid && (size_t)p->rmid[lit_reg] != 0;
    bool use_proj = skip && !lit_confirmed;
    const unsigned char *ew = use_proj ? cw : w;
    size_t elen = use_proj ? clen : wlen;

    bool pre_car = false, pre_op = false, pre_glue = false;
    classify_word(cf, ew, elen, false, &pre_car, &pre_op, &pre_glue);
    size_t pre_reg = NONE;
    if (pre_car) {
        pre_reg = lit_confirmed ? lit_reg : (use_proj ? reg_find(p, cw, clen) : lit_reg);
        if (pre_reg == NONE && use_proj) pre_reg = lit_reg;
    }
    if (learn && pre_car && p->n_open && p->n_regs && p->n_clause)
        observe_arrival(cf, p, pre_reg, end_kind);

    bool is_car = pre_car, is_op = pre_op, is_glue = pre_glue;
    if (learn) {
        classify_word(cf, ew, elen, true, &is_car, &is_op, &is_glue);
        update_prefix_stats(cf, w, wlen, after_rest, skip, lead_end, sid_pre, sid2_pre);
    }
    size_t reg_id = NONE;
    if (is_car) {
        reg_id = lit_confirmed ? lit_reg : reg_intern(p, ew, elen);
        if (!at_boundary && reg_id < p->n_regs && p->rmid) p->rmid[reg_id] = 1;
    }
    size_t op_id = is_op ? op_intern(cf, ew, elen, learn) : NONE;
    if (is_op && op_id == NONE) is_op = is_glue = false;
    if (!is_car && !is_op) return;
    if (!p->n_clause) {
        p->snap_n_cand = collect_live_binary(p, p->snap_cand);
        p->snap_valid = p->snap_n_cand != 0;
        p->snap_post_ret = p->prev_clause_returned;
        p->snap_prev_op = p->prev_clause_op;
        p->snap_actor_reg = is_car ? reg_id : NONE;
        p->snap_actor_end = end_kind;
        p->snap_op_id = NONE, p->snap_op_end = CF_END_SPACE;
        p->snap_dest_reg = NONE, p->snap_dest_end = CF_END_REST;
    } else if (p->snap_valid) {
        if (p->snap_actor_reg != NONE && p->snap_op_id == NONE && is_op && !is_car) {
            p->snap_op_id = op_id, p->snap_op_end = end_kind;
        } else if (p->snap_op_id != NONE && p->snap_dest_reg == NONE && is_car) {
            p->snap_dest_reg = reg_id, p->snap_dest_end = end_kind;
        }
    }
    step_token(cf, p, (CausalTok){reg_id, op_id, is_car, is_op, is_glue}, false, learn);
}

void causal_feed(CausalFaces *cf, size_t sym, bool learn) {
    CausalPlace *p = place_at(cf, cf->here);
    const Registers *r = cf->reg;
    if (learn) cf->bytes_seen++;
    if (!r || !r->any || sym - r->others < r->n_others || sym >= r->kinds) {
        p->apart = true, p->active_reg = NONE, p->exit_armed = false, p->n_exit_pend = 0;
        return;
    }
    if (learn) cf->bytes_eligible++;
    p->apart = false;
    if (learn && p->n_exit_pend) {
        size_t ek = exit_sym_kind(cf, r, sym);
        for (size_t i = 0; i < p->n_exit_pend; i++) {
            size_t lid = p->exit_law[i];
            if (lid < cf->n_laws) cf->laws[lid].exit_counts[p->exit_side[i]][ek]++;
        }
        p->n_exit_pend = 0;
    }
    if (learn && p->n_cont_exit) {
        size_t ek = exit_sym_kind(cf, r, sym);
        for (size_t i = 0; i < p->n_cont_exit; i++) {
            size_t lid = p->cont_exit_law[i];
            if (lid < cf->n_cont_laws) cf->cont_laws[lid].dest_exit[p->cont_exit_side[i]][p->cont_exit_slot[i]][ek]++;
        }
        p->n_cont_exit = 0;
    }
    if (p->exit_armed) p->exit_armed = false;
    bool cont_op_done = false, cont_actor_done = false;
    if (p->cont_phase == CF_CONT_OP) {
        size_t olen = p->cont_op < cf->op_cap ? cf->op_len[p->cont_op] : 0;
        const unsigned char *osp = olen ? cf->op_bytes + cf->op_off[p->cont_op] : NULL;
        if (osp && p->cont_pos < olen && (size_t)osp[p->cont_pos] == sym) p->cont_pos++;
        else if (osp && p->cont_pos == olen && r->sep[sym] && !r->rest[sym]) cont_op_done = true;
        else p->cont_phase = CF_CONT_IDLE;
    }
    if (p->active_reg != NONE) {
        size_t len = p->rlen[p->active_reg];
        const unsigned char *sp = p->rbytes + p->roff[p->active_reg];
        if (p->active_pos < len && (size_t)sp[p->active_pos] == sym) p->active_pos++;
        else {
            if (p->active_pos == len && r->sep[sym] && r->rest[sym] && p->remaining) {
                bool has_exit = false;
                for (size_t k = 0; k < CF_EXIT_KINDS; k++) has_exit |= p->active_exit[k] != 0;
                if (has_exit) p->exit_armed = true;
            }
            if (p->cont_phase == CF_CONT_ACTOR) {
                if (p->active_pos == len && r->sep[sym] && !r->rest[sym]) cont_actor_done = true;
                else p->cont_phase = CF_CONT_IDLE;
            } else if (p->cont_phase == CF_CONT_DEST) {
                p->cont_phase = CF_CONT_IDLE;
            }
            p->active_reg = NONE;
        }
    }
    if (r->sep[sym]) {
        flush_word(cf, p, sep_end_kind(r, sym), learn);
        bool is_rest = r->rest[sym];
        if (cont_actor_done && !is_rest) {
            if (p->n_clause == 1 && p->clause[0].is_carrier && p->clause[0].reg_id == p->cont_actor &&
                p->cont_op != NONE && p->cont_op < cf->op_cap && cf->op_len[p->cont_op]) {
                p->cont_phase = CF_CONT_OP, p->cont_pos = 0;
            } else {
                p->cont_phase = CF_CONT_IDLE;
            }
        } else if (cont_op_done && !is_rest) {
            if (p->cont_dest != NONE && p->cont_dest < p->n_regs && open_id_has_live(p, p->cont_origin)) {
                p->cont_phase = CF_CONT_DEST;
                p->active_reg = p->cont_dest, p->active_pos = 0, p->remaining = p->cont_rem;
                memcpy(p->active_end, p->cont_end, sizeof p->active_end);
                memcpy(p->active_exit, p->cont_exit, sizeof p->active_exit);
            } else {
                p->cont_phase = CF_CONT_IDLE;
            }
        }
        /* Read cached bracket snapshot r->said[sym] (1 opens, 2 closes) so DeferredHear is 100% race-free */
        size_t brk = r->said ? r->said[sym] : 0;
        if (brk == 1) p->open_brk++;
        else if (brk == 1 + 1 && p->open_brk) p->open_brk--;
        if (is_rest) {
            step_token(cf, p, (CausalTok){NONE, NONE, false, false, false}, true, learn);
            p->open_brk = 0;
            if (p->prev_rest) causal_censor_place(cf, p, learn), place_reset(p);
            else p->prev_rest = true;
        } else if (sym != r->space) {
            p->prev_rest = false;
            unsigned char b = (unsigned char)sym;
            if (brk == 1 || brk == 1 + 1 || p->open_brk) {
                size_t oid = op_intern(cf, &b, 1, learn);
                if (oid != NONE) step_token(cf, p, (CausalTok){NONE, oid, false, true, true}, false, learn);
            } else {
                step_token(cf, p, (CausalTok){NONE, NONE, false, false, false}, true, learn);
            }
        } else {
            p->prev_rest = false;
        }
    } else {
        if (!p->word_len) {
            bool ar = p->prev_rest;
            size_t passage_cap = (size_t)1 << ((HOLD_FRACTION >> 1) + 1 + 1 + 1);
            if (p->rbytes_n > passage_cap) causal_censor_place(cf, p, learn), place_reset(p);
            p->word_after_rest = ar;
        }
        p->prev_rest = false;
        if (p->word_len < CF_MAX_WORD) p->word[p->word_len++] = (unsigned char)sym;
    }
}

size_t causal_query_here(const CausalFaces *cf, size_t *confidence, const unsigned char **spell, size_t *len) {
    if (cf->here >= cf->n_places) {
        if (confidence) *confidence = 0;
        return NONE;
    }
    const CausalPlace *p = cf->places + cf->here;
    size_t best = NONE;
    size_t conf = score_place((CausalFaces *)cf, p, &best, NULL, NULL, NONE, NULL);
    if (confidence) *confidence = conf;
    if (best != NONE) {
        if (spell) *spell = p->rbytes + p->roff[best];
        if (len) *len = p->rlen[best];
    }
    return best;
}

bool causal_dist_here(const CausalFaces *cf, size_t *best_reg, size_t *conf,
                      size_t *p_rel, size_t *q_pre, size_t *mix, size_t cap) {
    if (cf->here >= cf->n_places) {
        if (best_reg) *best_reg = NONE;
        if (conf) *conf = 0;
        return false;
    }
    bool voted = false;
    size_t best = NONE;
    size_t c = score_place_dist((CausalFaces *)cf, cf->places + cf->here, &best, NULL, NULL, NONE,
                                &voted, p_rel, q_pre, mix, cap, NULL, NULL);
    if (best_reg) *best_reg = best;
    if (conf) *conf = c;
    return voted;
}

static void causal_hear(void *self, size_t sym) { causal_feed(self, sym, true); }
static void causal_heed(void *self, size_t sym) { causal_feed(self, sym, false); }
static void causal_follow(void *self, size_t sym) { causal_feed(self, sym, false); }
static void causal_enter(void *self, size_t k) { CausalFaces *cf = self; cf->here = k, (void)place_at(cf, k); }
static void causal_rest_fn(void *self) { causal_reset(self); }
static bool causal_priced(void *self) { return ((const CausalFaces *)self)->enabled; }
static bool causal_says_at(void *self, size_t k, size_t *tilt, size_t n_sym, size_t *state) {
    return (void)self, (void)k, (void)tilt, (void)n_sym, (void)state, false;
}

static bool mix_class_tilt(const CausalFaces *cf, const Simplex *m, size_t *tilt, size_t n_sym,
                           size_t remaining, size_t n_cls, const size_t *active_cls,
                           const size_t *cls_flow, size_t total, bool only_sep) {
    const Registers *r = cf->reg;
    if (!total || !remaining) return false;
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t q_sum = 0;
    for (size_t k = 0; k < n_cls; k++) if (cls_flow[k]) q_sum += active_cls[k];
    if (!q_sum) {
        if (!only_sep) return false;
        Quota q = {remaining, total, 0};
        for (size_t i = 0; i < m->n_ports; i++) {
            size_t x = m->port_sym[i];
            if (x < r->kinds && x < n_sym && r->sep && r->sep[x]) tilt[x] = quota_take(&q, m->flow[i]);
        }
        return true;
    }
    size_t theta = causal_gate_theta(&cf->gate);
    CausalWide m_cls[CF_END_KINDS + CF_EXIT_KINDS] = {0}, m_tot = 0;
    for (size_t k = 0; k < n_cls; k++) {
        if (!cls_flow[k]) continue;
        m_cls[k] = (CausalWide)(one - theta) * cls_flow[k] * q_sum + (CausalWide)theta * active_cls[k] * total;
        m_tot += m_cls[k];
    }
    if (!m_tot) return false;
    size_t cls_budget[CF_END_KINDS + CF_EXIT_KINDS] = {0};
    alloc_largest_remainder(cls_budget, n_cls, m_cls, remaining, m_tot);
    Quota qk[CF_END_KINDS + CF_EXIT_KINDS];
    for (size_t k = 0; k < n_cls; k++) qk[k] = (Quota){cls_budget[k], cls_flow[k] ? cls_flow[k] : 1, 0};
    for (size_t i = 0; i < m->n_ports; i++) {
        size_t x = m->port_sym[i];
        if (x >= n_sym) continue;
        if (only_sep && !(x < r->kinds && r->sep && r->sep[x])) continue;
        size_t k = only_sep ? sep_end_kind(r, x) : exit_sym_kind(cf, r, x);
        if (cls_budget[k]) tilt[x] = quota_take(&qk[k], m->flow[i]);
    }
    return true;
}

static bool causal_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    CausalFaces *cf = self;
    Holarchy *h = cf->h;
    if (!cf->enabled || !h || !h->saying || cf->here >= cf->n_places) return false;
    CausalPlace *p = cf->places + cf->here;
    if (p->apart) return false;
    size_t one = (size_t)1 << HOLD_FRACTION;
    Simplex *m = &h->lv[0].m;

    if (p->exit_armed) {
        const Registers *r = cf->reg;
        if (!r) { p->exit_armed = false; return false; }
        if (r->here < r->n_reach) r->reach[r->here].apart = true;
        simplex_flow(m);
        memset(tilt, 0, n_sym * sizeof *tilt);
        size_t cls_flow[CF_EXIT_KINDS] = {0}, total = 0;
        for (size_t i = 0; i < m->n_ports; i++) {
            size_t x = m->port_sym[i];
            if (x < n_sym) {
                size_t k = exit_sym_kind(cf, r, x);
                cls_flow[k] += m->flow[i], total += m->flow[i];
            }
        }
        if (!mix_class_tilt(cf, m, tilt, n_sym, p->remaining, CF_EXIT_KINDS, p->active_exit, cls_flow, total, false)) {
            p->exit_armed = false;
            return false;
        }
        *state = 0;
        return true;
    }

    if (p->cont_phase == CF_CONT_OP && p->cont_op != NONE && p->cont_op < cf->op_cap && cf->op_len[p->cont_op]) {
        size_t olen = cf->op_len[p->cont_op];
        if (p->cont_pos <= olen) {
            if (cf->reg && cf->reg->here < cf->reg->n_reach) cf->reg->reach[cf->reg->here].apart = true;
            simplex_flow(m);
            memset(tilt, 0, n_sym * sizeof *tilt);
            if (p->cont_pos == olen) {
                const Registers *r = cf->reg;
                size_t cls_flow[CF_END_KINDS] = {0}, total = 0;
                for (size_t i = 0; i < m->n_ports; i++) {
                    size_t x = m->port_sym[i];
                    if (x < r->kinds && x < n_sym && r->sep && r->sep[x]) {
                        size_t k = sep_end_kind(r, x);
                        cls_flow[k] += m->flow[i], total += m->flow[i];
                    }
                }
                if (!mix_class_tilt(cf, m, tilt, n_sym, p->cont_rem, CF_END_KINDS, p->cont_op_end, cls_flow, total, true)) {
                    p->cont_phase = CF_CONT_IDLE;
                    return false;
                }
                *state = 0;
                return true;
            }
            size_t y = cf->op_bytes[cf->op_off[p->cont_op] + p->cont_pos];
            if (y >= n_sym) { p->cont_phase = CF_CONT_IDLE; return false; }
            size_t port = y < m->port_of_len ? m->port_of[y] : NONE;
            size_t f = port == NONE ? 0 : m->flow[port];
            size_t mass = p->cont_rem;
            if (!p->cont_pos) mass = exposure_share(mass, f, m->wave);
            if (!mass) { p->cont_phase = CF_CONT_IDLE; return false; }
            size_t a = mass * m->wave, b = (one - mass) * f;
            size_t next = a + b ? (size_t)((CausalWide)a * one / (a + b)) : one - 1;
            p->cont_rem = next < one ? next : one - 1;
            tilt[y] = mass;
            *state = 0;
            return true;
        }
        p->cont_phase = CF_CONT_IDLE;
    }

    if (p->active_reg == NONE) {
        if (!p->n_clause && only_boundary_prefix(cf, p)) {
            if (!propose_continuation(cf, p)) return false;
        } else if (p->word_len || !p->n_open || !p->n_regs) {
            return false;
        } else {
            size_t best = NONE;
            size_t conf = score_place_dist(cf, p, &best, NULL, NULL, NONE, NULL, NULL, NULL, NULL, 0, p->active_end, p->active_exit);
            if (best == NONE || conf <= (one >> 1)) {
                if (p->n_clause == 1 && p->clause[0].is_carrier && recondition_cont_on_actor(cf, p, p->clause[0].reg_id)) {
                    /* Immediately issue byte 0 of the reconditioned operator! */
                    return causal_says(self, tilt, n_sym, state);
                }
                return false;
            }
            p->active_reg = best, p->active_pos = 0, p->remaining = conf;
        }
    }
    if (p->active_reg == NONE || p->active_pos > p->rlen[p->active_reg]) return false;
    bool at_end = p->active_pos == p->rlen[p->active_reg];
    if (cf->reg && cf->reg->here < cf->reg->n_reach) cf->reg->reach[cf->reg->here].apart = true;
    simplex_flow(m);
    memset(tilt, 0, n_sym * sizeof *tilt);
    if (at_end) {
        const Registers *r = cf->reg;
        size_t cls_flow[CF_END_KINDS] = {0}, total = 0;
        for (size_t i = 0; i < m->n_ports; i++) {
            size_t x = m->port_sym[i];
            if (x < r->kinds && x < n_sym && r->sep && r->sep[x]) {
                size_t k = sep_end_kind(r, x);
                cls_flow[k] += m->flow[i], total += m->flow[i];
            }
        }
        if (!mix_class_tilt(cf, m, tilt, n_sym, p->remaining, CF_END_KINDS, p->active_end, cls_flow, total, true)) {
            p->active_reg = NONE;
            return false;
        }
        *state = 0;
        return true;
    }
    size_t y = p->rbytes[p->roff[p->active_reg] + p->active_pos];
    if (y >= n_sym) return false;
    size_t port = y < m->port_of_len ? m->port_of[y] : NONE;
    size_t f = port == NONE ? 0 : m->flow[port];
    size_t mass = p->remaining;
    if (!p->active_pos) mass = exposure_share(mass, f, m->wave);
    if (!mass) return false;
    size_t a = mass * m->wave, b = (one - mass) * f;
    size_t next = a + b ? (size_t)((CausalWide)a * one / (a + b)) : one - 1;
    p->remaining = next < one ? next : one - 1;
    tilt[y] = mass;
    *state = 0;
    return true;
}

Knower holarchy_causal(CausalFaces *cf) {
    return (Knower){cf, causal_hear, causal_follow, causal_rest_fn, causal_says, true, false,
                    causal_heed, causal_enter, causal_priced, NULL, causal_says_at, NULL, NULL};
}

/* ---- exact 2x2x2 three-way binary contrast cube (ReceiverWitness.lean) ----------------------------------------------------- */

void causal_cube_observe(CausalCube *c, bool x, bool y, bool z) {
    size_t bx = x ? 1 : 0, by = y ? 1 : 0, bz = z ? 1 : 0;
    c->n++;
    c->m_xy[bx][by]++;
    c->m_xz[bx][bz]++;
    c->m_yz[by][bz]++;
    if (!bx && !by && !bz) c->n000++;
}

bool causal_cube_cells(const CausalCube *c, size_t cell[CF_CUBE_CELLS]) {
    size_t i000 = 0, i001 = 1, i010 = 1 << 1, i011 = (1 << 1) | 1;
    size_t i100 = 1 << (1 + 1), i101 = i100 | 1, i110 = i100 | (1 << 1), i111 = i110 | 1;
    size_t c000 = c->n000;
    if (c000 > c->m_xy[0][0] || c000 > c->m_xz[0][0] || c000 > c->m_yz[0][0]) return false;
    size_t c001 = c->m_xy[0][0] - c000;
    size_t c010 = c->m_xz[0][0] - c000;
    size_t c100 = c->m_yz[0][0] - c000;
    if (c010 > c->m_xy[0][1] || c100 > c->m_xy[1][0] || c100 > c->m_xz[1][0]) return false;
    size_t c011 = c->m_xy[0][1] - c010;
    size_t c101 = c->m_xy[1][0] - c100;
    size_t c110 = c->m_xz[1][0] - c100;
    if (c110 > c->m_xy[1][1]) return false;
    size_t c111 = c->m_xy[1][1] - c110;
    if (c001 + c011 != c->m_xz[0][1] || c101 + c111 != c->m_xz[1][1] ||
        c001 + c101 != c->m_yz[0][1] || c010 + c110 != c->m_yz[1][0] ||
        c011 + c111 != c->m_yz[1][1] ||
        c000 + c001 + c010 + c011 + c100 + c101 + c110 + c111 != c->n)
        return false;
    cell[i000] = c000, cell[i001] = c001, cell[i010] = c010, cell[i011] = c011;
    cell[i100] = c100, cell[i101] = c101, cell[i110] = c110, cell[i111] = c111;
    return true;
}

void causal_cube_parity_range(const CausalCube *c, size_t *min_even, size_t *min_odd) {
    size_t cell[CF_CUBE_CELLS] = {0};
    if (!causal_cube_cells(c, cell)) {
        if (min_even) *min_even = 0;
        if (min_odd) *min_odd = 0;
        return;
    }
    size_t ev[1 << (1 + 1)] = {cell[0], cell[(1 << 1) | 1], cell[(1 << (1 + 1)) | 1], cell[(1 << (1 + 1)) | (1 << 1)]};
    size_t od[1 << (1 + 1)] = {cell[1], cell[1 << 1], cell[1 << (1 + 1)], cell[(1 << (1 + 1)) | (1 << 1) | 1]};
    size_t me = ev[0], mo = od[0];
    for (size_t i = 1; i < (1 << (1 + 1)); i++) {
        if (ev[i] < me) me = ev[i];
        if (od[i] < mo) mo = od[i];
    }
    if (min_even) *min_even = me;
    if (min_odd) *min_odd = mo;
}

bool causal_cube_support_closed(const CausalCube *c) {
    size_t cell[CF_CUBE_CELLS] = {0};
    if (!causal_cube_cells(c, cell)) return false;
    for (size_t i = 0; i < CF_CUBE_CELLS; i++) {
        size_t x = i >> (1 + 1), y = (i >> 1) & 1, z = i & 1;
        bool implied = c->m_xy[x][y] && c->m_xz[x][z] && c->m_yz[y][z];
        if (implied != (cell[i] != 0)) return false;
    }
    return true;
}

bool causal_cube_factorizable(const CausalCube *c) {
    size_t cell[CF_CUBE_CELLS] = {0};
    if (!causal_cube_cells(c, cell)) return false;
    for (size_t i = 0; i < CF_CUBE_CELLS; i++) {
        size_t x = i >> (1 + 1), y = (i >> 1) & 1, z = i & 1;
        bool implied = c->m_xy[x][y] && c->m_xz[x][z] && c->m_yz[y][z];
        if (implied != (cell[i] != 0)) return false;
    }
    size_t i011 = (1 << 1) | 1, i100 = 1 << (1 + 1), i101 = i100 | 1, i110 = i100 | (1 << 1), i111 = i110 | 1;
    CausalQuad pe = (CausalQuad)cell[0] * cell[i011] * cell[i101] * cell[i110];
    CausalQuad po = (CausalQuad)cell[1] * cell[1 << 1] * cell[i100] * cell[i111];
    return pe == po;
}

size_t causal_cube_predict_z(const CausalCube *c, bool x, bool y, size_t scale) {
    size_t cell[CF_CUBE_CELLS] = {0};
    if (!causal_cube_cells(c, cell)) return scale >> 1;
    size_t base = ((x ? (size_t)1 : 0) << (1 + 1)) | ((y ? (size_t)1 : 0) << 1);
    size_t n0 = cell[base], n1 = cell[base | 1], tot = n0 + n1;
    if (!tot) return scale >> 1;
    return (size_t)((CausalWide)n1 * scale / tot);
}
