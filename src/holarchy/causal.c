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

static size_t *cf_exp2_tab(CausalFaces *cf) {
    if (!cf->exp2_tab) cf->exp2_tab = nought((size_t)1 << HOLD_FRACTION, sizeof *cf->exp2_tab);
    return cf->exp2_tab;
}

static size_t neg_exp2_q16_tab(size_t deficit_q16, size_t *tab) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t top = (size_t)HOLD_FRACTION << HOLD_FRACTION;
    if (!deficit_q16) return one;
    if (deficit_q16 >= top) return 0;
    if (!tab) return neg_exp2_q16(deficit_q16);
    size_t k = deficit_q16 >> HOLD_FRACTION;
    size_t f = deficit_q16 & (one - 1);
    if (!f) return one >> k;
    size_t v = tab[f];
    if (!v) {
        v = neg_exp2_q16(f);
        tab[f] = v;
    }
    return v >> k;
}

static size_t causal_gate_theta_raw_tab(const CausalGate *g, size_t *tab) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    CausalWide num = 0, den = 0;
    for (size_t j = 0; j <= CF_GRID_M; j++) {
        size_t w = neg_exp2_q16_tab(g->deficit[j], tab);
        den += w;
        num += (CausalWide)j * w;
    }
    if (!den) return one >> 1;
    return (size_t)(num * one / (den * CF_GRID_M));
}

static size_t causal_gate_theta_raw(const CausalGate *g) {
    return causal_gate_theta_raw_tab(g, NULL);
}

size_t causal_gate_theta(const CausalGate *g) {
    return g->theta_valid ? g->theta_cache : causal_gate_theta_raw(g);
}

static void causal_gate_observe_tab(CausalGate *g, size_t p_num, size_t q_num, size_t scale, bool censored, size_t *tab) {
    g->episodes++;
    if (censored) g->censored++;
    if (p_num == q_num) return;
    size_t lg_ms = hold_lg(hold_product(CF_GRID_M, scale, "a causal gate scale"));
    size_t best = NONE;
    for (size_t j = 0; j <= CF_GRID_M; j++) {
        size_t f = (CF_GRID_M - j) * p_num + j * q_num;
        if (!f) f = 1;
        g->deficit[j] = hold_sum(g->deficit[j], lg_ms - hold_lg(f), "a causal gate deficit");
        if (g->deficit[j] < best) best = g->deficit[j];
    }
    for (size_t j = 0; j <= CF_GRID_M; j++) g->deficit[j] -= best;
    g->theta_cache = causal_gate_theta_raw_tab(g, tab);
    g->theta_valid = true;
}

void causal_gate_observe(CausalGate *g, size_t p_num, size_t q_num, size_t scale, bool censored) {
    causal_gate_observe_tab(g, p_num, q_num, scale, censored, NULL);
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

static void rest_record(CausalRest *cr, size_t sym) {
    if (sym >= CF_BYTES) return;
    size_t key = sym + 1;
    if (cr->sym[0] == key) { cr->cnt[0]++; return; }
    if (cr->sym[1] == key) {
        cr->cnt[1]++;
        if (cr->cnt[1] > cr->cnt[0]) {
            size_t ts = cr->sym[0], tc = cr->cnt[0];
            cr->sym[0] = cr->sym[1], cr->cnt[0] = cr->cnt[1];
            cr->sym[1] = ts, cr->cnt[1] = tc;
        }
        return;
    }
    if (!cr->sym[0]) cr->sym[0] = key, cr->cnt[0] = 1;
    else if (!cr->sym[1]) cr->sym[1] = key, cr->cnt[1] = 1;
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
    p->prev_rest_sym = NONE;
    p->apart = p->prev_rest = p->word_after_rest = p->exit_armed = false;
    p->active_reg = NONE;
    p->active_pos = p->remaining = p->n_exit_pend = 0;
    memset(p->active_end, 0, sizeof p->active_end);
    memset(p->active_exit, 0, sizeof p->active_exit);
    memset(&p->active_rest, 0, sizeof p->active_rest);
    p->prev_clause_op = NONE;
    p->prev_clause_returned = p->cur_clause_returned = false;
    p->n_dis = 0;
    p->snap_valid = p->snap_post_ret = p->snap_quoted = p->snap_voted = p->cont_tried = false;
    p->snap_prev_op = NONE;
    p->snap_n_cand = p->snap_epoch = p->snap_gen = p->snap_bnd_sym = p->snap_n_act = 0;
    p->snap_out_rel = p->snap_out_pre = p->snap_unc_rel = p->snap_unc_pre = 0;
    p->snap_actor_reg = p->snap_op_id = p->snap_dest_reg = NONE;
    p->snap_actor_end = p->snap_op_end = p->snap_dest_end = 0;
    p->snap_actor_sym = p->snap_op_sym = p->snap_dest_sym = NONE;
    p->cont_phase = CF_CONT_IDLE;
    p->cont_origin = p->cont_actor = p->cont_op = p->cont_dest = NONE;
    p->cont_pos = p->cont_actor_conf = p->cont_op_conf = p->cont_dest_conf = p->cont_rem = p->n_cont_exit = 0;
    p->cont_n_ops = p->cont_op_other_w = p->cont_last_wave = 0;
    memset(p->cont_actor_end, 0, sizeof p->cont_actor_end);
    memset(p->cont_op_end, 0, sizeof p->cont_op_end);
    memset(p->cont_end, 0, sizeof p->cont_end);
    memset(p->cont_exit, 0, sizeof p->cont_exit);
    memset(&p->cont_actor_rest, 0, sizeof p->cont_actor_rest);
    memset(&p->cont_op_rest, 0, sizeof p->cont_op_rest);
    memset(&p->cont_rest, 0, sizeof p->cont_rest);
    p->pre.active = p->pre.has_word = p->pre.has_obs = p->pre.has_fids = p->pre.has_aids = false;
    p->pre.need_censor = p->pre.need_quote = false;
}

static void place_free(CausalPlace *p) {
    free(p->pre.rpos), free(p->pre.af_sig), free(p->pre.ag_sig), free(p->pre.ag_chg);
    free(p->pre.faces), free(p->pre.bin_lids);
    free(p->open), free(p->clause), free(p->rbytes), free(p->rmid), free(p->roff), free(p->rlen);
    memset(p, 0, sizeof *p);
}

static CausalPlace *place_at(CausalFaces *cf, size_t k) {
    if (k >= cf->n_places) {
        size_t was = cf->n_places;
        cf->places = nought_for(cf->places, &cf->places_cap, k + 1, sizeof *cf->places);
        for (size_t i = was; i <= k; i++) {
            cf->places[i].prev_rest_sym = NONE;
            cf->places[i].active_reg = NONE;
            cf->places[i].prev_clause_op = NONE;
            cf->places[i].snap_prev_op = NONE;
            cf->places[i].snap_actor_reg = cf->places[i].snap_op_id = cf->places[i].snap_dest_reg = NONE;
            cf->places[i].snap_actor_sym = cf->places[i].snap_op_sym = cf->places[i].snap_dest_sym = NONE;
            cf->places[i].cont_origin = cf->places[i].cont_actor = cf->places[i].cont_op = cf->places[i].cont_dest = NONE;
        }
        cf->n_places = k + 1;
    }
    return cf->places + k;
}

enum { CF_BORN_MASK = (1 << (HOLD_FRACTION - 1 - 1 - 1 - 1)) - 1 };

static inline bool frame_may_exist(const CausalFaces *cf, size_t last) {
    return bf_has(&cf->frame_born, last & CF_BORN_MASK);
}

static inline bool law_may_exist(const CausalFaces *cf, size_t query) {
    return query != NONE && bf_has(&cf->law_born, query & CF_BORN_MASK);
}

static inline size_t cont_born_sym(const size_t *seq, size_t len) {
    size_t idx = len > (1 + 1 + 1) ? (1 + 1 + 1) : (len - 1);
    return seq[idx] & CF_BORN_MASK;
}

static inline bool front_may_exist(const CausalFaces *cf, const size_t *seq, size_t len) {
    return len && bf_has(&cf->front_born, cont_born_sym(seq, len));
}

static inline bool act_may_exist(const CausalFaces *cf, const size_t *seq, size_t len) {
    return len && bf_has(&cf->act_born, cont_born_sym(seq, len));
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
        if (cf->snap_apart) bf_set(&cf->frame_born, seq[len - 1] & CF_BORN_MASK);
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
    runs_init(&cf->cont_fidx, NONE);
    runs_init(&cf->cont_aidx, NONE);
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

void causal_retire_place(CausalFaces *cf, size_t p, bool learn) {
    if (p >= cf->n_places) return;
    causal_censor_place(cf, cf->places + p, learn);
    place_reset(cf->places + p);
}

static void scbuf_free(CausalScoreBuf *sc) {
    free(sc->wit), free(sc->scores), free(sc->end_s), free(sc->exit_s);
    free(sc->rel_v), free(sc->pre_v), free(sc->mix_v);
    free(sc->mnum), free(sc->lr_ord), free(sc->lr_tmp);
    memset(sc, 0, sizeof *sc);
}

void causal_free(CausalFaces *cf) {
    if (cf->h && cf->h->causal == cf) cf->h->causal = NULL;
    runs_free(&cf->lex), runs_free(&cf->op_trie), runs_free(&cf->frames), runs_free(&cf->law_idx);
    runs_free(&cf->cont_fidx), runs_free(&cf->cont_aidx);
    free(cf->lex_n), free(cf->lex_mark), free(cf->lex_miss_sym);
    free(cf->op_bytes), free(cf->op_off), free(cf->op_len);
    free(cf->laws), free(cf->law_stamp), free(cf->front_stamp), free(cf->exp2_tab);
    free(cf->cont_fronts), free(cf->cont_acts);
    for (size_t c = 0; c < cf->n_shards; c++) free(cf->act_idx[c]);
    free(cf->act_idx), free(cf->act_n), free(cf->act_cap), free(cf->shard_elig);
    scbuf_free(&cf->scbuf);
    bf_free(&cf->frame_born), bf_free(&cf->law_born), bf_free(&cf->front_born), bf_free(&cf->act_born);
    for (size_t k = 0; k < cf->n_places; k++) place_free(&cf->places[k]);
    free(cf->coset_op_cls);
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

static size_t law_ret(const CausalLaw *law) {
    size_t ret = 0;
    for (size_t s = 0; s <= 1; s++)
        for (size_t b = 0; b < CF_DELAY_BINS; b++)
            ret += law->counts[s][b][CF_OUT_CONJ] + law->counts[s][b][CF_OUT_SAME];
    return ret;
}

static bool law_is_pred(const CausalLaw *law) {
    size_t third = 1 + 1 + 1;
    for (size_t s = 0; s <= 1; s++) {
        size_t sc = 0, ss = 0, so = 0;
        for (size_t b = 0; b < CF_DELAY_BINS; b++) {
            sc += law->counts[s][b][CF_OUT_CONJ];
            ss += law->counts[s][b][CF_OUT_SAME];
            so += law->counts[s][b][CF_OUT_OTHER];
        }
        size_t st = sc + ss + so;
        if (st >= CF_MIN_OBS && (sc * third > st || ss * third > st)) return true;
    }
    return false;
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

/* Utility-tiered compaction (Phase14ScalingProofs.lean: tiered_compaction_protects_sharp_and_shadows):
 * Tier 2 = predictive laws (>1/3 return purity), Tier 1 = active deferral shadows on queries that have
 * a Tier-2 law, Tier 0 = background / low-purity noise. Evict Tier 0 first with gentle cutoffs so
 * crisp 4-15 observation relational laws and active deferral shadows survive bulk corpus scaling. */
static void compact_laws(CausalFaces *cf) {
    if (!cf->n_laws && !cf->n_frames) return;
    size_t target = cf->max_laws ? cf->max_laws - (cf->max_laws >> 1 >> 1) : NONE;
    unsigned char *tier = cf->n_laws ? nought(cf->n_laws, sizeof *tier) : NULL;
    bool *q_pred = cf->n_frames ? nought(cf->n_frames, sizeof *q_pred) : NULL;
    const Spelling *root = cf->law_idx.node;
    if (tier && cf->law_idx.n_nodes) {
        for (size_t i = 0; i < root->kid_len; i++) {
            size_t a = cf->law_idx.kid[root->kid_off + i];
            const Spelling *pa = cf->law_idx.node + a;
            for (size_t j = 0; j < pa->kid_len; j++) {
                size_t b = cf->law_idx.kid[pa->kid_off + j];
                size_t old_q = cf->law_idx.node[b].sym, id = cf->law_idx.node[b].n;
                if (id != NONE && id < cf->n_laws && law_is_pred(cf->laws + id)) {
                    tier[id] = 1 + 1;
                    if (q_pred && old_q < cf->n_frames) q_pred[old_q] = true;
                }
            }
        }
        for (size_t i = 0; i < root->kid_len; i++) {
            size_t a = cf->law_idx.kid[root->kid_off + i];
            const Spelling *pa = cf->law_idx.node + a;
            for (size_t j = 0; j < pa->kid_len; j++) {
                size_t b = cf->law_idx.kid[pa->kid_off + j];
                size_t old_q = cf->law_idx.node[b].sym, id = cf->law_idx.node[b].n;
                if (id != NONE && id < cf->n_laws && !tier[id] && q_pred && old_q < cf->n_frames &&
                    q_pred[old_q] && law_total(cf->laws + id) >= CF_MIN_OBS)
                    tier[id] = 1;
            }
        }
    }
    free(q_pred);

    size_t evict_tier = 0, cutoff = 1, kept = 0;
    size_t small_lim = (size_t)1 << (1 + 1 + 1);
    for (evict_tier = 0; evict_tier <= 1 + 1; evict_tier++) {
        cutoff = evict_tier ? 0 : 1;
        for (;;) {
            kept = 0;
            for (size_t i = 0; i < cf->n_laws; i++) {
                size_t ti = (size_t)tier[i];
                if (ti > evict_tier) { kept++; continue; }
                if (ti < evict_tier) continue;
                size_t sc = evict_tier == 1 + 1 ? law_ret(cf->laws + i) : law_total(cf->laws + i);
                if (sc > cutoff) kept++;
            }
            if (kept <= target || cutoff >= (NONE >> 1)) break;
            size_t step = cutoff < small_lim ? 1 : (cutoff >> 1);
            cutoff = cutoff <= (NONE >> 1) - step ? cutoff + step : (NONE >> 1);
        }
        if (kept <= target) break;
    }
    bool *keep_l = cf->n_laws ? nought(cf->n_laws, sizeof *keep_l) : NULL;
    kept = 0;
    for (size_t i = 0; i < cf->n_laws; i++) {
        size_t ti = (size_t)tier[i];
        bool ok = ti > evict_tier;
        if (ti == evict_tier) {
            size_t sc = evict_tier == 1 + 1 ? law_ret(cf->laws + i) : law_total(cf->laws + i);
            ok = sc > cutoff;
        }
        if (ok) keep_l[i] = true, kept++;
    }
    free(tier);

    bool *keep_f = cf->n_frames ? nought(cf->n_frames, sizeof *keep_f) : NULL;
    if (keep_f && cf->any_bin_sig != NONE && cf->any_bin_sig < cf->n_frames)
        keep_f[cf->any_bin_sig] = true;
    if (keep_f && keep_l && cf->law_idx.n_nodes) {
        for (size_t i = 0; i < root->kid_len; i++) {
            size_t a = cf->law_idx.kid[root->kid_off + i];
            size_t old_op = cf->law_idx.node[a].sym;
            const Spelling *pa = cf->law_idx.node + a;
            for (size_t j = 0; j < pa->kid_len; j++) {
                size_t b = cf->law_idx.kid[pa->kid_off + j];
                size_t old_q = cf->law_idx.node[b].sym;
                size_t id = cf->law_idx.node[b].n;
                if (id != NONE && id < cf->n_laws && keep_l[id]) {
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
    if (f_map && keep_l && cf->law_idx.n_nodes && new_laws) {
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
                if (id == NONE || id >= cf->n_laws || !keep_l[id]) continue;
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
    runs_free(&cf->frames), runs_free(&cf->law_idx), free(cf->laws), free(keep_l), free(keep_f), free(f_map);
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

static bool cont_front_is_pred(const CausalContFront *f) {
    return f->obs >= CF_MIN_OBS && f->outside * (1 + 1) < f->obs;
}

static bool cont_act_is_pred(const CausalContAction *a) {
    return a->hit >= CF_MIN_OBS && a->op_other * (1 + 1) < a->hit;
}

static void copy_cont_fronts_dfs(const Runs *src, size_t u, size_t *seq, size_t depth,
                                 const CausalContFront *old_f, size_t old_n, const bool *keep_f,
                                 Runs *dst, CausalContFront **new_f, size_t *new_cap, size_t *n_out) {
    const Spelling *sp = src->node + u;
    if (sp->n != NONE && sp->n < old_n) {
        bool keep = (depth && seq[0] == CF_TAG_CONT_BASE) || keep_f[sp->n];
        if (keep) {
            size_t at = 0;
            for (size_t i = 0; i < depth; i++) at = runs_child(dst, at, seq[i], NONE);
            size_t nid = (*n_out)++;
            dst->node[at].n = nid;
            *new_f = nought_for(*new_f, new_cap, *n_out, sizeof **new_f);
            (*new_f)[nid] = old_f[sp->n];
        }
    }
    if (depth >= CF_CONT_KEY_MAX) return;
    for (size_t c = 0; c < sp->kid_len; c++) {
        size_t v = src->kid[sp->kid_off + c];
        seq[depth] = src->node[v].sym;
        copy_cont_fronts_dfs(src, v, seq, depth + 1, old_f, old_n, keep_f, dst, new_f, new_cap, n_out);
    }
}

/* Utility-tiered frontier compaction: evict Tier-0 (outside-dominated / sparse) fronts first
 * with gentle +1 steps below 8 before touching Tier-1 predictive relational frontiers. */
static void compact_cont_fronts(CausalFaces *cf) {
    if (!cf->n_cont_fronts) return;
    size_t target = cf->max_laws ? cf->max_laws - (cf->max_laws >> 1 >> 1) : NONE;
    size_t small_lim = (size_t)1 << (1 + 1 + 1);
    size_t evict_tier = 0, cutoff = 1, kept = 0;
    for (evict_tier = 0; evict_tier <= 1; evict_tier++) {
        cutoff = evict_tier ? 0 : 1;
        for (;;) {
            kept = 0;
            for (size_t i = 0; i < cf->n_cont_fronts; i++) {
                size_t ti = cont_front_is_pred(cf->cont_fronts + i) ? 1 : 0;
                if (ti > evict_tier || (ti == evict_tier && cf->cont_fronts[i].obs > cutoff)) kept++;
            }
            if (kept <= target || cutoff >= (NONE >> 1)) break;
            size_t step = cutoff < small_lim ? 1 : (cutoff >> 1);
            cutoff = cutoff <= (NONE >> 1) - step ? cutoff + step : (NONE >> 1);
        }
        if (kept <= target) break;
    }
    bool *keep_f = nought(cf->n_cont_fronts, sizeof *keep_f);
    for (size_t i = 0; i < cf->n_cont_fronts; i++) {
        size_t ti = cont_front_is_pred(cf->cont_fronts + i) ? 1 : 0;
        keep_f[i] = ti > evict_tier || (ti == evict_tier && cf->cont_fronts[i].obs > cutoff);
    }
    Runs new_idx;
    runs_init(&new_idx, NONE);
    CausalContFront *new_f = NULL;
    size_t new_cap = 0, new_n = 0;
    size_t seq[CF_CONT_KEY_MAX];
    if (cf->cont_fidx.n_nodes)
        copy_cont_fronts_dfs(&cf->cont_fidx, 0, seq, 0, cf->cont_fronts, cf->n_cont_fronts, keep_f,
                             &new_idx, &new_f, &new_cap, &new_n);
    free(keep_f), runs_free(&cf->cont_fidx), free(cf->cont_fronts);
    cf->cont_fidx = new_idx, cf->cont_fronts = new_f;
    cf->n_cont_fronts = new_n, cf->cont_fronts_cap = new_cap;
}

static void copy_cont_acts_dfs(const Runs *src, size_t u, size_t *seq, size_t depth,
                               const CausalContAction *old_a, size_t old_n, const bool *keep_a,
                               Runs *dst, CausalContAction **new_a, size_t *new_cap,
                               size_t *n_out, size_t *map) {
    const Spelling *sp = src->node + u;
    if (sp->n != NONE && sp->n < old_n && keep_a[sp->n]) {
        size_t at = 0;
        for (size_t i = 0; i < depth; i++) at = runs_child(dst, at, seq[i], NONE);
        size_t nid = (*n_out)++;
        dst->node[at].n = nid;
        map[sp->n] = nid;
        *new_a = nought_for(*new_a, new_cap, *n_out, sizeof **new_a);
        (*new_a)[nid] = old_a[sp->n];
    }
    if (depth >= CF_CONT_KEY_MAX) return;
    for (size_t c = 0; c < sp->kid_len; c++) {
        size_t v = src->kid[sp->kid_off + c];
        seq[depth] = src->node[v].sym;
        copy_cont_acts_dfs(src, v, seq, depth + 1, old_a, old_n, keep_a, dst, new_a, new_cap, n_out, map);
    }
}

/* Utility-tiered action compaction: protect Tier-1 predictive multi-operator continuation rows
 * (tracked ops > 50% of hit, hit >= CF_MIN_OBS) from raw cutoff doubling during bulk scaling. */
static void compact_cont_acts(CausalFaces *cf) {
    if (!cf->n_cont_acts) return;
    size_t target = cf->max_laws ? cf->max_laws - (cf->max_laws >> 1 >> 1) : NONE;
    size_t small_lim = (size_t)1 << (1 + 1 + 1);
    size_t evict_tier = 0, cutoff = 1, prev_cut = 0, kept = 0;
    for (evict_tier = 0; evict_tier <= 1; evict_tier++) {
        cutoff = evict_tier ? 0 : 1, prev_cut = cutoff;
        for (;;) {
            kept = 0;
            for (size_t i = 0; i < cf->n_cont_acts; i++) {
                size_t ti = cont_act_is_pred(cf->cont_acts + i) ? 1 : 0;
                if (ti > evict_tier || (ti == evict_tier && cf->cont_acts[i].hit > cutoff)) kept++;
            }
            if (kept <= target || cutoff >= (NONE >> 1)) break;
            prev_cut = cutoff;
            size_t step = cutoff < small_lim ? 1 : (cutoff >> 1);
            cutoff = cutoff <= (NONE >> 1) - step ? cutoff + step : (NONE >> 1);
        }
        if (kept <= target) break;
    }
    if (kept < target && cutoff > prev_cut + 1) {
        size_t lo = prev_cut, hi = cutoff;
        while (hi > lo + 1) {
            size_t mid = lo + ((hi - lo) >> 1), c = 0;
            for (size_t i = 0; i < cf->n_cont_acts; i++) {
                size_t ti = cont_act_is_pred(cf->cont_acts + i) ? 1 : 0;
                if (ti > evict_tier || (ti == evict_tier && cf->cont_acts[i].hit > mid)) c++;
            }
            if (c <= target) hi = mid;
            else lo = mid;
        }
        cutoff = hi;
    }
    size_t old_n = cf->n_cont_acts, old_gen = cf->cont_gen, n_keep = 0;
    bool *keep_a = nought(old_n, sizeof *keep_a);
    for (size_t i = 0; i < old_n; i++) {
        size_t ti = cont_act_is_pred(cf->cont_acts + i) ? 1 : 0;
        if (ti > evict_tier || (ti == evict_tier && cf->cont_acts[i].hit > cutoff)) keep_a[i] = true, n_keep++;
    }
    for (size_t i = 0; i < old_n && n_keep < target; i++) {
        if (keep_a[i]) continue;
        size_t ti = cont_act_is_pred(cf->cont_acts + i) ? 1 : 0;
        if (ti == evict_tier && cf->cont_acts[i].hit == cutoff) keep_a[i] = true, n_keep++;
    }
    size_t *map = resized(NULL, old_n, sizeof *map);
    for (size_t i = 0; i < old_n; i++) map[i] = NONE;
    Runs new_idx;
    runs_init(&new_idx, NONE);
    CausalContAction *new_a = NULL;
    size_t new_cap = 0, new_n = 0;
    size_t seq[CF_CONT_KEY_MAX];
    if (cf->cont_aidx.n_nodes)
        copy_cont_acts_dfs(&cf->cont_aidx, 0, seq, 0, cf->cont_acts, old_n, keep_a,
                           &new_idx, &new_a, &new_cap, &new_n, map);
    free(keep_a), runs_free(&cf->cont_aidx), free(cf->cont_acts);
    cf->cont_aidx = new_idx, cf->cont_acts = new_a;
    cf->n_cont_acts = new_n, cf->cont_acts_cap = new_cap;
    cf->cont_gen++;
    for (size_t k = 0; k < cf->n_places; k++) {
        CausalPlace *p = cf->places + k;
        size_t out = 0;
        for (size_t j = 0; j < p->n_cont_exit; j++) {
            size_t aid = p->cont_exit_act[j];
            if (p->cont_exit_gen[j] != old_gen || aid >= old_n || map[aid] == NONE) continue;
            p->cont_exit_act[out] = map[aid];
            p->cont_exit_gen[out] = cf->cont_gen;
            p->cont_exit_slot[out] = p->cont_exit_slot[j];
            out++;
        }
        p->n_cont_exit = out;
    }
    free(map);
}

void causal_compact(CausalFaces *cf) {
    if (cf->n_laws && (!cf->max_laws || cf->n_laws >= cf->max_laws - (cf->max_laws >> 1 >> 1) ||
                       cf->n_frames >= (cf->max_laws << 1) - (cf->max_laws >> 1)))
        compact_laws(cf);
    if (cf->n_cont_fronts && (!cf->max_laws || cf->n_cont_fronts >= cf->max_laws - (cf->max_laws >> 1 >> 1)))
        compact_cont_fronts(cf);
    if (cf->n_cont_acts && (!cf->max_laws || cf->n_cont_acts >= cf->max_laws - (cf->max_laws >> 1 >> 1)))
        compact_cont_acts(cf);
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
        if (ver >= ((size_t)1 << (1 + 1 + 1))) io_size(io, &f->open_coset);
        else if (!io->out) f->open_coset = NONE;
    }
    io_size(io, &p->clause_tick);
    if (ver >= 1 + 1 + 1) io_size(io, &p->next_open_id);
    else if (!io->out) p->next_open_id = p->clause_tick;
    io_size(io, &p->n_clause);
    if (!io->out && p->n_clause) p->clause = nought_for(p->clause, &p->clause_cap, p->n_clause, sizeof *p->clause);
    for (size_t i = 0; i < p->n_clause; i++) {
        CausalTok *t = p->clause + i;
        io_size(io, &t->reg_id), io_size(io, &t->op_id);
        if (ver >= ((size_t)1 << (1 + 1 + 1))) io_size(io, &t->unit_id);
        else if (!io->out) t->unit_id = NONE;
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
        if (ver >= ((size_t)1 << (1 + 1 + 1))) {
            for (size_t i = 0; i < p->snap_n_cand; i++) io_bytes(io, &p->snap_cand[i], sizeof p->snap_cand[i]);
        } else {
            typedef struct { size_t open_id, role_a, role_b, age_bin, span_len, open_op; } CandV7;
            for (size_t i = 0; i < p->snap_n_cand; i++) {
                CandV7 old = {0};
                io_bytes(io, &old, sizeof old);
                p->snap_cand[i] = (ContSnapCand){old.open_id, old.role_a, old.role_b, old.age_bin, old.span_len, old.open_op, NONE};
            }
        }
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
        if (ver >= ((1 << (1 + 1)) + 1)) {
            for (size_t i = 0; i < p->n_cont_exit; i++)
                io_size(io, &p->cont_exit_act[i]), io_size(io, &p->cont_exit_gen[i]), io_size(io, &p->cont_exit_slot[i]);
            io_bool(io, &p->snap_quoted), io_bool(io, &p->snap_voted), io_bool(io, &p->cont_tried);
            io_size(io, &p->snap_epoch), io_size(io, &p->snap_gen), io_size(io, &p->snap_n_act);
            if (p->snap_n_act > CF_CONT_SIDES) refuse("causal snap act beyond room");
            for (size_t i = 0; i < p->snap_n_act; i++)
                io_size(io, &p->snap_act_reg[i]), io_size(io, &p->snap_act_rel[i]), io_size(io, &p->snap_act_pre[i]);
            io_size(io, &p->snap_out_rel), io_size(io, &p->snap_out_pre);
            io_size(io, &p->snap_unc_rel), io_size(io, &p->snap_unc_pre);
            io_size(io, &p->cont_actor_conf), io_size(io, &p->cont_op_conf), io_size(io, &p->cont_dest_conf);
            if (ver >= ((1 << (1 + 1)) + 1 + 1)) io_size(io, &p->prev_rest_sym), io_size(io, &p->snap_bnd_sym);
            else if (!io->out) p->prev_rest_sym = NONE, p->snap_bnd_sym = 0;
            if (ver >= ((1 << (1 + 1)) + 1 + 1 + 1)) {
                io_bytes(io, &p->active_rest, sizeof p->active_rest);
                io_size(io, &p->snap_actor_sym), io_size(io, &p->snap_op_sym), io_size(io, &p->snap_dest_sym);
                io_bytes(io, &p->cont_actor_rest, sizeof p->cont_actor_rest);
                io_bytes(io, &p->cont_op_rest, sizeof p->cont_op_rest);
                io_bytes(io, &p->cont_rest, sizeof p->cont_rest);
                io_size(io, &p->cont_n_ops), io_size(io, &p->cont_op_other_w), io_size(io, &p->cont_last_wave);
                if (p->cont_n_ops > CF_CONT_OPS) refuse("causal cont ops beyond room");
                for (size_t j = 0; j < p->cont_n_ops; j++) {
                    io_size(io, &p->cont_ops[j]), io_size(io, &p->cont_op_w[j]), io_size(io, &p->cont_op_flow[j]);
                    io_size(io, &p->cont_op_dest[j]), io_size(io, &p->cont_op_dconf[j]);
                    for (size_t k = 0; k < CF_END_KINDS; k++)
                        io_size(io, &p->cont_op_ends[j][k]), io_size(io, &p->cont_dest_ends[j][k]);
                    for (size_t k = 0; k < CF_EXIT_KINDS; k++) io_size(io, &p->cont_dest_exits[j][k]);
                    io_bytes(io, &p->cont_op_rests[j], sizeof p->cont_op_rests[j]);
                    io_bytes(io, &p->cont_dest_rests[j], sizeof p->cont_dest_rests[j]);
                }
            } else if (!io->out) {
                memset(&p->active_rest, 0, sizeof p->active_rest);
                p->snap_actor_sym = p->snap_op_sym = p->snap_dest_sym = NONE;
                memset(&p->cont_actor_rest, 0, sizeof p->cont_actor_rest);
                memset(&p->cont_op_rest, 0, sizeof p->cont_op_rest);
                memset(&p->cont_rest, 0, sizeof p->cont_rest);
                memset(p->cont_op_rests, 0, sizeof p->cont_op_rests);
                memset(p->cont_dest_rests, 0, sizeof p->cont_dest_rests);
                p->cont_n_ops = p->cont_op_other_w = p->cont_last_wave = 0;
                if (p->cont_phase == CF_CONT_OP && p->cont_op != NONE && p->cont_op_conf) {
                    size_t one = (size_t)1 << HOLD_FRACTION;
                    p->cont_n_ops = 1;
                    p->cont_ops[0] = p->cont_op;
                    p->cont_op_w[0] = p->cont_op_conf;
                    p->cont_op_other_w = one > p->cont_op_conf ? one - p->cont_op_conf : 1;
                    p->cont_op_flow[0] = 0;
                    p->cont_op_dest[0] = p->cont_dest;
                    p->cont_op_dconf[0] = p->cont_dest_conf;
                    memcpy(p->cont_op_ends[0], p->cont_op_end, sizeof p->cont_op_ends[0]);
                    memcpy(p->cont_dest_ends[0], p->cont_end, sizeof p->cont_dest_ends[0]);
                    memcpy(p->cont_dest_exits[0], p->cont_exit, sizeof p->cont_dest_exits[0]);
                }
            }
        } else {
            for (size_t i = 0; i < p->n_cont_exit; i++) {
                size_t d1 = 0, d2 = 0, d3 = 0;
                io_size(io, &d1), io_size(io, &d2), io_size(io, &d3);
            }
            p->n_cont_exit = 0;
            p->snap_quoted = p->snap_voted = p->cont_tried = false;
            p->snap_epoch = p->snap_gen = p->snap_n_act = 0;
            p->snap_out_rel = p->snap_out_pre = p->snap_unc_rel = p->snap_unc_pre = 0;
            p->cont_actor_conf = p->cont_op_conf = p->cont_dest_conf = p->cont_rem;
            p->prev_rest_sym = NONE, p->snap_bnd_sym = 0;
            memset(&p->active_rest, 0, sizeof p->active_rest);
            p->snap_actor_sym = p->snap_op_sym = p->snap_dest_sym = NONE;
            memset(&p->cont_actor_rest, 0, sizeof p->cont_actor_rest);
            memset(&p->cont_op_rest, 0, sizeof p->cont_op_rest);
            memset(&p->cont_rest, 0, sizeof p->cont_rest);
            p->cont_n_ops = p->cont_op_other_w = p->cont_last_wave = 0;
        }
    } else if (!io->out) {
        p->prev_rest_sym = NONE, p->snap_bnd_sym = 0;
        memset(&p->active_rest, 0, sizeof p->active_rest);
        p->snap_actor_sym = p->snap_op_sym = p->snap_dest_sym = NONE;
        memset(&p->cont_actor_rest, 0, sizeof p->cont_actor_rest);
        memset(&p->cont_op_rest, 0, sizeof p->cont_op_rest);
        memset(&p->cont_rest, 0, sizeof p->cont_rest);
        p->cont_n_ops = p->cont_op_other_w = p->cont_last_wave = 0;
        p->prev_clause_op = NONE;
        p->prev_clause_returned = p->cur_clause_returned = p->snap_valid = p->snap_post_ret = false;
        p->snap_quoted = p->snap_voted = p->cont_tried = false;
        p->n_dis = 0;
        p->snap_prev_op = p->snap_actor_reg = p->snap_op_id = p->snap_dest_reg = NONE;
        p->snap_n_cand = p->snap_epoch = p->snap_gen = p->snap_bnd_sym = p->snap_n_act = 0;
        p->snap_out_rel = p->snap_out_pre = p->snap_unc_rel = p->snap_unc_pre = 0;
        p->snap_actor_end = p->snap_op_end = p->snap_dest_end = 0;
        p->cont_phase = CF_CONT_IDLE;
        p->cont_origin = p->cont_actor = p->cont_op = p->cont_dest = NONE;
        p->cont_pos = p->cont_actor_conf = p->cont_op_conf = p->cont_dest_conf = p->cont_rem = p->n_cont_exit = 0;
        memset(p->cont_actor_end, 0, sizeof p->cont_actor_end);
        memset(p->cont_op_end, 0, sizeof p->cont_op_end);
        memset(p->cont_end, 0, sizeof p->cont_end);
        memset(p->cont_exit, 0, sizeof p->cont_exit);
    }
}

void causal_io(Io *io, CausalFaces *cf) {
    static const char tag1[] = "causal", tag2[] = "causa2", tag3[] = "causa3",
                      tag4[] = "causa4", tag5[] = "causa5", tag6[] = "causa6", tag7[] = "causa7", tag8[] = "causa8";
    static_assert(sizeof tag1 == sizeof tag2 && sizeof tag2 == sizeof tag3 &&
                  sizeof tag3 == sizeof tag4 && sizeof tag4 == sizeof tag5 &&
                  sizeof tag5 == sizeof tag6 && sizeof tag6 == sizeof tag7 && sizeof tag7 == sizeof tag8);
    char tag[sizeof tag8];
    if (io->out) memcpy(tag, tag8, sizeof tag);
    io_bytes(io, tag, sizeof tag);
    size_t ver = !memcmp(tag, tag8, sizeof tag) ? ((size_t)1 << (1 + 1 + 1)) :
                 !memcmp(tag, tag7, sizeof tag) ? ((size_t)1 << (1 + 1)) + 1 + 1 + 1 :
                 !memcmp(tag, tag6, sizeof tag) ? ((size_t)1 << (1 + 1)) + 1 + 1 :
                 !memcmp(tag, tag5, sizeof tag) ? ((size_t)1 << (1 + 1)) + 1 :
                 !memcmp(tag, tag4, sizeof tag) ? ((size_t)1 << (1 + 1)) :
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
    if (ver >= ((1 << (1 + 1)) + 1 + 1 + 1)) {
        io_run(io, &cf->laws, &cf->n_laws, &cf->laws_cap, sizeof *cf->laws);
        for (size_t i = 0; i < CF_BYTES; i++)
            io_size(io, &cf->lead_hit[i]), io_size(io, &cf->lead_miss[i]),
            io_size(io, &cf->lead_var[i]), io_size(io, &cf->mid_seen[i]);
        for (size_t b = 0; b < CF_DELAY_BINS; b++)
            io_size(io, &cf->surv_returned[b]), io_size(io, &cf->surv_displaced[b]),
            io_size(io, &cf->surv_censored[b]);
    } else if (ver >= 1 + 1 + 1) {
        typedef struct {
            size_t counts[1 + 1][CF_DELAY_BINS][CF_OUTCOMES];
            size_t end_counts[1 + 1][CF_END_KINDS];
            size_t exit_counts[1 + 1][CF_EXIT_KINDS];
        } LawV6;
        size_t n = 0;
        io_size(io, &n);
        free(cf->laws);
        cf->n_laws = n, cf->laws_cap = n + 1;
        cf->laws = nought(cf->laws_cap, sizeof *cf->laws);
        for (size_t i = 0; i < n; i++) {
            LawV6 old = {0};
            io_bytes(io, &old, sizeof old);
            memcpy(cf->laws[i].counts, old.counts, sizeof old.counts);
            memcpy(cf->laws[i].end_counts, old.end_counts, sizeof old.end_counts);
            memcpy(cf->laws[i].exit_counts, old.exit_counts, sizeof old.exit_counts);
        }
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
    if (ver >= ((1 << (1 + 1)) + 1)) {
        io_runs_cf(io, &cf->cont_fidx);
        io_run(io, &cf->cont_fronts, &cf->n_cont_fronts, &cf->cont_fronts_cap, sizeof *cf->cont_fronts);
        io_runs_cf(io, &cf->cont_aidx);
        if (ver >= ((1 << (1 + 1)) + 1 + 1 + 1)) {
            io_run(io, &cf->cont_acts, &cf->n_cont_acts, &cf->cont_acts_cap, sizeof *cf->cont_acts);
        } else {
            typedef struct {
                size_t hit, op_other;
                size_t actor_end[CF_END_KINDS];
                size_t op_id[CF_CONT_OPS];
                size_t op_cnt[CF_CONT_OPS];
                size_t op_conj[CF_CONT_OPS];
                size_t op_same[CF_CONT_OPS];
                size_t op_end[CF_CONT_OPS][CF_END_KINDS];
                size_t dest_end[CF_CONT_OPS][CF_END_KINDS];
                size_t dest_exit[CF_CONT_OPS][CF_EXIT_KINDS];
            } ContActV6;
            size_t n = 0;
            io_size(io, &n);
            free(cf->cont_acts);
            cf->n_cont_acts = n, cf->cont_acts_cap = n + 1;
            cf->cont_acts = nought(cf->cont_acts_cap, sizeof *cf->cont_acts);
            for (size_t i = 0; i < n; i++) {
                ContActV6 old = {0};
                io_bytes(io, &old, sizeof old);
                CausalContAction *a = cf->cont_acts + i;
                a->hit = old.hit, a->op_other = old.op_other;
                memcpy(a->actor_end, old.actor_end, sizeof old.actor_end);
                memcpy(a->op_id, old.op_id, sizeof old.op_id);
                memcpy(a->op_cnt, old.op_cnt, sizeof old.op_cnt);
                memcpy(a->op_conj, old.op_conj, sizeof old.op_conj);
                memcpy(a->op_same, old.op_same, sizeof old.op_same);
                memcpy(a->op_end, old.op_end, sizeof old.op_end);
                memcpy(a->dest_end, old.dest_end, sizeof old.dest_end);
                memcpy(a->dest_exit, old.dest_exit, sizeof old.dest_exit);
            }
        }
        io_size(io, &cf->cont_epoch), io_size(io, &cf->cont_gen);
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
        io_size(io, &cf->cont_learn_hit), io_size(io, &cf->cont_learn_ambig), io_size(io, &cf->cont_learn_outside);
        io_size(io, &cf->cont_attempts), io_size(io, &cf->cont_opps), io_size(io, &cf->cont_retries);
        io_size(io, &cf->cont_admitted), io_size(io, &cf->cont_reconditioned), io_size(io, &cf->cont_completed);
        io_size(io, &cf->cont_declined), io_size(io, &cf->cont_no_match), io_size(io, &cf->cont_tied);
        io_size(io, &cf->cont_outside), io_size(io, &cf->cont_uncertain);
        io_size(io, &cf->cont_mode);
        io_bytes(io, &cf->last_trace, sizeof cf->last_trace);
        for (size_t j = 0; j <= CF_GRID_M; j++) io_size(io, &cf->cont_gate.deficit[j]);
        io_size(io, &cf->cont_gate.episodes), io_size(io, &cf->cont_gate.censored);
    } else if (ver == (1 << (1 + 1))) {
        typedef struct {
            size_t obs, outside;
            size_t hit[1 + 1];
            size_t actor_end[1 + 1][CF_END_KINDS];
            size_t op_id[1 + 1][CF_CONT_OPS];
            size_t op_cnt[1 + 1][CF_CONT_OPS];
            size_t op_conj[1 + 1][CF_CONT_OPS];
            size_t op_same[1 + 1][CF_CONT_OPS];
            size_t op_end[1 + 1][CF_CONT_OPS][CF_END_KINDS];
            size_t dest_end[1 + 1][CF_CONT_OPS][CF_END_KINDS];
            size_t dest_exit[1 + 1][CF_CONT_OPS][CF_EXIT_KINDS];
        } LegacyContLawV4;
        Runs old_idx;
        runs_init(&old_idx, NONE);
        io_runs_cf(io, &old_idx);
        runs_free(&old_idx);
        LegacyContLawV4 *old_l = NULL;
        size_t old_n = 0, old_cap = 0;
        io_run(io, &old_l, &old_n, &old_cap, sizeof *old_l);
        free(old_l);
        runs_free(&cf->cont_fidx), runs_init(&cf->cont_fidx, NONE);
        runs_free(&cf->cont_aidx), runs_init(&cf->cont_aidx, NONE);
        free(cf->cont_fronts), cf->cont_fronts = NULL, cf->n_cont_fronts = cf->cont_fronts_cap = 0;
        free(cf->cont_acts), cf->cont_acts = NULL, cf->n_cont_acts = cf->cont_acts_cap = 0;
        cf->cont_epoch = cf->cont_gen = 0;
        io_run(io, &cf->op_bytes, &cf->op_bytes_n, &cf->op_bytes_cap, sizeof *cf->op_bytes);
        size_t n_op_meta = cf->n_ops;
        io_size(io, &n_op_meta);
        free(cf->op_off), free(cf->op_len);
        cf->op_cap = n_op_meta + 1;
        cf->op_off = nought(cf->op_cap, sizeof *cf->op_off);
        cf->op_len = nought(cf->op_cap, sizeof *cf->op_len);
        for (size_t i = 0; i < n_op_meta; i++) io_size(io, &cf->op_off[i]), io_size(io, &cf->op_len[i]);
        io_size(io, &cf->surv_opened);
        for (size_t b = 0; b < CF_DELAY_BINS; b++) io_size(io, &cf->surv_superseded[b]);
        io_size(io, &cf->bytes_seen), io_size(io, &cf->bytes_eligible);
        io_size(io, &cf->words_seen), io_size(io, &cf->words_eligible);
        io_size(io, &cf->cont_attempts), io_size(io, &cf->cont_admitted), io_size(io, &cf->cont_declined);
        io_size(io, &cf->cont_mode);
        for (size_t j = 0; j <= CF_GRID_M; j++) io_size(io, &cf->cont_gate.deficit[j]);
        io_size(io, &cf->cont_gate.episodes), io_size(io, &cf->cont_gate.censored);
        cf->cont_learn_hit = cf->cont_learn_ambig = cf->cont_learn_outside = 0;
        cf->cont_opps = cf->cont_retries = cf->cont_reconditioned = cf->cont_completed = 0;
        cf->cont_no_match = cf->cont_tied = cf->cont_outside = cf->cont_uncertain = 0;
        memset(&cf->last_trace, 0, sizeof cf->last_trace);
    } else if (!io->out) {
        runs_free(&cf->cont_fidx), runs_init(&cf->cont_fidx, NONE);
        runs_free(&cf->cont_aidx), runs_init(&cf->cont_aidx, NONE);
        free(cf->cont_fronts), cf->cont_fronts = NULL, cf->n_cont_fronts = cf->cont_fronts_cap = 0;
        free(cf->cont_acts), cf->cont_acts = NULL, cf->n_cont_acts = cf->cont_acts_cap = 0;
        cf->cont_epoch = cf->cont_gen = 0;
        cf->surv_opened = 0;
        memset(cf->surv_superseded, 0, sizeof cf->surv_superseded);
        cf->bytes_seen = cf->bytes_eligible = cf->words_seen = cf->words_eligible = 0;
        cf->cont_learn_hit = cf->cont_learn_ambig = cf->cont_learn_outside = 0;
        cf->cont_attempts = cf->cont_opps = cf->cont_retries = 0;
        cf->cont_admitted = cf->cont_reconditioned = cf->cont_completed = 0;
        cf->cont_declined = cf->cont_no_match = cf->cont_tied = cf->cont_outside = cf->cont_uncertain = 0;
        cf->cont_mode = 0;
        memset(&cf->last_trace, 0, sizeof cf->last_trace);
        memset(&cf->cont_gate, 0, sizeof cf->cont_gate);
        rebuild_op_bytes(cf);
    }
    size_t np = cf->n_places;
    io_size(io, &np);
    if (!io->out) {
        for (size_t k = 0; k < cf->n_places; k++) place_free(&cf->places[k]);
        free(cf->coset_op_cls);
    free(cf->places);
        cf->places = NULL, cf->n_places = cf->places_cap = 0;
        if (np) (void)place_at(cf, np - 1);
    }
    for (size_t k = 0; k < np; k++) io_place_cf(io, &cf->places[k], ver);
    io_size(io, &cf->here);
    if (!io->out) {
        cf->gate.theta_cache = causal_gate_theta_raw(&cf->gate), cf->gate.theta_valid = true;
        cf->cont_gate.theta_cache = causal_gate_theta_raw(&cf->cont_gate), cf->cont_gate.theta_valid = true;
        cf->snap_apart = false;
    }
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
    size_t b0 = len ? (size_t)w[0] : 0;
    for (size_t i = 0; i < p->n_regs; i++)
        if (p->rlen[i] == len && (!len || (size_t)p->rbytes[p->roff[i]] == b0) && !memcmp(p->rbytes + p->roff[i], w, len)) return i;
    return NONE;
}

static size_t reg_append(CausalPlace *p, const unsigned char *w, size_t len) {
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

static size_t reg_intern(CausalPlace *p, const unsigned char *w, size_t len) {
    size_t found = reg_find(p, w, len);
    return found != NONE ? found : reg_append(p, w, len);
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
        if (cf->snap_apart) bf_set(&cf->law_born, query & CF_BORN_MASK);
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

static bool reg_in_live_open(const CausalPlace *p, size_t reg) {
    if (reg == NONE) return false;
    for (size_t i = 0; i < p->n_open; i++) {
        const CausalFace *f = p->open + i;
        if (!f->live || f->discharged || f->open_clause >= p->clause_tick) continue;
        if (f->role_a == reg || f->role_b == reg) return true;
    }
    return false;
}

/* Repeated-carrier slot generalization (Phase14ScalingProofs.lean: repeated_carrier_gap_unifies):
 * interior dual-role carriers that already occupy an earlier live open face project to CF_SLOT_GAP
 * so relational frames pool regardless of object noun frequency. */
static size_t fill_span_seq_gapped(const CausalPlace *p, size_t lo, size_t hi, size_t max_span,
                                   size_t tag, size_t *out, bool *changed) {
    *changed = false;
    if (hi <= lo || hi > lo + max_span) return 0;
    size_t k = 0;
    out[k++] = tag;
    for (size_t i = lo; i < hi; i++) {
        const CausalTok *tk = p->clause + i;
        if (tk->is_carrier && tk->is_op && !tk->is_glue && reg_in_live_open(p, tk->reg_id)) {
            out[k++] = CF_SLOT_GAP;
            *changed = true;
        } else {
            out[k++] = tk->is_op ? tk->op_id + CF_HUB_OFFSET : CF_SLOT_GAP;
        }
    }
    return k;
}

static size_t frame_find_node(const CausalFaces *cf, const size_t *seq, size_t len) {
    if (!len || !cf->frames.n_nodes) return NONE;
    size_t at = 0;
    for (size_t i = 0; i < len; i++) {
        at = runs_find(&cf->frames, at, seq[i]);
        if (at == NONE) return NONE;
    }
    return at;
}

static void push_face_inline(CausalFaces *cf, CausalPlace *p, bool is_unary, bool from_return, const size_t *fseq,
                             size_t slen, size_t span_len, size_t a, size_t b, size_t open_id, size_t clause_id, size_t open_coset, bool learn) {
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
            p->open[i].open_coset = open_coset;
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
    f->role_a = a, f->role_b = b, f->open_clause = p->clause_tick, f->open_id = open_id, f->clause_id = clause_id, f->open_coset = open_coset;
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
static void alloc_largest_remainder_buf(size_t *out, size_t n, const CausalWide *w, size_t budget, CausalWide tot, CausalScoreBuf *sc) {
    if (!n) return;
    memset(out, 0, n * sizeof *out);
    if (!budget || !tot) return;
    LrEntry s_ord[CF_CONT_SIDES + 1 + 1], s_tmp[CF_CONT_SIDES + 1 + 1];
    LrEntry *ord = NULL, *tmp = NULL;
    bool owned = false;
    if (n <= CF_CONT_SIDES + 1 + 1) ord = s_ord, tmp = s_tmp;
    else if (sc) {
        sc->lr_ord = room_for(sc->lr_ord, &sc->lr_cap, n, sizeof *ord);
        sc->lr_tmp = resized(sc->lr_tmp, sc->lr_cap, sizeof *tmp);
        ord = sc->lr_ord, tmp = sc->lr_tmp;
    } else ord = nought(n, sizeof *ord), tmp = nought(n, sizeof *tmp), owned = true;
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
    if (owned) free(tmp), free(ord);
}

static void alloc_largest_remainder(size_t *out, size_t n, const CausalWide *w, size_t budget, CausalWide tot) {
    alloc_largest_remainder_buf(out, n, w, budget, tot, NULL);
}

static void rest_norm(CausalRest *out, const CausalRest *in, size_t rest_tot, size_t one) {
    memset(out, 0, sizeof *out);
    if (!rest_tot || !in->sym[0]) return;
    size_t c0 = in->cnt[0] <= rest_tot ? in->cnt[0] : rest_tot;
    size_t rem = rest_tot - c0;
    size_t c1 = in->sym[1] ? (in->cnt[1] <= rem ? in->cnt[1] : rem) : 0;
    size_t co = rest_tot - c0 - c1;
    CausalWide v[1 + 1 + 1] = {c0, c1, co};
    size_t b[1 + 1 + 1] = {0};
    alloc_largest_remainder(b, 1 + 1 + 1, v, one, rest_tot);
    if (b[0]) out->sym[0] = in->sym[0], out->cnt[0] = b[0];
    if (in->sym[1] && b[1]) out->sym[1] = in->sym[1], out->cnt[1] = b[1];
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
static size_t score_place_dist_pre(CausalFaces *cf, const CausalPlace *p, const CausalPre *pr, CausalScoreBuf *sc,
                                   size_t *best_reg, size_t *p_rel_target, size_t *p_pre_target, size_t target_reg,
                                   bool *voted_out, size_t *rel_all, size_t *pre_all, size_t *mix_all,
                                   size_t cap, size_t *best_end, size_t *best_exit, CausalRest *best_rest) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t nc = p->n_regs;
    if (voted_out) *voted_out = false;
    if (best_end) memset(best_end, 0, CF_END_KINDS * sizeof *best_end);
    if (best_exit) memset(best_exit, 0, CF_EXIT_KINDS * sizeof *best_exit);
    if (best_rest) memset(best_rest, 0, sizeof *best_rest);
    if (!nc || !p->n_open || !p->n_clause || nc + 1 >= one) {
        if (best_reg) *best_reg = NONE;
        if (p_rel_target) *p_rel_target = one;
        if (p_pre_target) *p_pre_target = one;
        return 0;
    }
    bool use_pre = pr && pr->has_obs && pr->n_faces == p->n_open;
    bool frames_ok = use_pre && cf->frames.n_nodes == pr->snap_frames_n;
    bool laws_ok = use_pre && cf->law_idx.n_nodes == pr->snap_laws_n;
    size_t rpos_loc[CF_MAX_OPEN], nr = 0;
    const size_t *rpos = rpos_loc;
    if (use_pre) { rpos = pr->rpos, nr = pr->nr; }
    else for (size_t j = 0; j < p->n_clause && nr < CF_MAX_OPEN; j++)
        if (p->clause[j].is_carrier) rpos_loc[nr++] = j;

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

    WitnessCell *wit;
    CausalWide *scores, *end_scores = NULL, *exit_scores = NULL;
    if (sc) {
        sc->wit = room_for(sc->wit, &sc->wit_cap, n_oid * nc, sizeof *wit);
        wit = sc->wit, memset(wit, 0, n_oid * nc * sizeof *wit);
        sc->scores = room_for(sc->scores, &sc->scores_cap, nc + 1, sizeof *scores);
        scores = sc->scores;
        if (best_end) {
            sc->end_s = room_for(sc->end_s, &sc->end_cap, (nc + 1) * CF_END_KINDS, sizeof *end_scores);
            end_scores = sc->end_s, memset(end_scores, 0, (nc + 1) * CF_END_KINDS * sizeof *end_scores);
        }
        if (best_exit) {
            sc->exit_s = room_for(sc->exit_s, &sc->exit_cap, (nc + 1) * CF_EXIT_KINDS, sizeof *exit_scores);
            exit_scores = sc->exit_s, memset(exit_scores, 0, (nc + 1) * CF_EXIT_KINDS * sizeof *exit_scores);
        }
    } else {
        wit = nought(n_oid * nc, sizeof *wit);
        scores = nought(nc + 1, sizeof *scores);
        end_scores = best_end ? nought((nc + 1) * CF_END_KINDS, sizeof *end_scores) : NULL;
        exit_scores = best_exit ? nought((nc + 1) * CF_EXIT_KINDS, sizeof *exit_scores) : NULL;
    }
    for (size_t i = 0; i <= nc; i++) scores[i] = 1;
    bool any = false;

    size_t qf_seq[CF_MAX_QUERY + 1 + 1];
    size_t qf_len = fill_span_seq(p, 0, p->n_clause, CF_MAX_QUERY, CF_TAG_EMP_F, qf_seq);

    size_t af_loc[CF_MAX_OPEN], ag_loc[CF_MAX_OPEN];
    const size_t *af_sig = af_loc, *ag_sig = ag_loc;
    if (use_pre && frames_ok) { af_sig = pr->af_sig, ag_sig = pr->ag_sig; }
    else for (size_t r = 0; r < nr; r++) {
        size_t s1[CF_MAX_QUERY + 1 + 1], sg[CF_MAX_QUERY + 1 + 1];
        if (use_pre && pr->af_sig[r] != NONE) af_loc[r] = pr->af_sig[r];
        else {
            size_t last_s = p->clause[p->n_clause - 1].is_op ? p->clause[p->n_clause - 1].op_id + CF_HUB_OFFSET : CF_SLOT_GAP;
            if (use_pre && !frame_may_exist(cf, last_s)) af_loc[r] = NONE;
            else {
                size_t l1 = fill_span_seq(p, rpos[r] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, s1);
                af_loc[r] = frame_lookup(cf, s1, l1, false);
            }
        }
        if (use_pre && (!pr->ag_chg[r] || pr->ag_sig[r] != NONE)) ag_loc[r] = pr->ag_sig[r];
        else {
            size_t last_s = p->clause[p->n_clause - 1].is_op ? p->clause[p->n_clause - 1].op_id + CF_HUB_OFFSET : CF_SLOT_GAP;
            if (use_pre && !frame_may_exist(cf, last_s) && !frame_may_exist(cf, CF_SLOT_GAP)) ag_loc[r] = NONE;
            else {
                bool gch = false;
                size_t lg = fill_span_seq_gapped(p, rpos[r] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, sg, &gch);
                ag_loc[r] = gch ? frame_lookup(cf, sg, lg, false) : NONE;
            }
        }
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
        const CausalPreFace *pf = use_pre ? pr->faces + fi : NULL;
        size_t oi = 0;
        while (oi < n_oid && oids[oi] != f->open_id) oi++;
        if (oi >= n_oid) continue;
        size_t dt = pf ? pf->dt : (p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0);
        size_t dbin = pf ? pf->dbin : delay_bin(dt);
        size_t of_sig = pf && (pf->of_sig != NONE || frames_ok || !frame_may_exist(cf, f->fine_seq[f->seq_len - 1]))
            ? pf->of_sig : frame_lookup(cf, f->fine_seq, f->seq_len, false);
        if (!f->is_unary && nr) {
            size_t oh_sig = NONE, oc_sig = NONE;
            if (f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET) {
                if (pf && (pf->oh_sig != NONE || frames_ok || !frame_may_exist(cf, f->fine_seq[1]))) oh_sig = pf->oh_sig;
                else {
                    size_t oh_seq[1 + 1] = {CF_TAG_OP_HEAD, f->fine_seq[1]};
                    oh_sig = frame_lookup(cf, oh_seq, 1 + 1, false);
                }
            }
            if (f->open_coset != NONE) {
                if (pf && (pf->oc_sig != NONE || frames_ok || !frame_may_exist(cf, f->open_coset))) oc_sig = pf->oc_sig;
                else {
                    size_t oc_seq[1 + 1] = {CF_TAG_COSET_OP, f->open_coset};
                    oc_sig = frame_lookup(cf, oc_seq, 1 + 1, false);
                }
            }
            size_t boff = pf ? pf->bin_off : 0;
            for (size_t a = 0; a < nr; a++) {
                if (rpos[a] + 1 >= p->n_clause) continue;
                size_t anc = p->clause[rpos[a]].reg_id;
                if (anc != f->role_a && anc != f->role_b) continue;
                const size_t *bl = pf ? pr->bin_lids + boff : NULL;
                boff += CF_BL_STRIDE;
                size_t side = anc == f->role_a ? 0 : 1;
                size_t conj = side ? f->role_a : f->role_b;
                size_t cc = 0, cs = 0, ct = 0;
                size_t tier = boost_fine;
                bool l_af = bl && (laws_ok || !law_may_exist(cf, af_sig[a]));
                size_t lid = bl && (bl[CF_BL_OF] != NONE || l_af) ? bl[CF_BL_OF] : law_lookup_id(cf, of_sig, af_sig[a], false);
                const CausalLaw *law = lid == NONE ? NULL : cf->laws + lid;
                bool ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                if (!ok && oh_sig != NONE) {
                    tier = boost_mid;
                    lid = bl && (bl[CF_BL_OH] != NONE || l_af) ? bl[CF_BL_OH] : law_lookup_id(cf, oh_sig, af_sig[a], false);
                    law = lid == NONE ? NULL : cf->laws + lid;
                    ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                }
                if (!ok && oc_sig != NONE) {
                    tier = boost_uf;
                    lid = bl && (bl[CF_BL_OC] != NONE || l_af) ? bl[CF_BL_OC] : law_lookup_id(cf, oc_sig, af_sig[a], false);
                    law = lid == NONE ? NULL : cf->laws + lid;
                    ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                }
                if (!ok) {
                    tier = 1;
                    lid = bl && (bl[CF_BL_ANY] != NONE || l_af) ? bl[CF_BL_ANY] : law_lookup_id(cf, cf->any_bin_sig, af_sig[a], false);
                    law = lid == NONE ? NULL : cf->laws + lid;
                    ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                }
                if (!ok && ag_sig[a] != NONE) {
                    bool l_ag = bl && (laws_ok || !law_may_exist(cf, ag_sig[a]));
                    tier = boost_mid;
                    lid = bl && (bl[CF_BL_GOF] != NONE || l_ag) ? bl[CF_BL_GOF] : law_lookup_id(cf, of_sig, ag_sig[a], false);
                    law = lid == NONE ? NULL : cf->laws + lid;
                    ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                    if (!ok && oh_sig != NONE) {
                        tier = boost_uf;
                        lid = bl && (bl[CF_BL_GOH] != NONE || l_ag) ? bl[CF_BL_GOH] : law_lookup_id(cf, oh_sig, ag_sig[a], false);
                        law = lid == NONE ? NULL : cf->laws + lid;
                        ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                    }
                    if (!ok && oc_sig != NONE) {
                        tier = boost_ub;
                        lid = bl && (bl[CF_BL_GOC] != NONE || l_ag) ? bl[CF_BL_GOC] : law_lookup_id(cf, oc_sig, ag_sig[a], false);
                        law = lid == NONE ? NULL : cf->laws + lid;
                        ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                    }
                    if (!ok) {
                        tier = 1;
                        lid = bl && (bl[CF_BL_GANY] != NONE || l_ag) ? bl[CF_BL_GANY] : law_lookup_id(cf, cf->any_bin_sig, ag_sig[a], false);
                        law = lid == NONE ? NULL : cf->laws + lid;
                        ok = read_law(law, side, dbin, false, &cc, &cs, &ct);
                    }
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
            size_t ctag = pf ? pf->ctag : contact_tag(p, f, rpos, nr);
            bool q_may = !use_pre || (qf_len && frame_may_exist(cf, qf_len > 1 ? qf_seq[qf_len - 1] : ctag));
            size_t qf_sig;
            if (pf && (pf->qf_sig != NONE || frames_ok || !q_may)) qf_sig = pf->qf_sig;
            else qf_seq[0] = ctag, qf_sig = frame_lookup(cf, qf_seq, qf_len, false);
            bool l_q = pf && (laws_ok || !law_may_exist(cf, qf_sig));
            size_t cc = 0, cs = 0, ct = 0;
            size_t tier = boost_uf;
            size_t lid = pf && (pf->lid_q != NONE || l_q) ? pf->lid_q : law_lookup_id(cf, of_sig, qf_sig, false);
            const CausalLaw *law = lid == NONE ? NULL : cf->laws + lid;
            bool ok = read_law(law, 0, dbin, true, &cc, &cs, &ct);
            if (!ok && f->seq_len > (1 << 1 << 1)) {
                tier = boost_ub;
                size_t base_sig = pf && (pf->base_sig != NONE || frames_ok || !frame_may_exist(cf, f->fine_seq[(1 << 1 << 1) - 1]))
                    ? pf->base_sig : frame_lookup(cf, f->fine_seq, 1 << 1 << 1, false);
                lid = pf && (pf->lid_q_b != NONE || l_q) ? pf->lid_q_b : law_lookup_id(cf, base_sig, qf_sig, false);
                law = lid == NONE ? NULL : cf->laws + lid;
                ok = read_law(law, 0, dbin, true, &cc, &cs, &ct);
            }
            if (!ok && ctag != CF_TAG_EMP_F) {
                bool e_may = !use_pre || (qf_len && frame_may_exist(cf, qf_len > 1 ? qf_seq[qf_len - 1] : CF_TAG_EMP_F));
                size_t emp_sig;
                if (pf && (pf->emp_sig != NONE || frames_ok || !e_may)) emp_sig = pf->emp_sig;
                else qf_seq[0] = CF_TAG_EMP_F, emp_sig = frame_lookup(cf, qf_seq, qf_len, false);
                bool l_e = pf && (laws_ok || !law_may_exist(cf, emp_sig));
                tier = boost_ub;
                lid = pf && (pf->lid_e != NONE || l_e) ? pf->lid_e : law_lookup_id(cf, of_sig, emp_sig, false);
                law = lid == NONE ? NULL : cf->laws + lid;
                ok = read_law(law, 0, dbin, true, &cc, &cs, &ct);
                if (!ok && f->seq_len > (1 << 1 << 1)) {
                    tier = 1;
                    size_t base_sig = pf && (pf->base_sig != NONE || frames_ok || !frame_may_exist(cf, f->fine_seq[(1 << 1 << 1) - 1]))
                        ? pf->base_sig : frame_lookup(cf, f->fine_seq, 1 << 1 << 1, false);
                    lid = pf && (pf->lid_e_b != NONE || l_e) ? pf->lid_e_b : law_lookup_id(cf, base_sig, emp_sig, false);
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

    size_t slots = nc + 1, budget = one - slots;
    size_t t_idx = target_reg < nc ? target_reg : nc;
    CausalWide tot = 0, best_s = 0;
    size_t best_i = 0, ties = 0;
    for (size_t i = 0; i <= nc; i++) tot += scores[i];
    bool need_all = rel_all || pre_all || mix_all || best_reg;
    size_t uq = budget / slots, ur = budget % slots;
    size_t r_target = 1 + uq + (t_idx < ur ? 1 : 0), q_target = r_target, m_best = 0;
    if (need_all) {
        for (size_t i = 0; i < nc; i++) {
            if (scores[i] > best_s) best_s = scores[i], best_i = i, ties = 1;
            else if (scores[i] == best_s) ties++;
        }
        size_t theta = causal_gate_theta(&cf->gate);
        size_t *rel_v, *pre_v, *mix_v;
        CausalWide *mnum;
        if (sc) {
            sc->rel_v = room_for(sc->rel_v, &sc->slots_cap, slots, sizeof *rel_v);
            sc->pre_v = resized(sc->pre_v, sc->slots_cap, sizeof *pre_v);
            sc->mix_v = resized(sc->mix_v, sc->slots_cap, sizeof *mix_v);
            sc->mnum = room_for(sc->mnum, &sc->mnum_cap, slots, sizeof *mnum);
            rel_v = sc->rel_v, pre_v = sc->pre_v, mix_v = sc->mix_v, mnum = sc->mnum;
        } else {
            rel_v = nought(slots, sizeof *rel_v);
            pre_v = nought(slots, sizeof *pre_v);
            mix_v = nought(slots, sizeof *mix_v);
            mnum = nought(slots, sizeof *mnum);
        }
        for (size_t i = 0; i < slots; i++) rel_v[i] = 1 + uq + (i < ur ? 1 : 0);
        if (any) {
            alloc_largest_remainder_buf(pre_v, slots, scores, budget, tot, sc);
            for (size_t i = 0; i < slots; i++) pre_v[i]++;
        } else memcpy(pre_v, rel_v, slots * sizeof *pre_v);
        for (size_t i = 0; i < slots; i++)
            mnum[i] = (CausalWide)(one - theta) * rel_v[i] + (CausalWide)theta * pre_v[i];
        alloc_largest_remainder_buf(mix_v, slots, mnum, one, (CausalWide)one * one, sc);
        for (size_t i = 0; i < slots; i++) {
            if (rel_all && i < cap) rel_all[i] = rel_v[i];
            if (pre_all && i < cap) pre_all[i] = pre_v[i];
            if (mix_all && i < cap) mix_all[i] = mix_v[i];
        }
        r_target = rel_v[t_idx], q_target = pre_v[t_idx], m_best = mix_v[best_i];
        if (!sc) free(mnum), free(mix_v), free(pre_v), free(rel_v);
    } else if (any) {
        CausalWide tnum = scores[t_idx] * budget;
        q_target = 1 + (size_t)(tnum / tot);
        CausalWide trem = tnum % tot;
        size_t left = budget, beat = 0;
        for (size_t i = 0; i < slots; i++) {
            CausalWide inum = scores[i] * budget;
            left -= (size_t)(inum / tot);
            CausalWide irem = inum % tot;
            if (irem > trem || (irem == trem && i < t_idx)) beat++;
        }
        if (beat < left) q_target++;
    }

    if (any && ties == 1 && best_end && end_scores) {
        CausalWide esum = 0;
        for (size_t k = 0; k < CF_END_KINDS; k++) esum += end_scores[best_i * CF_END_KINDS + k];
        if (esum) alloc_largest_remainder_buf(best_end, CF_END_KINDS, end_scores + best_i * CF_END_KINDS, one, esum, sc);
    }
    if (any && ties == 1 && best_rest) {
        CausalWide rvote[CF_BYTES] = {0}, rother = 0, rtot = 0;
        for (size_t oi = 0; oi < n_oid; oi++) {
            const WitnessCell *wc = wit + oi * nc + best_i;
            if (!wc->w || !wc->law) continue;
            size_t rt = wc->law->end_counts[wc->side][CF_END_REST];
            if (rt < CF_MIN_OBS) continue;
            const CausalRest *cr = &wc->law->end_rest[wc->side];
            if (!cr->sym[0]) continue;
            size_t c0 = cr->cnt[0] <= rt ? cr->cnt[0] : rt;
            size_t c1 = cr->sym[1] ? (cr->cnt[1] <= rt - c0 ? cr->cnt[1] : rt - c0) : 0;
            size_t co = rt - c0 - c1;
            if (c0 && cr->sym[0] <= CF_BYTES) rvote[cr->sym[0] - 1] += wc->w * c0 / rt;
            if (c1 && cr->sym[1] <= CF_BYTES) rvote[cr->sym[1] - 1] += wc->w * c1 / rt;
            if (co) rother += wc->w * co / rt;
            rtot += wc->w * (c0 + c1 + co) / rt;
        }
        if (rtot) {
            size_t s0 = NONE, s1 = NONE;
            CausalWide w0 = 0, w1 = 0, sum_all = rother;
            for (size_t x = 0; x < CF_BYTES; x++) {
                if (!rvote[x]) continue;
                sum_all += rvote[x];
                if (rvote[x] > w0) w1 = w0, s1 = s0, w0 = rvote[x], s0 = x;
                else if (rvote[x] > w1) w1 = rvote[x], s1 = x;
            }
            if (s0 != NONE && sum_all) {
                CausalWide rem = sum_all - w0 - (s1 != NONE ? w1 : 0);
                CausalWide v[1 + 1 + 1] = {w0, s1 != NONE ? w1 : 0, rem};
                size_t b[1 + 1 + 1] = {0};
                alloc_largest_remainder_buf(b, 1 + 1 + 1, v, one, sum_all, sc);
                if (b[0]) best_rest->sym[0] = s0 + 1, best_rest->cnt[0] = b[0];
                if (s1 != NONE && b[1]) best_rest->sym[1] = s1 + 1, best_rest->cnt[1] = b[1];
            }
        }
    }
    if (any && ties == 1 && best_exit && exit_scores) {
        CausalWide xsum = 0;
        for (size_t k = 0; k < CF_EXIT_KINDS; k++) xsum += exit_scores[best_i * CF_EXIT_KINDS + k];
        if (xsum) alloc_largest_remainder_buf(best_exit, CF_EXIT_KINDS, exit_scores + best_i * CF_EXIT_KINDS, one, xsum, sc);
    }
    if (!sc) free(wit), free(exit_scores), free(end_scores), free(scores);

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

static size_t score_place_dist(CausalFaces *cf, const CausalPlace *p, size_t *best_reg,
                               size_t *p_rel_target, size_t *p_pre_target, size_t target_reg,
                               bool *voted_out, size_t *rel_all, size_t *pre_all, size_t *mix_all,
                               size_t cap, size_t *best_end, size_t *best_exit, CausalRest *best_rest) {
    return score_place_dist_pre(cf, p, NULL, NULL, best_reg, p_rel_target, p_pre_target, target_reg,
                                voted_out, rel_all, pre_all, mix_all, cap, best_end, best_exit, best_rest);
}

static size_t score_place(CausalFaces *cf, const CausalPlace *p, size_t *best_reg,
                          size_t *p_rel_target, size_t *p_pre_target, size_t target_reg, bool *voted_out) {
    return score_place_dist(cf, p, best_reg, p_rel_target, p_pre_target, target_reg, voted_out, NULL, NULL, NULL, 0, NULL, NULL, NULL);
}

static void arm_exit_pend(CausalPlace *p, size_t law_id, size_t side) {
    if (law_id == NONE || p->n_exit_pend >= CF_MAX_OPEN) return;
    for (size_t i = 0; i < p->n_exit_pend; i++)
        if (p->exit_law[i] == law_id && p->exit_side[i] == side) return;
    p->exit_law[p->n_exit_pend] = law_id;
    p->exit_side[p->n_exit_pend] = side;
    p->n_exit_pend++;
}

static void record_obs_id(CausalFaces *cf, CausalPlace *p, size_t lid, size_t side, size_t dbin, size_t out, size_t end_kind, size_t end_sym) {
    if (lid == NONE) return;
    if (cf->snap_apart && lid < cf->law_stamp_cap) cf->law_stamp[lid] = cf->moment_gen;
    CausalLaw *law = cf->laws + lid;
    law->counts[side][dbin][out]++;
    if (out != CF_OUT_OTHER && end_kind < CF_END_KINDS) {
        law->end_counts[side][end_kind]++;
        if (end_kind == CF_END_REST) {
            rest_record(&law->end_rest[side], end_sym);
            if (p) arm_exit_pend(p, lid, side);
        }
    }
}

static void record_obs_sig(CausalFaces *cf, CausalPlace *p, size_t osig, const size_t *qseq, size_t qlen,
                           size_t side, size_t dbin, size_t out, size_t end_kind, size_t end_sym, bool born) {
    if (osig == NONE || !qlen) return;
    size_t qsig = frame_lookup(cf, qseq, qlen, born);
    if (qsig == NONE) return;
    record_obs_id(cf, p, law_lookup_id(cf, osig, qsig, born), side, dbin, out, end_kind, end_sym);
}

static void record_obs_pre(CausalFaces *cf, CausalPlace *p, size_t pre_lid, bool known_miss, size_t osig,
                           const size_t *oseq, size_t olen, size_t qsig, const size_t *qseq, size_t qlen,
                           size_t side, size_t dbin, size_t out, size_t end_kind, size_t end_sym, bool born) {
    if (pre_lid != NONE) { record_obs_id(cf, p, pre_lid, side, dbin, out, end_kind, end_sym); return; }
    if ((known_miss && !born) || (qsig == NONE && !qlen)) return;
    if (osig == NONE) {
        if (!olen || !born) return;
        osig = frame_lookup(cf, oseq, olen, true);
    }
    if (qsig != NONE) {
        record_obs_id(cf, p, law_lookup_id(cf, osig, qsig, born), side, dbin, out, end_kind, end_sym);
        return;
    }
    record_obs_sig(cf, p, osig, qseq, qlen, side, dbin, out, end_kind, end_sym, born);
}

static void record_obs(CausalFaces *cf, CausalPlace *p, const size_t *oseq, size_t olen, const size_t *qseq, size_t qlen,
                       size_t side, size_t dbin, size_t out, size_t end_kind, size_t end_sym, bool born) {
    if (!olen || !qlen) return;
    size_t osig = frame_lookup(cf, oseq, olen, born);
    if (osig == NONE) return;
    record_obs_sig(cf, p, osig, qseq, qlen, side, dbin, out, end_kind, end_sym, born);
}

/* Read-only pre-resolution of frame and law IDs for one place's observe_arrival/score_place on crew_run. */
static void pre_observe_arrival(const CausalFaces *cf, const CausalPlace *p, CausalPre *pr) {
    CausalFaces *mcf = (CausalFaces *)cf;
    size_t nr = 0;
    for (size_t j = 0; j < p->n_clause && nr < CF_MAX_OPEN; j++)
        if (p->clause[j].is_carrier) nr++;
    if (nr > pr->r_cap) {
        size_t cap = room_past(nr);
        pr->rpos = resized(pr->rpos, cap, sizeof *pr->rpos);
        pr->af_sig = resized(pr->af_sig, cap, sizeof *pr->af_sig);
        pr->ag_sig = resized(pr->ag_sig, cap, sizeof *pr->ag_sig);
        pr->ag_chg = resized(pr->ag_chg, cap, sizeof *pr->ag_chg);
        pr->r_cap = cap;
    }
    pr->nr = 0;
    for (size_t j = 0; j < p->n_clause && pr->nr < CF_MAX_OPEN; j++)
        if (p->clause[j].is_carrier) pr->rpos[pr->nr++] = j;
    size_t qf_seq[CF_MAX_QUERY + 1 + 1];
    size_t qf_len = fill_span_seq(p, 0, p->n_clause, CF_MAX_QUERY, CF_TAG_EMP_F, qf_seq);
    size_t emp_sig = frame_lookup(mcf, qf_seq, qf_len, false);
    for (size_t r = 0; r < pr->nr; r++) {
        size_t s1[CF_MAX_QUERY + 1 + 1], sg[CF_MAX_QUERY + 1 + 1];
        size_t l1 = fill_span_seq(p, pr->rpos[r] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, s1);
        pr->af_sig[r] = frame_lookup(mcf, s1, l1, false);
        bool gch = false;
        size_t lg = fill_span_seq_gapped(p, pr->rpos[r] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, sg, &gch);
        pr->ag_chg[r] = gch;
        pr->ag_sig[r] = gch ? frame_lookup(mcf, sg, lg, false) : NONE;
    }
    pr->faces = room_for(pr->faces, &pr->faces_cap, p->n_open + 1, sizeof *pr->faces);
    pr->n_faces = p->n_open, pr->n_bin_lids = 0;
    for (size_t fi = 0; fi < p->n_open; fi++) {
        const CausalFace *f = p->open + fi;
        CausalPreFace *pf = pr->faces + fi;
        if (!f->live || f->discharged) { pf->valid = false; continue; }
        pf->valid = true, pf->is_unary = f->is_unary, pf->bin_off = pr->n_bin_lids;
        pf->dt = p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0;
        pf->dbin = delay_bin(pf->dt);
        pf->of_sig = frame_lookup(mcf, f->fine_seq, f->seq_len, false);
        pf->oh_sig = pf->oc_sig = pf->base_sig = pf->qf_sig = pf->emp_sig = NONE;
        pf->lid_q = pf->lid_q_b = pf->lid_e = pf->lid_e_b = NONE;
        if (!f->is_unary && pr->nr) {
            if (f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET) {
                size_t oh_seq[1 + 1] = {CF_TAG_OP_HEAD, f->fine_seq[1]};
                pf->oh_sig = frame_lookup(mcf, oh_seq, 1 + 1, false);
            }
            if (f->open_coset != NONE) {
                size_t oc_seq[1 + 1] = {CF_TAG_COSET_OP, f->open_coset};
                pf->oc_sig = frame_lookup(mcf, oc_seq, 1 + 1, false);
            }
            for (size_t a = 0; a < pr->nr; a++) {
                if (pr->rpos[a] + 1 >= p->n_clause) continue;
                size_t anc = p->clause[pr->rpos[a]].reg_id;
                if (anc != f->role_a && anc != f->role_b) continue;
                size_t off = pr->n_bin_lids;
                pr->bin_lids = room_for(pr->bin_lids, &pr->bin_lids_cap, off + CF_BL_STRIDE, sizeof *pr->bin_lids);
                size_t *bl = pr->bin_lids + off;
                pr->n_bin_lids = off + CF_BL_STRIDE;
                bl[CF_BL_OF] = law_lookup_id(mcf, pf->of_sig, pr->af_sig[a], false);
                bl[CF_BL_OH] = law_lookup_id(mcf, pf->oh_sig, pr->af_sig[a], false);
                bl[CF_BL_OC] = law_lookup_id(mcf, pf->oc_sig, pr->af_sig[a], false);
                bl[CF_BL_ANY] = law_lookup_id(mcf, cf->any_bin_sig, pr->af_sig[a], false);
                bl[CF_BL_GOF] = pr->ag_chg[a] ? law_lookup_id(mcf, pf->of_sig, pr->ag_sig[a], false) : NONE;
                bl[CF_BL_GOH] = pr->ag_chg[a] ? law_lookup_id(mcf, pf->oh_sig, pr->ag_sig[a], false) : NONE;
                bl[CF_BL_GOC] = pr->ag_chg[a] ? law_lookup_id(mcf, pf->oc_sig, pr->ag_sig[a], false) : NONE;
                bl[CF_BL_GANY] = pr->ag_chg[a] ? law_lookup_id(mcf, cf->any_bin_sig, pr->ag_sig[a], false) : NONE;
            }
        } else if (f->is_unary) {
            pf->ctag = contact_tag(p, f, pr->rpos, pr->nr);
            pf->emp_sig = emp_sig;
            qf_seq[0] = pf->ctag;
            pf->qf_sig = pf->ctag == CF_TAG_EMP_F ? emp_sig : frame_lookup(mcf, qf_seq, qf_len, false);
            if (f->seq_len > (1 << 1 << 1)) pf->base_sig = frame_lookup(mcf, f->fine_seq, 1 << 1 << 1, false);
            pf->lid_q = law_lookup_id(mcf, pf->of_sig, pf->qf_sig, false);
            pf->lid_q_b = law_lookup_id(mcf, pf->base_sig, pf->qf_sig, false);
            pf->lid_e = pf->ctag == CF_TAG_EMP_F ? pf->lid_q : law_lookup_id(mcf, pf->of_sig, emp_sig, false);
            pf->lid_e_b = pf->ctag == CF_TAG_EMP_F ? pf->lid_q_b : law_lookup_id(mcf, pf->base_sig, emp_sig, false);
        }
    }
    pr->snap_frames_n = cf->frames.n_nodes, pr->snap_laws_n = cf->law_idx.n_nodes, pr->has_obs = true;
}

static bool score_pre_clean(const CausalFaces *cf, const CausalPlace *p, const CausalPre *pr, size_t pre_reg) {
    if (!pr || !pr->has_score || !pr->has_obs || pr->n_faces != p->n_open ||
        cf->bnd_gen != pr->pre_bnd_gen || pr->score_pre_reg != pre_reg)
        return false;
    bool frames_chg = cf->frames.n_nodes != pr->snap_frames_n;
    bool laws_chg = cf->law_idx.n_nodes != pr->snap_laws_n;
    size_t last_s = 0;
    bool q_in_range = false;
    if (frames_chg) {
        last_s = p->n_clause ? (p->clause[p->n_clause - 1].is_op ? p->clause[p->n_clause - 1].op_id + CF_HUB_OFFSET : CF_SLOT_GAP) : 0;
        q_in_range = p->n_clause && p->n_clause <= CF_MAX_QUERY;
        for (size_t r = 0; r < pr->nr; r++) {
            if (pr->af_sig[r] == NONE && frame_may_exist(cf, last_s)) return false;
            if (pr->ag_chg[r] && pr->ag_sig[r] == NONE && (frame_may_exist(cf, last_s) || frame_may_exist(cf, CF_SLOT_GAP)))
                return false;
        }
    }
    size_t gen = cf->moment_gen, scap = cf->law_stamp_cap;
    const size_t *st = cf->law_stamp;
    for (size_t fi = 0; fi < p->n_open; fi++) {
        const CausalFace *f = p->open + fi;
        if (!f->live || f->discharged) continue;
        const CausalPreFace *pf = pr->faces + fi;
        if (!pf->valid) return false;
        if (frames_chg && pf->of_sig == NONE && frame_may_exist(cf, f->fine_seq[f->seq_len - 1])) return false;
        if (!f->is_unary && pr->nr) {
            bool has_oh = f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET;
            if (frames_chg && has_oh && pf->oh_sig == NONE && frame_may_exist(cf, f->fine_seq[1])) return false;
            if (frames_chg && f->open_coset != NONE && pf->oc_sig == NONE && frame_may_exist(cf, f->open_coset)) return false;
            size_t boff = pf->bin_off;
            for (size_t a = 0; a < pr->nr; a++) {
                if (pr->rpos[a] + 1 >= p->n_clause) continue;
                size_t anc = p->clause[pr->rpos[a]].reg_id;
                if (anc != f->role_a && anc != f->role_b) continue;
                const size_t *bl = pr->bin_lids + boff;
                boff += CF_BL_STRIDE;
                bool l_af = laws_chg && law_may_exist(cf, pr->af_sig[a]);
                bool l_ag = laws_chg && pr->ag_chg[a] && law_may_exist(cf, pr->ag_sig[a]);
                for (size_t k = 0; k < CF_BL_STRIDE; k++) {
                    size_t lid = bl[k];
                    if (lid != NONE) { if (lid < scap && st[lid] == gen) return false; }
                    else if (k < CF_BL_GOF ? l_af : l_ag) return false;
                }
            }
        } else if (f->is_unary && f->role_a < p->n_regs) {
            if (frames_chg && q_in_range) {
                size_t q_last = p->n_clause > 1 ? last_s : pf->ctag;
                if (pf->qf_sig == NONE && frame_may_exist(cf, q_last)) return false;
                if (f->seq_len > (1 << 1 << 1) && pf->base_sig == NONE && frame_may_exist(cf, f->fine_seq[(1 << 1 << 1) - 1]))
                    return false;
                if (pf->ctag != CF_TAG_EMP_F && pf->emp_sig == NONE &&
                    frame_may_exist(cf, p->n_clause > 1 ? last_s : CF_TAG_EMP_F))
                    return false;
            }
            bool l_q = laws_chg && law_may_exist(cf, pf->qf_sig);
            bool l_e = laws_chg && pf->ctag != CF_TAG_EMP_F && law_may_exist(cf, pf->emp_sig);
            if (pf->lid_q != NONE) { if (pf->lid_q < scap && st[pf->lid_q] == gen) return false; }
            else if (l_q) return false;
            if (f->seq_len > (1 << 1 << 1)) {
                if (pf->lid_q_b != NONE) { if (pf->lid_q_b < scap && st[pf->lid_q_b] == gen) return false; }
                else if (l_q) return false;
            }
            if (pf->ctag != CF_TAG_EMP_F) {
                if (pf->lid_e != NONE) { if (pf->lid_e < scap && st[pf->lid_e] == gen) return false; }
                else if (l_e) return false;
                if (f->seq_len > (1 << 1 << 1)) {
                    if (pf->lid_e_b != NONE) { if (pf->lid_e_b < scap && st[pf->lid_e_b] == gen) return false; }
                    else if (l_e) return false;
                }
            }
        }
    }
    return true;
}

/* Prospective pre-observation update: price pre_reg (or escape when NONE) against
 * existing local history and record law outcomes and closing boundary class BEFORE interning any novel word. */
static void observe_arrival_pre(CausalFaces *cf, CausalPlace *p, size_t pre_reg, size_t end_kind, size_t end_sym, const CausalPre *pr) {
    size_t p_rel = 0, p_pre = 0;
    bool voted = false;
    if (score_pre_clean(cf, p, pr, pre_reg)) p_rel = pr->pre_p_rel, p_pre = pr->pre_p_pre, voted = pr->pre_voted;
    else (void)score_place_dist_pre(cf, p, pr, &cf->scbuf, NULL, &p_rel, &p_pre, pre_reg, &voted, NULL, NULL, NULL, 0, NULL, NULL, NULL);
    if (voted) causal_gate_observe_tab(&cf->gate, p_rel, p_pre, (size_t)1 << HOLD_FRACTION, false, cf_exp2_tab(cf));

    bool use_pre = pr && pr->has_obs && pr->n_faces == p->n_open;
    size_t rpos_loc[CF_MAX_OPEN], nr = 0;
    const size_t *rpos = rpos_loc;
    if (use_pre) { rpos = pr->rpos, nr = pr->nr; }
    else for (size_t j = 0; j < p->n_clause && nr < CF_MAX_OPEN; j++)
        if (p->clause[j].is_carrier) rpos_loc[nr++] = j;

    size_t qf_seq[CF_MAX_QUERY + 1 + 1];
    size_t qf_len = fill_span_seq(p, 0, p->n_clause, CF_MAX_QUERY, CF_TAG_EMP_F, qf_seq);

    for (size_t fi = 0; fi < p->n_open; fi++) {
        const CausalFace *f = p->open + fi;
        if (!f->live || f->discharged) continue;
        const CausalPreFace *pf = use_pre ? pr->faces + fi : NULL;
        bool frames_ok = use_pre && cf->frames.n_nodes == pr->snap_frames_n;
        bool laws_ok = use_pre && cf->law_idx.n_nodes == pr->snap_laws_n;
        size_t dt = pf ? pf->dt : (p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0);
        size_t dbin = pf ? pf->dbin : delay_bin(dt);
        size_t of_sig = pf && (pf->of_sig != NONE || frames_ok) ? pf->of_sig : frame_lookup(cf, f->fine_seq, f->seq_len, false);
        if (!f->is_unary && nr) {
            bool has_oh = f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET;
            size_t oh_seq[1 + 1] = {CF_TAG_OP_HEAD, has_oh ? f->fine_seq[1] : 0};
            size_t oh_sig = !has_oh ? NONE : (pf && (pf->oh_sig != NONE || frames_ok) ? pf->oh_sig : frame_lookup(cf, oh_seq, 1 + 1, false));
            bool has_oc = f->open_coset != NONE;
            size_t oc_seq[1 + 1] = {CF_TAG_COSET_OP, has_oc ? f->open_coset : 0};
            size_t oc_sig = !has_oc ? NONE : (pf && (pf->oc_sig != NONE || frames_ok) ? pf->oc_sig : frame_lookup(cf, oc_seq, 1 + 1, false));
            size_t boff = pf ? pf->bin_off : 0;
            for (size_t a = 0; a < nr; a++) {
                if (rpos[a] + 1 >= p->n_clause) continue;
                size_t anc = p->clause[rpos[a]].reg_id;
                if (anc != f->role_a && anc != f->role_b) continue;
                const size_t *bl = pf ? pr->bin_lids + boff : NULL;
                boff += CF_BL_STRIDE;
                frames_ok = use_pre && cf->frames.n_nodes == pr->snap_frames_n;
                laws_ok = use_pre && cf->law_idx.n_nodes == pr->snap_laws_n;
                of_sig = pf && (pf->of_sig != NONE || frames_ok) ? pf->of_sig : frame_lookup(cf, f->fine_seq, f->seq_len, false);
                oh_sig = !has_oh ? NONE : (pf && (pf->oh_sig != NONE || frames_ok) ? pf->oh_sig : frame_lookup(cf, oh_seq, 1 + 1, false));
                oc_sig = !has_oc ? NONE : (pf && (pf->oc_sig != NONE || frames_ok) ? pf->oc_sig : frame_lookup(cf, oc_seq, 1 + 1, false));
                size_t side = anc == f->role_a ? 0 : 1;
                size_t conj = side ? f->role_a : f->role_b;
                size_t out = pre_reg == conj ? CF_OUT_CONJ : (pre_reg == anc ? CF_OUT_SAME : CF_OUT_OTHER);
                bool born = out != CF_OUT_OTHER;
                size_t af_seq[CF_MAX_QUERY + 1 + 1], af_len = 0, af_s = NONE;
                size_t last_s = p->clause[p->n_clause - 1].is_op ? p->clause[p->n_clause - 1].op_id + CF_HUB_OFFSET : CF_SLOT_GAP;
                bool af_may = !use_pre || frame_may_exist(cf, last_s);
                if (use_pre && (pr->af_sig[a] != NONE || !af_may)) af_s = pr->af_sig[a];
                if (!use_pre || born || (af_s == NONE && af_may))
                    af_len = fill_span_seq(p, rpos[a] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, af_seq);
                if (af_s == NONE && af_len && af_may) af_s = frame_lookup(cf, af_seq, af_len, false);
                bool l_af = bl && (laws_ok || !law_may_exist(cf, af_s));
                bool shadow_born = false;
                if (!born && af_s != NONE) {
                    size_t la = bl && (bl[CF_BL_ANY] != NONE || l_af) ? bl[CF_BL_ANY] : law_lookup_id(cf, cf->any_bin_sig, af_s, false);
                    if (la != NONE) shadow_born = true;
                    else if (oh_sig != NONE)
                        shadow_born = (bl && (bl[CF_BL_OH] != NONE || l_af) ? bl[CF_BL_OH] : law_lookup_id(cf, oh_sig, af_s, false)) != NONE;
                    else if (oc_sig != NONE)
                        shadow_born = (bl && (bl[CF_BL_OC] != NONE || l_af) ? bl[CF_BL_OC] : law_lookup_id(cf, oc_sig, af_s, false)) != NONE;
                }
                bool b_or_s = born || shadow_born;
                if (use_pre) {
                    record_obs_pre(cf, p, bl[CF_BL_OF], l_af, of_sig, f->fine_seq, f->seq_len, af_s, af_seq, af_len, side, dbin, out, end_kind, end_sym, b_or_s);
                    if (has_oh)
                        record_obs_pre(cf, p, bl[CF_BL_OH], l_af, oh_sig, oh_seq, 1 + 1, af_s, af_seq, af_len, side, dbin, out, end_kind, end_sym, b_or_s);
                    if (has_oc)
                        record_obs_pre(cf, p, bl[CF_BL_OC], l_af, oc_sig, oc_seq, 1 + 1, af_s, af_seq, af_len, side, dbin, out, end_kind, end_sym, b_or_s);
                    if (f->span_len <= CF_MAX_OPENER)
                        record_obs_pre(cf, p, bl[CF_BL_ANY], l_af, cf->any_bin_sig, NULL, 0, af_s, af_seq, af_len, side, dbin, out, end_kind, end_sym, born);
                } else {
                    record_obs(cf, p, f->fine_seq, f->seq_len, af_seq, af_len, side, dbin, out, end_kind, end_sym, b_or_s);
                    if (has_oh) record_obs(cf, p, oh_seq, 1 + 1, af_seq, af_len, side, dbin, out, end_kind, end_sym, b_or_s);
                    if (has_oc) record_obs(cf, p, oc_seq, 1 + 1, af_seq, af_len, side, dbin, out, end_kind, end_sym, b_or_s);
                    if (f->span_len <= CF_MAX_OPENER) record_obs_sig(cf, p, cf->any_bin_sig, af_seq, af_len, side, dbin, out, end_kind, end_sym, born);
                }
                bool ag_chg = use_pre ? pr->ag_chg[a] : false;
                size_t ag_seq[CF_MAX_QUERY + 1 + 1], ag_len = 0, ag_s = NONE;
                if (!use_pre) ag_len = fill_span_seq_gapped(p, rpos[a] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, ag_seq, &ag_chg);
                if (ag_chg) {
                    bool ag_may = !use_pre || frame_may_exist(cf, last_s) || frame_may_exist(cf, CF_SLOT_GAP);
                    if (use_pre && (pr->ag_sig[a] != NONE || !ag_may)) ag_s = pr->ag_sig[a];
                    if (!use_pre || born || (ag_s == NONE && ag_may)) {
                        bool dummy = false;
                        ag_len = fill_span_seq_gapped(p, rpos[a] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, ag_seq, &dummy);
                    }
                    if (ag_s == NONE && ag_len && ag_may) ag_s = frame_lookup(cf, ag_seq, ag_len, false);
                    bool l_ag = bl && (laws_ok || !law_may_exist(cf, ag_s));
                    of_sig = pf && (pf->of_sig != NONE || !frame_may_exist(cf, f->fine_seq[f->seq_len - 1])) ? pf->of_sig : frame_lookup(cf, f->fine_seq, f->seq_len, false);
                    oh_sig = !has_oh ? NONE : (pf && (pf->oh_sig != NONE || !frame_may_exist(cf, f->fine_seq[1])) ? pf->oh_sig : frame_lookup(cf, oh_seq, 1 + 1, false));
                    oc_sig = !has_oc ? NONE : (pf && (pf->oc_sig != NONE || !frame_may_exist(cf, f->open_coset)) ? pf->oc_sig : frame_lookup(cf, oc_seq, 1 + 1, false));
                    bool g_shadow = false;
                    if (!born && ag_s != NONE) {
                        size_t lg = bl && (bl[CF_BL_GANY] != NONE || l_ag) ? bl[CF_BL_GANY] : law_lookup_id(cf, cf->any_bin_sig, ag_s, false);
                        if (lg != NONE) g_shadow = true;
                        else if (oh_sig != NONE)
                            g_shadow = (bl && (bl[CF_BL_GOH] != NONE || l_ag) ? bl[CF_BL_GOH] : law_lookup_id(cf, oh_sig, ag_s, false)) != NONE;
                        else if (oc_sig != NONE)
                            g_shadow = (bl && (bl[CF_BL_GOC] != NONE || l_ag) ? bl[CF_BL_GOC] : law_lookup_id(cf, oc_sig, ag_s, false)) != NONE;
                    }
                    bool gb_or_s = born || g_shadow;
                    if (use_pre) {
                        record_obs_pre(cf, p, bl[CF_BL_GOF], l_ag, of_sig, f->fine_seq, f->seq_len, ag_s, ag_seq, ag_len, side, dbin, out, end_kind, end_sym, gb_or_s);
                        if (has_oh)
                            record_obs_pre(cf, p, bl[CF_BL_GOH], l_ag, oh_sig, oh_seq, 1 + 1, ag_s, ag_seq, ag_len, side, dbin, out, end_kind, end_sym, gb_or_s);
                        if (has_oc)
                            record_obs_pre(cf, p, bl[CF_BL_GOC], l_ag, oc_sig, oc_seq, 1 + 1, ag_s, ag_seq, ag_len, side, dbin, out, end_kind, end_sym, gb_or_s);
                        if (f->span_len <= CF_MAX_OPENER)
                            record_obs_pre(cf, p, bl[CF_BL_GANY], l_ag, cf->any_bin_sig, NULL, 0, ag_s, ag_seq, ag_len, side, dbin, out, end_kind, end_sym, born);
                    } else if (ag_len) {
                        record_obs(cf, p, f->fine_seq, f->seq_len, ag_seq, ag_len, side, dbin, out, end_kind, end_sym, gb_or_s);
                        if (has_oh) record_obs(cf, p, oh_seq, 1 + 1, ag_seq, ag_len, side, dbin, out, end_kind, end_sym, gb_or_s);
                        if (has_oc) record_obs(cf, p, oc_seq, 1 + 1, ag_seq, ag_len, side, dbin, out, end_kind, end_sym, gb_or_s);
                        if (f->span_len <= CF_MAX_OPENER) record_obs_sig(cf, p, cf->any_bin_sig, ag_seq, ag_len, side, dbin, out, end_kind, end_sym, born);
                    }
                }
            }
        } else if (f->is_unary) {
            size_t ctag = pf ? pf->ctag : contact_tag(p, f, rpos, nr);
            qf_seq[0] = ctag;
            size_t out = pre_reg == f->role_a ? CF_OUT_CONJ : CF_OUT_OTHER;
            bool born = out == CF_OUT_CONJ;
            bool q_may = !use_pre || (qf_len && frame_may_exist(cf, qf_len > 1 ? qf_seq[qf_len - 1] : ctag));
            size_t qf_s = pf && (pf->qf_sig != NONE || !q_may) ? pf->qf_sig : frame_lookup(cf, qf_seq, qf_len, false);
            bool l_q = pf && (laws_ok || !law_may_exist(cf, qf_s));
            size_t base_s = f->seq_len <= (1 << 1 << 1) ? NONE :
                (pf && (pf->base_sig != NONE || !frame_may_exist(cf, f->fine_seq[(1 << 1 << 1) - 1])) ? pf->base_sig : frame_lookup(cf, f->fine_seq, 1 << 1 << 1, false));
            if (pf) {
                record_obs_pre(cf, p, pf->lid_q, l_q, of_sig, f->fine_seq, f->seq_len, qf_s, qf_seq, qf_len, 0, dbin, out, end_kind, end_sym, born);
                if (f->seq_len > (1 << 1 << 1))
                    record_obs_pre(cf, p, pf->lid_q_b, l_q, base_s, f->fine_seq, 1 << 1 << 1, qf_s, qf_seq, qf_len, 0, dbin, out, end_kind, end_sym, born);
            } else {
                record_obs(cf, p, f->fine_seq, f->seq_len, qf_seq, qf_len, 0, dbin, out, end_kind, end_sym, born);
                if (f->seq_len > (1 << 1 << 1)) record_obs(cf, p, f->fine_seq, 1 << 1 << 1, qf_seq, qf_len, 0, dbin, out, end_kind, end_sym, born);
            }
            if (ctag != CF_TAG_EMP_F) {
                bool e_may = !use_pre || (qf_len && frame_may_exist(cf, qf_len > 1 ? qf_seq[qf_len - 1] : CF_TAG_EMP_F));
                of_sig = pf && (pf->of_sig != NONE || !frame_may_exist(cf, f->fine_seq[f->seq_len - 1])) ? pf->of_sig : frame_lookup(cf, f->fine_seq, f->seq_len, false);
                base_s = f->seq_len <= (1 << 1 << 1) ? NONE :
                    (pf && (pf->base_sig != NONE || !frame_may_exist(cf, f->fine_seq[(1 << 1 << 1) - 1])) ? pf->base_sig : frame_lookup(cf, f->fine_seq, 1 << 1 << 1, false));
                qf_seq[0] = CF_TAG_EMP_F;
                size_t emp_s = pf && (pf->emp_sig != NONE || !e_may) ? pf->emp_sig : frame_lookup(cf, qf_seq, qf_len, false);
                bool l_e = pf && (laws_ok || !law_may_exist(cf, emp_s));
                if (pf) {
                    record_obs_pre(cf, p, pf->lid_e, l_e, of_sig, f->fine_seq, f->seq_len, emp_s, qf_seq, qf_len, 0, dbin, out, end_kind, end_sym, born);
                    if (f->seq_len > (1 << 1 << 1))
                        record_obs_pre(cf, p, pf->lid_e_b, l_e, base_s, f->fine_seq, 1 << 1 << 1, emp_s, qf_seq, qf_len, 0, dbin, out, end_kind, end_sym, born);
                } else {
                    record_obs(cf, p, f->fine_seq, f->seq_len, qf_seq, qf_len, 0, dbin, out, end_kind, end_sym, born);
                    if (f->seq_len > (1 << 1 << 1)) record_obs(cf, p, f->fine_seq, 1 << 1 << 1, qf_seq, qf_len, 0, dbin, out, end_kind, end_sym, born);
                }
            }
        }
    }
}

static void observe_arrival(CausalFaces *cf, CausalPlace *p, size_t pre_reg, size_t end_kind, size_t end_sym) {
    observe_arrival_pre(cf, p, pre_reg, end_kind, end_sym, NULL);
}

static size_t cont_front_id(CausalFaces *cf, const size_t *seq, size_t len, bool create) {
    if (!len) return NONE;
    size_t lim = cf->max_laws ? cf->max_laws : 0;
    bool is_base = seq[0] == CF_TAG_CONT_BASE;
    size_t at = 0;
    for (size_t i = 0; i < len; i++) {
        size_t next = runs_find(&cf->cont_fidx, at, seq[i]);
        if (next == NONE) {
            if (!create || (!is_base && lim && cf->n_cont_fronts >= lim)) return NONE;
            next = runs_child(&cf->cont_fidx, at, seq[i], NONE);
        }
        at = next;
    }
    if (cf->cont_fidx.node[at].n == NONE) {
        if (!create || (!is_base && lim && cf->n_cont_fronts >= lim)) return NONE;
        size_t id = cf->n_cont_fronts++;
        cf->cont_fidx.node[at].n = id;
        cf->cont_fronts = nought_for(cf->cont_fronts, &cf->cont_fronts_cap, cf->n_cont_fronts, sizeof *cf->cont_fronts);
        cf->cont_fronts[id].birth_epoch = cf->cont_epoch;
        cf->cont_fronts[id].last_epoch = cf->cont_epoch;
        if (cf->snap_apart) bf_set(&cf->front_born, cont_born_sym(seq, len));
    }
    return cf->cont_fidx.node[at].n;
}

static size_t cont_act_id(CausalFaces *cf, const size_t *seq, size_t len, bool create) {
    if (!len) return NONE;
    size_t lim = cf->max_laws ? cf->max_laws : 0;
    size_t at = 0;
    for (size_t i = 0; i < len; i++) {
        size_t next = runs_find(&cf->cont_aidx, at, seq[i]);
        if (next == NONE) {
            if (!create || (lim && cf->n_cont_acts >= lim)) return NONE;
            next = runs_child(&cf->cont_aidx, at, seq[i], NONE);
        }
        at = next;
    }
    if (cf->cont_aidx.node[at].n == NONE) {
        if (!create || (lim && cf->n_cont_acts >= lim)) return NONE;
        size_t id = cf->n_cont_acts++;
        cf->cont_aidx.node[at].n = id;
        cf->cont_acts = nought_for(cf->cont_acts, &cf->cont_acts_cap, cf->n_cont_acts, sizeof *cf->cont_acts);
        for (size_t k = 0; k < CF_CONT_OPS; k++) cf->cont_acts[id].op_id[k] = NONE;
        if (cf->snap_apart) bf_set(&cf->act_born, cont_born_sym(seq, len));
    }
    return cf->cont_aidx.node[at].n;
}

/* Collect all recent live non-discharged, non-closure binary openings PLUS standalone unary
 * bindings (whose open_id/clause_id has no live binary face covering role_a), sorted canonically
 * by ascending open_id (oldest first, newest last; independent of p->open[] permutation). */
static size_t collect_live_binary(const CausalPlace *p, ContSnapCand *out) {
    size_t n = 0;
    for (size_t fi = 0; fi < p->n_open; fi++) {
        const CausalFace *f = p->open + fi;
        if (f->is_unary || f->from_return || !f->live || f->discharged) continue;
        size_t dt = p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0;
        if (dt > CF_MAX_CONT_AGE) continue;
        size_t oop = (f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET) ? f->fine_seq[1] : 0;
        ContSnapCand c = {f->open_id, f->role_a, f->role_b, dt, f->span_len, oop, f->open_coset};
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
    /* Admit standalone unary bindings (e.g. code definitions/imports/single-carrier turns)
     * without duplicating any opening already represented by a live binary pair. */
    for (size_t fi = 0; fi < p->n_open; fi++) {
        const CausalFace *f = p->open + fi;
        if (!f->is_unary || f->from_return || !f->live || f->discharged || f->role_a == NONE) continue;
        size_t dt = p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0;
        if (dt > CF_MAX_CONT_AGE) continue;
        bool covered = false;
        for (size_t bi = 0; bi < p->n_open; bi++) {
            const CausalFace *g = p->open + bi;
            if (g->is_unary || !g->live || g->discharged) continue;
            if (g->open_id == f->open_id ||
                (g->clause_id == f->clause_id && (g->role_a == f->role_a || g->role_b == f->role_a))) {
                covered = true;
                break;
            }
        }
        if (covered) continue;
        size_t four = 1 << (1 + 1);
        size_t oop = (f->seq_len > four && f->fine_seq[four] >= CF_HUB_OFFSET) ? f->fine_seq[four] :
                     (f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET) ? f->fine_seq[1] :
                     (f->seq_len >= 1 + 1 + 1 && f->fine_seq[1 + 1] >= CF_HUB_OFFSET) ? f->fine_seq[1 + 1] : 0;
        ContSnapCand c = {f->open_id, f->role_a, NONE, dt, 0, oop, f->open_coset};
        size_t pos = 0;
        while (pos < n && out[pos].open_id < c.open_id) pos++;
        if (pos < n && out[pos].open_id == c.open_id) continue;
        if (n >= CF_MAX_OPEN) continue;
        for (size_t k = n; k > pos; k--) out[k] = out[k - 1];
        out[pos] = c;
        n++;
    }
    return n;
}

static size_t cont_slot_of(size_t i, size_t m) {
    if (m <= CF_CONT_SLOTS) return i;
    size_t half = CF_CONT_SLOTS >> 1;
    if (i < half) return i;
    if (i + half >= m) return half + (i - (m - half));
    return NONE;
}

static size_t cont_canon_cands(size_t m, size_t out_idx[CF_CONT_SLOTS]) {
    if (m <= CF_CONT_SLOTS) {
        for (size_t i = 0; i < m; i++) out_idx[i] = i;
        return m;
    }
    size_t half = CF_CONT_SLOTS >> 1;
    for (size_t i = 0; i < half; i++) out_idx[i] = i;
    for (size_t i = 0; i < half; i++) out_idx[half + i] = m - half + i;
    return CF_CONT_SLOTS;
}

static void cont_front_keys(const ContSnapCand *cand, size_t m, bool post_ret, size_t prev_op, size_t bnd_sym, bool no_origin,
                            size_t kf[], size_t *lf, size_t kp[], size_t *lp,
                            size_t kr[], size_t *lr, size_t ko[], size_t *lo,
                            size_t ks[], size_t *ls, size_t kb[], size_t *lb) {
    size_t m_bin = m <= CF_CONT_SLOTS ? m : CF_CONT_SLOTS + 1;
    size_t pr = post_ret ? 1 : 0;
    size_t po = prev_op != NONE ? prev_op + CF_HUB_OFFSET : 0;
    size_t nb = 0;
    kb[nb++] = CF_TAG_CONT_BASE;
    kb[nb++] = m_bin;
    kb[nb++] = pr;
    kb[nb++] = no_origin ? 1 : 0;
    *lb = nb;
    if (no_origin) {
        *lf = *lp = *lr = *lo = *ls = 0;
        return;
    }
    size_t cidx[CF_CONT_SLOTS];
    size_t k = cont_canon_cands(m, cidx);
    size_t nf = 0;
    kf[nf++] = CF_TAG_CONT_FULL;
    kf[nf++] = m_bin;
    kf[nf++] = pr;
    kf[nf++] = po;
    kf[nf++] = bnd_sym;
    for (size_t i = 0; i < k; i++) kf[nf++] = cand[cidx[i]].open_op;
    for (size_t i = 0; i < k; i++) kf[nf++] = cand[cidx[i]].span_len;
    *lf = nf;

    size_t np = 0;
    kp[np++] = CF_TAG_CONT_PREV;
    kp[np++] = m_bin;
    kp[np++] = pr;
    kp[np++] = po;
    kp[np++] = bnd_sym;
    for (size_t i = 0; i < k; i++) kp[np++] = cand[cidx[i]].age_bin;
    for (size_t i = 0; i < k; i++) kp[np++] = cand[cidx[i]].span_len;
    *lp = np;

    /* Boundary-anchored recent frontier keys: preserve prev_op, exact boundary symbol
     * (separating e.g. '.' from '\n' and ' ' with zero hardcoded ASCII), and newest opening. */
    const ContSnapCand *newest = cand + cidx[k - 1];
    size_t nr = 0;
    kr[nr++] = CF_TAG_CONT_RECENT;
    kr[nr++] = m_bin;
    kr[nr++] = pr;
    kr[nr++] = po;
    kr[nr++] = bnd_sym;
    kr[nr++] = newest->open_op;
    kr[nr++] = newest->span_len;
    *lr = nr;

    size_t no = 0;
    ko[no++] = CF_TAG_CONT_PREVOP;
    ko[no++] = m_bin;
    ko[no++] = pr;
    ko[no++] = po;
    ko[no++] = bnd_sym;
    *lo = no;

    size_t ns = 0;
    ks[ns++] = CF_TAG_CONT_STRUCT;
    ks[ns++] = m_bin;
    ks[ns++] = pr;
    for (size_t i = 0; i < k; i++) ks[ns++] = cand[cidx[i]].age_bin;
    for (size_t i = 0; i < k; i++) ks[ns++] = cand[cidx[i]].span_len;
    *ls = ns;
}

static size_t cont_front_lookup(CausalFaces *cf, const size_t *seq, size_t len, const size_t *fids, bool fok, size_t slot) {
    if (!len) return NONE;
    if (fids && (fids[slot] != NONE || fok || !front_may_exist(cf, seq, len))) return fids[slot];
    return cont_front_id(cf, seq, len, false);
}

static size_t cont_front_best_pre(CausalFaces *cf, const ContSnapCand *cand, size_t m,
                                  bool post_ret, size_t prev_op, size_t bnd_sym, size_t *tier_out,
                                  const size_t *fids, size_t snap_fidx_n, size_t *tier_idx_out) {
    bool no_origin = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN;
    bool fok = fids && cf->cont_fidx.n_nodes == snap_fidx_n;
    size_t four = (size_t)1 << (1 + 1);
    const size_t tiers[CF_CONT_FKEYS] = {four + 1 + 1, four + 1, four, 1 + 1 + 1, 1 + 1, 1};
    if (fok && !no_origin) {
        for (size_t k = 0; k < CF_CONT_FKEYS; k++) {
            size_t id = fids[k];
            if (id != NONE && cf->cont_fronts[id].obs >= CF_MIN_OBS) {
                if (tier_out) *tier_out = tiers[k];
                if (tier_idx_out) *tier_idx_out = k;
                return id;
            }
        }
        if (tier_idx_out) *tier_idx_out = CF_CONT_FKEYS;
        return NONE;
    }
    size_t kf[CF_CONT_KEY_MAX], kp[CF_CONT_KEY_MAX], ks[CF_CONT_KEY_MAX];
    size_t kr[(1 << (1 + 1 + 1))], ko[(1 << (1 + 1)) + 1], kb[1 << (1 + 1)];
    size_t lf = 0, lp = 0, lr = 0, lo = 0, ls = 0, lb = 0;
    cont_front_keys(cand, m, post_ret, prev_op, bnd_sym, no_origin, kf, &lf, kp, &lp, kr, &lr, ko, &lo, ks, &ls, kb, &lb);
    const size_t *seqs[CF_CONT_FKEYS] = {kf, kp, kr, ko, ks, kb};
    const size_t lens[CF_CONT_FKEYS] = {lf, lp, lr, lo, ls, lb};
    for (size_t k = 0; k < CF_CONT_FKEYS; k++) {
        size_t id = cont_front_lookup(cf, seqs[k], lens[k], fids, fok, k);
        if (id != NONE && cf->cont_fronts[id].obs >= CF_MIN_OBS) {
            if (tier_out) *tier_out = tiers[k];
            if (tier_idx_out) *tier_idx_out = k;
            return id;
        }
    }
    if (tier_idx_out) *tier_idx_out = CF_CONT_FKEYS;
    return NONE;
}

static size_t cont_front_best(CausalFaces *cf, const ContSnapCand *cand, size_t m,
                              bool post_ret, size_t prev_op, size_t bnd_sym, size_t *tier_out) {
    return cont_front_best_pre(cf, cand, m, post_ret, prev_op, bnd_sym, tier_out, NULL, 0, NULL);
}

static void cont_act_keys(size_t live_cnt, bool post_ret, size_t prev_op, size_t bnd_sym, size_t idx,
                          const ContSnapCand *c, size_t side, bool no_origin,
                          size_t kf[], size_t *lf, size_t kp[], size_t *lp,
                          size_t ks[], size_t *ls, size_t kb[], size_t *lb) {
    size_t three = 1 + 1 + 1;
    size_t live_bin = live_cnt <= three ? live_cnt : (1 << (1 + 1));
    size_t r_old = idx < three ? idx : three;
    size_t r_new = (live_cnt - 1 - idx) < three ? (live_cnt - 1 - idx) : three;
    size_t pr = post_ret ? 1 : 0;
    size_t po = prev_op != NONE ? prev_op + CF_HUB_OFFSET : 0;
    size_t bs = no_origin ? 0 : bnd_sym;
    size_t age = c->age_bin, span = c->span_len, oop = c->open_op;
    if (no_origin) r_old = r_new = age = span = oop = 0;

    size_t nf = 0;
    kf[nf++] = CF_TAG_CONT_FULL;
    kf[nf++] = live_bin;
    kf[nf++] = pr;
    kf[nf++] = po;
    kf[nf++] = bs;
    kf[nf++] = r_old;
    kf[nf++] = r_new;
    kf[nf++] = age;
    kf[nf++] = span;
    kf[nf++] = oop;
    kf[nf++] = side;
    *lf = nf;

    size_t np = 0;
    kp[np++] = CF_TAG_CONT_PREV;
    kp[np++] = live_bin;
    kp[np++] = pr;
    kp[np++] = po;
    kp[np++] = bs;
    kp[np++] = r_old;
    kp[np++] = r_new;
    kp[np++] = age;
    kp[np++] = span;
    kp[np++] = side;
    *lp = np;

    size_t ns = 0;
    ks[ns++] = CF_TAG_CONT_STRUCT;
    ks[ns++] = live_bin;
    ks[ns++] = pr;
    ks[ns++] = r_old;
    ks[ns++] = r_new;
    ks[ns++] = age;
    ks[ns++] = span;
    ks[ns++] = side;
    *ls = ns;

    size_t nb = 0;
    kb[nb++] = CF_TAG_CONT_BASE;
    kb[nb++] = live_bin;
    kb[nb++] = pr;
    kb[nb++] = r_old;
    kb[nb++] = r_new;
    kb[nb++] = side;
    *lb = nb;
}

static void cont_norm_counts(size_t *out, size_t n, const size_t *cnt, size_t scale) {
    memset(out, 0, n * sizeof *out);
    CausalWide w[CF_END_KINDS + CF_EXIT_KINDS] = {0}, tot = 0;
    for (size_t i = 0; i < n; i++) w[i] = cnt[i], tot += cnt[i];
    if (tot) alloc_largest_remainder(out, n, w, scale, tot);
}

typedef struct {
    size_t n_ops, other_w, total_conf, act_hit, best_op_cnt, best_dest_cnt;
    size_t op_id[CF_CONT_OPS];
    size_t op_w[CF_CONT_OPS];
    size_t dest[CF_CONT_OPS];
    size_t dconf[CF_CONT_OPS];
    size_t op_end[CF_CONT_OPS][CF_END_KINDS];
    size_t dest_end[CF_CONT_OPS][CF_END_KINDS];
    size_t dest_exit[CF_CONT_OPS][CF_EXIT_KINDS];
    CausalRest op_rest[CF_CONT_OPS];
    CausalRest dest_rest[CF_CONT_OPS];
} ContOpSet;

/* Precision-weighted multi-operator vocation extraction (GenerativeFlock.lean:
 * precision_weighted_compromise & flock_pythagorean): retains all admissible tracked
 * operators (op_cnt >= CF_MIN_OBS) whenever their collective share exceeds half of act->hit,
 * allocating exact gate-mixed posterior weights alongside explicit OTHER release mass so no
 * single operator unilaterally crushes competing valid operators. */
static bool cont_extract_multi(const CausalFaces *cf, const CausalContAction *act, const ContSnapCand *cand,
                               size_t side, ContOpSet *out, size_t actor_end[CF_END_KINDS], CausalRest *actor_rest) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    memset(out, 0, sizeof *out);
    for (size_t j = 0; j < CF_CONT_OPS; j++) out->op_id[j] = NONE, out->dest[j] = NONE;
    cont_norm_counts(actor_end, CF_END_KINDS, act->actor_end, one);
    if (actor_rest) rest_norm(actor_rest, &act->actor_rest, act->actor_end[CF_END_REST], one);
    if (cf->cont_mode == CF_CONT_MODE_ACTOR || act->hit < CF_MIN_OBS) return false;

    size_t idx[CF_CONT_OPS], n_ops = 0, sum_ops = 0;
    for (size_t k = 0; k < CF_CONT_OPS; k++) {
        size_t oid = act->op_id[k], c = act->op_cnt[k];
        if (oid == NONE || c < CF_MIN_OBS || oid >= cf->op_cap || !cf->op_len[oid]) continue;
        size_t pos = n_ops;
        while (pos > 0) {
            size_t prev = idx[pos - 1];
            if (act->op_cnt[prev] > c || (act->op_cnt[prev] == c && act->op_id[prev] < oid)) break;
            idx[pos] = prev;
            pos--;
        }
        idx[pos] = k;
        n_ops++;
        sum_ops += c;
    }
    if (!n_ops || sum_ops < CF_MIN_OBS || sum_ops * (1 + 1) <= act->hit) return false;

    size_t other_cnt = act->hit >= sum_ops ? act->hit - sum_ops : 0;
    size_t n_out = n_ops + 1;
    if (n_out >= one) return false;
    size_t budget = one - n_out;
    CausalWide scores[CF_CONT_OPS + 1] = {0}, tot = 0;
    for (size_t j = 0; j < n_ops; j++) scores[j] = (CausalWide)act->op_cnt[idx[j]] * n_out + 1, tot += scores[j];
    scores[n_ops] = (CausalWide)other_cnt * n_out + 1, tot += scores[n_ops];

    size_t rel_v[CF_CONT_OPS + 1] = {0}, pre_v[CF_CONT_OPS + 1] = {0}, mix_v[CF_CONT_OPS + 1] = {0};
    CausalWide mnum[CF_CONT_OPS + 1] = {0};
    size_t uq = budget / n_out, ur = budget % n_out;
    for (size_t i = 0; i < n_out; i++) rel_v[i] = 1 + uq + (i < ur ? 1 : 0);
    alloc_largest_remainder(pre_v, n_out, scores, budget, tot);
    for (size_t i = 0; i < n_out; i++) pre_v[i]++;
    size_t theta = causal_gate_theta(&cf->cont_gate);
    for (size_t i = 0; i < n_out; i++)
        mnum[i] = (CausalWide)(one - theta) * rel_v[i] + (CausalWide)theta * pre_v[i];
    alloc_largest_remainder(mix_v, n_out, mnum, one, (CausalWide)one * one);

    size_t other_w = mix_v[n_ops];
    size_t total_conf = one > other_w ? one - other_w : 0;
    if (total_conf <= (one >> 1)) return false;

    out->n_ops = n_ops;
    out->other_w = other_w;
    out->total_conf = total_conf;
    out->act_hit = act->hit;
    out->best_op_cnt = act->op_cnt[idx[0]];

    size_t three = 1 + 1 + 1;
    for (size_t j = 0; j < n_ops; j++) {
        size_t k = idx[j], c = act->op_cnt[k];
        out->op_id[j] = act->op_id[k];
        out->op_w[j] = mix_v[j];
        size_t cc = act->op_conj[k], cs = act->op_same[k];
        size_t co = c >= cc + cs ? c - cc - cs : 0;
        size_t dest = NONE, best_d = 0;
        if (cc * three > c && cc >= cs && cc > co) dest = side ? cand->role_a : cand->role_b, best_d = cc;
        else if (cs * three > c && cs > cc && cs > co) dest = side ? cand->role_b : cand->role_a, best_d = cs;
        if (dest != NONE) {
            size_t p_d = one / three;
            size_t q_d = (size_t)(((CausalWide)best_d * three + 1) * one / ((CausalWide)(c + 1) * three));
            size_t d_c = (size_t)(((CausalWide)(one - theta) * p_d + (CausalWide)theta * q_d) / one);
            if (d_c <= (one >> 1)) dest = NONE, best_d = 0, d_c = 0;
            out->dest[j] = dest;
            out->dconf[j] = d_c;
            if (!j) out->best_dest_cnt = best_d;
        }
        cont_norm_counts(out->op_end[j], CF_END_KINDS, act->op_end[k], one);
        cont_norm_counts(out->dest_end[j], CF_END_KINDS, act->dest_end[k], one);
        cont_norm_counts(out->dest_exit[j], CF_EXIT_KINDS, act->dest_exit[k], one);
        rest_norm(&out->op_rest[j], &act->op_rest[k], act->op_end[k][CF_END_REST], one);
        rest_norm(&out->dest_rest[j], &act->dest_rest[k], act->dest_end[k][CF_END_REST], one);
    }
    return true;
}

static void place_load_cont_ops(CausalPlace *p, const ContOpSet *ops) {
    p->cont_n_ops = ops->n_ops;
    p->cont_op_other_w = ops->other_w;
    p->cont_last_wave = 0;
    for (size_t j = 0; j < ops->n_ops; j++) {
        p->cont_ops[j] = ops->op_id[j];
        p->cont_op_w[j] = ops->op_w[j];
        p->cont_op_flow[j] = 0;
        p->cont_op_dest[j] = ops->dest[j];
        p->cont_op_dconf[j] = ops->dconf[j];
        memcpy(p->cont_op_ends[j], ops->op_end[j], sizeof p->cont_op_ends[j]);
        memcpy(p->cont_dest_ends[j], ops->dest_end[j], sizeof p->cont_dest_ends[j]);
        memcpy(p->cont_dest_exits[j], ops->dest_exit[j], sizeof p->cont_dest_exits[j]);
        p->cont_op_rests[j] = ops->op_rest[j];
        p->cont_dest_rests[j] = ops->dest_rest[j];
    }
    if (ops->n_ops) {
        p->cont_op = ops->op_id[0];
        p->cont_op_conf = ops->total_conf;
        p->cont_dest = ops->dest[0];
        p->cont_dest_conf = ops->dconf[0];
        memcpy(p->cont_op_end, ops->op_end[0], sizeof p->cont_op_end);
        memcpy(p->cont_end, ops->dest_end[0], sizeof p->cont_end);
        memcpy(p->cont_exit, ops->dest_exit[0], sizeof p->cont_exit);
        p->cont_op_rest = ops->op_rest[0];
        p->cont_rest = ops->dest_rest[0];
    } else {
        p->cont_op = NONE, p->cont_dest = NONE;
        p->cont_op_conf = 0, p->cont_dest_conf = 0;
        memset(p->cont_op_end, 0, sizeof p->cont_op_end);
        memset(p->cont_end, 0, sizeof p->cont_end);
        memset(p->cont_exit, 0, sizeof p->cont_exit);
        memset(&p->cont_op_rest, 0, sizeof p->cont_op_rest);
        memset(&p->cont_rest, 0, sizeof p->cont_rest);
    }
}

typedef struct {
    bool voted;
    size_t outcome, tier, front_id, front_obs;
    size_t n_act;
    size_t act_reg[CF_CONT_SIDES];
    size_t act_mask[CF_CONT_SIDES];
    size_t act_rel[CF_CONT_SIDES];
    size_t act_pre[CF_CONT_SIDES];
    size_t act_mix[CF_CONT_SIDES];
    size_t out_rel, out_pre, unc_rel, unc_pre;
    size_t best_reg, best_mask, best_slot, best_conf;
} ContScore;

/* Score all canonical candidate actors projected onto distinct registers alongside explicit OUTSIDE
 * and UNCERTAIN from ONE common-exposure CausalContFront row (ContinuationEvidence.lean). */
static void score_cont_frontier_pre(CausalFaces *cf, const ContSnapCand *cand, size_t m,
                                    bool post_ret, size_t prev_op, size_t bnd_sym, ContScore *sc,
                                    const size_t *fids, size_t snap_fidx_n, bool need_mix, size_t *tier_idx_out) {
    memset(sc, 0, sizeof *sc);
    if (tier_idx_out) *tier_idx_out = CF_CONT_FKEYS;
    size_t one = (size_t)1 << HOLD_FRACTION;
    sc->front_id = sc->best_reg = sc->best_slot = NONE;
    sc->out_rel = sc->out_pre = sc->unc_rel = sc->unc_pre = one;
    sc->outcome = CF_CONT_RES_NO_MATCH;
    if (!m || cf->cont_mode == CF_CONT_MODE_OFF) return;

    size_t tier = 0;
    size_t fid = cont_front_best_pre(cf, cand, m, post_ret, prev_op, bnd_sym, &tier, fids, snap_fidx_n, tier_idx_out);
    if (fid == NONE) return;
    const CausalContFront *front = cf->cont_fronts + fid;
    sc->front_id = fid, sc->tier = tier, sc->front_obs = front->obs;

    size_t cidx[CF_CONT_SLOTS];
    size_t k = cont_canon_cands(m, cidx);
    size_t n_act = 0;
    for (size_t ci = 0; ci < k; ci++) {
        const ContSnapCand *c = cand + cidx[ci];
        for (size_t side = 0; side <= 1; side++) {
            size_t reg = side ? c->role_b : c->role_a;
            if (reg == NONE) continue;
            size_t slot = (ci << 1) | side;
            size_t g = 0;
            while (g < n_act && sc->act_reg[g] != reg) g++;
            if (g == n_act) {
                sc->act_reg[n_act] = reg;
                sc->act_mask[n_act] = (size_t)1 << slot;
                n_act++;
            } else {
                sc->act_mask[g] |= (size_t)1 << slot;
            }
        }
    }
    if (!n_act) return;
    sc->n_act = n_act;

    CausalWide act_cnt[CF_CONT_SIDES] = {0};
    CausalWide out_cnt = 0, unc_cnt = 0, total_obs = 0;
    bool no_origin = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN;
    if (no_origin) {
        for (size_t g = 0; g < n_act; g++) {
            for (size_t s = 0; s < (k << 1); s++)
                if (sc->act_mask[g] & ((size_t)1 << s)) act_cnt[g] += front->lower_slot[s & 1];
        }
        CausalWide amb = front->ambig_other;
        for (size_t r = 0; r < CF_CONT_AMBIG; r++) amb += front->ambig_cnt[r];
        unc_cnt = amb * k;
        out_cnt = (CausalWide)front->outside * k;
        total_obs = (CausalWide)front->obs * k;
    } else {
        size_t assigned_lower = 0, total_lower = 0;
        for (size_t g = 0; g < n_act; g++) {
            for (size_t s = 0; s < (k << 1); s++) {
                if (sc->act_mask[g] & ((size_t)1 << s)) {
                    act_cnt[g] += front->lower_slot[s];
                    assigned_lower += front->lower_slot[s];
                }
            }
        }
        for (size_t s = 0; s < CF_CONT_SIDES; s++) total_lower += front->lower_slot[s];
        unc_cnt = (total_lower >= assigned_lower ? total_lower - assigned_lower : 0) + front->ambig_other;
        for (size_t r = 0; r < CF_CONT_AMBIG; r++) {
            size_t am = front->ambig_mask[r], ac = front->ambig_cnt[r];
            if (!am || !ac) continue;
            bool placed = false;
            for (size_t g = 0; g < n_act; g++) {
                if ((am & ~sc->act_mask[g]) == 0) {
                    act_cnt[g] += ac;
                    placed = true;
                    break;
                }
            }
            if (!placed) unc_cnt += ac;
        }
        out_cnt = front->outside;
        total_obs = front->obs;
    }

    size_t has_unc = unc_cnt ? 1 : 0;
    size_t n_out = n_act + 1 + has_unc;
    if (n_out >= one) return;
    size_t budget = one - n_out;

    CausalWide scores[CF_CONT_SIDES + 1 + 1] = {0};
    CausalWide tot = 0, best_s = 0;
    size_t best_i = 0, ties = 0;
    for (size_t g = 0; g < n_act; g++) scores[g] = act_cnt[g] * n_out + 1;
    scores[n_act] = out_cnt * n_out + 1;
    if (has_unc) scores[n_act + 1] = unc_cnt * n_out + 1;
    for (size_t i = 0; i < n_out; i++) {
        tot += scores[i];
        if (scores[i] > best_s) best_s = scores[i], best_i = i, ties = 1;
        else if (scores[i] == best_s) ties++;
    }
    (void)total_obs;

    size_t rel_v[CF_CONT_SIDES + 1 + 1] = {0};
    size_t pre_v[CF_CONT_SIDES + 1 + 1] = {0};
    size_t mix_v[CF_CONT_SIDES + 1 + 1] = {0};
    CausalWide mnum[CF_CONT_SIDES + 1 + 1] = {0};
    size_t uq = budget / n_out, ur = budget % n_out;
    for (size_t i = 0; i < n_out; i++) rel_v[i] = 1 + uq + (i < ur ? 1 : 0);
    alloc_largest_remainder(pre_v, n_out, scores, budget, tot);
    for (size_t i = 0; i < n_out; i++) pre_v[i]++;
    for (size_t g = 0; g < n_act; g++) {
        sc->act_rel[g] = rel_v[g];
        sc->act_pre[g] = pre_v[g];
    }
    sc->out_rel = rel_v[n_act], sc->out_pre = pre_v[n_act];
    sc->unc_rel = has_unc ? rel_v[n_act + 1] : rel_v[n_act];
    sc->unc_pre = has_unc ? pre_v[n_act + 1] : pre_v[n_act];
    sc->voted = true;
    if (!need_mix) return;
    size_t theta = causal_gate_theta(&cf->cont_gate);
    for (size_t i = 0; i < n_out; i++)
        mnum[i] = (CausalWide)(one - theta) * rel_v[i] + (CausalWide)theta * pre_v[i];
    alloc_largest_remainder(mix_v, n_out, mnum, one, (CausalWide)one * one);
    for (size_t g = 0; g < n_act; g++) sc->act_mix[g] = mix_v[g];

    if (has_unc && best_i == n_act + 1) {
        sc->outcome = CF_CONT_RES_UNCERTAIN;
        return;
    }
    if (best_i == n_act) {
        sc->outcome = CF_CONT_RES_OUTSIDE;
        return;
    }
    if (ties > 1) {
        sc->outcome = CF_CONT_RES_TIED;
        return;
    }
    if (mix_v[best_i] <= (one >> 1)) {
        sc->outcome = (has_unc && unc_cnt >= out_cnt) ? CF_CONT_RES_UNCERTAIN : CF_CONT_RES_OUTSIDE;
        return;
    }

    sc->outcome = CF_CONT_RES_ADMITTED;
    sc->best_reg = sc->act_reg[best_i];
    sc->best_mask = sc->act_mask[best_i];
    sc->best_conf = mix_v[best_i];

    /* Determine whether a single compatible origin uniquely owns the chosen actor. */
    size_t n_bits = 0, only_s = NONE;
    for (size_t s = 0; s < (k << 1); s++)
        if (sc->best_mask & ((size_t)1 << s)) n_bits++, only_s = s;
    if (n_bits == 1) {
        sc->best_slot = only_s;
    } else if (!no_origin) {
        size_t dom_s = NONE, dom_c = 0;
        for (size_t s = 0; s < (k << 1); s++) {
            if (!(sc->best_mask & ((size_t)1 << s))) continue;
            size_t c = front->lower_slot[s];
            if (c > dom_c) dom_c = c, dom_s = s;
            else if (c == dom_c) dom_s = NONE;
        }
        if (dom_s != NONE && dom_c >= CF_MIN_OBS && (CausalWide)dom_c * (1 + 1) > act_cnt[best_i])
            sc->best_slot = dom_s;
    }
}

static void score_cont_frontier(CausalFaces *cf, const ContSnapCand *cand, size_t m,
                                bool post_ret, size_t prev_op, size_t bnd_sym, ContScore *sc) {
    score_cont_frontier_pre(cf, cand, m, post_ret, prev_op, bnd_sym, sc, NULL, 0, true, NULL);
}

static void freeze_cont_quote_pre(CausalFaces *cf, CausalPlace *p, const size_t *fids, size_t snap_fidx_n) {
    p->snap_quoted = true;
    p->snap_voted = false;
    p->snap_n_act = 0;
    size_t one = (size_t)1 << HOLD_FRACTION;
    p->snap_out_rel = p->snap_out_pre = p->snap_unc_rel = p->snap_unc_pre = one;
    if (!p->snap_valid || !p->snap_n_cand || cf->cont_mode == CF_CONT_MODE_OFF) return;
    ContScore sc;
    score_cont_frontier_pre(cf, p->snap_cand, p->snap_n_cand, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym, &sc, fids, snap_fidx_n, false, NULL);
    p->snap_voted = sc.voted;
    p->snap_n_act = sc.n_act;
    for (size_t g = 0; g < sc.n_act; g++) {
        p->snap_act_reg[g] = sc.act_reg[g];
        p->snap_act_rel[g] = sc.act_rel[g];
        p->snap_act_pre[g] = sc.act_pre[g];
    }
    p->snap_out_rel = sc.out_rel, p->snap_out_pre = sc.out_pre;
    p->snap_unc_rel = sc.unc_rel, p->snap_unc_pre = sc.unc_pre;
}

static void freeze_cont_quote(CausalFaces *cf, CausalPlace *p) { freeze_cont_quote_pre(cf, p, NULL, 0); }

static void resolve_fids(const CausalFaces *cf, const CausalPlace *p, CausalPre *pr) {
    size_t kf[CF_CONT_KEY_MAX], kp[CF_CONT_KEY_MAX], ks[CF_CONT_KEY_MAX];
    size_t kr[1 << (1 + 1 + 1)], ko[(1 << (1 + 1)) + 1], kb[1 << (1 + 1)];
    size_t lf = 0, lp = 0, lr = 0, lo = 0, ls = 0, lb = 0;
    cont_front_keys(p->snap_cand, p->snap_n_cand, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym,
                    cf->cont_mode == CF_CONT_MODE_NO_ORIGIN, kf, &lf, kp, &lp, kr, &lr, ko, &lo, ks, &ls, kb, &lb);
    const size_t *seqs[CF_CONT_FKEYS] = {kf, kp, kr, ko, ks, kb};
    const size_t lens[CF_CONT_FKEYS] = {lf, lp, lr, lo, ls, lb};
    for (size_t k = 0; k < CF_CONT_FKEYS; k++)
        pr->fids[k] = cont_front_id((CausalFaces *)cf, seqs[k], lens[k], false);
    pr->snap_fidx_n = cf->cont_fidx.n_nodes, pr->has_fids = true;
}

static void freeze_cont_snap_pre(CausalFaces *cf, CausalPlace *p, bool quote, CausalPre *pr) {
    p->snap_n_cand = collect_live_binary(p, p->snap_cand);
    p->snap_valid = p->snap_n_cand != 0;
    p->snap_post_ret = p->prev_clause_returned;
    p->snap_prev_op = p->prev_clause_op;
    p->snap_bnd_sym = (p->prev_rest_sym < CF_BYTES) ? p->prev_rest_sym + 1 : 0;
    p->snap_epoch = cf->cont_epoch;
    p->snap_gen = cf->cont_gen;
    p->snap_actor_reg = p->snap_op_id = p->snap_dest_reg = NONE;
    p->snap_actor_end = p->snap_op_end = CF_END_SPACE;
    p->snap_dest_end = CF_END_REST;
    p->snap_quoted = false, p->snap_voted = false, p->snap_n_act = 0;
    if (quote && p->snap_valid) {
        if (pr && cf->cont_mode != CF_CONT_MODE_OFF) {
            resolve_fids(cf, p, pr);
            freeze_cont_quote_pre(cf, p, pr->fids, pr->snap_fidx_n);
        } else freeze_cont_quote(cf, p);
    }
}

static void freeze_cont_snap(CausalFaces *cf, CausalPlace *p, bool quote) { freeze_cont_snap_pre(cf, p, quote, NULL); }

static void record_cont_front_one_pre(CausalFaces *cf, const size_t *seq, size_t len, size_t pre_id,
                                      bool has_fids, bool fok,
                                      size_t kind, size_t resolved_slot, size_t ambig_mask) {
    if (!len) return;
    size_t id = pre_id;
    if (id == NONE) {
        if (has_fids && seq[0] != CF_TAG_CONT_BASE && cf->max_laws && cf->n_cont_fronts >= cf->max_laws &&
            (fok || !front_may_exist(cf, seq, len)))
            return;
        id = cont_front_id(cf, seq, len, true);
    }
    if (id == NONE) return;
    CausalContFront *f = cf->cont_fronts + id;
    f->obs++;
    f->last_epoch = cf->cont_epoch;
    if (cf->snap_apart && id < cf->front_stamp_cap) cf->front_stamp[id] = cf->moment_gen;
    if (kind == 0) {
        f->outside++;
    } else if (kind == 1 && resolved_slot < CF_CONT_SIDES) {
        f->lower_slot[resolved_slot]++;
    } else if (ambig_mask) {
        size_t empty = NONE;
        for (size_t r = 0; r < CF_CONT_AMBIG; r++) {
            if (f->ambig_mask[r] == ambig_mask) { f->ambig_cnt[r]++; return; }
            if (!f->ambig_mask[r] && empty == NONE) empty = r;
        }
        if (empty != NONE) f->ambig_mask[empty] = ambig_mask, f->ambig_cnt[empty] = 1;
        else f->ambig_other++;
    } else {
        f->ambig_other++;
    }
}

static size_t cont_op_slot(CausalContAction *act, size_t oid) {
    size_t empty = NONE, low = 0;
    for (size_t k = 0; k < CF_CONT_OPS; k++) {
        if (act->op_id[k] == oid) return k;
        if (act->op_id[k] == NONE && empty == NONE) empty = k;
        if (act->op_cnt[k] < act->op_cnt[low]) low = k;
    }
    size_t s = empty != NONE ? empty : low;
    if (empty == NONE && act->op_cnt[s] > 1) return NONE;
    if (empty == NONE) act->op_other += act->op_cnt[s];
    act->op_id[s] = oid;
    act->op_cnt[s] = act->op_conj[s] = act->op_same[s] = 0;
    memset(act->op_end[s], 0, sizeof act->op_end[s]);
    memset(act->dest_end[s], 0, sizeof act->dest_end[s]);
    memset(act->dest_exit[s], 0, sizeof act->dest_exit[s]);
    memset(&act->op_rest[s], 0, sizeof act->op_rest[s]);
    memset(&act->dest_rest[s], 0, sizeof act->dest_rest[s]);
    return s;
}

static void record_cont_act_one_pre(CausalFaces *cf, CausalPlace *p, const size_t *seq, size_t len, size_t pre_id,
                                    bool has_aids, bool aok,
                                    const ContSnapCand *c, size_t side,
                                    size_t actor_end, size_t actor_sym,
                                    size_t op_id, size_t op_end, size_t op_sym,
                                    size_t dest_reg, size_t dest_end, size_t dest_sym) {
    if (!len) return;
    size_t id = pre_id;
    if (id == NONE) {
        if (has_aids && cf->max_laws && cf->n_cont_acts >= cf->max_laws &&
            (aok || !act_may_exist(cf, seq, len)))
            return;
        id = cont_act_id(cf, seq, len, true);
    }
    if (id == NONE) return;
    CausalContAction *act = cf->cont_acts + id;
    act->hit++;
    if (actor_end < CF_END_KINDS) {
        act->actor_end[actor_end]++;
        if (actor_end == CF_END_REST) rest_record(&act->actor_rest, actor_sym);
    }
    if (op_id == NONE) {
        act->op_other++;
        return;
    }
    size_t slot = cont_op_slot(act, op_id);
    if (slot == NONE) {
        act->op_other++;
        return;
    }
    act->op_cnt[slot]++;
    if (op_end < CF_END_KINDS) {
        act->op_end[slot][op_end]++;
        if (op_end == CF_END_REST) rest_record(&act->op_rest[slot], op_sym);
    }
    size_t partner = side ? c->role_a : c->role_b;
    size_t actor = side ? c->role_b : c->role_a;
    if (dest_reg != NONE && dest_reg == partner) act->op_conj[slot]++;
    else if (dest_reg != NONE && dest_reg == actor) act->op_same[slot]++;
    if (dest_reg != NONE && dest_end < CF_END_KINDS) {
        act->dest_end[slot][dest_end]++;
        if (dest_end == CF_END_REST) {
            rest_record(&act->dest_rest[slot], dest_sym);
            if (p->n_cont_exit < CF_CONT_EXIT_MAX) {
                p->cont_exit_act[p->n_cont_exit] = id;
                p->cont_exit_gen[p->n_cont_exit] = cf->cont_gen;
                p->cont_exit_slot[p->n_cont_exit] = slot;
                p->n_cont_exit++;
            }
        }
    }
}

static void resolve_aids(const CausalFaces *cf, const CausalPlace *p, CausalPre *pr) {
    size_t m = p->snap_n_cand, match_i = NONE, match_side = 0, hits = 0;
    for (size_t i = 0; i < m; i++) {
        const ContSnapCand *c = p->snap_cand + i;
        if (p->snap_actor_reg == c->role_a && p->snap_actor_reg != c->role_b) match_i = i, match_side = 0, hits++;
        else if (p->snap_actor_reg == c->role_b && p->snap_actor_reg != c->role_a) match_i = i, match_side = 1, hits++;
    }
    if (hits > 1) {
        size_t ref_i = NONE, ref_s = 0, ref_n = 0;
        if (p->snap_dest_reg != NONE && p->snap_dest_reg != p->snap_actor_reg) {
            for (size_t i = 0; i < m; i++) {
                const ContSnapCand *c = p->snap_cand + i;
                if (p->snap_actor_reg == c->role_a && p->snap_dest_reg == c->role_b) ref_i = i, ref_s = 0, ref_n++;
                else if (p->snap_actor_reg == c->role_b && p->snap_dest_reg == c->role_a) ref_i = i, ref_s = 1, ref_n++;
            }
        }
        if (ref_n == 1) match_i = ref_i, match_side = ref_s, hits = 1;
        else match_i = NONE;
    }
    if (hits != 1 || match_i == NONE) return;
    bool no_origin = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN;
    size_t af[(1 << (1 + 1 + 1)) + 1 + 1 + 1], ap[(1 << (1 + 1 + 1)) + 1 + 1];
    size_t as[1 << (1 + 1 + 1)], ab[(1 << (1 + 1)) + (1 + 1)];
    size_t alf = 0, alp = 0, als = 0, alb = 0;
    cont_act_keys(m, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym, match_i, p->snap_cand + match_i, match_side, no_origin,
                  af, &alf, ap, &alp, as, &als, ab, &alb);
    const size_t *seqs[1 << (1 + 1)] = {af, ap, as, ab};
    const size_t lens[1 << (1 + 1)] = {alf, alp, als, alb};
    size_t four = (size_t)1 << (1 + 1);
    for (size_t k = 0; k < four; k++)
        pr->aids[k] = cont_slot_of(match_i, m) != NONE ? cont_act_id((CausalFaces *)cf, seqs[k], lens[k], false) : NONE;
    size_t po = p->snap_prev_op != NONE ? p->snap_prev_op + CF_HUB_OFFSET : 0;
    const ContSnapCand *mc = p->snap_cand + match_i;
    size_t ar[(1 << (1 + 1)) + 1 + 1] = {CF_TAG_CONT_RECOND, p->snap_post_ret ? 1 : 0, po, p->snap_bnd_sym, mc->span_len, match_side};
    size_t ao[(1 << (1 + 1)) + 1] = {CF_TAG_CONT_OOP, p->snap_post_ret ? 1 : 0, mc->open_op, mc->span_len, match_side};
    size_t ao2[1 << (1 + 1)] = {CF_TAG_CONT_OOP_ANY, mc->open_op, mc->span_len, match_side};
    size_t ac[1 << (1 + 1)] = {CF_TAG_CONT_COSET, mc->open_coset, mc->span_len, match_side};
    pr->aids[four] = no_origin ? NONE : cont_act_id((CausalFaces *)cf, ar, four + 1 + 1, false);
    pr->aids[four + 1] = (no_origin || !mc->open_op) ? NONE : cont_act_id((CausalFaces *)cf, ao, four + 1, false);
    pr->aids[four + 1 + 1] = (no_origin || !mc->open_op) ? NONE : cont_act_id((CausalFaces *)cf, ao2, four, false);
    pr->aids[four + 1 + 1 + 1] = (no_origin || mc->open_coset == NONE) ? NONE : cont_act_id((CausalFaces *)cf, ac, four, false);
    pr->snap_aidx_n = cf->cont_aidx.n_nodes, pr->has_aids = true;
}

static void observe_cont_clause_pre(CausalFaces *cf, CausalPlace *p, const CausalPre *pr) {
    if (!p->snap_valid || !p->snap_n_cand || cf->cont_mode == CF_CONT_MODE_OFF) return;
    if (!p->snap_quoted) freeze_cont_quote_pre(cf, p, pr && pr->has_fids ? pr->fids : NULL, pr ? pr->snap_fidx_n : 0);

    size_t m = p->snap_n_cand;
    size_t match_i = NONE, match_side = 0, hits = 0, compat_mask = 0;
    if (p->snap_actor_reg != NONE) {
        for (size_t i = 0; i < m; i++) {
            const ContSnapCand *c = p->snap_cand + i;
            size_t slot_c = cont_slot_of(i, m);
            if (p->snap_actor_reg == c->role_a && p->snap_actor_reg != c->role_b) {
                match_i = i, match_side = 0, hits++;
                if (slot_c != NONE) compat_mask |= (size_t)1 << (slot_c << 1);
            } else if (p->snap_actor_reg == c->role_b && p->snap_actor_reg != c->role_a) {
                match_i = i, match_side = 1, hits++;
                if (slot_c != NONE) compat_mask |= (size_t)1 << ((slot_c << 1) | 1);
            }
        }
    }

    /* Update cont_gate strictly from the frozen pre-clause actor quote (zero cross-lane drift). */
    if (p->snap_voted) {
        size_t p_rel = p->snap_out_rel, q_pre = p->snap_out_pre;
        if (hits) {
            bool found = false;
            for (size_t g = 0; g < p->snap_n_act; g++) {
                if (p->snap_act_reg[g] == p->snap_actor_reg) {
                    p_rel = p->snap_act_rel[g], q_pre = p->snap_act_pre[g], found = true;
                    break;
                }
            }
            if (!found) p_rel = p->snap_unc_rel, q_pre = p->snap_unc_pre;
        }
        causal_gate_observe_tab(&cf->cont_gate, p_rel, q_pre, (size_t)1 << HOLD_FRACTION, false, cf_exp2_tab(cf));
    }

    /* Delayed origin refinement under shared actor (ContinuationEvidence.lean: refinement). */
    size_t kind = 0, res_slot = NONE;
    if (!hits) {
        kind = 0;
        cf->cont_learn_outside++;
    } else {
        if (hits > 1) {
            size_t ref_i = NONE, ref_s = 0, ref_n = 0;
            if (p->snap_dest_reg != NONE && p->snap_dest_reg != p->snap_actor_reg) {
                for (size_t i = 0; i < m; i++) {
                    const ContSnapCand *c = p->snap_cand + i;
                    if (p->snap_actor_reg == c->role_a && p->snap_dest_reg == c->role_b)
                        ref_i = i, ref_s = 0, ref_n++;
                    else if (p->snap_actor_reg == c->role_b && p->snap_dest_reg == c->role_a)
                        ref_i = i, ref_s = 1, ref_n++;
                }
            }
            if (ref_n == 1) match_i = ref_i, match_side = ref_s, hits = 1;
            else match_i = NONE;
        }
        if (hits == 1 && match_i != NONE) {
            size_t sc = cont_slot_of(match_i, m);
            if (sc != NONE) {
                kind = 1;
                res_slot = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN ? match_side : ((sc << 1) | match_side);
                cf->cont_learn_hit++;
            } else {
                kind = 1 + 1;
                cf->cont_learn_ambig++;
            }
        } else {
            kind = 1 + 1;
            cf->cont_learn_ambig++;
        }
    }

    bool no_origin = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN;
    size_t kf[CF_CONT_KEY_MAX], kp[CF_CONT_KEY_MAX], ks[CF_CONT_KEY_MAX];
    size_t kr[1 << (1 + 1 + 1)], ko[(1 << (1 + 1)) + 1], kb[1 << (1 + 1)];
    size_t lf = 0, lp = 0, lr = 0, lo = 0, ls = 0, lb = 0;
    cont_front_keys(p->snap_cand, m, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym, no_origin,
                    kf, &lf, kp, &lp, kr, &lr, ko, &lo, ks, &ls, kb, &lb);
    size_t rec_mask = no_origin ? 0 : compat_mask;
    const size_t *fseq[CF_CONT_FKEYS] = {kf, kp, kr, ko, ks, kb};
    const size_t flen[CF_CONT_FKEYS] = {lf, lp, lr, lo, ls, lb};
    const size_t *fids = pr && pr->has_fids ? pr->fids : NULL;
    bool has_fids = fids != NULL, fok = has_fids && cf->cont_fidx.n_nodes == pr->snap_fidx_n;
    for (size_t k = 0; k < CF_CONT_FKEYS; k++)
        record_cont_front_one_pre(cf, fseq[k], flen[k], has_fids ? fids[k] : NONE, has_fids, fok, kind, res_slot, rec_mask);

    if (hits == 1 && match_i != NONE) {
        const size_t *aids = pr && pr->has_aids ? pr->aids : NULL;
        bool has_aids = aids != NULL, aok = has_aids && cf->cont_aidx.n_nodes == pr->snap_aidx_n;
        size_t four = (size_t)1 << (1 + 1);
        if (kind == 1) {
            size_t af[(1 << (1 + 1 + 1)) + 1 + 1 + 1], ap[(1 << (1 + 1 + 1)) + 1 + 1];
            size_t as[1 << (1 + 1 + 1)], ab[(1 << (1 + 1)) + (1 + 1)];
            size_t alf = 0, alp = 0, als = 0, alb = 0;
            cont_act_keys(m, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym, match_i, p->snap_cand + match_i, match_side, no_origin,
                          af, &alf, ap, &alp, as, &als, ab, &alb);
            const size_t *aseq[1 << (1 + 1)] = {af, ap, as, ab};
            const size_t alen[1 << (1 + 1)] = {alf, alp, als, alb};
            for (size_t k = 0; k < four; k++)
                record_cont_act_one_pre(cf, p, aseq[k], alen[k], has_aids ? aids[k] : NONE, has_aids, aok, p->snap_cand + match_i, match_side,
                                        p->snap_actor_end, p->snap_actor_sym, p->snap_op_id, p->snap_op_end, p->snap_op_sym,
                                        p->snap_dest_reg, p->snap_dest_end, p->snap_dest_sym);
        }
        if (!no_origin) {
            const ContSnapCand *mc = p->snap_cand + match_i;
            size_t po = p->snap_prev_op != NONE ? p->snap_prev_op + CF_HUB_OFFSET : 0;
            size_t ar[(1 << (1 + 1)) + 1 + 1] = {
                CF_TAG_CONT_RECOND, p->snap_post_ret ? 1 : 0, po, p->snap_bnd_sym, mc->span_len, match_side
            };
            record_cont_act_one_pre(cf, p, ar, four + 1 + 1, has_aids ? aids[four] : NONE, has_aids, aok,
                                    mc, match_side,
                                    p->snap_actor_end, p->snap_actor_sym, p->snap_op_id, p->snap_op_end, p->snap_op_sym,
                                    p->snap_dest_reg, p->snap_dest_end, p->snap_dest_sym);
            if (mc->open_op) {
                size_t ao[(1 << (1 + 1)) + 1] = {
                    CF_TAG_CONT_OOP, p->snap_post_ret ? 1 : 0, mc->open_op, mc->span_len, match_side
                };
                record_cont_act_one_pre(cf, p, ao, four + 1, has_aids ? aids[four + 1] : NONE, has_aids, aok,
                                        mc, match_side,
                                        p->snap_actor_end, p->snap_actor_sym, p->snap_op_id, p->snap_op_end, p->snap_op_sym,
                                        p->snap_dest_reg, p->snap_dest_end, p->snap_dest_sym);
                size_t ao2[1 << (1 + 1)] = {
                    CF_TAG_CONT_OOP_ANY, mc->open_op, mc->span_len, match_side
                };
                record_cont_act_one_pre(cf, p, ao2, four, has_aids ? aids[four + 1 + 1] : NONE, has_aids, aok,
                                        mc, match_side,
                                        p->snap_actor_end, p->snap_actor_sym, p->snap_op_id, p->snap_op_end, p->snap_op_sym,
                                        p->snap_dest_reg, p->snap_dest_end, p->snap_dest_sym);
            }
            if (mc->open_coset != NONE) {
                size_t ac[1 << (1 + 1)] = {
                    CF_TAG_CONT_COSET, mc->open_coset, mc->span_len, match_side
                };
                record_cont_act_one_pre(cf, p, ac, four, has_aids ? aids[four + 1 + 1 + 1] : NONE, has_aids, aok,
                                        mc, match_side,
                                        p->snap_actor_end, p->snap_actor_sym, p->snap_op_id, p->snap_op_end, p->snap_op_sym,
                                        p->snap_dest_reg, p->snap_dest_end, p->snap_dest_sym);
            }
        }
    }
    cf->cont_epoch++;
}

static bool only_boundary_prefix(const CausalFaces *cf, const CausalPlace *p) {
    for (size_t i = 0; i < p->word_len; i++)
        if (!causal_is_boundary_prefix(cf, p->word[i])) return false;
    return true;
}

static bool cont_extract_multi_tiered(CausalFaces *cf, size_t m, bool post_ret, size_t prev_op, size_t bnd_sym,
                                      size_t ci, const ContSnapCand *cand, size_t side, bool allow_uncond,
                                      ContOpSet *ops, size_t actor_end[CF_END_KINDS], CausalRest *actor_rest) {
    bool no_origin = cf->cont_mode == CF_CONT_MODE_NO_ORIGIN;
    size_t af[(1 << (1 + 1 + 1)) + 1 + 1 + 1], ap[(1 << (1 + 1 + 1)) + 1 + 1];
    size_t as[1 << (1 + 1 + 1)], ab[(1 << (1 + 1)) + (1 + 1)];
    size_t alf = 0, alp = 0, als = 0, alb = 0;
    cont_act_keys(m, post_ret, prev_op, bnd_sym, ci, cand, side, no_origin, af, &alf, ap, &alp, as, &als, ab, &alb);
    size_t four = (size_t)1 << (1 + 1);
    size_t po = prev_op != NONE ? prev_op + CF_HUB_OFFSET : 0;
    size_t ar[(1 << (1 + 1)) + 1 + 1] = {CF_TAG_CONT_RECOND, post_ret ? 1 : 0, po, bnd_sym, cand->span_len, side};
    size_t ao[(1 << (1 + 1)) + 1] = {CF_TAG_CONT_OOP, post_ret ? 1 : 0, cand->open_op, cand->span_len, side};
    size_t ao2[1 << (1 + 1)] = {CF_TAG_CONT_OOP_ANY, cand->open_op, cand->span_len, side};
    size_t ac[1 << (1 + 1)] = {CF_TAG_CONT_COSET, cand->open_coset, cand->span_len, side};
    size_t ids[CF_CONT_AKEYS] = {
        cont_act_id(cf, af, alf, false),
        (no_origin || !cand->open_op) ? NONE : cont_act_id(cf, ao, four + 1, false),
        (no_origin || !cand->open_op) ? NONE : cont_act_id(cf, ao2, four, false),
        (no_origin || cand->open_coset == NONE) ? NONE : cont_act_id(cf, ac, four, false),
        cont_act_id(cf, ap, alp, false),
        no_origin ? NONE : cont_act_id(cf, ar, four + 1 + 1, false),
        allow_uncond ? cont_act_id(cf, as, als, false) : NONE,
        allow_uncond ? cont_act_id(cf, ab, alb, false) : NONE
    };
    bool got_ae = false;
    size_t tmp_ae[CF_END_KINDS];
    CausalRest tmp_ar;
    memset(actor_end, 0, CF_END_KINDS * sizeof *actor_end);
    if (actor_rest) memset(actor_rest, 0, sizeof *actor_rest);
    memset(ops, 0, sizeof *ops);
    for (size_t t = 0; t < CF_CONT_AKEYS; t++) {
        if (ids[t] == NONE) continue;
        const CausalContAction *act = cf->cont_acts + ids[t];
        if (act->hit < CF_MIN_OBS) continue;
        if (cont_extract_multi(cf, act, cand, side, ops, got_ae ? tmp_ae : actor_end, got_ae ? &tmp_ar : actor_rest)) return true;
        if (!got_ae) {
            cont_norm_counts(actor_end, CF_END_KINDS, act->actor_end, (size_t)1 << HOLD_FRACTION);
            if (actor_rest) rest_norm(actor_rest, &act->actor_rest, act->actor_end[CF_END_REST], (size_t)1 << HOLD_FRACTION);
            got_ae = true;
        }
    }
    return false;
}

static bool propose_continuation(CausalFaces *cf, CausalPlace *p) {
    if (cf->cont_mode == CF_CONT_MODE_OFF || p->n_clause || !only_boundary_prefix(cf, p)) return false;
    ContSnapCand cand[CF_MAX_OPEN];
    size_t m = collect_live_binary(p, cand);
    if (!m) return false;
    cf->cont_attempts++;
    if (!p->cont_tried) cf->cont_opps++, p->cont_tried = true;
    else cf->cont_retries++;

    size_t bnd_sym = (!p->word_len && p->prev_rest_sym < CF_BYTES) ? p->prev_rest_sym + 1 : 0;
    ContScore sc;
    score_cont_frontier(cf, cand, m, p->prev_clause_returned, p->prev_clause_op, bnd_sym, &sc);
    cf->last_trace = (CausalContTrace){
        sc.outcome, sc.tier, sc.front_obs, 0, 0, 0,
        causal_gate_theta(&cf->cont_gate), sc.best_conf, 0, 0
    };
    if (sc.outcome != CF_CONT_RES_ADMITTED || sc.best_reg == NONE || sc.best_reg >= p->n_regs || !p->rlen[sc.best_reg]) {
        cf->cont_declined++;
        if (sc.outcome == CF_CONT_RES_NO_MATCH) cf->cont_no_match++;
        else if (sc.outcome == CF_CONT_RES_TIED) cf->cont_tied++;
        else if (sc.outcome == CF_CONT_RES_UNCERTAIN) cf->cont_uncertain++;
        else cf->cont_outside++;
        return false;
    }

    size_t cidx[CF_CONT_SLOTS];
    (void)cont_canon_cands(m, cidx);
    ContOpSet ops;
    memset(&ops, 0, sizeof ops);
    size_t origin_id = NONE;
    memset(p->cont_actor_end, 0, sizeof p->cont_actor_end);
    memset(&p->cont_actor_rest, 0, sizeof p->cont_actor_rest);
    if (sc.best_slot != NONE) {
        size_t ci = cidx[sc.best_slot >> 1], side = sc.best_slot & 1;
        origin_id = cand[ci].open_id;
        (void)cont_extract_multi_tiered(cf, m, p->prev_clause_returned, p->prev_clause_op, bnd_sym,
                                        ci, cand + ci, side, true, &ops, p->cont_actor_end, &p->cont_actor_rest);
    }
    cf->last_trace.act_hit = ops.act_hit;
    cf->last_trace.op_cnt = ops.best_op_cnt;
    cf->last_trace.dest_cnt = ops.best_dest_cnt;
    cf->last_trace.op_conf = ops.total_conf;
    cf->last_trace.dest_conf = ops.n_ops ? ops.dconf[0] : 0;

    cf->cont_admitted++;
    p->cont_phase = CF_CONT_ACTOR;
    p->cont_origin = origin_id;
    p->cont_actor = sc.best_reg;
    place_load_cont_ops(p, &ops);
    p->cont_pos = 0;
    p->cont_actor_conf = sc.best_conf;
    p->cont_rem = sc.best_conf;
    p->active_reg = sc.best_reg;
    p->active_pos = 0;
    p->remaining = sc.best_conf;
    memcpy(p->active_end, p->cont_actor_end, sizeof p->active_end);
    p->active_rest = p->cont_actor_rest;
    memset(p->active_exit, 0, sizeof p->active_exit);
    return true;
}

static bool recondition_cont_on_actor(CausalFaces *cf, CausalPlace *p, size_t actor_reg) {
    if (cf->cont_mode != CF_CONT_MODE_JOINT || !p->snap_valid || !p->snap_n_cand || actor_reg == NONE) return false;
    size_t m = p->snap_n_cand, match_i = NONE, match_side = 0, hits = 0, compat_mask = 0;
    for (size_t i = 0; i < m; i++) {
        const ContSnapCand *c = p->snap_cand + i;
        if (!open_id_has_live(p, c->open_id)) continue;
        size_t sc = cont_slot_of(i, m);
        if (actor_reg == c->role_a && actor_reg != c->role_b) {
            match_i = i, match_side = 0, hits++;
            if (sc != NONE) compat_mask |= (size_t)1 << (sc << 1);
        } else if (actor_reg == c->role_b && actor_reg != c->role_a) {
            match_i = i, match_side = 1, hits++;
            if (sc != NONE) compat_mask |= (size_t)1 << ((sc << 1) | 1);
        }
    }
    if (!hits) return false;
    if (hits > 1) {
        size_t fid = cont_front_best(cf, p->snap_cand, m, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym, NULL);
        bool resolved = false;
        if (fid != NONE && compat_mask) {
            const CausalContFront *front = cf->cont_fronts + fid;
            size_t cidx[CF_CONT_SLOTS];
            size_t k = cont_canon_cands(m, cidx);
            size_t dom_s = NONE, dom_c = 0, tot_c = 0;
            for (size_t s = 0; s < (k << 1); s++) {
                if (!(compat_mask & ((size_t)1 << s))) continue;
                size_t c = front->lower_slot[s];
                tot_c += c;
                if (c > dom_c) dom_c = c, dom_s = s;
                else if (c == dom_c) dom_s = NONE;
            }
            if (dom_s != NONE && dom_c >= CF_MIN_OBS && dom_c * (1 + 1) > tot_c)
                match_i = cidx[dom_s >> 1], match_side = dom_s & 1, resolved = true;
        }
        /* Witnessed continuation refinement (Phase14ScalingProofs.lean: witnessed_recond_resolves_unique_and_abstains_tie):
         * when dual-role tokens create spurious open pairs sharing actor_reg, select the unique pair
         * backed by a strictly dominant witnessed continuation action and abstain on symmetric ties. */
        if (!resolved) {
            size_t best_i = NONE, best_side = 0, best_hit = 0, sec_hit = 0;
            size_t best_op = NONE, best_dest = NONE;
            bool best_has_dest = false;
            for (size_t i = 0; i < m; i++) {
                const ContSnapCand *c = p->snap_cand + i;
                if (!open_id_has_live(p, c->open_id)) continue;
                size_t side = NONE;
                if (actor_reg == c->role_a && actor_reg != c->role_b) side = 0;
                else if (actor_reg == c->role_b && actor_reg != c->role_a) side = 1;
                if (side == NONE) continue;
                ContOpSet to;
                size_t t_ae[CF_END_KINDS];
                if (!cont_extract_multi_tiered(cf, m, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym,
                                               i, c, side, false, &to, t_ae, NULL) || !to.act_hit)
                    continue;
                size_t t_op = to.n_ops ? to.op_id[0] : NONE, t_dest = to.n_ops ? to.dest[0] : NONE;
                bool t_hd = t_dest != NONE;
                if (best_has_dest && !t_hd) continue;
                if (t_hd && !best_has_dest) {
                    best_has_dest = true, best_hit = to.act_hit, sec_hit = 0;
                    best_i = i, best_side = side, best_op = t_op, best_dest = t_dest;
                } else if (to.act_hit > best_hit) {
                    if (best_i != NONE && (t_op != best_op || t_dest != best_dest) && best_hit > sec_hit)
                        sec_hit = best_hit;
                    best_hit = to.act_hit, best_i = i, best_side = side, best_op = t_op, best_dest = t_dest;
                } else if ((t_op != best_op || t_dest != best_dest) && to.act_hit > sec_hit) {
                    sec_hit = to.act_hit;
                }
            }
            if (best_i == NONE || best_hit <= sec_hit * (1 + 1)) return false;
            match_i = best_i, match_side = best_side;
        }
    }
    ContOpSet ops;
    if (!cont_extract_multi_tiered(cf, m, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym,
                                   match_i, p->snap_cand + match_i, match_side, false, &ops, p->cont_actor_end, &p->cont_actor_rest))
        return false;
    cf->cont_reconditioned++;
    cf->last_trace = (CausalContTrace){
        CF_CONT_RES_ADMITTED, 0, 0, ops.act_hit, ops.best_op_cnt, ops.best_dest_cnt,
        causal_gate_theta(&cf->cont_gate), 0, ops.total_conf, ops.n_ops ? ops.dconf[0] : 0
    };
    p->cont_phase = CF_CONT_OP;
    p->cont_origin = p->snap_cand[match_i].open_id;
    p->cont_actor = actor_reg;
    place_load_cont_ops(p, &ops);
    p->cont_pos = 0;
    p->cont_rem = ops.total_conf;
    return true;
}

/* Zero-shot transverse functional equivalence: determine whether a CosetAtlas leaf is strictly
 * an operator functional class (majority operator mass among its emitted members in cf->lex),
 * cached O(1) per cosets.generation. */
static bool coset_is_op_class(CausalFaces *cf, size_t cid) {
    if (!cf->h || cid >= cf->h->cosets.n_cosets || cf->h->cosets.n_cosets <= 1) return false;
    const CosetAtlas *ca = &cf->h->cosets;
    if (cf->coset_op_gen != ca->generation || cf->coset_op_cap < ca->n_cosets) {
        size_t nc = ca->n_cosets;
        cf->coset_op_cls = resized(cf->coset_op_cls, nc + 1, sizeof *cf->coset_op_cls);
        cf->coset_op_cap = nc;
        cf->coset_op_gen = ca->generation;
        for (size_t c = 0; c < nc; c++) {
            size_t op_w = 0, car_w = 0;
            size_t e0 = ca->emit_off[c], e1 = ca->emit_off[c + 1];
            for (size_t e = e0; e < e1; e++) {
                size_t u = ca->emit_unit[e], w = ca->emit_cnt[e];
                size_t len = holarchy_spell(cf->h, 0, u, NULL, 0);
                if (!len || len >= CF_MAX_WORD) continue;
                size_t syms[CF_MAX_WORD];
                unsigned char bytes[CF_MAX_WORD];
                holarchy_spell(cf->h, 0, u, syms, len);
                bool ok = true;
                for (size_t i = 0; i < len; i++) {
                    if (syms[i] >= CF_BYTES) { ok = false; break; }
                    bytes[i] = (unsigned char)syms[i];
                }
                if (!ok) continue;
                bool is_c = false, is_o = false, is_g = false;
                classify_word(cf, bytes, len, false, &is_c, &is_o, &is_g);
                if (is_o && !is_c) op_w += w;
                else if (is_c && !is_o) car_w += w;
            }
            cf->coset_op_cls[c] = op_w > car_w;
        }
    }
    return cf->coset_op_cls[cid];
}

static size_t clause_online_coset(const CausalFaces *cf, const CausalPlace *p, size_t idx) {
    if (!cf->h || cf->h->cosets.n_cosets <= 1) return NONE;
    size_t lctx[1 + 1], rctx[1 + 1 + 1], nl = 0, nr_c = 0;
    if (idx >= 1 + 1 && p->clause[idx - 1 - 1].unit_id != NONE) lctx[nl++] = p->clause[idx - 1 - 1].unit_id;
    if (idx >= 1 && p->clause[idx - 1].unit_id != NONE) lctx[nl++] = p->clause[idx - 1].unit_id;
    for (size_t k = 1; k <= 1 + 1 + 1 && idx + k < p->n_clause; k++)
        if (p->clause[idx + k].unit_id != NONE) rctx[nr_c++] = p->clause[idx + k].unit_id;
    return coset_assign_online(&cf->h->cosets, lctx, nl, rctx, nr_c, NULL, 0);
}

static void step_token_pre(CausalFaces *cf, CausalPlace *p, CausalTok tok, bool clause_end, bool learn, const CausalPre *pr) {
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

    /* Select the clause's governing relation operator: prefer the first non-glue operator strictly
     * between opening carriers (capturing dual-role content verbs like gave/sold/spoke/met at 1 GiB+
     * scale; Phase14ScalingProofs.lean: dual_role_verb_at_1gib_scale), falling back to non-glue, glue, or any op. */
    size_t first_car = NONE, last_car = 0;
    for (size_t j = 0; j < p->n_clause; j++) {
        if (!p->clause[j].is_carrier) continue;
        if (first_car == NONE) first_car = j;
        last_car = j;
    }
    size_t clause_op = NONE, clause_op_ng = NONE, clause_op_glue = NONE, clause_op_fb = NONE;
    for (size_t j = 0; j < p->n_clause; j++) {
        if (!p->clause[j].is_op) continue;
        if (!p->clause[j].is_glue) {
            if (first_car != NONE && j > first_car && j < last_car && clause_op == NONE)
                clause_op = p->clause[j].op_id;
            if (clause_op_ng == NONE) clause_op_ng = p->clause[j].op_id;
        } else if (clause_op_glue == NONE) {
            clause_op_glue = p->clause[j].op_id;
        }
        if (clause_op_fb == NONE) clause_op_fb = p->clause[j].op_id;
    }
    if (clause_op == NONE) clause_op = clause_op_ng != NONE ? clause_op_ng :
                                       clause_op_glue != NONE ? clause_op_glue : clause_op_fb;
    if (learn && p->n_clause) observe_cont_clause_pre(cf, p, pr);

    /* Zero-shot operator-coset recognition: an unseen interior token surrounded by bilateral
     * anchor flanks belonging strictly to an operator coset (e.g. unseen verb "handed" before
     * "the book to") acts as an operator of that coset, NOT a spurious entity carrier. */
    if (cf->h && cf->h->cosets.n_cosets > 1 && p->n_clause > 1 + 1) {
        for (size_t j = 1; j + 1 < p->n_clause; j++) {
            if (!p->clause[j].is_carrier || p->clause[j].is_op) continue;
            size_t u = p->clause[j].unit_id;
            if (u != NONE && coset_of(&cf->h->cosets, u) != NONE) continue;
            size_t cid = clause_online_coset(cf, p, j);
            if (cid != NONE && coset_is_op_class(cf, cid)) p->clause[j].is_carrier = false;
        }
    }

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
        push_face_inline(cf, p, true, false, fseq, flen, 1, p->clause[rpos[r]].reg_id, NONE, u_oid, cid, NONE, learn);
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
                size_t open_coset = NONE;
                if (cf->h && cf->h->cosets.n_cosets > 1 && rpos[a] + 1 < rpos[b]) {
                    size_t hidx = rpos[a] + 1;
                    size_t hu = p->clause[hidx].unit_id;
                    size_t cid = hu != NONE ? coset_of(&cf->h->cosets, hu) : NONE;
                    if (cid == NONE) cid = clause_online_coset(cf, p, hidx);
                    if (cid != NONE) open_coset = coset_tag_of(&cf->h->cosets, cid);
                }
                size_t b_oid = shared_oid != NONE ? shared_oid : p->next_open_id++;
                push_face_inline(cf, p, false, from_ret, fseq, fl, span, ra, rb, b_oid, cid, open_coset, learn);
            }
        }
    }
    if (p->n_clause) {
        p->prev_clause_op = clause_op;
        p->prev_clause_returned = p->cur_clause_returned;
    }
    p->cur_clause_returned = false;
    p->n_dis = 0;
    p->snap_valid = p->snap_quoted = p->snap_voted = p->cont_tried = false;
    p->snap_n_cand = p->snap_n_act = 0;
    p->snap_actor_reg = p->snap_op_id = p->snap_dest_reg = NONE;
    p->cont_phase = CF_CONT_IDLE;
    p->active_reg = NONE;
    p->cont_n_ops = p->cont_op_other_w = p->cont_last_wave = 0;
    p->clause_tick++;
    p->n_clause = 0;
}

static void step_token(CausalFaces *cf, CausalPlace *p, CausalTok tok, bool clause_end, bool learn) {
    step_token_pre(cf, p, tok, clause_end, learn, NULL);
}

static void update_prefix_stats(CausalFaces *cf, const unsigned char *w, size_t wlen,
                                bool after_rest, size_t skip, size_t lead_end,
                                size_t sid_pre, size_t sid2_pre) {
    if (wlen <= 1) return;
    bool bw[CF_MAX_WORD];
    for (size_t i = 0; i < wlen; i++) bw[i] = causal_is_boundary_prefix(cf, w[i]);
    size_t c0 = w[0], pc_chk = NONE;
    bool pc_was = false;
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
                pc_chk = pc, pc_was = causal_is_boundary_prefix(cf, pc);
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
    bool flip = pc_chk != NONE && causal_is_boundary_prefix(cf, pc_chk) != pc_was;
    for (size_t i = 0; i < wlen && !flip; i++) flip = causal_is_boundary_prefix(cf, w[i]) != bw[i];
    if (flip) cf->bnd_gen++;
}

static void classify_lex_id(const CausalFaces *cf, const unsigned char *w, size_t len, size_t id,
                            bool *is_carrier, bool *is_op, bool *is_glue) {
    *is_carrier = true, *is_op = false, *is_glue = false;
    const Registers *r = cf->reg;
    if (!r || !len) { *is_carrier = false; return; }
    if (len == 1 && w[0] < r->kinds && r->sep && r->sep[w[0]]) {
        *is_carrier = false, *is_op = true, *is_glue = true;
        return;
    }
    size_t c = id != NONE ? cf->lex_n[id] : 0, N = cf->total_words;
    if (!c || !N) return;
    if ((CausalWide)c * ((size_t)1 << (HOLD_FRACTION >> 1)) >= N) {
        *is_carrier = false, *is_op = true, *is_glue = true;
        return;
    }
    if ((CausalWide)c * c * c >= N) *is_op = true;
}

static void flush_word_pre(CausalFaces *cf, CausalPlace *p, size_t end_kind, size_t end_sym, bool learn, const CausalPre *pr) {
    if (!p->word_len) return;
    unsigned char w[CF_MAX_WORD];
    size_t wlen = p->word_len;
    bool after_rest = p->word_after_rest;
    p->word_len = 0, p->word_after_rest = false;
    memcpy(w, p->word, wlen);

    if (learn) cf->words_seen++;
    bool use_pr = pr && pr->has_word && cf->bnd_gen == pr->pre_bnd_gen;
    bool at_boundary = use_pr ? pr->at_boundary : (after_rest || (!p->n_clause && !p->clause_tick));
    size_t skip = 0;
    if (use_pr) skip = pr->skip;
    else if (at_boundary)
        while (skip + 1 < wlen && causal_is_boundary_prefix(cf, w[skip])) skip++;
    const unsigned char *cw = w + skip;
    size_t clen = wlen - skip;

    size_t lead_end = 1;
    if (use_pr) lead_end = pr->lead_end;
    else while (lead_end < wlen && ((size_t)w[lead_end] == (size_t)w[0] || causal_is_boundary_prefix(cf, w[lead_end]))) lead_end++;
    bool lex_ok = use_pr && cf->lex.n_nodes == pr->snap_lex_n;
    size_t sid_pre = NONE, sid2_pre = NONE;
    if (learn && after_rest && wlen > 1 && lead_end < wlen)
        sid_pre = use_pr && (pr->sid_pre != NONE || lex_ok) ? pr->sid_pre : lex_find_id(cf, w + lead_end, wlen - lead_end);
    if (learn && after_rest && lead_end == 1 && wlen > 1 + 1 && sid_pre == NONE &&
        !cf->mid_seen[w[0]] && !cf->mid_seen[w[1]])
        sid2_pre = use_pr && (pr->sid2_pre != NONE || lex_ok) ? pr->sid2_pre : lex_find_id(cf, w + 1 + 1, wlen - (1 + 1));

    size_t lit_reg = use_pr ? pr->lit_reg : reg_find(p, w, wlen);
    bool lit_confirmed = use_pr ? pr->lit_confirmed : (lit_reg != NONE && p->rmid && (size_t)p->rmid[lit_reg] != 0);
    bool use_proj = use_pr ? pr->use_proj : (skip && !lit_confirmed);
    const unsigned char *ew = use_proj ? cw : w;
    size_t elen = use_proj ? clen : wlen;

    bool pre_car = false, pre_op = false, pre_glue = false;
    size_t ew_lex_id = use_pr && (pr->ew_lex_id != NONE || lex_ok) ? pr->ew_lex_id : lex_find_id(cf, ew, elen);
    if (use_pr) classify_lex_id(cf, ew, elen, ew_lex_id, &pre_car, &pre_op, &pre_glue);
    else classify_word(cf, ew, elen, false, &pre_car, &pre_op, &pre_glue);
    size_t pre_reg = NONE;
    if (pre_car) {
        if (use_pr && pr->pre_car) pre_reg = pr->pre_reg;
        else {
            pre_reg = lit_confirmed ? lit_reg : (use_proj ? reg_find(p, cw, clen) : lit_reg);
            if (pre_reg == NONE && use_proj) pre_reg = lit_reg;
        }
    }
    if (learn && (pre_car || pre_op) && p->n_open && p->n_regs && p->n_clause) {
        if (pre_car) cf->words_eligible++;
        if (use_pr && pr->has_obs && pre_car == pr->pre_car && pre_op == pr->pre_op)
            observe_arrival_pre(cf, p, pre_car ? pre_reg : NONE, end_kind, end_sym, pr);
        else observe_arrival(cf, p, pre_car ? pre_reg : NONE, end_kind, end_sym);
    }

    bool is_car = pre_car, is_op = pre_op, is_glue = pre_glue;
    if (learn) {
        if (ew_lex_id != NONE && cf->reg && elen &&
            !(elen == 1 && ew[0] < cf->reg->kinds && cf->reg->sep && cf->reg->sep[ew[0]])) {
            cf->lex_n[ew_lex_id]++, cf->total_words++;
            classify_lex_id(cf, ew, elen, ew_lex_id, &is_car, &is_op, &is_glue);
        } else classify_word(cf, ew, elen, true, &is_car, &is_op, &is_glue);
        update_prefix_stats(cf, w, wlen, after_rest, skip, lead_end, sid_pre, sid2_pre);
    }
    size_t reg_id = NONE;
    if (is_car) {
        if (lit_confirmed) reg_id = lit_reg;
        else if (use_pr && pr->pre_car) reg_id = pr->ew_reg != NONE ? pr->ew_reg : reg_append(p, ew, elen);
        else reg_id = reg_intern(p, ew, elen);
        if (!at_boundary && reg_id < p->n_regs && p->rmid) p->rmid[reg_id] = 1;
    }
    size_t op_id = NONE;
    if (is_op) op_id = use_pr && pr->pre_op && pr->ew_op_id != NONE ? pr->ew_op_id : op_intern(cf, ew, elen, learn);
    if (is_op && op_id == NONE) is_op = is_glue = false;
    if (!is_car && !is_op) return;
    if (!p->n_clause) {
        if (!p->snap_valid) freeze_cont_snap(cf, p, learn);
        p->snap_actor_reg = is_car ? reg_id : NONE;
        p->snap_actor_end = end_kind, p->snap_actor_sym = end_sym;
        p->snap_op_id = NONE, p->snap_op_end = CF_END_SPACE, p->snap_op_sym = NONE;
        p->snap_dest_reg = NONE, p->snap_dest_end = CF_END_REST, p->snap_dest_sym = NONE;
    } else if (p->snap_valid) {
        if (p->n_clause == 1 && p->snap_actor_reg != NONE && p->snap_op_id == NONE && is_op) {
            p->snap_op_id = op_id, p->snap_op_end = end_kind, p->snap_op_sym = end_sym;
        } else if (p->n_clause == 1 + 1 && p->snap_op_id != NONE && p->snap_dest_reg == NONE && is_car) {
            p->snap_dest_reg = reg_id, p->snap_dest_end = end_kind, p->snap_dest_sym = end_sym;
        }
    }
    size_t unit_id = NONE;
    if (cf->h && cf->h->n && cf->h->cosets.n_cosets > 1 && cf->h->lv[0].runs.n_nodes) {
        const Runs *R = &cf->h->lv[0].runs;
        size_t at = 0;
        for (size_t i = 0; i < elen && at != NONE; i++) at = runs_find(R, at, (size_t)ew[i]);
        if (at != NONE) unit_id = R->node[at].n;
    }
    step_token(cf, p, (CausalTok){reg_id, op_id, unit_id, is_car, is_op, is_glue}, false, learn);
}

static void flush_word(CausalFaces *cf, CausalPlace *p, size_t end_kind, size_t end_sym, bool learn) {
    flush_word_pre(cf, p, end_kind, end_sym, learn, NULL);
}

static bool step_cont_op(const CausalFaces *cf, CausalPlace *p, size_t sym) {
    const Registers *r = cf->reg;
    bool cont_op_done = false;
    if (p->cont_phase != CF_CONT_OP) return false;
    if (!p->cont_n_ops) { p->cont_phase = CF_CONT_IDLE; return false; }
    if (r->sep[sym] && !r->rest[sym]) {
        size_t win = NONE;
        for (size_t j = 0; j < p->cont_n_ops; j++) {
            size_t oid = p->cont_ops[j];
            if (oid < cf->op_cap && cf->op_len[oid] == p->cont_pos) { win = j; break; }
        }
        if (win != NONE) {
            p->cont_op = p->cont_ops[win], p->cont_dest = p->cont_op_dest[win];
            p->cont_dest_conf = p->cont_op_dconf[win];
            memcpy(p->cont_end, p->cont_dest_ends[win], sizeof p->cont_end);
            memcpy(p->cont_exit, p->cont_dest_exits[win], sizeof p->cont_exit);
            p->cont_rest = p->cont_dest_rests[win];
            cont_op_done = true;
        } else p->cont_phase = CF_CONT_IDLE, p->cont_n_ops = 0;
        return cont_op_done;
    }
    size_t kept = 0, f_sym = 0;
    bool got_f = false;
    for (size_t j = 0; j < p->cont_n_ops; j++) {
        size_t oid = p->cont_ops[j];
        size_t olen = oid < cf->op_cap ? cf->op_len[oid] : 0;
        const unsigned char *osp = olen ? cf->op_bytes + cf->op_off[oid] : NULL;
        if (!osp || p->cont_pos >= olen || (size_t)osp[p->cont_pos] != sym) continue;
        if (!got_f) f_sym = p->cont_op_flow[j], got_f = true;
        if (kept != j) {
            p->cont_ops[kept] = p->cont_ops[j], p->cont_op_w[kept] = p->cont_op_w[j];
            p->cont_op_flow[kept] = p->cont_op_flow[j], p->cont_op_dest[kept] = p->cont_op_dest[j];
            p->cont_op_dconf[kept] = p->cont_op_dconf[j];
            memcpy(p->cont_op_ends[kept], p->cont_op_ends[j], sizeof p->cont_op_ends[kept]);
            memcpy(p->cont_dest_ends[kept], p->cont_dest_ends[j], sizeof p->cont_dest_ends[kept]);
            memcpy(p->cont_dest_exits[kept], p->cont_dest_exits[j], sizeof p->cont_dest_exits[kept]);
            p->cont_op_rests[kept] = p->cont_op_rests[j];
            p->cont_dest_rests[kept] = p->cont_dest_rests[j];
        }
        kept++;
    }
    if (!kept) { p->cont_phase = CF_CONT_IDLE, p->cont_n_ops = 0; return false; }
    p->cont_n_ops = kept, p->cont_op = p->cont_ops[0], p->cont_pos++;
    if (p->cont_last_wave && p->cont_op_other_w && f_sym) {
        size_t nw = (size_t)((CausalWide)p->cont_op_other_w * f_sym / p->cont_last_wave);
        p->cont_op_other_w = nw ? nw : 1;
    }
    p->cont_last_wave = 0;
    size_t sum_w = 0, one = (size_t)1 << HOLD_FRACTION;
    for (size_t j = 0; j < kept; j++) sum_w += p->cont_op_w[j];
    size_t tot_w = sum_w + p->cont_op_other_w;
    size_t nr = tot_w ? (size_t)((CausalWide)sum_w * one / tot_w) : one - 1;
    p->cont_rem = nr < one ? nr : one - 1;
    return false;
}

static bool step_active_reg(const Registers *r, CausalPlace *p, size_t sym, bool *completed) {
    bool cont_actor_done = false;
    *completed = false;
    if (p->active_reg == NONE) return false;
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
            if (p->active_pos == len && r->sep[sym]) *completed = true;
            p->cont_phase = CF_CONT_IDLE;
        }
        p->active_reg = NONE;
    }
    return cont_actor_done;
}

static void commit_exits(CausalFaces *cf, CausalPlace *p, size_t sym) {
    const Registers *r = cf->reg;
    if (p->n_exit_pend) {
        size_t ek = exit_sym_kind(cf, r, sym);
        for (size_t i = 0; i < p->n_exit_pend; i++) {
            size_t lid = p->exit_law[i];
            if (lid < cf->n_laws) cf->laws[lid].exit_counts[p->exit_side[i]][ek]++;
        }
        p->n_exit_pend = 0;
    }
    if (p->n_cont_exit) {
        size_t ek = exit_sym_kind(cf, r, sym);
        for (size_t i = 0; i < p->n_cont_exit; i++) {
            size_t aid = p->cont_exit_act[i];
            if (p->cont_exit_gen[i] == cf->cont_gen && aid < cf->n_cont_acts)
                cf->cont_acts[aid].dest_exit[p->cont_exit_slot[i]][ek]++;
        }
        p->n_cont_exit = 0;
    }
}

static void feed_sep_tail(CausalFaces *cf, CausalPlace *p, size_t sym, bool learn,
                          bool cont_actor_done, bool cont_op_done, const CausalPre *pr) {
    const Registers *r = cf->reg;
    bool is_rest = r->rest[sym];
    if (cont_actor_done && !is_rest) {
        if (p->n_clause == 1 && p->clause[0].is_carrier && p->clause[0].reg_id == p->cont_actor &&
            p->cont_n_ops && p->cont_op_conf)
            p->cont_phase = CF_CONT_OP, p->cont_pos = 0, p->cont_rem = p->cont_op_conf;
        else p->cont_phase = CF_CONT_IDLE, p->cont_n_ops = 0;
    } else if (cont_op_done && !is_rest) {
        p->cont_n_ops = 0;
        if (p->cont_dest != NONE && p->cont_dest < p->n_regs && p->cont_dest_conf &&
            open_id_has_live(p, p->cont_origin)) {
            p->cont_phase = CF_CONT_DEST;
            p->active_reg = p->cont_dest, p->active_pos = 0, p->remaining = p->cont_dest_conf;
            memcpy(p->active_end, p->cont_end, sizeof p->active_end);
            memcpy(p->active_exit, p->cont_exit, sizeof p->active_exit);
            p->active_rest = p->cont_rest;
        } else p->cont_phase = CF_CONT_IDLE;
    }
    /* Read cached bracket snapshot r->said[sym] (1 opens, 2 closes) so DeferredHear is 100% race-free */
    size_t brk = r->said ? r->said[sym] : 0;
    if (brk == 1) p->open_brk++;
    else if (brk == 1 + 1 && p->open_brk) p->open_brk--;
    if (is_rest) {
        step_token_pre(cf, p, (CausalTok){NONE, NONE, NONE, false, false, false}, true, learn, pr);
        p->open_brk = 0;
        /* Only a repeated identical rest (e.g. \n\n or ..) resets the passage;
         * distinct rests such as .\n preserve openings and registers across line breaks. */
        if (p->prev_rest && sym == p->prev_rest_sym) causal_censor_place(cf, p, learn), place_reset(p);
        else p->prev_rest = true, p->prev_rest_sym = sym;
    } else if (sym != r->space) {
        p->prev_rest = false, p->prev_rest_sym = NONE;
        unsigned char b = (unsigned char)sym;
        if (brk == 1 || brk == 1 + 1 || p->open_brk) {
            size_t oid = op_intern(cf, &b, 1, learn);
            if (oid != NONE) step_token(cf, p, (CausalTok){NONE, oid, NONE, false, true, true}, false, learn);
        } else step_token_pre(cf, p, (CausalTok){NONE, NONE, NONE, false, false, false}, true, learn, pr);
    } else p->prev_rest = false;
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
    if (learn && (p->n_exit_pend || p->n_cont_exit)) commit_exits(cf, p, sym);
    if (p->exit_armed) p->exit_armed = false;
    bool cont_op_done = step_cont_op(cf, p, sym);
    bool completed = false;
    bool cont_actor_done = step_active_reg(r, p, sym, &completed);
    if (completed) cf->cont_completed++;
    if (r->sep[sym]) {
        flush_word(cf, p, sep_end_kind(r, sym), sym, learn);
        feed_sep_tail(cf, p, sym, learn, cont_actor_done, cont_op_done, NULL);
    } else {
        if (!p->word_len) {
            bool ar = p->prev_rest;
            size_t passage_cap = (size_t)1 << ((HOLD_FRACTION >> 1) + 1 + 1 + 1);
            if (p->rbytes_n > passage_cap) causal_censor_place(cf, p, learn), place_reset(p);
            p->word_after_rest = ar;
            if (!p->n_clause && !p->snap_valid) freeze_cont_snap(cf, p, learn);
        }
        p->prev_rest = false, p->prev_rest_sym = NONE;
        if (p->word_len < CF_MAX_WORD) p->word[p->word_len++] = (unsigned char)sym;
    }
}

static bool quote_pre_clean(const CausalFaces *cf, const CausalPre *pr) {
    if (!pr->has_quote || !pr->has_fids) return false;
    bool fok = cf->cont_fidx.n_nodes == pr->snap_fidx_n;
    size_t gen = cf->moment_gen, fcap = cf->front_stamp_cap;
    const size_t *fst = cf->front_stamp;
    if (pr->quote_fid != NONE && (pr->quote_fid >= fcap || fst[pr->quote_fid] == gen)) return false;
    for (size_t k = 0; k < pr->quote_tier_idx; k++) {
        size_t fid = pr->fids[k];
        if (fid != NONE) {
            if (fid >= fcap || fst[fid] == gen) return false;
        } else if (!fok) {
            return false;
        }
    }
    return true;
}

static void apply_quote_pre(CausalPlace *p, const CausalPre *pr) {
    p->snap_quoted = true;
    p->snap_voted = pr->quote_voted;
    p->snap_n_act = pr->quote_n_act;
    for (size_t g = 0; g < pr->quote_n_act; g++) {
        p->snap_act_reg[g] = pr->quote_act_reg[g];
        p->snap_act_rel[g] = pr->quote_act_rel[g];
        p->snap_act_pre[g] = pr->quote_act_pre[g];
    }
    p->snap_out_rel = pr->quote_out_rel, p->snap_out_pre = pr->quote_out_pre;
    p->snap_unc_rel = pr->quote_unc_rel, p->snap_unc_pre = pr->quote_unc_pre;
}

static void act_push(CausalFaces *cf, size_t core, size_t idx) {
    if (cf->act_n[core] >= cf->act_cap[core]) {
        size_t cap = room_past(cf->act_n[core] + 1);
        cf->act_idx[core] = resized(cf->act_idx[core], cap, sizeof *cf->act_idx[core]);
        cf->act_cap[core] = cap;
    }
    cf->act_idx[core][cf->act_n[core]++] = idx;
}

void causal_snap(CausalFaces *cf) {
    cf->snap_apart = cf->enabled && cf->reg && cf->reg->any && cf->reg->kinds;
    if (!cf->snap_apart) return;
    runs_column(&cf->lex), runs_column(&cf->op_trie), runs_column(&cf->frames);
    runs_column(&cf->law_idx), runs_column(&cf->cont_fidx), runs_column(&cf->cont_aidx);
    cf->snap_lex_n = cf->lex.n_nodes, cf->snap_ops_n = cf->op_trie.n_nodes;
    cf->snap_frames_n = cf->frames.n_nodes, cf->snap_laws_n = cf->law_idx.n_nodes;
    cf->snap_fidx_n = cf->cont_fidx.n_nodes, cf->snap_aidx_n = cf->cont_aidx.n_nodes;
    bf_clear(&cf->frame_born), bf_clear(&cf->law_born), bf_clear(&cf->front_born), bf_clear(&cf->act_born);
    if (++cf->moment_gen == 0) {
        if (cf->law_stamp && cf->law_stamp_cap) memset(cf->law_stamp, 0, cf->law_stamp_cap * sizeof *cf->law_stamp);
        if (cf->front_stamp && cf->front_stamp_cap) memset(cf->front_stamp, 0, cf->front_stamp_cap * sizeof *cf->front_stamp);
        cf->moment_gen = 1;
    }
    if (cf->n_laws > cf->law_stamp_cap) {
        size_t was = cf->law_stamp_cap;
        cf->law_stamp = resized(cf->law_stamp, cf->laws_cap, sizeof *cf->law_stamp);
        memset(cf->law_stamp + was, 0, (cf->laws_cap - was) * sizeof *cf->law_stamp);
        cf->law_stamp_cap = cf->laws_cap;
    }
    if (cf->n_cont_fronts > cf->front_stamp_cap) {
        size_t was = cf->front_stamp_cap;
        cf->front_stamp = resized(cf->front_stamp, cf->cont_fronts_cap, sizeof *cf->front_stamp);
        memset(cf->front_stamp + was, 0, (cf->cont_fronts_cap - was) * sizeof *cf->front_stamp);
        cf->front_stamp_cap = cf->cont_fronts_cap;
    }
    size_t *tab = cf_exp2_tab(cf);
    if (!cf->gate.theta_valid) cf->gate.theta_cache = causal_gate_theta_raw_tab(&cf->gate, tab), cf->gate.theta_valid = true;
    if (!cf->cont_gate.theta_valid) cf->cont_gate.theta_cache = causal_gate_theta_raw_tab(&cf->cont_gate, tab), cf->cont_gate.theta_valid = true;
    size_t shards = cf->h ? crew_size(cf->h->hold.crew) : 1;
    if (!shards) shards = 1;
    if (shards > cf->n_shards) {
        size_t was = cf->n_shards;
        cf->act_idx = resized(cf->act_idx, shards, sizeof *cf->act_idx);
        cf->act_n = resized(cf->act_n, shards, sizeof *cf->act_n);
        cf->act_cap = resized(cf->act_cap, shards, sizeof *cf->act_cap);
        cf->shard_elig = resized(cf->shard_elig, shards, sizeof *cf->shard_elig);
        for (size_t c = was; c < shards; c++) cf->act_idx[c] = NULL, cf->act_n[c] = cf->act_cap[c] = cf->shard_elig[c] = 0;
        cf->n_shards = shards;
    }
    for (size_t c = 0; c < cf->n_shards; c++) cf->act_n[c] = 0, cf->shard_elig[c] = 0;
    cf->act_ready = cf->act_idx != NULL && cf->n_shards > 0;
}

static void causal_hear_at_impl(CausalFaces *cf, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to, size_t core, bool use_act) {
    const Registers *r = cf->reg;
    (void)n;
    if (!cf->snap_apart) return;
    size_t elig = 0;
    CausalScoreBuf sc = {0};
    size_t passage_cap = (size_t)1 << ((HOLD_FRACTION >> 1) + 1 + 1 + 1);
    for (size_t i = from; i < to; i++) {
        CausalPlace *p = cf->places + place[i];
        CausalPre *pr = &p->pre;
        size_t s = sym[i];
        pr->active = true, pr->elig = pr->need_censor = pr->need_quote = pr->pre_snapped = pr->is_sep = false;
        pr->cont_op_done = pr->cont_actor_done = pr->inc_cont_completed = false;
        pr->has_word = pr->has_obs = pr->has_score = pr->pre_voted = pr->has_fids = pr->has_aids = false;
        pr->has_quote = pr->quote_voted = false;
        pr->pre_bnd_gen = cf->bnd_gen;
        if (!r || !r->any || s - r->others < r->n_others || s >= r->kinds) {
            p->apart = true, p->active_reg = NONE, p->exit_armed = false, p->n_exit_pend = 0;
            if (use_act) pr->active = false;
            continue;
        }
        pr->elig = true, p->apart = false, elig++;
        if (p->exit_armed) p->exit_armed = false;
        pr->cont_op_done = step_cont_op(cf, p, s);
        pr->cont_actor_done = step_active_reg(r, p, s, &pr->inc_cont_completed);
        if (!r->sep[s]) {
            if (!p->word_len) {
                if (p->rbytes_n > passage_cap) {
                    pr->need_censor = true;
                    if (use_act) act_push(cf, core, i);
                    continue;
                }
                p->word_after_rest = p->prev_rest;
                if (!p->n_clause && !p->snap_valid) {
                    freeze_cont_snap_pre(cf, p, false, pr);
                    if (p->snap_valid && cf->cont_mode != CF_CONT_MODE_OFF) {
                        resolve_fids(cf, p, pr);
                        ContScore qsc;
                        score_cont_frontier_pre(cf, p->snap_cand, p->snap_n_cand, p->snap_post_ret, p->snap_prev_op, p->snap_bnd_sym,
                                                &qsc, pr->fids, pr->snap_fidx_n, false, &pr->quote_tier_idx);
                        pr->has_quote = true, pr->quote_fid = qsc.front_id;
                        pr->quote_voted = qsc.voted, pr->quote_n_act = qsc.n_act;
                        for (size_t g = 0; g < qsc.n_act; g++) {
                            pr->quote_act_reg[g] = qsc.act_reg[g];
                            pr->quote_act_rel[g] = qsc.act_rel[g];
                            pr->quote_act_pre[g] = qsc.act_pre[g];
                        }
                        pr->quote_out_rel = qsc.out_rel, pr->quote_out_pre = qsc.out_pre;
                        pr->quote_unc_rel = qsc.unc_rel, pr->quote_unc_pre = qsc.unc_pre;
                    }
                    pr->pre_snapped = true, pr->need_quote = p->snap_valid;
                    pr->pre_epoch = cf->cont_epoch, pr->pre_gen = cf->cont_gen, pr->pre_gate_eps = cf->cont_gate.episodes;
                }
            }
            p->prev_rest = false, p->prev_rest_sym = NONE;
            if (p->word_len < CF_MAX_WORD) p->word[p->word_len++] = (unsigned char)s;
            if (use_act) {
                if (pr->pre_snapped || p->n_exit_pend || p->n_cont_exit) act_push(cf, core, i);
                else pr->active = false;
            }
            continue;
        }
        pr->is_sep = true, pr->end_kind = sep_end_kind(r, s);
        if (use_act) act_push(cf, core, i);
        if (p->word_len) {
            pr->has_word = true;
            const unsigned char *w = p->word;
            size_t wlen = p->word_len;
            bool after_rest = p->word_after_rest;
            pr->at_boundary = after_rest || (!p->n_clause && !p->clause_tick);
            pr->skip = 0;
            if (pr->at_boundary)
                while (pr->skip + 1 < wlen && causal_is_boundary_prefix(cf, w[pr->skip])) pr->skip++;
            pr->lead_end = 1;
            while (pr->lead_end < wlen && ((size_t)w[pr->lead_end] == (size_t)w[0] || causal_is_boundary_prefix(cf, w[pr->lead_end]))) pr->lead_end++;
            pr->sid_pre = after_rest && wlen > 1 && pr->lead_end < wlen ? lex_find_id(cf, w + pr->lead_end, wlen - pr->lead_end) : NONE;
            pr->sid2_pre = after_rest && pr->lead_end == 1 && wlen > 1 + 1 && pr->sid_pre == NONE &&
                !cf->mid_seen[w[0]] && !cf->mid_seen[w[1]] ? lex_find_id(cf, w + 1 + 1, wlen - (1 + 1)) : NONE;
            pr->lit_reg = reg_find(p, w, wlen);
            pr->lit_confirmed = pr->lit_reg != NONE && p->rmid && (size_t)p->rmid[pr->lit_reg] != 0;
            pr->use_proj = pr->skip && !pr->lit_confirmed;
            const unsigned char *ew = pr->use_proj ? w + pr->skip : w;
            size_t elen = pr->use_proj ? wlen - pr->skip : wlen;
            pr->ew_lex_id = lex_find_id(cf, ew, elen);
            classify_lex_id(cf, ew, elen, pr->ew_lex_id, &pr->pre_car, &pr->pre_op, &pr->pre_glue);
            pr->pre_reg = pr->ew_reg = NONE;
            if (pr->pre_car) {
                if (pr->lit_confirmed) pr->ew_reg = pr->pre_reg = pr->lit_reg;
                else {
                    pr->ew_reg = pr->use_proj ? reg_find(p, w + pr->skip, wlen - pr->skip) : pr->lit_reg;
                    pr->pre_reg = pr->ew_reg != NONE ? pr->ew_reg : (pr->use_proj ? pr->lit_reg : NONE);
                }
            }
            pr->ew_op_id = pr->pre_op ? op_intern(cf, ew, elen, false) : NONE;
            pr->snap_lex_n = cf->lex.n_nodes, pr->snap_ops_n = cf->op_trie.n_nodes;
            if ((pr->pre_car || pr->pre_op) && p->n_open && p->n_regs && p->n_clause) {
                pre_observe_arrival(cf, p, pr);
                pr->score_pre_reg = pr->pre_car ? pr->pre_reg : NONE;
                (void)score_place_dist_pre(cf, p, pr, &sc, NULL, &pr->pre_p_rel, &pr->pre_p_pre,
                                           pr->score_pre_reg, &pr->pre_voted, NULL, NULL, NULL, 0, NULL, NULL, NULL);
                pr->has_score = true;
            }
        }
        if (p->snap_valid && p->snap_n_cand && cf->cont_mode != CF_CONT_MODE_OFF) {
            resolve_fids(cf, p, pr);
            size_t brk = r->said ? r->said[s] : 0;
            bool ends_c = r->rest[s] || (s != r->space && brk != 1 && brk != 1 + 1 && !p->open_brk);
            if (!pr->has_word && ends_c && p->snap_actor_reg != NONE) resolve_aids(cf, p, pr);
        }
    }
    scbuf_free(&sc);
    if (use_act) cf->shard_elig[core] += elig;
}

void causal_hear_at_core(CausalFaces *cf, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to, size_t core) {
    bool use_act = cf->act_ready && core < cf->n_shards;
    causal_hear_at_impl(cf, n, place, sym, from, to, core, use_act);
}

static void causal_hear_at(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to) {
    CausalFaces *cf = self;
    cf->act_ready = false;
    causal_hear_at_impl(cf, n, place, sym, from, to, 0, false);
}

static void causal_rest_active_one(CausalFaces *cf, CausalPlace *p, size_t sym) {
    CausalPre *pr = &p->pre;
    pr->active = false;
    if (p->n_exit_pend || p->n_cont_exit) commit_exits(cf, p, sym);
    if (!pr->is_sep) {
        if (pr->need_censor) {
            causal_censor_place(cf, p, true), place_reset(p);
            p->word_after_rest = false;
            if (!p->n_clause && !p->snap_valid) freeze_cont_snap(cf, p, true);
            p->prev_rest = false, p->prev_rest_sym = NONE;
            if (p->word_len < CF_MAX_WORD) p->word[p->word_len++] = (unsigned char)sym;
            return;
        }
        if (pr->pre_snapped) {
            if (cf->cont_epoch != pr->pre_epoch || cf->cont_gen != pr->pre_gen)
                p->snap_epoch = cf->cont_epoch, p->snap_gen = cf->cont_gen;
            if (pr->need_quote) {
                if (quote_pre_clean(cf, pr)) apply_quote_pre(p, pr);
                else freeze_cont_quote_pre(cf, p, pr->has_fids ? pr->fids : NULL, pr->snap_fidx_n);
            }
        }
        return;
    }
    if (pr->inc_cont_completed) cf->cont_completed++;
    flush_word_pre(cf, p, pr->end_kind, sym, true, pr);
    feed_sep_tail(cf, p, sym, true, pr->cont_actor_done, pr->cont_op_done, pr);
}

static void causal_hear_rest(void *self, size_t sym) {
    CausalFaces *cf = self;
    CausalPlace *p = place_at(cf, cf->here);
    CausalPre *pr = &p->pre;
    if (!cf->snap_apart || !pr->active) { causal_feed(cf, sym, true); return; }
    cf->bytes_seen++;
    if (!pr->elig) { pr->active = false; return; }
    cf->bytes_eligible++;
    causal_rest_active_one(cf, p, sym);
}

static void causal_hear_rest_all(void *self, size_t n, const size_t *place, const size_t *sym) {
    CausalFaces *cf = self;
    if (!cf->snap_apart) {
        for (size_t i = 0; i < n; i++) {
            cf->here = place[i];
            (void)place_at(cf, place[i]);
            causal_feed(cf, sym[i], true);
        }
        return;
    }
    cf->bytes_seen += n;
    if (cf->act_ready) {
        for (size_t c = 0; c < cf->n_shards; c++) {
            cf->bytes_eligible += cf->shard_elig[c];
            const size_t *idx = cf->act_idx[c];
            size_t m = cf->act_n[c];
            for (size_t k = 0; k < m; k++) causal_rest_active_one(cf, cf->places + place[idx[k]], sym[idx[k]]);
        }
        return;
    }
    for (size_t i = 0; i < n; i++) {
        CausalPlace *p = cf->places + place[i];
        CausalPre *pr = &p->pre;
        if (!pr->active) {
            cf->here = place[i];
            causal_feed(cf, sym[i], true);
            continue;
        }
        if (!pr->elig) { pr->active = false; continue; }
        cf->bytes_eligible++;
        if (!pr->is_sep && !pr->need_censor && !pr->pre_snapped && !p->n_exit_pend && !p->n_cont_exit) {
            pr->active = false;
            continue;
        }
        causal_rest_active_one(cf, p, sym[i]);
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
                                &voted, p_rel, q_pre, mix, cap, NULL, NULL, NULL);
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
                           const size_t *cls_flow, size_t total, bool only_sep, const CausalRest *rest_pref) {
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
    bool split_rest = false;
    size_t sub_budget[1 + 1 + 1] = {0};
    Quota qs[1 + 1 + 1];
    if (only_sep && rest_pref && rest_pref->sym[0] && cls_budget[CF_END_REST] && cls_flow[CF_END_REST]) {
        size_t sub_flow[1 + 1 + 1] = {0};
        for (size_t i = 0; i < m->n_ports; i++) {
            size_t x = m->port_sym[i];
            if (x >= n_sym || !(x < r->kinds && r->sep && r->sep[x])) continue;
            if (sep_end_kind(r, x) != CF_END_REST) continue;
            size_t b = x + 1 == rest_pref->sym[0] ? 0 : (rest_pref->sym[1] && x + 1 == rest_pref->sym[1] ? 1 : (1 + 1));
            sub_flow[b] += m->flow[i];
        }
        size_t q_sub[1 + 1 + 1];
        q_sub[0] = rest_pref->cnt[0];
        q_sub[1] = rest_pref->sym[1] ? rest_pref->cnt[1] : 0;
        q_sub[1 + 1] = one > q_sub[0] + q_sub[1] ? one - q_sub[0] - q_sub[1] : 0;
        size_t q_rsum = 0;
        for (size_t b = 0; b < 1 + 1 + 1; b++) if (sub_flow[b]) q_rsum += q_sub[b];
        if (q_rsum) {
            CausalWide m_sub[1 + 1 + 1] = {0}, m_stot = 0;
            for (size_t b = 0; b < 1 + 1 + 1; b++) {
                if (!sub_flow[b]) continue;
                m_sub[b] = (CausalWide)(one - theta) * sub_flow[b] * q_rsum + (CausalWide)theta * q_sub[b] * cls_flow[CF_END_REST];
                m_stot += m_sub[b];
            }
            if (m_stot) {
                alloc_largest_remainder(sub_budget, 1 + 1 + 1, m_sub, cls_budget[CF_END_REST], m_stot);
                for (size_t b = 0; b < 1 + 1 + 1; b++) qs[b] = (Quota){sub_budget[b], sub_flow[b] ? sub_flow[b] : 1, 0};
                split_rest = true;
            }
        }
    }
    Quota qk[CF_END_KINDS + CF_EXIT_KINDS];
    for (size_t k = 0; k < n_cls; k++) qk[k] = (Quota){cls_budget[k], cls_flow[k] ? cls_flow[k] : 1, 0};
    for (size_t i = 0; i < m->n_ports; i++) {
        size_t x = m->port_sym[i];
        if (x >= n_sym) continue;
        if (only_sep && !(x < r->kinds && r->sep && r->sep[x])) continue;
        size_t k = only_sep ? sep_end_kind(r, x) : exit_sym_kind(cf, r, x);
        if (k == CF_END_REST && split_rest) {
            size_t b = x + 1 == rest_pref->sym[0] ? 0 : (rest_pref->sym[1] && x + 1 == rest_pref->sym[1] ? 1 : (1 + 1));
            if (sub_budget[b]) tilt[x] = quota_take(&qs[b], m->flow[i]);
        } else if (cls_budget[k]) {
            tilt[x] = quota_take(&qk[k], m->flow[i]);
        }
    }
    return true;
}

/* Zero-veto 1-operator deferred-bridge proposal (Phase14ScalingProofs.lean: bridge_exposure_zero_veto):
 * when a multi-token query prefix defers (e.g. "The clerk greeted "), inspect cf->frames children
 * under SPECIFIC live open faces (of_sig / oh_sig, never any_bin_sig) for a unique bridging operator
 * ("the", "to", "of", "from") that unlocks a high-purity conjugate return law at depth +1. */
static bool propose_bridge_op(CausalFaces *cf, CausalPlace *p) {
    if (p->word_len || p->n_clause < 1 + 1 || !p->n_open || !p->n_regs) return false;
    size_t rpos[CF_MAX_OPEN], nr = 0;
    for (size_t j = 0; j < p->n_clause && nr < CF_MAX_OPEN; j++)
        if (p->clause[j].is_carrier) rpos[nr++] = j;
    if (!nr) return false;

    size_t cand_op[CF_MAX_OPEN], n_cand = 0;
    CausalWide cand_w[CF_MAX_OPEN] = {0};
    size_t cand_cc[CF_MAX_OPEN] = {0}, cand_ct[CF_MAX_OPEN] = {0};
    size_t third = 1 + 1 + 1, gain_scale = (size_t)1 << (HOLD_FRACTION >> 1);
    size_t boost_fine = (size_t)1 << (1 + 1), boost_head = 1 + 1;

    for (size_t a = 0; a < nr; a++) {
        if (rpos[a] + 1 >= p->n_clause || p->n_clause - rpos[a] - 1 >= CF_MAX_QUERY) continue;
        size_t anc = p->clause[rpos[a]].reg_id;
        size_t s1[CF_MAX_QUERY + 1 + 1], sg[CF_MAX_QUERY + 1 + 1];
        size_t l1 = fill_span_seq(p, rpos[a] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, s1);
        bool gch = false;
        size_t lg = fill_span_seq_gapped(p, rpos[a] + 1, p->n_clause, CF_MAX_QUERY, CF_TAG_AFT_F, sg, &gch);
        size_t qnodes[1 + 1] = {
            frame_find_node(cf, s1, l1),
            gch ? frame_find_node(cf, sg, lg) : NONE
        };
        for (size_t qi = 0; qi <= 1; qi++) {
            size_t qnode = qnodes[qi];
            if (qnode == NONE) continue;
            const Spelling *qn = cf->frames.node + qnode;
            if (!qn->kid_len) continue;
            for (size_t fi = 0; fi < p->n_open; fi++) {
                const CausalFace *f = p->open + fi;
                if (!f->live || f->discharged || f->is_unary) continue;
                if (f->role_a != anc && f->role_b != anc) continue;
                size_t side = anc == f->role_a ? 0 : 1;
                size_t dt = p->clause_tick >= f->open_clause ? p->clause_tick - f->open_clause : 0;
                size_t dbin = delay_bin(dt);
                size_t of_sig = frame_lookup(cf, f->fine_seq, f->seq_len, false);
                size_t oh_sig = NONE, oc_sig = NONE;
                if (f->seq_len >= 1 + 1 && f->fine_seq[1] >= CF_HUB_OFFSET) {
                    size_t oh_seq[1 + 1] = {CF_TAG_OP_HEAD, f->fine_seq[1]};
                    oh_sig = frame_lookup(cf, oh_seq, 1 + 1, false);
                }
                if (f->open_coset != NONE) {
                    size_t oc_seq[1 + 1] = {CF_TAG_COSET_OP, f->open_coset};
                    oc_sig = frame_lookup(cf, oc_seq, 1 + 1, false);
                }
                if (of_sig == NONE && oh_sig == NONE && oc_sig == NONE) continue;
                for (size_t c = 0; c < qn->kid_len; c++) {
                    size_t ch = cf->frames.kid[qn->kid_off + c];
                    size_t sym = cf->frames.node[ch].sym, ext_qsig = cf->frames.node[ch].n;
                    if (ext_qsig == NONE || sym < CF_HUB_OFFSET) continue;
                    size_t ext_op = sym - CF_HUB_OFFSET;
                    if (ext_op >= cf->op_cap || !cf->op_len[ext_op]) continue;
                    size_t cc = 0, cs = 0, ct = 0, tier = boost_fine;
                    size_t lid = law_lookup_id(cf, of_sig, ext_qsig, false);
                    bool ok = read_law(lid == NONE ? NULL : cf->laws + lid, side, dbin, false, &cc, &cs, &ct);
                    if (!ok && oh_sig != NONE) {
                        tier = boost_head;
                        lid = law_lookup_id(cf, oh_sig, ext_qsig, false);
                        ok = read_law(lid == NONE ? NULL : cf->laws + lid, side, dbin, false, &cc, &cs, &ct);
                    }
                    if (!ok && oc_sig != NONE) {
                        tier = 1;
                        lid = law_lookup_id(cf, oc_sig, ext_qsig, false);
                        ok = read_law(lid == NONE ? NULL : cf->laws + lid, side, dbin, false, &cc, &cs, &ct);
                    }
                    if (!ok || cc < CF_MIN_OBS || cc * third <= ct || cc <= cs) continue;
                    size_t direct = CF_MAX_OPENER + 1 - (f->span_len <= CF_MAX_OPENER ? f->span_len : CF_MAX_OPENER);
                    CausalWide w = (CausalWide)cc * gain_scale * recency_weight(dt) * tier * direct / (ct + 1);
                    if (qi) w >>= 1;
                    if (!w) continue;
                    size_t idx = 0;
                    while (idx < n_cand && cand_op[idx] != ext_op) idx++;
                    if (idx == n_cand) {
                        if (n_cand >= CF_MAX_OPEN) continue;
                        cand_op[n_cand] = ext_op, cand_w[n_cand] = w;
                        cand_cc[n_cand] = cc, cand_ct[n_cand] = ct;
                        n_cand++;
                    } else if (w > cand_w[idx]) {
                        cand_w[idx] = w, cand_cc[idx] = cc, cand_ct[idx] = ct;
                    }
                }
            }
        }
    }
    if (!n_cand) return false;
    size_t best_i = 0;
    CausalWide best_w = 0, sec_w = 0;
    for (size_t i = 0; i < n_cand; i++) {
        if (cand_w[i] > best_w) sec_w = best_w, best_w = cand_w[i], best_i = i;
        else if (cand_w[i] > sec_w) sec_w = cand_w[i];
    }
    if (!best_w || best_w <= sec_w * (1 + 1)) return false;
    size_t one = (size_t)1 << HOLD_FRACTION, theta = causal_gate_theta(&cf->gate);
    size_t p_u = one >> 1;
    size_t q_u = (size_t)((CausalWide)cand_cc[best_i] * one / (cand_ct[best_i] + 1));
    size_t conf = (size_t)(((CausalWide)(one - theta) * p_u + (CausalWide)theta * q_u) / one);
    if (conf <= (one >> 1)) return false;

    p->cont_phase = CF_CONT_OP;
    p->cont_origin = NONE;
    p->cont_actor = NONE;
    p->cont_op = cand_op[best_i];
    p->cont_dest = NONE;
    p->cont_pos = 0;
    p->cont_op_conf = conf;
    p->cont_dest_conf = 0;
    p->cont_rem = conf;
    p->cont_n_ops = 1;
    p->cont_op_other_w = one > conf ? one - conf : 1;
    p->cont_last_wave = 0;
    p->cont_ops[0] = cand_op[best_i];
    p->cont_op_w[0] = conf;
    p->cont_op_flow[0] = 0;
    p->cont_op_dest[0] = NONE;
    p->cont_op_dconf[0] = 0;
    memset(p->cont_op_end, 0, sizeof p->cont_op_end);
    p->cont_op_end[CF_END_SPACE] = one;
    memcpy(p->cont_op_ends[0], p->cont_op_end, sizeof p->cont_op_ends[0]);
    memset(p->cont_dest_ends[0], 0, sizeof p->cont_dest_ends[0]);
    memset(p->cont_dest_exits[0], 0, sizeof p->cont_dest_exits[0]);
    memset(&p->cont_op_rests[0], 0, sizeof p->cont_op_rests[0]);
    memset(&p->cont_dest_rests[0], 0, sizeof p->cont_dest_rests[0]);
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
        if (!mix_class_tilt(cf, m, tilt, n_sym, p->remaining, CF_EXIT_KINDS, p->active_exit, cls_flow, total, false, NULL)) {
            p->exit_armed = false;
            return false;
        }
        *state = 0;
        return true;
    }

    if (p->cont_phase == CF_CONT_OP && p->cont_n_ops) {
        if (cf->reg && cf->reg->here < cf->reg->n_reach) cf->reg->reach[cf->reg->here].apart = true;
        simplex_flow(m);
        memset(tilt, 0, n_sym * sizeof *tilt);
        p->cont_last_wave = m->wave;

        size_t end_j = NONE, n_ext = 0;
        for (size_t j = 0; j < p->cont_n_ops; j++) {
            size_t oid = p->cont_ops[j];
            size_t olen = oid < cf->op_cap ? cf->op_len[oid] : 0;
            if (!olen || p->cont_pos > olen) continue;
            if (p->cont_pos == olen) end_j = j;
            else n_ext++;
        }
        if (!n_ext && end_j != NONE) {
            const Registers *r = cf->reg;
            size_t cls_flow[CF_END_KINDS] = {0}, total = 0;
            for (size_t i = 0; i < m->n_ports; i++) {
                size_t x = m->port_sym[i];
                if (x < r->kinds && x < n_sym && r->sep && r->sep[x]) {
                    size_t k = sep_end_kind(r, x);
                    cls_flow[k] += m->flow[i], total += m->flow[i];
                }
            }
            if (!mix_class_tilt(cf, m, tilt, n_sym, p->cont_rem, CF_END_KINDS, p->cont_op_ends[end_j], cls_flow, total, true, &p->cont_op_rests[end_j])) {
                p->cont_phase = CF_CONT_IDLE, p->cont_n_ops = 0;
                return false;
            }
            *state = 0;
            return true;
        }
        if (n_ext) {
            size_t sym_w[CF_BYTES] = {0}, f_sup = 0, active_w = 0, end_w = 0;
            for (size_t j = 0; j < p->cont_n_ops; j++) {
                size_t oid = p->cont_ops[j];
                size_t olen = oid < cf->op_cap ? cf->op_len[oid] : 0;
                p->cont_op_flow[j] = 0;
                if (!olen || p->cont_pos >= olen) continue;
                size_t y = cf->op_bytes[cf->op_off[oid] + p->cont_pos];
                if (y >= n_sym || y >= CF_BYTES) continue;
                size_t port = y < m->port_of_len ? m->port_of[y] : NONE;
                size_t f = port == NONE ? 0 : m->flow[port];
                p->cont_op_flow[j] = f;
                if (!p->cont_pos && !f) continue;
                if (!sym_w[y]) f_sup += f;
                sym_w[y] += p->cont_op_w[j];
                active_w += p->cont_op_w[j];
            }
            const Registers *r = cf->reg;
            size_t sep_cls[CF_END_KINDS] = {0}, sep_tot = 0;
            if (end_j != NONE && r) {
                for (size_t i = 0; i < m->n_ports; i++) {
                    size_t x = m->port_sym[i];
                    if (x < r->kinds && x < n_sym && r->sep && r->sep[x]) {
                        size_t k = sep_end_kind(r, x);
                        sep_cls[k] += m->flow[i], sep_tot += m->flow[i];
                    }
                }
                if (sep_tot) end_w = p->cont_op_w[end_j], active_w += end_w, f_sup += sep_tot;
            }
            size_t total_w = active_w + p->cont_op_other_w;
            if (!active_w || !total_w || (!p->cont_pos && !f_sup)) {
                p->cont_phase = CF_CONT_IDLE, p->cont_n_ops = 0;
                return false;
            }
            size_t base_mass = (size_t)((CausalWide)active_w * one / total_w);
            if (base_mass >= one) base_mass = one - 1;
            size_t v_mass = !p->cont_pos ? exposure_share(base_mass, f_sup, m->wave) : base_mass;
            if (!v_mass) {
                p->cont_phase = CF_CONT_IDLE, p->cont_n_ops = 0;
                return false;
            }
            bool any_tilt = false;
            for (size_t y = 0; y < CF_BYTES && y < n_sym; y++) {
                if (!sym_w[y]) continue;
                size_t ty = (size_t)((CausalWide)sym_w[y] * v_mass / active_w);
                if (ty) tilt[y] = ty, any_tilt = true;
            }
            if (end_w && end_j != NONE) {
                size_t em = (size_t)((CausalWide)end_w * v_mass / active_w);
                if (em && mix_class_tilt(cf, m, tilt, n_sym, em, CF_END_KINDS, p->cont_op_ends[end_j], sep_cls, sep_tot, true, &p->cont_op_rests[end_j]))
                    any_tilt = true;
            }
            if (!any_tilt) {
                p->cont_phase = CF_CONT_IDLE, p->cont_n_ops = 0;
                return false;
            }
            *state = 0;
            return true;
        }
        p->cont_phase = CF_CONT_IDLE, p->cont_n_ops = 0;
    }

    if (p->active_reg == NONE) {
        if (!p->n_clause && only_boundary_prefix(cf, p)) {
            if (!propose_continuation(cf, p)) return false;
        } else if (p->word_len || !p->n_open || !p->n_regs) {
            return false;
        } else {
            size_t best = NONE;
            size_t conf = score_place_dist(cf, p, &best, NULL, NULL, NONE, NULL, NULL, NULL, NULL, 0, p->active_end, p->active_exit, &p->active_rest);
            if (best == NONE || conf <= (one >> 1)) {
                if (p->n_clause == 1 && p->clause[0].is_carrier && recondition_cont_on_actor(cf, p, p->clause[0].reg_id)) {
                    /* Immediately issue byte 0 of the reconditioned operator! */
                    return causal_says(self, tilt, n_sym, state);
                }
                if (propose_bridge_op(cf, p)) {
                    /* Immediately issue byte 0 of the zero-veto bridging operator! */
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
        if (!mix_class_tilt(cf, m, tilt, n_sym, p->remaining, CF_END_KINDS, p->active_end, cls_flow, total, true, &p->active_rest)) {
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
                    causal_heed, causal_enter, causal_priced, NULL, causal_says_at, causal_hear_at, causal_hear_rest, causal_hear_rest_all};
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
