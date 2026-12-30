/* resonance.c: Unified FiberedResonance + ScaleHolon whole-unit/chord proposal.
 * Phase 2: zero per-byte bignums (chart_log2_ratio precomputed once at build_macro_basins),
 * non-resetting 3-channel Doob-telescope evidence, sharp macro basin weighting (no 0.5 floor),
 * runtime-only L2/L3/basin ablation flags, and shared res_collect_upper(). */
#include "holarchy/holarchy.h"
#include "number/chart.h"
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 ResWide;
enum : size_t {
    RES_PAIR = 1 + 1, RES_TRIPLE = RES_PAIR + 1, RES_QUAD = RES_PAIR << 1, RES_CENT_ITERS = RES_QUAD + 1,
    RES_CH_LOW = 0, RES_CH_ORD, RES_CH_STR, RES_CH_COUNT,
    RES_MIN_PLACE_EPS = RES_QUAD, RES_LIVE_EP_MAX_RESTS = HOLD_FRACTION, RES_NEG_EP_MAX_RESTS = CHAR_BIT
};

static inline size_t res_min_eps_den(void)      { return HOLD_FRACTION; }
static inline size_t res_max_eps_den(void)      { return (size_t)1 << (HOLD_FRACTION >> 1); }
static inline size_t res_max_ep_len(void)       { return SPAN_PLACES << 1; }
static inline size_t res_max_ent_slots(void)    { return SPAN_PLACES >> 1; }
static inline size_t res_live_ep_cap(void)      { return (size_t)1 << (HOLD_FRACTION >> 1); }
static inline size_t res_dyn_rel_cap(const Holarchy *h) { return res_live_ep_cap() + (hold_places(h->units + 1) * (SPAN_PLACES >> 1)); }
static inline size_t res_max_spell(void)        { return SPAN_PLACES; }
static inline size_t res_sheet_prior_rows(void) { return CHAR_BIT; }
static inline size_t res_min_pair_hits(void)    { return SPAN_PLACES >> (HOLD_FRACTION >> RES_PAIR); }
static inline size_t res_up_cand_cap(void)      { return SPAN_PLACES << 1; }
static inline size_t res_doob_sh(void)          { return (CHAR_BIT >> 1) + 1; }
static inline size_t res_min_op_cnt(const Holarchy *h) {
    size_t d = (h && h->units) ? hold_places(h->units) : HOLD_FRACTION;
    return d < CHAR_BIT ? CHAR_BIT : d;
}

static void res_scratch_ports(FiberedResonance *r, size_t np) {
    if (np <= r->sc_np_cap) return;
    size_t cap = room_past(np);
    r->sc_p_base = resized(r->sc_p_base, cap, sizeof *r->sc_p_base), r->sc_cons = resized(r->sc_cons, cap, sizeof *r->sc_cons);
    r->sc_env = resized(r->sc_env, cap, sizeof *r->sc_env), r->sc_cand = resized(r->sc_cand, cap, sizeof *r->sc_cand);
    r->sc_p0 = resized(r->sc_p0, cap, sizeof *r->sc_p0), r->sc_pm = resized(r->sc_pm, cap, sizeof *r->sc_pm);
    r->sc_qc = resized(r->sc_qc, cap, sizeof *r->sc_qc), r->sc_cw_buf = resized(r->sc_cw_buf, cap, sizeof(ResWide));
    r->sc_acc = resized(r->sc_acc, cap, sizeof(ResWide)), r->sc_p0_w = resized(r->sc_p0_w, cap, sizeof(ResWide));
    r->sc_cw = resized(r->sc_cw, cap, sizeof(ResWide)), r->sc_np_cap = cap;
}
static void res_scratch_spell(FiberedResonance *r, size_t len) {
    if (len <= r->sc_sp_cap) return;
    size_t cap = room_past(len);
    r->sc_csp = resized(r->sc_csp, cap, sizeof *r->sc_csp), r->sc_tsp = resized(r->sc_tsp, cap, sizeof *r->sc_tsp), r->sc_sp_cap = cap;
}
static void res_scratch_up(FiberedResonance *r, size_t n) {
    if (n <= r->sc_up_cap) return;
    size_t cap = room_past(n);
    r->sc_ord_k = resized(r->sc_ord_k, cap, sizeof *r->sc_ord_k), r->sc_str_k = resized(r->sc_str_k, cap, sizeof *r->sc_str_k), r->sc_up_cap = cap;
}
static void res_scratch_vec(FiberedResonance *r, size_t n) {
    if (n <= r->sc_vec_cap) return;
    size_t cap = room_past(n);
    r->sc_vec_mt = resized(r->sc_vec_mt, cap, sizeof(ResWide)), r->sc_vec_mu = resized(r->sc_vec_mu, cap, sizeof *r->sc_vec_mu);
    r->sc_lik = resized(r->sc_lik, cap, sizeof *r->sc_lik), r->sc_anc_mu = resized(r->sc_anc_mu, cap, sizeof *r->sc_anc_mu), r->sc_vec_cap = cap;
}

static size_t res_isqrt(ResWide x) {
    ResWide res = 0, bit = (ResWide)1 << ((SPAN_PLACES << 1) - RES_PAIR);
    while (bit > x) bit >>= RES_PAIR;
    for (; bit; bit >>= RES_PAIR) { if (x >= res + bit) x -= res + bit, res = (res >> 1) + bit; else res >>= 1; }
    return (size_t)res;
}
static size_t res_level_z_q16(const Holarchy *h, size_t k, size_t s0_steps) {
    const Simplex *sk = &h->lv[k].m;
    size_t sk_steps = sk->steps ? sk->steps : 1, eps_q = sk->n_ports > 1 ? hold_lg(sk->n_ports) : ((size_t)1 << HOLD_FRACTION);
    size_t ind_q = (size_t)(((ResWide)s0_steps << HOLD_FRACTION) / sk_steps);
    size_t z = res_isqrt((((ResWide)(ind_q ? ind_q : 1) << HOLD_FRACTION) / (ResWide)eps_q) << HOLD_FRACTION);
    return z ? z : 1;
}
static size_t res_junction_tpow_q16(size_t z1, size_t z2) {
    ResWide s = (ResWide)z1 + (ResWide)z2, den = s * s;
    return den ? (size_t)(((((ResWide)z1 * (ResWide)z2) << RES_PAIR) << HOLD_FRACTION) / den) : 0;
}
static void res_update_impedance(Holarchy *h) {
    if (h->n <= 1) { h->res.l_tpow_min_q16 = (size_t)1 << HOLD_FRACTION; return; }
    size_t s0 = h->lv[0].m.steps ? h->lv[0].m.steps : 1, prev_z = res_level_z_q16(h, 0, s0), min_tp = (size_t)1 << HOLD_FRACTION;
    for (size_t k = 1; k < h->n; k++) {
        size_t z = res_level_z_q16(h, k, s0), tp = res_junction_tpow_q16(prev_z, z);
        if (tp < min_tp) min_tp = tp;
        prev_z = z;
    }
    h->res.l_tpow_min_q16 = min_tp;
}
static size_t res_cum_tpow_q16(const Holarchy *h, size_t target_lv) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!target_lv || h->n <= 1) return one;
    size_t s0 = h->lv[0].m.steps ? h->lv[0].m.steps : 1, prev_z = res_level_z_q16(h, 0, s0), cum = one;
    for (size_t k = 1; k <= target_lv && k < h->n; k++) {
        size_t z = res_level_z_q16(h, k, s0);
        cum = (size_t)(((ResWide)cum * (ResWide)res_junction_tpow_q16(prev_z, z)) >> HOLD_FRACTION), prev_z = z;
    }
    return cum ? cum : 1;
}

/* Exact WithdrawalRadius.lean & GenerativeFlock.lean compromise. */
size_t resonance_withdrawal_radius(size_t F, size_t f, size_t N, size_t V, size_t D) {
    if (F <= f || !D || !N || V > N) return 0;
    ResWide fv = (ResWide)F * (ResWide)V, fn = (ResWide)f * (ResWide)N;
    if (fv <= fn) return 0;
    ResWide gap = fv - fn, df = (ResWide)(F - f), price = df * df * (ResWide)D, g2 = gap * gap;
    return price && g2 > 1 ? (size_t)((g2 - 1) / price) : 0;
}
size_t resonance_vocation_compromise(size_t k1, size_t k2, size_t a1, size_t a2) {
    ResWide den = (ResWide)k1 + (ResWide)k2;
    return den ? (size_t)(((ResWide)k1 * (ResWide)a1 + (ResWide)k2 * (ResWide)a2) / den) : a1;
}

/* Exact integer carried-phase apportionment summing identically to wave. */
static void res_apportion(const ResWide *w, size_t n, size_t wave, size_t *out) {
    if (!n) return;
    ResWide sum = 0, acc = 0;
    for (size_t i = 0; i < n; i++) sum += w[i];
    if (!sum) { size_t q = wave / n, rem = wave % n; for (size_t i = 0; i < n; i++) out[i] = q + (i < rem ? 1 : 0); return; }
    size_t given = 0;
    for (size_t i = 0; i < n; i++) { acc += w[i]; size_t tgt = (size_t)((acc * (ResWide)wave) / sum); out[i] = tgt - given, given = tgt; }
    if (given != wave) out[n - 1] += wave - given;
}
static void res_apportion_live(const ResWide *w, const size_t *mask, size_t n, size_t wave, size_t *out) {
    size_t live = 0;
    ResWide sum = 0;
    for (size_t i = 0; i < n; i++) { if (!mask[i]) { out[i] = 0; continue; } live++, sum += w[i]; }
    if (!live || live > wave) return;
    size_t budget = wave - live, given = 0;
    if (!sum) {
        size_t q = budget / live, rem = budget % live, k = 0;
        for (size_t i = 0; i < n; i++) if (mask[i]) out[i] = 1 + q + (k < rem ? 1 : 0), k++;
        return;
    }
    ResWide phase = 0;
    for (size_t i = 0; i < n; i++) {
        if (!mask[i]) { out[i] = 0; continue; }
        ResWide num = phase + (ResWide)budget * w[i];
        size_t share = (size_t)(num / sum);
        phase = num % sum, out[i] = 1 + share, given += out[i];
    }
    if (phase || given != wave) refuse("an unbalanced fibered resonance wave");
}
static size_t res_argmax(const size_t *v, size_t n) {
    size_t best = 0;
    for (size_t i = 1; i < n; i++) if (v[i] > v[best]) best = i;
    return best;
}
static size_t res_unit_count(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u == NONE || u >= L->n_units || !L->unit_node[u]) return 0;
    size_t nd = L->unit_node[u];
    return (nd < h->counted_cap && h->ended) ? h->ended[nd] : 0;
}
static bool unit_is_sep(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u == NONE || u >= L->n_units || !L->unit_node[u] || !h->n_cut0) return false;
    size_t nd = L->unit_node[u];
    return !L->runs.node[nd].parent && L->runs.node[nd].sym < h->n_cut0 && h->cut0[L->runs.node[nd].sym] == CUT_SEP;
}
static bool unit_is_rest(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u == NONE || u >= L->n_units || !L->unit_node[u] || !h->binder || !h->binder->rest) return false;
    size_t nd = L->unit_node[u];
    return !L->runs.node[nd].parent && L->runs.node[nd].sym < h->binder->kinds && h->binder->rest[L->runs.node[nd].sym];
}
static inline bool ep_is_rest(const Holarchy *h, size_t u) { return u == NONE || unit_is_rest(h, u); }
size_t resonance_stem_unit(const Holarchy *h, size_t u, size_t *trail_out) {
    if (trail_out) *trail_out = NONE;
    if (!h || !h->n || u == NONE) return NONE;
    const Level *L = &h->lv[0];
    if (u >= L->n_units || !L->unit_node[u]) return NONE;
    size_t nd = L->unit_node[u], par = L->runs.node[nd].parent;
    if (!par) return NONE;
    size_t su = L->runs.node[par].n;
    if (su == NONE || su >= L->n_units || !L->unit_node[su]) return NONE;
    if (trail_out) *trail_out = L->runs.node[nd].sym;
    return su;
}
static size_t res_discover_trail_rest(const Holarchy *h, const size_t *ep, size_t elen) {
    size_t scnt[(size_t)1 << CHAR_BIT] = {0}, best_s = NONE, best_c = 0;
    const Registers *b = h->binder;
    size_t K = b ? b->kinds : 0, sp = (b && b->space < K) ? b->space : NONE;
    for (size_t i = 0; i < elen; i++) {
        size_t ts = NONE, su = resonance_stem_unit(h, ep[i], &ts);
        if (su == NONE || ts >= ((size_t)1 << CHAR_BIT)) continue;
        if ((h->n_cut0 && ts < h->n_cut0 && h->cut0[ts] == CUT_SEP) || (b && b->rest && ts < K && b->rest[ts])) continue;
        bool dup = false, bare = false;
        for (size_t j = 0; j < i && !dup; j++) dup = ep[j] == ep[i];
        if (dup) continue;
        for (size_t j = 0; j < elen && !bare; j++) bare = ep[j] == su;
        if (bare) scnt[ts]++;
    }
    for (size_t s0 = 0; s0 < ((size_t)1 << CHAR_BIT); s0++) {
        if (scnt[s0] < RES_PAIR) continue;
        if (b && b->pair && sp != NONE && s0 < K) {
            size_t bwd = b->pair[sp * K + s0], fwd = b->pair[s0 * K + sp];
            for (size_t k = 0; b->rest && k < K; k++) if (b->rest[k]) fwd += b->pair[s0 * K + k];
            if (fwd <= (bwd << RES_TRIPLE)) continue;
        }
        if (scnt[s0] > best_c) best_c = scnt[s0], best_s = s0;
    }
    return best_s;
}
static size_t res_expand_ep(const Holarchy *h, const size_t *ep, size_t elen, size_t ts, size_t *out, size_t cap) {
    size_t n = 0;
    const Level *L = &h->lv[0];
    for (size_t i = 0; i < elen && n < cap; i++) {
        size_t u = ep[i], s_out = NONE, su = ts != NONE ? resonance_stem_unit(h, u, &s_out) : NONE;
        if (ts != NONE && su != NONE && s_out == ts) {
            out[n++] = su;
            if (n < cap) out[n++] = NONE;
        } else if (ts != NONE && u < L->n_units && L->unit_node[u] && L->runs.node[L->unit_node[u]].parent &&
                   L->runs.node[L->unit_node[u]].sym == ts) {
            out[n++] = u;
            if (n < cap) out[n++] = NONE;
        } else out[n++] = u;
    }
    return n;
}
static size_t unit_first_sym(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u == NONE || u >= L->n_units || !L->unit_node[u]) return NONE;
    size_t x = L->unit_node[u];
    while (L->runs.node[x].parent) x = L->runs.node[x].parent;
    return L->runs.node[x].sym;
}
static size_t unit_coset_id(const Holarchy *h, size_t u) {
    if (h->cosets.n_cosets <= 1 || u == NONE) return 0;
    size_t cid = coset_of(&h->cosets, u);
    return cid != NONE && cid < h->cosets.n_cosets ? cid : 0;
}
static size_t discover_idle_unit(const Holarchy *h) {
    const Level *L = &h->lv[0];
    if (!L->n_units || !h->ended) return NONE;
    if (h->binder && h->binder->space != NONE) {
        size_t x = runs_find(&L->runs, 0, h->binder->space);
        if (x != NONE && L->runs.node[x].n != NONE) return L->runs.node[x].n;
    }
    size_t best_u = NONE, best_c = 0, total = 0;
    for (size_t u = 0; u < L->n_units; u++) {
        size_t nd = L->unit_node[u], c = (nd && nd < h->counted_cap) ? h->ended[nd] : 0;
        total += c;
        if (c > best_c) best_c = c, best_u = u;
    }
    return (best_u != NONE && total && best_c * HOLD_FRACTION >= total) ? best_u : NONE;
}

static inline size_t tilt_ratio_q16(size_t num, size_t den) {
    ResWide q = ((ResWide)num << HOLD_FRACTION) / (ResWide)(den ? den : 1);
    size_t cap = (size_t)1 << (HOLD_FRACTION + CHAR_BIT);
    return q > (ResWide)cap ? cap : (q ? (size_t)q : 1);
}
static inline size_t hold_ratio_q16(const Hold *t, size_t b, size_t u) {
    if (!t || !t->cls || b >= t->n_cls) return (size_t)1 << HOLD_FRACTION;
    size_t num, den;
    hold_ratio(t, b, u, &num, &den);
    return tilt_ratio_q16(num, den);
}
static size_t sat_cap(size_t num, size_t den, size_t cap) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    ResWide d = (ResWide)(den ? den : 1);
    if (num >= (size_t)d) return (size_t)(((ResWide)cap * (ResWide)num * one) / ((ResWide)num + (ResWide)(cap - 1) * d));
    return (size_t)((((ResWide)num * (ResWide)(cap - 1) + d) * one) / ((ResWide)cap * d));
}
static inline size_t sat_sheet(size_t bag) { return sat_cap(bag, (size_t)1 << HOLD_FRACTION, CHAR_BIT); }
static inline size_t sat_macro(size_t bag) { return sat_cap(bag, (size_t)1 << HOLD_FRACTION, CHAR_BIT << 1); }

static void free_macro(FiberedResonance *r) {
    free(r->basin_of), free(r->w_macro_prior), free(r->mu_macro), free(r->mu_macro_prompt), free(r->p_macro_first);
    free(r->macro_u_row), free(r->macro_lik), free(r->macro_log_q16), free(r->macro_lik_tmp), free(r->pin_macro);
    r->basin_of = r->w_macro_prior = r->mu_macro = r->mu_macro_prompt = r->p_macro_first = NULL;
    r->macro_u_row = r->macro_log_q16 = r->macro_lik_tmp = r->pin_macro = NULL, r->macro_lik = NULL;
    r->n_macro = r->n_macro_u = r->pin_macro_n = r->pin_macro_cap = 0;
}
static void free_sheets(FiberedResonance *r) {
    free_macro(r);
    free(r->w_prior), free(r->mu_unit), free(r->mu_live), free(r->mu_prompt);
    free(r->p_sheet_sym), free(r->p_sheet_first), free(r->p_sheet_coset);
    free(r->p_glob_sym), free(r->p_glob_first), free(r->p_glob_coset);
    r->w_prior = r->mu_unit = r->mu_live = r->mu_prompt = r->p_sheet_sym = r->p_sheet_first = r->p_sheet_coset = NULL;
    r->p_glob_sym = r->p_glob_first = r->p_glob_coset = NULL;
    r->n_sheets = r->n_ports = r->n_units = r->n_cosets = 0, r->prompt_anchored = false;
}
void resonance_init(FiberedResonance *r) {
    memset(r, 0, sizeof *r);
    r->idle_unit = r->target_unit = r->close_unit = r->trail_rest_sym = r->chord_last_unit = NONE, r->use_coset_m = true;
    simplex_init(&r->quot_m, NULL);
}
void resonance_free(FiberedResonance *r) {
    free_sheets(r), phrase_free(&r->phrase), simplex_free(&r->quot_m);
    free(r->up_ord_unit), free(r->up_ord_cells), free(r->up_str_unit), free(r->up_str_cells);
    free(r->last_low_p), free(r->last_ord_p), free(r->last_str_p);
    live_free(&r->live), free(r->coarse_ops), free(r->coarse_ev);
    free(r->op_unit_map), free(r->op_coset_map), free(r->op_close_map), free(r->ep_units), free(r->rel_pool), free(r->rel_off);
    free(r->sc_p_base), free(r->sc_cons), free(r->sc_env), free(r->sc_cand), free(r->sc_p0), free(r->sc_pm), free(r->sc_qc);
    free(r->sc_cw_buf), free(r->sc_acc), free(r->sc_p0_w), free(r->sc_cw);
    free(r->sc_csp), free(r->sc_tsp), free(r->sc_ord_k), free(r->sc_str_k);
    free(r->sc_vec_mt), free(r->sc_vec_mu), free(r->sc_lik), free(r->sc_anc_mu);
    memset(r, 0, sizeof *r);
    r->idle_unit = r->target_unit = r->close_unit = r->trail_rest_sym = r->chord_last_unit = NONE, r->use_coset_m = true;
    for (size_t i = 0; i < (SPAN_PLACES >> 1); i++) r->anchor_next[i] = NONE;
}
void resonance_invalidate(FiberedResonance *r) {
    r->built = r->target_dirty = r->up_cached = r->last_up_active = r->last_has_ord = r->last_has_str = false;
    r->target_unit = r->close_unit = NONE, r->up_ord_n = r->up_str_n = r->up_ord_tot = r->up_str_tot = 0;
}
void resonance_reset(FiberedResonance *r) {
    if (r->w_prior && r->n_sheets) {
        memcpy(r->mu_unit, r->w_prior, r->n_sheets * sizeof *r->mu_unit);
        memcpy(r->mu_live, r->w_prior, r->n_sheets * sizeof *r->mu_live);
        if (r->mu_prompt) memcpy(r->mu_prompt, r->w_prior, r->n_sheets * sizeof *r->mu_prompt);
        r->last_sheet = res_argmax(r->mu_live, r->n_sheets);
    }
    if (r->w_macro_prior && r->n_macro) {
        memcpy(r->mu_macro, r->w_macro_prior, r->n_macro * sizeof *r->mu_macro);
        if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, r->w_macro_prior, r->n_macro * sizeof *r->mu_macro_prompt);
        if (r->pin_macro && r->pin_macro_n == r->n_macro) memcpy(r->pin_macro, r->w_macro_prior, r->n_macro * sizeof *r->pin_macro);
    }
    r->prompt_anchored = false, r->poison_run = 0;
    r->up_ord_n = r->up_str_n = r->up_ord_tot = r->up_str_tot = 0, r->up_cached = false;
    r->up_w_low = r->up_w_ord = r->up_w_str = 0, r->ep_len = 0;
    r->last_up_active = r->last_has_ord = r->last_has_str = r->target_dirty = false;
    r->target_unit = r->close_unit = r->chord_last_unit = NONE;
    r->n_chords = r->chord_last_ep_len = r->n_anchors = r->anchor_last_idx = 0, r->anchor_last_valid = false;
    r->reset_gen++;
}

/* ---- Stage B.1: Parallel Dirichlet-shrunk sheets + O(sqrt(B)) macro basins + chart_log2_ratio ---- */
typedef struct {
    const Holarchy *h;
    FiberedResonance *r;
    const ResWide *in_sym, *out_sym, *in_fst, *out_fst, *in_cos, *out_cos;
    const size_t *emp_s, *emp_f, *emp_c, *col_cnt, *col_fp, *col_cid, *col_off, *col_len, *col_ports;
    size_t B, np, K, W, sp_cap, one_q, prior_rows;
    ResWide *sym_acc, *fst_acc, *cos_acc;
    size_t *abs_s, *abs_f, *abs_c, *raw_s, *raw_f, *raw_c, *sp_buf;
} SheetBuildCtx;

static void res_apply_diff(ResWide *acc, const size_t *cnt, size_t n, size_t diff, bool add) {
    for (size_t i = 0; i < n; i++) {
        if (!cnt[i]) continue;
        ResWide d = (ResWide)cnt[i] * (ResWide)diff;
        acc[i] = add ? acc[i] + d : (acc[i] > d ? acc[i] - d : 0);
    }
}
static void build_sheets_part(void *ctx, size_t core, size_t from, size_t to) {
    SheetBuildCtx *sc = ctx;
    const Holarchy *h = sc->h;
    FiberedResonance *r = sc->r;
    const Hold *t = &h->hold;
    const Level *L = &h->lv[0];
    const Simplex *m = &L->m;
    size_t B = sc->B, np = sc->np, K = sc->K, W = sc->W, sp_cap = sc->sp_cap, one_q = sc->one_q, pr = sc->prior_rows;
    ResWide *sa = sc->sym_acc + core * np, *fa = sc->fst_acc + core * np, *ca = sc->cos_acc + core * K;
    size_t *as = sc->abs_s + core * np, *af = sc->abs_f + core * np, *ac = sc->abs_c + core * K;
    size_t *rs = sc->raw_s + core * np, *rf = sc->raw_f + core * np, *rc = sc->raw_c + core * K, *sb = sc->sp_buf + core * sp_cap;
    for (size_t b = from; b < to; b++) {
        size_t rb = (B > 1) ? hold_ratio_q16(t, b, NONE) : one_q;
        if (!rb) rb = 1;
        for (size_t p = 0; p < np; p++)
            sa[p] = (ResWide)rb * sc->in_sym[p] + (ResWide)one_q * sc->out_sym[p],
            fa[p] = (ResWide)rb * sc->in_fst[p] + (ResWide)one_q * sc->out_fst[p];
        for (size_t c = 0; c < K; c++) ca[c] = (ResWide)rb * sc->in_cos[c] + (ResWide)one_q * sc->out_cos[c];
        if (B > 1 && t->cls) {
            const Class *cl = &t->cls[b];
            for (size_t idx = 0; idx < cl->n_tilt; idx++) {
                size_t u = cl->tilt[idx].sym;
                if (u >= L->n_units || u >= t->n_sym || !L->unit_node[u]) continue;
                size_t bag = tilt_ratio_q16(cl->tilt[idx].num, cl->tilt[idx].den);
                if (bag == rb) continue;
                size_t nd = L->unit_node[u], cnt = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1, len = 0;
                for (size_t x = nd; x && len < sp_cap; x = L->runs.node[x].parent) sb[len++] = L->runs.node[x].sym;
                if (!len) continue;
                size_t fp = sb[len - 1] < m->port_of_len ? m->port_of[sb[len - 1]] : NONE, cid = unit_coset_id(h, u);
                bool inc = bag > rb;
                ResWide d = (ResWide)cnt * (ResWide)(inc ? bag - rb : rb - bag);
                if (fp != NONE) fa[fp] = inc ? fa[fp] + d : (fa[fp] > d ? fa[fp] - d : 0);
                for (size_t j = 0; j < len; j++) {
                    size_t s0 = sb[j];
                    if (s0 < m->port_of_len && m->port_of[s0] != NONE) {
                        size_t sp = m->port_of[s0];
                        sa[sp] = inc ? sa[sp] + d : (sa[sp] > d ? sa[sp] - d : 0);
                    }
                }
                if (cid < K) ca[cid] = inc ? ca[cid] + d : (ca[cid] > d ? ca[cid] - d : 0);
            }
            if (cl->absent.words && t->n_columns) {
                size_t ba = (size_t)((ResWide)one_q / (ResWide)(hold_product(cl->held, t->span, "the class size") + 1));
                if (!ba) ba = 1;
                if (ba != rb) {
                    memset(as, 0, np * sizeof *as), memset(af, 0, np * sizeof *af), memset(ac, 0, K * sizeof *ac);
                    for (size_t w = 0; w < cl->absent.words; w++)
                        for (span bits = cl->absent.w[w]; bits; bits &= bits - 1) {
                            size_t col = w * SPAN_PLACES + (size_t)__builtin_ctzll(bits);
                            if (col >= t->n_columns) break;
                            size_t cnt = sc->col_cnt[col];
                            if (!cnt) continue;
                            if (sc->col_fp[col] != NONE) af[sc->col_fp[col]] += cnt;
                            for (size_t j = 0; j < sc->col_len[col]; j++) as[sc->col_ports[sc->col_off[col] + j]] += cnt;
                            if (sc->col_cid[col] < K) ac[sc->col_cid[col]] += cnt;
                        }
                    bool inc = ba > rb;
                    size_t diff = inc ? ba - rb : rb - ba;
                    res_apply_diff(sa, as, np, diff, inc), res_apply_diff(fa, af, np, diff, inc), res_apply_diff(ca, ac, K, diff, inc);
                }
            }
        }
        res_apportion(sa, np, W, rs), res_apportion(fa, np, W, rf), res_apportion(ca, K, W, rc);
        size_t held = (B > 1 && t->cls) ? t->cls[b].held : pr;
        size_t hb = (size_t)(((ResWide)held * (ResWide)W) / (ResWide)(held + pr));
        for (size_t p = 0; p < np; p++)
            sa[p] = (ResWide)(W - hb) * sc->emp_s[p] + (ResWide)hb * rs[p],
            fa[p] = (ResWide)(W - hb) * sc->emp_f[p] + (ResWide)hb * rf[p];
        for (size_t c = 0; c < K; c++) ca[c] = (ResWide)(W - hb) * sc->emp_c[c] + (ResWide)hb * rc[c];
        res_apportion(sa, np, W, r->p_sheet_sym + b * np), res_apportion(fa, np, W, r->p_sheet_first + b * np), res_apportion(ca, K, W, r->p_sheet_coset + b * K);
        for (size_t p = 0; p < np; p++) { if (!r->p_sheet_sym[b * np + p]) r->p_sheet_sym[b * np + p] = 1; if (!r->p_sheet_first[b * np + p]) r->p_sheet_first[b * np + p] = 1; }
        for (size_t c = 0; c < K; c++) if (!r->p_sheet_coset[b * K + c]) r->p_sheet_coset[b * K + c] = 1;
    }
}
static void build_sheets(Holarchy *h) {
    FiberedResonance *r = &h->res;
    free_sheets(r);
    const Simplex *m = &h->lv[0].m;
    const Level *L = &h->lv[0];
    const Hold *t = &h->hold;
    size_t np = m->n_ports;
    if (!np || !m->wave) return;
    size_t B = t->n_cls > 1 ? t->n_cls : 1, K = h->cosets.n_cosets > 1 ? h->cosets.n_cosets : 1, W = m->wave;
    r->n_sheets = B, r->n_ports = np, r->n_units = L->n_units, r->n_cosets = K;
    size_t tau = t->span ? t->span : res_min_eps_den();
    if (B > 1 && t->trans.n == B && t->trans.classes == B && t->trans.bits && t->trans.start && t->trans.count) {
        ResWide tot = 0, sw = 0;
        for (size_t b = 0; b < B; b++) {
            const span *rb = t->trans.bits + b * t->trans.width;
            size_t idx = t->trans.start[b];
            for (size_t w0 = 0; w0 < t->trans.width; w0++)
                for (span bits = rb[w0]; bits; bits &= bits - 1) {
                    size_t col = w0 * SPAN_PLACES + (size_t)__builtin_ctzll(bits), cnt = t->trans.count[idx++];
                    tot += cnt;
                    if (col != b) sw += cnt;
                }
        }
        if (tot) tau = (size_t)((tot * (ResWide)(t->span ? t->span : 1)) / (sw + 1));
    }
    r->eps_den = tau < RES_QUAD ? RES_QUAD : tau, r->emp_obs = r->emp_sw = 0;
    r->w_prior = nought(B, sizeof *r->w_prior), r->mu_unit = nought(B, sizeof *r->mu_unit);
    r->mu_live = nought(B, sizeof *r->mu_live), r->mu_prompt = nought(B, sizeof *r->mu_prompt);
    r->p_sheet_sym = nought(B * np, sizeof *r->p_sheet_sym), r->p_sheet_first = nought(B * np, sizeof *r->p_sheet_first);
    r->p_sheet_coset = nought(B * K, sizeof *r->p_sheet_coset), r->p_glob_sym = nought(np, sizeof *r->p_glob_sym);
    r->p_glob_first = nought(np, sizeof *r->p_glob_first), r->p_glob_coset = nought(K, sizeof *r->p_glob_coset);
    ResWide *pw = nought(B, sizeof *pw);
    for (size_t b = 0; b < B; b++) pw[b] = (B > 1 && t->cls) ? (ResWide)t->cls[b].held + 1 : 1;
    res_apportion(pw, B, W, r->w_prior), free(pw);
    memcpy(r->mu_unit, r->w_prior, B * sizeof *r->mu_unit), memcpy(r->mu_live, r->w_prior, B * sizeof *r->mu_live);
    memcpy(r->mu_prompt, r->w_prior, B * sizeof *r->mu_prompt), r->prompt_anchored = false, r->last_sheet = res_argmax(r->mu_live, B);
    ResWide *in_s = nought(np, sizeof *in_s), *out_s = nought(np, sizeof *out_s), *in_f = nought(np, sizeof *in_f), *out_f = nought(np, sizeof *out_f);
    ResWide *in_c = nought(K, sizeof *in_c), *out_c = nought(K, sizeof *out_c);
    size_t sp_cap = res_max_spell(), *sp_buf = nought(sp_cap, sizeof *sp_buf);
    for (size_t u = 0; u < L->n_units; u++) {
        size_t nd = L->unit_node[u], len = 0;
        if (!nd) continue;
        size_t cnt = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1;
        for (size_t x = nd; x && len < sp_cap; x = L->runs.node[x].parent) sp_buf[len++] = L->runs.node[x].sym;
        if (!len) continue;
        bool in_h = B > 1 && u < t->n_sym;
        size_t fp = sp_buf[len - 1] < m->port_of_len ? m->port_of[sp_buf[len - 1]] : NONE, cid = unit_coset_id(h, u);
        if (fp != NONE) (in_h ? in_f : out_f)[fp] += cnt;
        for (size_t j = 0; j < len; j++) if (sp_buf[j] < m->port_of_len && m->port_of[sp_buf[j]] != NONE) (in_h ? in_s : out_s)[m->port_of[sp_buf[j]]] += cnt;
        if (cid < K) (in_h ? in_c : out_c)[cid] += cnt;
    }
    ResWide *ts = nought(np, sizeof *ts), *tf = nought(np, sizeof *tf), *tc = nought(K, sizeof *tc);
    for (size_t p = 0; p < np; p++) ts[p] = in_s[p] + out_s[p] + 1, tf[p] = in_f[p] + out_f[p] + 1;
    for (size_t c = 0; c < K; c++) tc[c] = in_c[c] + out_c[c] + 1;
    size_t *es = nought(np, sizeof *es), *ef = nought(np, sizeof *ef), *ec = nought(K, sizeof *ec);
    res_apportion(ts, np, W, es), res_apportion(tf, np, W, ef), res_apportion(tc, K, W, ec), free(ts), free(tf), free(tc);
    for (size_t p = 0; p < np; p++) { if (!es[p]) es[p] = 1; if (!ef[p]) ef[p] = 1; }
    for (size_t c = 0; c < K; c++) if (!ec[c]) ec[c] = 1;
    size_t ncol = B > 1 ? t->n_columns : 0;
    size_t *cc = ncol ? nought(ncol, sizeof *cc) : NULL, *cf = ncol ? nought(ncol, sizeof *cf) : NULL, *ci = ncol ? nought(ncol, sizeof *ci) : NULL;
    size_t *co = ncol ? nought(ncol, sizeof *co) : NULL, *cl = ncol ? nought(ncol, sizeof *cl) : NULL, *cp = NULL, cp_n = 0, cp_cap = 0;
    for (size_t col = 0; col < ncol; col++) {
        size_t u = t->column[col].sym, len = 0;
        if (u >= L->n_units || u >= t->n_sym || !L->unit_node[u]) continue;
        size_t nd = L->unit_node[u];
        for (size_t x = nd; x && len < sp_cap; x = L->runs.node[x].parent) sp_buf[len++] = L->runs.node[x].sym;
        if (!len) continue;
        cc[col] = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1;
        cf[col] = sp_buf[len - 1] < m->port_of_len ? m->port_of[sp_buf[len - 1]] : NONE, ci[col] = unit_coset_id(h, u), co[col] = cp_n;
        cp = room_for(cp, &cp_cap, cp_n + len, sizeof *cp);
        size_t pl = 0;
        for (size_t j = 0; j < len; j++) if (sp_buf[j] < m->port_of_len && m->port_of[sp_buf[j]] != NONE) cp[cp_n + pl++] = m->port_of[sp_buf[j]];
        cl[col] = pl, cp_n += pl;
    }
    free(sp_buf);
    size_t cores = h->hold.crew ? crew_size(h->hold.crew) : 1;
    if (!cores) cores = 1;
    SheetBuildCtx sc = {
        .h = h, .r = r, .in_sym = in_s, .out_sym = out_s, .in_fst = in_f, .out_fst = out_f, .in_cos = in_c, .out_cos = out_c,
        .emp_s = es, .emp_f = ef, .emp_c = ec, .col_cnt = cc, .col_fp = cf, .col_cid = ci, .col_off = co, .col_len = cl, .col_ports = cp,
        .B = B, .np = np, .K = K, .W = W, .sp_cap = sp_cap, .one_q = (size_t)1 << HOLD_FRACTION, .prior_rows = res_sheet_prior_rows(),
        .sym_acc = nought(cores * np, sizeof *sc.sym_acc), .fst_acc = nought(cores * np, sizeof *sc.fst_acc), .cos_acc = nought(cores * K, sizeof *sc.cos_acc),
        .abs_s = nought(cores * np, sizeof *sc.abs_s), .abs_f = nought(cores * np, sizeof *sc.abs_f), .abs_c = nought(cores * K, sizeof *sc.abs_c),
        .raw_s = nought(cores * np, sizeof *sc.raw_s), .raw_f = nought(cores * np, sizeof *sc.raw_f), .raw_c = nought(cores * K, sizeof *sc.raw_c),
        .sp_buf = nought(cores * sp_cap, sizeof *sc.sp_buf),
    };
    crew_run(h->hold.crew, B, build_sheets_part, &sc);
    free(sc.sym_acc), free(sc.fst_acc), free(sc.cos_acc), free(sc.abs_s), free(sc.abs_f), free(sc.abs_c);
    free(sc.raw_s), free(sc.raw_f), free(sc.raw_c), free(sc.sp_buf), free(cc), free(cf), free(ci), free(co), free(cl), free(cp);
    free(es), free(ef), free(ec), free(in_s), free(out_s), free(in_f), free(out_f), free(in_c), free(out_c);
    ResWide *gs = nought(np, sizeof *gs), *gf = nought(np, sizeof *gf), *gc = nought(K, sizeof *gc);
    for (size_t b = 0; b < B; b++) {
        ResWide wb = r->w_prior[b];
        for (size_t p = 0; p < np; p++) gs[p] += wb * r->p_sheet_sym[b * np + p], gf[p] += wb * r->p_sheet_first[b * np + p];
        for (size_t c = 0; c < K; c++) gc[c] += wb * r->p_sheet_coset[b * K + c];
    }
    res_apportion(gs, np, W, r->p_glob_sym), res_apportion(gf, np, W, r->p_glob_first), res_apportion(gc, K, W, r->p_glob_coset);
    for (size_t p = 0; p < np; p++) { if (!r->p_glob_sym[p]) r->p_glob_sym[p] = 1; if (!r->p_glob_first[p]) r->p_glob_first[p] = 1; }
    for (size_t c = 0; c < K; c++) if (!r->p_glob_coset[c]) r->p_glob_coset[c] = 1;
    free(gs), free(gf), free(gc);
}

typedef struct {
    const Hold *t; const FiberedResonance *r; const size_t *m_mass, *col_row;
    size_t B, M, U, n_rows, one_q, *acc_cov, *raw_r;
    ResWide *acc_num;
} MacroLikCtx;

static void macro_lik_part(void *ctx, size_t core, size_t from, size_t to) {
    MacroLikCtx *mc = ctx;
    const Hold *t = mc->t;
    const FiberedResonance *r = mc->r;
    size_t n_rows = mc->n_rows, one_q = mc->one_q;
    ResWide *an = mc->acc_num + core * n_rows;
    size_t *ac = mc->acc_cov + core * n_rows;
    for (size_t m = from; m < to; m++) {
        memset(an, 0, n_rows * sizeof *an), memset(ac, 0, n_rows * sizeof *ac);
        size_t wm = mc->m_mass[m];
        for (size_t b = 0; b < mc->B; b++) {
            if (r->basin_of[b] != m) continue;
            const Class *cl = &t->cls[b];
            size_t wb = cl->held + 1;
            for (size_t i = 0; i < cl->n_tilt; i++) {
                size_t u = cl->tilt[i].sym, row = u < mc->U ? r->macro_u_row[u] : NONE;
                if (row == NONE) continue;
                an[row] += (ResWide)wb * (((ResWide)cl->tilt[i].num << HOLD_FRACTION) / (ResWide)(cl->tilt[i].den ? cl->tilt[i].den : 1));
                ac[row] += wb;
            }
            for (size_t w0 = 0; w0 < cl->absent.words; w0++)
                for (span bits = cl->absent.w[w0]; bits; bits &= bits - 1) {
                    size_t c = w0 * SPAN_PLACES + (size_t)__builtin_ctzll(bits);
                    if (c < t->n_columns && mc->col_row[c] != NONE) ac[mc->col_row[c]] += wb;
                }
        }
        size_t *dst = mc->raw_r + m * n_rows, den = wm + 1;
        for (size_t row = 0; row < n_rows; row++) {
            size_t uncov = wm > ac[row] ? wm - ac[row] : 0;
            size_t rv = (size_t)((an[row] + (ResWide)(uncov + 1) * one_q) / (ResWide)den);
            dst[row] = rv ? rv : 1;
        }
    }
}
static bool macro_sig_keep(const Holarchy *h, const FiberedResonance *r, size_t u, size_t U) {
    return u < U && u < h->hold.n_sym && h->lv[0].unit_node[u] && u != r->idle_unit && !unit_is_sep(h, u) && !unit_is_rest(h, u);
}
static void build_macro_basins(Holarchy *h) {
    FiberedResonance *r = &h->res;
    free_macro(r);
    const Hold *t = &h->hold;
    const Level *L = &h->lv[0];
    size_t B = r->n_sheets, np = r->n_ports, U = r->n_units < L->n_units ? r->n_units : L->n_units, W = h->lv[0].m.wave;
    if (B <= 1 || !t->cls || !np || !W || !U) return;
    size_t m_nat = transport_root(B), M_cap = m_nat > res_max_ent_slots() ? m_nat : res_max_ent_slots();
    size_t M = B < M_cap ? B : M_cap, one_q = (size_t)1 << HOLD_FRACTION, sig_cap = SPAN_PLACES;
    r->basin_of = nought(B, sizeof *r->basin_of);
    if (B <= M_cap) {
        for (size_t b = 0; b < B; b++) r->basin_of[b] = b;
    } else {
        size_t *sig_off = nought(B + 1, sizeof *sig_off), *sig_u = nought(B * sig_cap + 1, sizeof *sig_u);
        size_t *sig_w = nought(B * sig_cap + 1, sizeof *sig_w), *df = nought(U, sizeof *df);
        for (size_t b = 0; b < B; b++)
            for (size_t i = 0; i < t->cls[b].n_tilt; i++)
                if (macro_sig_keep(h, r, t->cls[b].tilt[i].sym, U) && t->cls[b].tilt[i].num > t->cls[b].tilt[i].den) df[t->cls[b].tilt[i].sym]++;
        size_t tot_sig = 0, *lu = nought(sig_cap, sizeof *lu), *lw = nought(sig_cap, sizeof *lw), *ls = nought(sig_cap, sizeof *ls);
        bool keep_df1 = B <= (SPAN_PLACES << 1);
        for (size_t b = 0; b < B; b++) {
            const Class *cl = &t->cls[b];
            size_t nl = 0;
            for (size_t i = 0; i < cl->n_tilt; i++) {
                size_t u = cl->tilt[i].sym;
                if (!macro_sig_keep(h, r, u, U) || cl->tilt[i].num <= cl->tilt[i].den || df[u] < RES_PAIR || (df[u] << 1) > B) continue;
                size_t bag = tilt_ratio_q16(cl->tilt[i].num, cl->tilt[i].den);
                if (bag <= one_q) continue;
                size_t ex = sat_sheet(bag) - one_q, sc = (ex >> (HOLD_FRACTION >> 1)) * hold_places(B / df[u]) + 1;
                if (nl < sig_cap) lu[nl] = u, lw[nl] = ex, ls[nl] = sc, nl++;
                else { size_t mi = 0; for (size_t j = 1; j < nl; j++) if (ls[j] < ls[mi]) mi = j; if (sc > ls[mi]) lu[mi] = u, lw[mi] = ex, ls[mi] = sc; }
            }
            for (size_t i = 0; keep_df1 && i < cl->n_tilt && nl < sig_cap; i++) {
                size_t u = cl->tilt[i].sym;
                if (!macro_sig_keep(h, r, u, U) || cl->tilt[i].num <= cl->tilt[i].den || df[u] != 1) continue;
                size_t bag = tilt_ratio_q16(cl->tilt[i].num, cl->tilt[i].den);
                if (bag > one_q) lu[nl] = u, lw[nl] = sat_sheet(bag) - one_q, ls[nl] = lw[nl] >> (HOLD_FRACTION >> 1), nl++;
            }
            sig_off[b] = tot_sig;
            for (size_t j = 0; j < nl; j++) sig_u[tot_sig] = lu[j], sig_w[tot_sig] = lw[j], tot_sig++;
        }
        free(lu), free(lw), free(ls), sig_off[B] = tot_sig, memset(df, 0, U * sizeof *df);
        for (size_t k = 0; k < tot_sig; k++) df[sig_u[k]]++;
        size_t *inv_off = nought(U + 1, sizeof *inv_off), inv_tot = 0;
        for (size_t u = 0; u < U; u++) { inv_off[u] = inv_tot; if (df[u] >= RES_PAIR && (df[u] << 1) <= B) inv_tot += df[u]; }
        inv_off[U] = inv_tot;
        size_t *inv_b = nought(inv_tot + 1, sizeof *inv_b), *inv_cur = nought(U, sizeof *inv_cur);
        memcpy(inv_cur, inv_off, U * sizeof *inv_cur);
        for (size_t b = 0; b < B; b++)
            for (size_t k = sig_off[b]; k < sig_off[b + 1]; k++)
                if (df[sig_u[k]] >= RES_PAIR && (df[sig_u[k]] << 1) <= B) inv_b[inv_cur[sig_u[k]]++] = b;
        free(inv_cur);
        size_t *seeds = nought(M, sizeof *seeds), *hub = nought(B, sizeof *hub), *max_sim = nought(B, sizeof *max_sim);
        size_t *tmp_sim = nought(B, sizeof *tmp_sim), *touched = nought(B, sizeof *touched);
        bool *is_seed = nought(B, sizeof *is_seed);
        size_t s0 = 0;
        ResWide best_hub = 0;
        for (size_t b = 0; b < B; b++) {
            size_t deg = 0;
            for (size_t k = sig_off[b]; k < sig_off[b + 1]; k++) if (df[sig_u[k]] >= RES_PAIR && (df[sig_u[k]] << 1) <= B) deg += df[sig_u[k]] - 1;
            hub[b] = deg;
            ResWide sc = (ResWide)(deg + 1) * (ResWide)(t->cls[b].held + 1);
            if (sig_off[b + 1] > sig_off[b] && sc > best_hub) best_hub = sc, s0 = b;
        }
        seeds[0] = s0, is_seed[s0] = true;
        for (size_t m = 1; m < M; m++) {
            size_t prev = seeds[m - 1], nt = 0;
            for (size_t k = sig_off[prev]; k < sig_off[prev + 1]; k++) {
                size_t u = sig_u[k];
                if (df[u] < RES_PAIR || (df[u] << 1) > B) continue;
                size_t idf = hold_places(B / df[u]);
                for (size_t p = inv_off[u]; p < inv_off[u + 1]; p++) { size_t b = inv_b[p]; if (!tmp_sim[b]) touched[nt++] = b; tmp_sim[b] += idf; }
            }
            for (size_t i = 0; i < nt; i++) { size_t b = touched[i]; if (tmp_sim[b] > max_sim[b]) max_sim[b] = tmp_sim[b]; tmp_sim[b] = 0; }
            size_t best_b = NONE;
            ResWide best_sc = 0;
            for (size_t pass = 0; pass < RES_PAIR && best_b == NONE; pass++)
                for (size_t b = 0; b < B; b++) {
                    if (is_seed[b] || (!pass && sig_off[b + 1] - sig_off[b] < RES_QUAD)) continue;
                    ResWide sc = ((ResWide)(hub[b] + 1) * (ResWide)(t->cls[b].held + 1)) / ((ResWide)max_sim[b] + 1);
                    if (best_b == NONE || sc > best_sc) best_b = b, best_sc = sc;
                }
            if (best_b == NONE) { M = m; break; }
            seeds[m] = best_b, is_seed[best_b] = true;
        }
        free(is_seed), free(hub), free(max_sim), free(tmp_sim), free(touched);
        size_t *b_score = nought(B * M, sizeof *b_score);
        for (size_t m = 0; m < M; m++)
            for (size_t k = sig_off[seeds[m]]; k < sig_off[seeds[m] + 1]; k++) {
                size_t u = sig_u[k];
                if (df[u] < RES_PAIR || (df[u] << 1) > B) continue;
                size_t idf = hold_places(B / df[u]);
                for (size_t p = inv_off[u]; p < inv_off[u + 1]; p++) b_score[inv_b[p] * M + m] += idf;
            }
        for (size_t b = 0; b < B; b++) {
            size_t best_m = NONE, best_v = 0;
            for (size_t m = 0; m < M; m++) if (b_score[b * M + m] > best_v) best_v = b_score[b * M + m], best_m = m;
            r->basin_of[b] = best_m;
        }
        for (size_t m = 0; m < M; m++) r->basin_of[seeds[m]] = m;
        free(b_score), free(seeds), free(inv_off), free(inv_b);
        size_t cent_cap = SPAN_PLACES << 1, mark_gen = 1;
        size_t *top_u = nought(cent_cap, sizeof *top_u), *top_w = nought(cent_cap, sizeof *top_w);
        size_t *acc_u = nought(U, sizeof *acc_u), *acc_mark = nought(U, sizeof *acc_mark), *u_list = nought(U, sizeof *u_list);
        size_t *c_u = nought(M * cent_cap + 1, sizeof *c_u), *c_w = nought(M * cent_cap + 1, sizeof *c_w), *c_off = nought(M + 1, sizeof *c_off);
        size_t *u_m_off = nought(U + 1, sizeof *u_m_off), *u_m_cnt = nought(U, sizeof *u_m_cnt);
        size_t *u_m_id = nought(M * cent_cap + 1, sizeof *u_m_id), *u_m_wt = nought(M * cent_cap + 1, sizeof *u_m_wt);
        ResWide *m_sc = nought(M, sizeof *m_sc);
        size_t *next_b = nought(B, sizeof *next_b);
        bool has_tr = t->trans.n == B && t->trans.classes == B && t->trans.bits && t->trans.start && t->trans.count;
        for (size_t iter = 0; iter < RES_CENT_ITERS; iter++) {
            size_t tot_c = 0, run = 0;
            memset(u_m_cnt, 0, U * sizeof *u_m_cnt);
            for (size_t m = 0; m < M; m++) {
                size_t nu = 0, b_mass = 0, nt = 0;
                mark_gen++;
                for (size_t b = 0; b < B; b++) {
                    if (r->basin_of[b] != m) continue;
                    size_t wb = t->cls[b].held + 1;
                    b_mass += wb;
                    for (size_t k = sig_off[b]; k < sig_off[b + 1]; k++) {
                        size_t u = sig_u[k];
                        if (df[u] < RES_PAIR || (df[u] << 1) > B) continue;
                        if (acc_mark[u] != mark_gen) acc_mark[u] = mark_gen, acc_u[u] = 0, u_list[nu++] = u;
                        acc_u[u] += (wb * (sig_w[k] >> (HOLD_FRACTION >> 1))) + 1;
                    }
                }
                if (!b_mass) b_mass = 1;
                for (size_t i = 0; i < nu; i++) {
                    size_t u = u_list[i], wv = ((acc_u[u] << (HOLD_FRACTION >> 1)) / b_mass) * hold_places(B / df[u]);
                    if (!wv) wv = 1;
                    if (nt < cent_cap) top_u[nt] = u, top_w[nt] = wv, nt++;
                    else { size_t mi = 0; for (size_t j = 1; j < nt; j++) if (top_w[j] < top_w[mi]) mi = j; if (wv > top_w[mi]) top_u[mi] = u, top_w[mi] = wv; }
                }
                c_off[m] = tot_c;
                for (size_t j = 0; j < nt; j++) c_u[tot_c] = top_u[j], c_w[tot_c] = top_w[j], u_m_cnt[top_u[j]]++, tot_c++;
            }
            c_off[M] = tot_c;
            for (size_t u = 0; u < U; u++) u_m_off[u] = run, run += u_m_cnt[u], u_m_cnt[u] = u_m_off[u];
            u_m_off[U] = run;
            for (size_t m = 0; m < M; m++)
                for (size_t k = c_off[m]; k < c_off[m + 1]; k++) { size_t pos = u_m_cnt[c_u[k]]++; u_m_id[pos] = m, u_m_wt[pos] = c_w[k]; }
            for (size_t b = 0; b < B; b++) {
                memset(m_sc, 0, M * sizeof *m_sc);
                for (size_t k = sig_off[b]; k < sig_off[b + 1]; k++)
                    for (size_t p = u_m_off[sig_u[k]]; p < u_m_off[sig_u[k] + 1]; p++)
                        m_sc[u_m_id[p]] += (ResWide)u_m_wt[p] * (ResWide)(sig_w[k] >> (HOLD_FRACTION >> 1));
                if (has_tr) {
                    const span *rb = t->trans.bits + b * t->trans.width;
                    size_t idx = t->trans.start[b];
                    for (size_t w0 = 0; w0 < t->trans.width; w0++)
                        for (span bits = rb[w0]; bits; bits &= bits - 1) {
                            size_t col = w0 * SPAN_PLACES + (size_t)__builtin_ctzll(bits);
                            if (col < B && col != b && r->basin_of[col] < M) m_sc[r->basin_of[col]] += (ResWide)t->trans.count[idx] << (HOLD_FRACTION >> 1);
                            idx++;
                        }
                }
                size_t best_m = r->basin_of[b];
                ResWide best_v = 0;
                for (size_t m = 0; m < M; m++) if (m_sc[m] > best_v) best_v = m_sc[m], best_m = m;
                next_b[b] = best_m;
            }
            memcpy(r->basin_of, next_b, B * sizeof *r->basin_of);
        }
        for (size_t b = 0; b < B; b++) if (r->basin_of[b] >= M) r->basin_of[b] = 0;
        free(next_b), free(top_u), free(top_w), free(acc_u), free(acc_mark), free(u_list), free(c_u), free(c_w), free(c_off);
        free(u_m_off), free(u_m_cnt), free(u_m_id), free(u_m_wt), free(m_sc), free(sig_off), free(sig_u), free(sig_w), free(df);
    }
    size_t *b_cnt = nought(M, sizeof *b_cnt), *remap = nought(M, sizeof *remap), M_live = 0;
    for (size_t b = 0; b < B; b++) b_cnt[r->basin_of[b]]++;
    for (size_t m = 0; m < M; m++) remap[m] = b_cnt[m] ? M_live++ : NONE;
    for (size_t b = 0; b < B; b++) r->basin_of[b] = remap[r->basin_of[b]];
    free(b_cnt), free(remap), M = M_live;
    if (M <= 1) { free_macro(r); return; }
    r->n_macro = M, r->pin_macro_n = r->pin_macro_cap = M;
    r->w_macro_prior = nought(M, sizeof *r->w_macro_prior), r->mu_macro = nought(M, sizeof *r->mu_macro);
    r->mu_macro_prompt = nought(M, sizeof *r->mu_macro_prompt), r->pin_macro = nought(M, sizeof *r->pin_macro);
    r->p_macro_first = nought(M * np, sizeof *r->p_macro_first), r->macro_log_q16 = nought(M, sizeof *r->macro_log_q16);
    r->macro_lik_tmp = nought(M, sizeof *r->macro_lik_tmp);
    ResWide *mw = nought(M, sizeof *mw), *pf_acc = nought(M * np, sizeof *pf_acc);
    size_t *m_mass = nought(M, sizeof *m_mass);
    for (size_t b = 0; b < B; b++) {
        size_t m = r->basin_of[b];
        ResWide wb = r->w_prior[b];
        mw[m] += wb, m_mass[m] += t->cls[b].held + 1;
        for (size_t p = 0; p < np; p++) pf_acc[m * np + p] += wb * r->p_sheet_first[b * np + p];
    }
    res_apportion(mw, M, W, r->w_macro_prior), free(mw);
    memcpy(r->mu_macro, r->w_macro_prior, M * sizeof *r->mu_macro);
    memcpy(r->mu_macro_prompt, r->w_macro_prior, M * sizeof *r->mu_macro_prompt);
    memcpy(r->pin_macro, r->w_macro_prior, M * sizeof *r->pin_macro);
    /* Precompute certified dyadic log-ratios, partition check, and peak order once per rebuild (0 bignums/byte). */
    const GrainShift g = grain_shift(HOLD_FRACTION), g_hi = grain_shift(SPAN_PLACES);
    Count cW = {0}, cm = {0}, cp_hi = {0};
    count_of(&cW, W);
    SignedDyadic log_z = {0};
    size_t peak_m = 0;
    count_of(&cp_hi, r->w_macro_prior[0] ? r->w_macro_prior[0] : 1);
    for (size_t m = 0; m < M; m++) {
        size_t wm = r->w_macro_prior[m] ? r->w_macro_prior[m] : 1;
        SignedDyadic lr = {0}, lp = {0}, lz_next = {0};
        count_of(&cm, wm);
        chart_log2_ratio(&lr, &cW, &cm, g);
        chart_log2_ratio(&lp, &cm, &cW, g);
        if (!m) signed_dyadic_copy(&log_z, &lp);
        else chart_log2_add(&lz_next, &log_z, &lp, g), signed_dyadic_free(&log_z), log_z = lz_next;
        if (m && chart_ziv_log2_cmp(&cm, &cW, &cp_hi, &cW, g, g_hi, NULL) == ENC_ABOVE)
            peak_m = m, count_of(&cp_hi, wm);
        r->macro_log_q16[m] = (!lr.hi.back.n && lr.hi.fore.n) ? (lr.hi.fore.n > 1 ? SIZE_MAX : (size_t)lr.hi.fore.limb[0]) : 0;
        signed_dyadic_free(&lr), signed_dyadic_free(&lp);
    }
    if (log_z.hi.fore.n && !log_z.hi.back.n) {
        size_t shift = log_z.hi.fore.n > 1 ? 0 : (size_t)log_z.hi.fore.limb[0];
        if (shift > 0 && peak_m < M) r->macro_log_q16[peak_m] += shift;
    }
    signed_dyadic_free(&log_z), count_free(&cW), count_free(&cm), count_free(&cp_hi);
    for (size_t m = 0; m < M; m++) {
        res_apportion(pf_acc + m * np, np, W, r->p_macro_first + m * np);
        for (size_t p = 0; p < np; p++) if (!r->p_macro_first[m * np + p]) r->p_macro_first[m * np + p] = 1;
    }
    free(pf_acc);
    r->macro_u_row = nought(U, sizeof *r->macro_u_row);
    for (size_t u = 0; u < U; u++) r->macro_u_row[u] = NONE;
    size_t *col_row = nought(t->n_columns + 1, sizeof *col_row), n_rows = 0;
    for (size_t c = 0; c < t->n_columns; c++) {
        size_t u = t->column[c].sym;
        if (u < U && u < t->n_sym && L->unit_node[u]) { if (r->macro_u_row[u] == NONE) r->macro_u_row[u] = n_rows++; col_row[c] = r->macro_u_row[u]; }
        else col_row[c] = NONE;
    }
    for (size_t b = 0; b < B; b++)
        for (size_t i = 0; i < t->cls[b].n_tilt; i++) {
            size_t u = t->cls[b].tilt[i].sym;
            if (u < U && u < t->n_sym && L->unit_node[u] && r->macro_u_row[u] == NONE) r->macro_u_row[u] = n_rows++;
        }
    r->n_macro_u = n_rows;
    if (n_rows) {
        size_t cores = crew_size(h->hold.crew), *raw_r = nought(M * n_rows, sizeof *raw_r);
        MacroLikCtx mc = {.t = t, .r = r, .m_mass = m_mass, .col_row = col_row, .B = B, .M = M, .U = U, .n_rows = n_rows,
                          .one_q = one_q, .raw_r = raw_r, .acc_num = nought(cores * n_rows, sizeof *mc.acc_num), .acc_cov = nought(cores * n_rows, sizeof *mc.acc_cov)};
        crew_run(h->hold.crew, M, macro_lik_part, &mc);
        free(mc.acc_num), free(mc.acc_cov);
        r->macro_lik = nought(n_rows * M, sizeof *r->macro_lik);
        size_t sh = res_doob_sh();
        for (size_t row = 0; row < n_rows; row++) {
            ResWide mean_w = 0;
            for (size_t m = 0; m < M; m++) mean_w += (ResWide)r->w_macro_prior[m] * raw_r[m * n_rows + row];
            size_t mean = (size_t)(mean_w / W);
            if (!mean) mean = 1;
            unsigned short *dst = r->macro_lik + row * M;
            for (size_t m = 0; m < M; m++) {
                size_t lq = sat_macro((size_t)(((ResWide)raw_r[m * n_rows + row] * one_q) / mean)) >> sh;
                dst[m] = (unsigned short)(lq ? lq : 1);
            }
        }
        free(raw_r);
    }
    free(col_row), free(m_mass);
}

/* ---- Stage D: Compact Fibered Live receptor + Mode-1 operator certification ---- */
typedef struct { size_t open_key, close_unit, count; } PairVote;
typedef struct {
    size_t *prow, *ent_u, ep_cap, max_slots, min_op, max_rel_eps, K, rel_done, min_open_cnt, pair_cap;
    PairVote *u_votes, *c_votes, *cl_votes;
    size_t nu_v, cu_v, nc_v, cc_v, ncl_v, ccl_v;
} LiveBuildCtx;

static void pair_vote_add(PairVote **arr, size_t *n, size_t *cap, size_t ok, size_t cu) {
    for (size_t i = 0; i < *n; i++) if ((*arr)[i].open_key == ok && (*arr)[i].close_unit == cu) { (*arr)[i].count++; return; }
    *arr = room_for(*arr, cap, *n + 1, sizeof **arr), (*arr)[(*n)++] = (PairVote){ok, cu, 1};
}
static ResOpPair *pair_vote_pack(const PairVote *v, size_t nv, bool strict_maj, size_t *out_n) {
    *out_n = 0;
    if (!nv) return NULL;
    size_t cap = 0;
    ResOpPair *map = NULL;
    for (size_t i = 0; i < nv; i++) {
        size_t ok = v[i].open_key, best_u = NONE, best_c = 0, tot = 0;
        bool seen = false;
        for (size_t j = 0; j < *out_n; j++) if (map[j].open_key == ok) { seen = true; break; }
        if (seen) continue;
        for (size_t j = i; j < nv; j++) if (v[j].open_key == ok) { tot += v[j].count; if (v[j].count > best_c) best_c = v[j].count, best_u = v[j].close_unit; }
        if (best_u != NONE && best_c >= res_min_pair_hits() && (strict_maj ? ((best_c << 1) > tot) : ((best_c * RES_TRIPLE) >= tot)))
            map = room_for(map, &cap, *out_n + 1, sizeof *map), map[(*out_n)++] = (ResOpPair){ok, best_u, best_c, tot};
    }
    return map;
}
static size_t pair_map_lookup(const ResOpPair *map, size_t n, size_t key) {
    for (size_t i = 0; i < n; i++) if (map[i].open_key == key) return map[i].close_unit;
    return NONE;
}
static void rel_pool_add(FiberedResonance *r, const size_t *ep, size_t elen, size_t max_eps) {
    if (!elen || r->n_rel_eps >= max_eps) return;
    for (size_t e = 0; e < r->n_rel_eps; e++)
        if (r->rel_off[e + 1] - r->rel_off[e] == elen && !memcmp(r->rel_pool + r->rel_off[e], ep, elen * sizeof *ep)) return;
    if (!r->n_rel_eps) r->rel_off = room_for(r->rel_off, &r->rel_off_cap, RES_PAIR, sizeof *r->rel_off), r->rel_off[0] = 0;
    r->rel_pool = room_for(r->rel_pool, &r->rel_pool_cap, r->rel_pool_n + elen, sizeof *r->rel_pool);
    memcpy(r->rel_pool + r->rel_pool_n, ep, elen * sizeof *ep), r->rel_pool_n += elen;
    r->rel_off = room_for(r->rel_off, &r->rel_off_cap, r->n_rel_eps + RES_PAIR, sizeof *r->rel_off);
    r->rel_off[++r->n_rel_eps] = r->rel_pool_n;
}
static size_t coarse_op_slot(FiberedResonance *r, size_t op, bool create) {
    for (size_t i = 0; i < r->n_coarse_ops; i++) if (r->coarse_ops[i] == op) return i;
    if (!create || r->n_coarse_ops >= r->live_k) return NONE;
    if (r->n_coarse_ops >= r->coarse_ops_cap) {
        size_t ev_cap = r->coarse_ops_cap;
        r->coarse_ops = room_for(r->coarse_ops, &r->coarse_ops_cap, r->n_coarse_ops + 1, sizeof *r->coarse_ops);
        r->coarse_ev = nought_for(r->coarse_ev, &ev_cap, r->coarse_ops_cap, sizeof *r->coarse_ev);
    }
    size_t slot = r->n_coarse_ops++;
    r->coarse_ops[slot] = op, r->coarse_ev[slot] = (ResOpEv){0};
    return slot;
}
static bool op_certified(const FiberedResonance *r, size_t op, size_t *cert_q16_out) {
    size_t slot = NONE;
    for (size_t i = 0; i < r->n_coarse_ops; i++) if (r->coarse_ops[i] == op) { slot = i; break; }
    if (slot == NONE) return false;
    const ResOpEv *oe = &r->coarse_ev[slot];
    size_t tot = oe->upper_hits + oe->missed;
    if (!preserve(oe->ev) || oe->lower_hits <= oe->missed) return false;
    if (r->live_places > 1 && oe->diag && resonance_withdrawal_radius(RES_PAIR, 1, tot, oe->upper_hits, oe->diag) < 1) return false;
    if (cert_q16_out) {
        size_t one = (size_t)1 << HOLD_FRACTION, q = (size_t)(((ResWide)oe->lower_hits << HOLD_FRACTION) / (ResWide)(tot + 1));
        *cert_q16_out = q < (one >> 1) ? (one >> 1) : (q > one ? one : q);
    }
    return true;
}
bool resonance_op_certified(const FiberedResonance *r, size_t op) { return r && op_certified(r, op, NULL); }
static bool pair_certified(const FiberedResonance *r, size_t open_u, size_t close_u, size_t *cert_q16_out) {
    if (!r || open_u == NONE || close_u == NONE) return false;
    const ResOpPair *pr = NULL;
    for (size_t i = 0; i < r->n_op_unit; i++) if (r->op_unit_map[i].open_key == open_u && r->op_unit_map[i].close_unit == close_u) { pr = &r->op_unit_map[i]; break; }
    if (!pr || pr->hits < res_min_pair_hits() || (pr->hits < pr->total && pr->total - pr->hits > (pr->total >> RES_PAIR))) return false;
    if (op_certified(r, close_u, cert_q16_out)) return true;
    for (size_t i = 0; i < r->n_coarse_ops; i++) if (r->coarse_ops[i] == close_u && r->coarse_ev[i].upper_hits < res_min_pair_hits()) return false;
    if (cert_q16_out) {
        size_t one = (size_t)1 << HOLD_FRACTION, q = (size_t)(((ResWide)pr->hits << HOLD_FRACTION) / (ResWide)(pr->total + 1));
        *cert_q16_out = q < (one >> 1) ? (one >> 1) : (q > one ? one : q);
    }
    return true;
}
bool resonance_pair_certified(const FiberedResonance *r, size_t open_u, size_t close_u) { return pair_certified(r, open_u, close_u, NULL); }

static bool train_live_episode(Holarchy *h, LiveBuildCtx *bc, const size_t *ep, size_t elen,
                               size_t place_id, size_t *pl_rel, size_t per_place_cap, bool *paired_out) {
    FiberedResonance *r = &h->res;
    bool trained = false, has_pair = false;
    for (size_t q = RES_TRIPLE; q < elen && bc->rel_done < bc->max_rel_eps && *pl_rel < per_place_cap; q++) {
        size_t ans = ep[q], op = ep[q - 1], cue = ep[q - RES_PAIR];
        if (ans == cue || op == ans || op == cue || ep_is_rest(h, ans) || ep_is_rest(h, cue) || ep_is_rest(h, op) || unit_is_sep(h, ans) || unit_is_sep(h, cue) || unit_is_sep(h, op)) continue;
        size_t c_ans = res_unit_count(h, ans), c_cue = res_unit_count(h, cue), c_op = res_unit_count(h, op), c_max = c_ans > c_cue ? c_ans : c_cue;
        if (c_op < bc->min_op || (c_op << 1) < c_max) continue;
        size_t ans_f = NONE, cue_f = NONE, open_pos = NONE, open_u = NONE;
        bool has_rest = false;
        for (size_t j = 0; j + RES_PAIR < q; j++) { if (ans_f == NONE && ep[j] == ans) ans_f = j; if (cue_f == NONE && ep[j] == cue) cue_f = j; }
        if (ans_f == NONE || cue_f == NONE) continue;
        for (size_t j = ans_f + 1; j < q - RES_PAIR && !has_rest; j++) has_rest = ep_is_rest(h, ep[j]);
        if (!has_rest) continue;
        for (size_t j = 0; j + RES_PAIR < q && open_pos == NONE; j++) {
            size_t cu = ep[j + 1];
            if (ep[j] != ans || cu == ans || cu == cue || unit_is_sep(h, cu) || ep_is_rest(h, cu) || res_unit_count(h, cu) < bc->min_op || (res_unit_count(h, cu) << 1) < c_max) continue;
            for (size_t k = j + RES_PAIR; k < q && !ep_is_rest(h, ep[k]); k++) if (ep[k] == cue) { open_pos = j + 1, open_u = cu; break; }
        }
        if (c_op < (c_max << 1) && open_pos == NONE) continue;
        size_t ep_lm_th = c_op >= (c_max << 1) ? (c_op >> 1) : (c_max << 1), op_slot = coarse_op_slot(r, op, true), n_ent = 0;
        if (ep_lm_th < bc->min_op) ep_lm_th = bc->min_op;
        if (open_pos != NONE && bc->pair_cap) {
            size_t seen = 0;
            for (size_t vi = 0; vi < bc->nu_v; vi++) if (bc->u_votes[vi].open_key == open_u) seen += bc->u_votes[vi].count;
            if (seen >= bc->pair_cap) continue;
        }
        for (size_t j = 0; j <= q; j++) {
            size_t u = ep[j];
            if (u == cue) bc->prow[j] = r->live_coincide;
            else if (ep_is_rest(h, u)) bc->prow[j] = r->live_rest;
            else if (j == q - 1 || j == open_pos || unit_is_sep(h, u) || res_unit_count(h, u) >= ep_lm_th) bc->prow[j] = 1 + unit_coset_id(h, u);
            else {
                size_t slot = NONE;
                for (size_t s0 = 0; s0 < n_ent; s0++) if (bc->ent_u[s0] == u) { slot = s0; break; }
                if (slot == NONE) slot = n_ent < bc->max_slots ? n_ent++ : (n_ent - 1), bc->ent_u[slot] = u;
                bc->prow[j] = r->live_first_ent + ((bc->rel_done + slot) % bc->max_slots);
            }
        }
        live_hear(&r->live, bc->prow, q + 1);
        if (op_slot != NONE) {
            ResOpEv *oe = &r->coarse_ev[op_slot];
            size_t cue_occ = 0;
            for (size_t j = 0; j + RES_PAIR < q; j++) if (ep[j] == cue) cue_occ++;
            witness(&oe->ev, true, false), oe->upper_hits++;
            if (cue_occ == 1 || open_pos != NONE) oe->lower_hits++;
            if (oe->last_place != place_id + 1) oe->last_place = place_id + 1, oe->place_hits = 0;
            oe->diag += (oe->place_hits << 1) + 1, oe->place_hits++;
        }
        if (q + 1 < elen && unit_is_sep(h, ep[q + 1])) pair_vote_add(&bc->cl_votes, &bc->ncl_v, &bc->ccl_v, op, ep[q + 1]);
        bc->rel_done++, (*pl_rel)++, trained = true;
        if (open_pos != NONE) {
            size_t c_open = res_unit_count(h, open_u), oc = coset_of(&h->cosets, open_u);
            has_pair = true;
            if (c_open && (!bc->min_open_cnt || c_open < bc->min_open_cnt)) bc->min_open_cnt = c_open;
            pair_vote_add(&bc->u_votes, &bc->nu_v, &bc->cu_v, open_u, op);
            if (oc != NONE && oc < bc->K) pair_vote_add(&bc->c_votes, &bc->nc_v, &bc->cc_v, oc, op);
        }
    }
    if (paired_out) *paired_out = has_pair;
    return trained;
}
static void build_live(Holarchy *h, size_t max_rel_eps) {
    FiberedResonance *r = &h->res;
    live_free(&r->live), free(r->coarse_ops), free(r->coarse_ev), free(r->op_unit_map), free(r->op_coset_map), free(r->op_close_map);
    r->coarse_ops = NULL, r->coarse_ev = NULL, r->n_coarse_ops = r->coarse_ops_cap = 0;
    r->op_unit_map = r->op_coset_map = r->op_close_map = NULL, r->n_op_unit = r->n_op_coset = r->n_op_close = r->live_trained_eps = 0;
    r->trail_rest_sym = NONE, r->live_ready = false;
    const Hold *t = &h->hold;
    if (h->n < RES_PAIR || h->cosets.n_cosets <= 1 || !max_rel_eps) return;
    size_t K = h->cosets.n_cosets, max_slots = res_max_ent_slots();
    r->live_k = K, r->live_coincide = K + 1, r->live_rest = K + RES_PAIR, r->live_first_ent = r->live_rest + 1;
    size_t seed_n = r->live_first_ent + max_slots, *seed = nought(seed_n, sizeof *seed);
    live_preserve(&r->live, RES_PAIR, false);
    for (size_t k = 0; k < seed_n; k++) seed[k] = k;
    live_hear(&r->live, seed, seed_n), free(seed);
    size_t ep_cap = res_max_ep_len(), exp_cap = ep_cap << 1, *ep = nought(ep_cap, sizeof *ep), *exp = nought(exp_cap, sizeof *exp), n_places = t->n_place + 1;
    size_t trail_votes[(size_t)1 << CHAR_BIT] = {0};
    LiveBuildCtx bc = {.prow = nought(exp_cap, sizeof *bc.prow), .ent_u = nought(max_slots, sizeof *bc.ent_u),
                       .ep_cap = exp_cap, .max_slots = max_slots, .min_op = res_min_op_cnt(h), .max_rel_eps = max_rel_eps, .K = K};
    r->live_places = n_places;
    const Level *L0 = &h->lv[0];
    size_t *pl_pos = nought(n_places, sizeof *pl_pos), init_rel = 0, dcap = res_dyn_rel_cap(h);
    if (r->n_rel_eps && r->rel_pool && r->rel_off) {
        size_t w_ep = 0, w_pos = 0;
        for (size_t e = 0; e < r->n_rel_eps; e++) {
            size_t s0 = r->rel_off[e], len = r->rel_off[e + 1] - s0;
            bool alive = len >= RES_QUAD && len <= ep_cap;
            for (size_t j = 0; j < len && alive; j++) alive = r->rel_pool[s0 + j] < L0->n_units && L0->unit_node[r->rel_pool[s0 + j]];
            if (!alive) continue;
            if (w_pos != s0) memmove(r->rel_pool + w_pos, r->rel_pool + s0, len * sizeof *r->rel_pool);
            r->rel_off[w_ep] = w_pos, w_pos += len, r->rel_off[++w_ep] = w_pos;
        }
        r->n_rel_eps = w_ep, r->rel_pool_n = w_pos, init_rel = w_ep;
    }
    bool *seen_rel = init_rel ? nought(init_rel, sizeof *seen_rel) : NULL;
    size_t cap_ref = max_rel_eps > dcap ? max_rel_eps : dcap, p_cap0 = n_places > 1 ? (cap_ref / n_places) : cap_ref;
    if (p_cap0 < RES_MIN_PLACE_EPS) p_cap0 = RES_MIN_PLACE_EPS;
    for (size_t sweep = 0; sweep < RES_PAIR && bc.rel_done < max_rel_eps; sweep++) {
        size_t per_p = sweep ? max_rel_eps : p_cap0;
        bc.pair_cap = sweep ? 0 : (dcap >> RES_PAIR);
        for (size_t p = 0; p < n_places && bc.rel_done < max_rel_eps; p++) {
            size_t len = p < t->n_place ? t->place[p].n : t->n_seq, i = pl_pos[p], pl_rel = 0;
            const size_t *seq = p < t->n_place ? t->place[p].seq : t->seq;
            while (i < len && bc.rel_done < max_rel_eps && pl_rel < per_p) {
                size_t elen = 0, rests = 0;
                while (i < len && elen < ep_cap) {
                    size_t u = seq[i++];
                    if (u == r->idle_unit) continue;
                    ep[elen++] = u;
                    if (unit_is_rest(h, u) && (++rests >= RES_LIVE_EP_MAX_RESTS || (elen > 1 && unit_is_rest(h, ep[elen - RES_PAIR]))) && elen >= RES_QUAD) break;
                }
                if (elen < RES_QUAD) continue;
                for (size_t e = 0; e < init_rel; e++)
                    if (r->rel_off[e + 1] - r->rel_off[e] == elen && !memcmp(r->rel_pool + r->rel_off[e], ep, elen * sizeof *ep)) { seen_rel[e] = true; break; }
                bool has_pair = false;
                size_t ts = res_discover_trail_rest(h, ep, elen);
                size_t xn = ts != NONE ? res_expand_ep(h, ep, elen, ts, exp, exp_cap) : elen;
                (void)train_live_episode(h, &bc, ts != NONE ? exp : ep, xn, n_places + p, &pl_rel, per_p, &has_pair);
                if (has_pair) {
                    if (ts != NONE) trail_votes[ts]++;
                    rel_pool_add(r, ep, elen, max_rel_eps);
                }
            }
            pl_pos[p] = i;
        }
    }
    bc.pair_cap = 0;
    for (size_t e = 0; e < init_rel && bc.rel_done < max_rel_eps; e++) {
        size_t dummy = 0, len_e = r->rel_off[e + 1] - r->rel_off[e];
        const size_t *pe = r->rel_pool + r->rel_off[e];
        if (!seen_rel[e]) {
            bool hp = false;
            size_t ts = res_discover_trail_rest(h, pe, len_e);
            size_t xn = ts != NONE ? res_expand_ep(h, pe, len_e, ts, exp, exp_cap) : len_e;
            (void)train_live_episode(h, &bc, ts != NONE ? exp : pe, xn, e, &dummy, max_rel_eps, &hp);
            if (hp && ts != NONE) trail_votes[ts]++;
        }
    }
    size_t best_ts = NONE, best_tv = 0;
    for (size_t s0 = 0; s0 < ((size_t)1 << CHAR_BIT); s0++) if (trail_votes[s0] > best_tv) best_tv = trail_votes[s0], best_ts = s0;
    if (best_ts != NONE && best_tv >= res_min_pair_hits()) r->trail_rest_sym = best_ts;
    free(seen_rel), free(pl_pos);
    for (size_t p = 0; r->n_coarse_ops && p < n_places; p++) {
        size_t len = p < t->n_place ? t->place[p].n : t->n_seq;
        const size_t *seq = p < t->n_place ? t->place[p].seq : t->seq;
        for (size_t i = 0; i < len; ) {
            size_t elen = 0, rests = 0;
            while (i < len && elen < ep_cap) {
                size_t u = seq[i++];
                if (u == r->idle_unit) continue;
                ep[elen++] = u;
                if (unit_is_rest(h, u) && ++rests >= RES_NEG_EP_MAX_RESTS && elen >= RES_QUAD) break;
            }
            const size_t *np_ep = r->trail_rest_sym != NONE ? exp : ep;
            size_t np_n = r->trail_rest_sym != NONE ? res_expand_ep(h, ep, elen, r->trail_rest_sym, exp, exp_cap) : elen;
            for (size_t q = RES_TRIPLE; np_n >= RES_QUAD && q < np_n; q++) {
                size_t op = np_ep[q - 1], op_slot = coarse_op_slot(r, op, false), cue = np_ep[q - RES_PAIR], ans = np_ep[q];
                if (op_slot == NONE || unit_is_sep(h, cue) || ep_is_rest(h, cue) || unit_is_sep(h, op) || ep_is_rest(h, op)) continue;
                size_t c_op = res_unit_count(h, op), cue_f = NONE;
                if (c_op < bc.min_op || (c_op << 1) < res_unit_count(h, cue)) continue;
                bool rest_mid = false, is_pos = false;
                for (size_t j = 0; j + RES_PAIR < q; j++) { if (np_ep[j] == cue && cue_f == NONE) cue_f = j; if (cue_f != NONE && ep_is_rest(h, np_ep[j])) rest_mid = true; }
                if (cue_f == NONE || !rest_mid) continue;
                if (ans != cue && !unit_is_sep(h, ans) && !ep_is_rest(h, ans) && (c_op << 1) >= res_unit_count(h, ans))
                    for (size_t j = 0; j + RES_PAIR < q && !is_pos; j++)
                        if (np_ep[j] == ans) for (size_t k = j + 1; k < q - RES_PAIR && !is_pos; k++) is_pos = ep_is_rest(h, np_ep[k]);
                if (!is_pos) witness(&r->coarse_ev[op_slot].ev, false, true), r->coarse_ev[op_slot].missed++;
            }
        }
    }
    r->op_unit_map = pair_vote_pack(bc.u_votes, bc.nu_v, true, &r->n_op_unit);
    r->op_coset_map = pair_vote_pack(bc.c_votes, bc.nc_v, false, &r->n_op_coset);
    r->op_close_map = pair_vote_pack(bc.cl_votes, bc.ncl_v, true, &r->n_op_close);
    size_t max_votes = 0, win_min = 0;
    for (size_t i = 0; i < r->n_op_unit; i++) if (r->op_unit_map[i].hits > max_votes) max_votes = r->op_unit_map[i].hits;
    for (size_t i = 0; i < r->n_op_unit; i++) {
        size_t c_op = (r->op_unit_map[i].hits << RES_PAIR) >= max_votes ? res_unit_count(h, r->op_unit_map[i].open_key) : 0;
        if (c_op && (!win_min || c_op < win_min)) win_min = c_op;
    }
    if (!win_min) win_min = bc.min_open_cnt;
    r->op_lm_th = (win_min >> 1) >= bc.min_op ? (win_min >> 1) : bc.min_op;
    free(bc.u_votes), free(bc.c_votes), free(bc.cl_votes), free(ep), free(exp), free(bc.prow), free(bc.ent_u);
    r->live_trained_eps = bc.rel_done, r->live_ready = bc.rel_done > 0;
}
static void build_live_only(Holarchy *h) {
    FiberedResonance *r = &h->res;
    live_free(&r->live), free(r->coarse_ops), free(r->coarse_ev), free(r->op_unit_map), free(r->op_coset_map), free(r->op_close_map);
    r->coarse_ops = NULL, r->coarse_ev = NULL, r->n_coarse_ops = r->coarse_ops_cap = 0;
    r->op_unit_map = r->op_coset_map = r->op_close_map = NULL, r->n_op_unit = r->n_op_coset = r->n_op_close = r->live_trained_eps = 0;
    r->trail_rest_sym = NONE, r->quot_ready = r->live_ready = false, r->use_coset_m = true, r->idle_unit = discover_idle_unit(h);
    if (h->n >= RES_PAIR && h->cosets.n_cosets > 1) build_live(h, res_dyn_rel_cap(h));
}
void resonance_rebuild(Holarchy *h) {
    if (!h || !h->n || !h->res.enabled) return;
    Hold *t = &h->hold;
    if (!t->past.start && t->span && t->n_sym) hold_index(t, h->asking ? h->asked_from : t->n_seq);
    if (!t->past.sides.joint && t->past.start) hold_interfaces(t);
    build_sheets(h), build_macro_basins(h), build_live_only(h), res_update_impedance(h);
    h->res.built = true, resonance_reset(&h->res);
}
static void extend_ports(FiberedResonance *r, size_t new_np) {
    size_t old_np = r->n_ports, B = r->n_sheets;
    if (new_np <= old_np || !B) return;
    size_t *ns = nought(B * new_np, sizeof *ns), *nf = nought(B * new_np, sizeof *nf), *gs = nought(new_np, sizeof *gs), *gf = nought(new_np, sizeof *gf);
    for (size_t b = 0; b < B; b++) {
        memcpy(ns + b * new_np, r->p_sheet_sym + b * old_np, old_np * sizeof *ns);
        memcpy(nf + b * new_np, r->p_sheet_first + b * old_np, old_np * sizeof *nf);
        for (size_t p = old_np; p < new_np; p++) ns[b * new_np + p] = nf[b * new_np + p] = 1;
    }
    if (r->n_macro && r->p_macro_first) {
        size_t *nmf = nought(r->n_macro * new_np, sizeof *nmf);
        for (size_t m = 0; m < r->n_macro; m++) {
            memcpy(nmf + m * new_np, r->p_macro_first + m * old_np, old_np * sizeof *nmf);
            for (size_t p = old_np; p < new_np; p++) nmf[m * new_np + p] = 1;
        }
        free(r->p_macro_first), r->p_macro_first = nmf;
    }
    memcpy(gs, r->p_glob_sym, old_np * sizeof *gs), memcpy(gf, r->p_glob_first, old_np * sizeof *gf);
    for (size_t p = old_np; p < new_np; p++) gs[p] = gf[p] = 1;
    free(r->p_sheet_sym), free(r->p_sheet_first), free(r->p_glob_sym), free(r->p_glob_first);
    r->p_sheet_sym = ns, r->p_sheet_first = nf, r->p_glob_sym = gs, r->p_glob_first = gf, r->n_ports = new_np;
}
void resonance_ensure(Holarchy *h) {
    if (!h || !h->n || !h->res.enabled) return;
    FiberedResonance *r = &h->res;
    size_t B = h->hold.n_cls > 1 ? h->hold.n_cls : 1, K = h->cosets.n_cosets > 1 ? h->cosets.n_cosets : 1, np = h->lv[0].m.n_ports;
    if (!r->built || r->n_sheets != B || r->n_cosets != K || np < r->n_ports) resonance_rebuild(h);
    else if (np > r->n_ports) extend_ports(r, np);
}

/* ---- Macroscopic PathWitness carry, basin checks & target resolution ---- */
static void vec_carry_step(FiberedResonance *r, const size_t *w_prior, size_t len, size_t ed,
                           const size_t *mu_in, const size_t *lik, size_t wave, size_t *mu_out) {
    if (len <= 1 || !w_prior) return;
    res_scratch_vec(r, len);
    ResWide *mt = r->sc_vec_mt;
    size_t *mu_t = r->sc_vec_mu;
    for (size_t b = 0; b < len; b++) mt[b] = (ResWide)(ed - 1) * mu_in[b] + w_prior[b];
    res_apportion(mt, len, wave, mu_t);
    for (size_t b = 0; b < len; b++) mt[b] = (ResWide)mu_t[b] * (lik[b] ? lik[b] : 1);
    res_apportion(mt, len, wave, mu_out);
}
static void macro_unit_liks(const FiberedResonance *r, size_t u, size_t *lik_out) {
    size_t M = r->n_macro, one = (size_t)1 << HOLD_FRACTION, sh = res_doob_sh();
    if (!M) return;
    if (!r->macro_lik || !r->macro_u_row || u >= r->n_units || r->macro_u_row[u] == NONE) {
        for (size_t m = 0; m < M; m++) lik_out[m] = one;
        return;
    }
    const unsigned short *row = r->macro_lik + r->macro_u_row[u] * M;
    for (size_t m = 0; m < M; m++) lik_out[m] = (size_t)row[m] << sh;
}
static bool macro_is_neutral(const FiberedResonance *r, size_t u) {
    if (!r || r->n_macro <= 1 || !r->macro_lik || !r->macro_u_row || u >= r->n_units || r->macro_u_row[u] == NONE) return false;
    const unsigned short *row = r->macro_lik + r->macro_u_row[u] * r->n_macro;
    size_t lo = row[0], hi = row[0];
    for (size_t m = 1; m < r->n_macro; m++) { if (row[m] < lo) lo = row[m]; if (row[m] > hi) hi = row[m]; }
    return hi < ((lo ? lo : 1) << 1);
}
static void res_macro_peaks(const FiberedResonance *r, size_t *k_cur, size_t *k_pin) {
    size_t kc = 0, kp = 0;
    if (r->mu_macro) for (size_t m = 0; m < r->n_macro; m++) if (r->mu_macro[m] > kc) kc = r->mu_macro[m];
    if ((r->prompt_anchored || r->n_anchors) && r->pin_macro && r->pin_macro_n == r->n_macro)
        for (size_t m = 0; m < r->n_macro; m++) if (r->pin_macro[m] > kp) kp = r->pin_macro[m];
    *k_cur = kc, *k_pin = kp;
}
static bool res_macro_locked(const FiberedResonance *r, size_t k_pin) {
    if (r->ablate_basin || r->n_macro <= 1 || !r->w_macro_prior || !r->pin_macro || r->pin_macro_n != r->n_macro) return false;
    size_t best_pr = res_argmax(r->w_macro_prior, r->n_macro), best_pi = res_argmax(r->pin_macro, r->n_macro);
    return k_pin > r->w_macro_prior[best_pr] && (!r->macro_log_q16 || r->macro_log_q16[best_pi] > 0);
}
static size_t res_macro_eff_at(const FiberedResonance *r, size_t m, size_t k_cur, size_t k_pin) {
    if (!r->mu_macro) return 0;
    if (!(r->prompt_anchored || r->n_anchors) || !r->pin_macro || r->pin_macro_n != r->n_macro) return r->mu_macro[m];
    if (r->n_anchors && r->poison_run < CHAR_BIT && res_macro_locked(r, k_pin)) return r->pin_macro[m];
    return resonance_vocation_compromise((r->poison_run < CHAR_BIT && k_cur > k_pin) ? k_pin : k_cur, k_pin, r->mu_macro[m], r->pin_macro[m]);
}
static size_t macro_sheet_factor(const FiberedResonance *r, size_t u, size_t wave) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (r->ablate_basin || r->n_macro <= 1 || !r->mu_macro || !r->macro_lik || !r->macro_u_row || u >= r->n_units || r->macro_u_row[u] == NONE) return one;
    size_t M = r->n_macro, sh = res_doob_sh(), kc = 0, kp = 0;
    res_macro_peaks(r, &kc, &kp);
    const unsigned short *row = r->macro_lik + r->macro_u_row[u] * M;
    ResWide acc = 0;
    for (size_t m = 0; m < M; m++) acc += (ResWide)res_macro_eff_at(r, m, kc, kp) * row[m];
    size_t f = (size_t)((acc << sh) / (ResWide)wave);
    return f ? f : 1;
}
size_t resonance_macro_prompt_support(const FiberedResonance *r, size_t unit, size_t wave) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!r || r->ablate_basin || !wave || r->n_macro <= 1 || !r->macro_lik || !r->macro_u_row || unit >= r->n_units || r->macro_u_row[unit] == NONE) return one;
    const size_t *mu = (r->prompt_anchored && r->mu_macro_prompt) ? r->mu_macro_prompt : r->mu_macro;
    if (!mu) return one;
    const unsigned short *row = r->macro_lik + r->macro_u_row[unit] * r->n_macro;
    ResWide acc = 0;
    for (size_t m = 0; m < r->n_macro; m++) acc += (ResWide)mu[m] * row[m];
    size_t f = (size_t)((acc << res_doob_sh()) / (ResWide)wave);
    return f ? f : 1;
}
static size_t ep_online_op_coset(const Holarchy *h, const size_t *ep, size_t n, size_t i, size_t min_cnt) {
    if (h->cosets.n_cosets <= 1) return NONE;
    size_t lctx[RES_PAIR], rctx[RES_TRIPLE], nl = 0, nr = 0;
    for (size_t k = i; k > 0 && nl < RES_PAIR; k--) lctx[nl++] = ep[k - 1];
    for (size_t k = i + 1; k < n && nr < RES_TRIPLE; k++) rctx[nr++] = ep[k];
    size_t cand = holarchy_online_coset(h, lctx, nl, rctx, nr);
    if (cand == NONE || cand >= h->res.live_k) return NONE;
    if (pair_map_lookup(h->res.op_coset_map, h->res.n_op_coset, cand) != NONE) return cand;
    ResWide hi = 0, tot = 0;
    for (size_t e = h->cosets.emit_off[cand]; e < h->cosets.emit_off[cand + 1]; e++) {
        tot += h->cosets.emit_cnt[e];
        if (res_unit_count(h, h->cosets.emit_unit[e]) >= min_cnt) hi += h->cosets.emit_cnt[e];
    }
    return (tot && (hi << 1) > tot) ? cand : NONE;
}
static void update_live_target(Holarchy *h) {
    FiberedResonance *r = &h->res;
    r->target_unit = r->close_unit = NONE, r->target_cert_q16 = 0;
    if (r->ep_len < RES_PAIR) return;
    size_t n = r->ep_len, min_op = res_min_op_cnt(h), exp_buf[SPAN_PLACES << RES_PAIR];
    const size_t *ep = r->ep_units;
    if (r->trail_rest_sym != NONE) n = res_expand_ep(h, r->ep_units, r->ep_len, r->trail_rest_sym, exp_buf, SPAN_PLACES << RES_PAIR), ep = exp_buf;
    if (r->live_ready && n >= RES_TRIPLE) {
        size_t last = ep[n - 1], prev = ep[n - RES_PAIR], c_last = res_unit_count(h, last), c_prev = res_unit_count(h, prev), cert = 0;
        bool last_op = false, prev_cue = false;
        if (!unit_is_sep(h, last) && !ep_is_rest(h, last) && c_last >= min_op) {
            if (c_last >= (c_prev << 1) && op_certified(r, last, &cert)) last_op = true;
            else if ((c_last << 1) >= c_prev)
                for (size_t j = 0; j + RES_PAIR < n && !last_op; j++) last_op = pair_certified(r, ep[j], last, &cert);
        }
        if (last_op && !unit_is_sep(h, prev) && !ep_is_rest(h, prev)) {
            size_t fp = NONE;
            for (size_t j = 0; j + RES_PAIR < n; j++) { if (ep[j] == prev && fp == NONE) fp = j; if (fp != NONE && ep_is_rest(h, ep[j])) { prev_cue = true; break; } }
        }
        if (prev_cue) {
            size_t lm_th = c_last >= (c_prev << 1) ? (c_last >> 1) : (c_prev << 1);
            if (lm_th < min_op) lm_th = min_op;
            res_scratch_spell(r, n + 1);
            size_t *proj = r->sc_tsp, base_u = r->live.n + 1;
            for (size_t i = 0; i < n; i++) {
                size_t u = ep[i];
                if (u == prev) proj[i] = r->live_coincide;
                else if (ep_is_rest(h, u)) proj[i] = r->live_rest;
                else if (i == n - 1 || pair_map_lookup(r->op_unit_map, r->n_op_unit, u) == last || unit_is_sep(h, u) || res_unit_count(h, u) >= lm_th) proj[i] = 1 + unit_coset_id(h, u);
                else {
                    bool rep = false, after_e = i > 0 && !unit_is_sep(h, ep[i - 1]) && !ep_is_rest(h, ep[i - 1]) && res_unit_count(h, ep[i - 1]) < lm_th;
                    for (size_t j = 0; j < n && !rep; j++) rep = j != i && ep[j] == u;
                    size_t oc = (!rep && after_e) ? ep_online_op_coset(h, ep, n, i, lm_th) : NONE;
                    if (oc != NONE) proj[i] = 1 + oc;
                    else { size_t fi = i; for (size_t j = 0; j < i; j++) if (ep[j] == u) { fi = j; break; } proj[i] = base_u + fi; }
                }
            }
            LiveTrace tr = {0};
            Reply rep = live_trace(&r->live, proj, n, true, &tr);
            if (rep.say != NONE && rep.say >= base_u && rep.say < base_u + n && ep[rep.say - base_u] != prev) {
                r->target_unit = ep[rep.say - base_u], r->close_unit = pair_map_lookup(r->op_close_map, r->n_op_close, last);
                if (r->close_unit == NONE && r->trail_rest_sym == NONE && rep.close == r->live_rest && h->binder && h->binder->rest)
                    for (size_t j = n; j-- > 0; ) if (unit_is_rest(h, ep[j])) { r->close_unit = ep[j]; break; }
                r->target_cert_q16 = cert;
                return;
            }
        }
    }
    const Hold *t = &h->hold;
    if (t->past.start && t->span > RES_PAIR && r->ep_len >= RES_TRIPLE) {
        size_t rn = r->ep_len, clen = rn - 1 < t->span - 1 ? rn - 1 : t->span - 1;
        Completion comp = hold_complete(t, r->ep_units + (rn - 1 - clen), clen, r->ep_units[rn - 1]);
        if (comp.tests > 1 && comp.unit < h->lv[0].n_units && h->lv[0].unit_node[comp.unit])
            r->target_unit = comp.unit, r->close_unit = comp.boundary < h->lv[0].n_units ? comp.boundary : NONE,
            r->target_cert_q16 = (size_t)(((ResWide)comp.tests << HOLD_FRACTION) / (ResWide)(comp.tests + 1));
    }
}

void resonance_observe_sym(Holarchy *h, size_t sym) {
    if (!h || !h->n || !h->res.enabled || !h->res.built) return;
    FiberedResonance *r = &h->res;
    if (!r->last_up_active) return;
    r->last_up_active = false;
    const Simplex *m = &h->lv[0].m;
    size_t p = sym < m->port_of_len ? m->port_of[sym] : NONE;
    if (p == NONE || p >= r->last_up_np) return;
    size_t mu_out[RES_CH_COUNT];
    ResWide mt[RES_CH_COUNT] = {
        (ResWide)(r->up_w_low ? r->up_w_low : 1) * (r->last_low_p[p] ? r->last_low_p[p] : 1),
        r->last_has_ord ? (ResWide)r->up_w_ord * (r->last_ord_p[p] ? r->last_ord_p[p] : 1) : 0,
        r->last_has_str ? (ResWide)r->up_w_str * (r->last_str_p[p] ? r->last_str_p[p] : 1) : 0
    };
    res_apportion(mt, RES_CH_COUNT, m->wave, mu_out);
    r->up_w_low = mu_out[RES_CH_LOW] ? mu_out[RES_CH_LOW] : 1, r->up_w_ord = mu_out[RES_CH_ORD], r->up_w_str = mu_out[RES_CH_STR];
}
static bool ep_closes_cycle(const size_t *ep, size_t n, size_t nxt) {
    for (size_t p = 1; p <= (CHAR_BIT << 1) && n >= p; p++) {
        if (ep[n - p] != nxt) continue;
        if (p == 1) return true;
        if (n >= p + 1 && ep[n - 1] == ep[n - 1 - p] && (p <= RES_PAIR || (n >= p + RES_PAIR && ep[n - RES_PAIR] == ep[n - RES_PAIR - p]))) return true;
    }
    return false;
}
static void res_chord_sync(FiberedResonance *r) {
    if (r->n_chords && (r->chord_last_ep_len != r->ep_len || r->chord_last_unit != (r->ep_len ? r->ep_units[r->ep_len - 1] : NONE))) r->n_chords = 0;
}
static bool res_anchor_record(Holarchy *h, size_t unit) {
    FiberedResonance *r = &h->res;
    if (r->anchor_last_valid && unit != r->idle_unit && r->anchor_last_idx < r->n_anchors)
        r->anchor_next[r->anchor_last_idx] = unit, r->anchor_last_valid = false;
    if (unit == NONE || unit == r->idle_unit || unit_is_sep(h, unit) || unit_is_rest(h, unit)) return false;
    if (r->n_macro > 1 && (!r->macro_u_row || unit >= r->n_units || r->macro_u_row[unit] == NONE || macro_is_neutral(r, unit))) return false;
    size_t rare_th = h->units / (SPAN_PLACES << RES_PAIR), cnt = res_unit_count(h, unit), cap = SPAN_PLACES >> 1;
    if (!cnt || cnt > (rare_th ? rare_th : 1)) return false;
    for (size_t i = 0; i < r->n_anchors; i++) if (r->anchors[i] == unit) { r->anchor_last_idx = i, r->anchor_last_valid = true; return true; }
    size_t slot = r->n_anchors < cap ? r->n_anchors++ : 0;
    if (slot == 0 && r->n_anchors == cap) {
        for (size_t i = 1; i < cap; i++) if (r->anchor_cnt[i] > r->anchor_cnt[slot]) slot = i;
        if (cnt >= r->anchor_cnt[slot]) return false;
    }
    r->anchors[slot] = unit, r->anchor_cnt[slot] = cnt, r->anchor_next[slot] = NONE, r->anchor_last_idx = slot, r->anchor_last_valid = true;
    return true;
}
static void res_anchor_rebuild_from_ep(Holarchy *h) {
    FiberedResonance *r = &h->res;
    const Hold *t = &h->hold;
    size_t W = h->lv[0].m.wave;
    r->n_anchors = r->anchor_last_idx = r->n_chords = r->chord_last_ep_len = 0, r->anchor_last_valid = false, r->chord_last_unit = NONE;
    if (!r->ep_len) return;
    bool replay = r->ep_len <= res_max_ep_len() && r->n_macro > 1 && r->pin_macro && r->pin_macro_n == r->n_macro && r->w_macro_prior && r->macro_lik_tmp && W;
    size_t *mu_tmp = NULL, ed_base = r->eps_den ? r->eps_den : res_min_eps_den(), prev_u = NONE;
    if (replay) {
        res_scratch_vec(r, r->n_macro), mu_tmp = r->sc_anc_mu;
        memcpy(mu_tmp, r->w_macro_prior, r->n_macro * sizeof *mu_tmp), memcpy(r->pin_macro, r->w_macro_prior, r->n_macro * sizeof *r->pin_macro);
    }
    for (size_t i = 0; i < r->ep_len; i++) {
        size_t u = r->ep_units[i];
        bool is_anc = res_anchor_record(h, u);
        if (replay && r->n_sheets > 1 && u != r->idle_unit && u < t->n_sym && !macro_is_neutral(r, u) && prev_u != u) {
            size_t ed = (prev_u != NONE && t->past.sides.joint && hold_wall(t, prev_u, u)) ? ed_base : (ed_base << 1);
            size_t ed_m = ed > res_max_eps_den() ? ed : res_max_eps_den(), kp = r->pin_macro[res_argmax(r->pin_macro, r->n_macro)];
            bool locked = r->n_anchors > 0 && res_macro_locked(r, kp);
            macro_unit_liks(r, u, r->macro_lik_tmp);
            vec_carry_step(r, locked ? r->pin_macro : r->w_macro_prior, r->n_macro, ed_m, mu_tmp, r->macro_lik_tmp, W, mu_tmp);
            if (!r->n_anchors || is_anc) {
                if (!r->n_anchors) memcpy(r->pin_macro, mu_tmp, r->n_macro * sizeof *r->pin_macro);
                else vec_carry_step(r, r->w_macro_prior, r->n_macro, ed_m, r->pin_macro, r->macro_lik_tmp, W, r->pin_macro);
                if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, r->pin_macro, r->n_macro * sizeof *r->mu_macro_prompt);
            }
        }
        prev_u = u;
    }
    r->anchor_last_valid = false;
}
void resonance_observe_unit(Holarchy *h, size_t unit, bool from_say) {
    if (!h || !h->n || !h->res.enabled || !h->res.built) return;
    FiberedResonance *r = &h->res;
    size_t W = h->lv[0].m.wave;
    r->up_ord_n = r->up_str_n = r->up_ord_tot = r->up_str_tot = 0, r->up_cached = false;
    res_chord_sync(r);
    if (unit != r->idle_unit) {
        size_t wk = 0;
        for (size_t i = 0; i < r->n_chords; i++) {
            ResChord *c = &r->chords[i];
            if (c->pos < c->len && c->seq[c->pos] == unit && ++c->pos < c->len) r->chords[wk++] = *c;
        }
        r->n_chords = wk;
    }
    bool is_anc = !from_say && res_anchor_record(h, unit);
    if (r->n_sheets > 1 && h->hold.cls && r->n_sheets <= h->hold.n_cls && unit != r->idle_unit && unit < h->hold.n_sym) {
        const Hold *t = &h->hold;
        size_t prev_u = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE, ed_base = r->eps_den ? r->eps_den : res_min_eps_den();
        bool at_wall = prev_u != NONE && t->past.sides.joint && hold_wall(t, prev_u, unit), is_sep_u = unit_is_sep(h, unit), dup = false;
        for (size_t k = 0; k < RES_QUAD && k < r->ep_len && !dup; k++) dup = r->ep_units[r->ep_len - 1 - k] == unit;
        if (!from_say) r->prompt_anchored = false, r->poison_run = 0;
        else if (!r->prompt_anchored) {
            if (r->mu_prompt) memcpy(r->mu_prompt, r->mu_unit, r->n_sheets * sizeof *r->mu_prompt);
            if (r->mu_macro_prompt && r->mu_macro && r->n_macro) memcpy(r->mu_macro_prompt, r->mu_macro, r->n_macro * sizeof *r->mu_macro_prompt);
            if (r->pin_macro && r->mu_macro && r->pin_macro_n == r->n_macro && !r->n_anchors) memcpy(r->pin_macro, r->mu_macro, r->n_macro * sizeof *r->pin_macro);
            r->prompt_anchored = true, r->poison_run = 0;
        }
        size_t ed_eff = at_wall ? ed_base : (ed_base << 1), ed_m = ed_eff > res_max_eps_den() ? ed_eff : res_max_eps_den();
        bool has_pin = ((from_say && r->prompt_anchored) || (!from_say && r->n_anchors != 0)) && r->n_macro > 1 && r->pin_macro && r->pin_macro_n == r->n_macro && W;
        bool locked = has_pin && res_macro_locked(r, r->pin_macro[res_argmax(r->pin_macro, r->n_macro)]);
        bool m_neu = r->n_macro > 1 && macro_is_neutral(r, unit), poison = false;
        if (from_say && locked && !is_sep_u && !m_neu && r->macro_lik && r->macro_u_row && unit < r->n_units && r->macro_u_row[unit] != NONE) {
            const unsigned short *row = r->macro_lik + r->macro_u_row[unit] * r->n_macro;
            ResWide msup = 0;
            for (size_t mm = 0; mm < r->n_macro; mm++) msup += (ResWide)r->pin_macro[mm] * row[mm];
            poison = (size_t)((msup << res_doob_sh()) / (ResWide)W) < ((size_t)1 << (HOLD_FRACTION - (CHAR_BIT >> 1)));
        }
        if (poison) r->poison_run++; else if (!is_sep_u && !m_neu) r->poison_run = 0;
        if (!poison && !is_sep_u && !dup && !(m_neu && (locked || r->n_anchors))) {
            res_scratch_vec(r, r->n_sheets);
            for (size_t b = 0; b < r->n_sheets; b++) r->sc_lik[b] = sat_sheet(hold_ratio_q16(t, b, unit));
            vec_carry_step(r, (locked || r->n_anchors) && r->mu_prompt ? r->mu_prompt : r->w_prior, r->n_sheets, ed_eff, r->mu_unit, r->sc_lik, W, r->mu_unit);
            if (!from_say && r->mu_prompt) memcpy(r->mu_prompt, r->mu_unit, r->n_sheets * sizeof *r->mu_prompt);
        }
        if (!poison && !m_neu && r->n_macro > 1 && r->mu_macro && r->macro_lik_tmp && prev_u != unit) {
            macro_unit_liks(r, unit, r->macro_lik_tmp);
            vec_carry_step(r, locked ? r->pin_macro : r->w_macro_prior, r->n_macro, ed_m, r->mu_macro, r->macro_lik_tmp, W, r->mu_macro);
            if (!from_say && r->pin_macro && r->pin_macro_n == r->n_macro && (!r->n_anchors || is_anc)) {
                if (!r->n_anchors) memcpy(r->pin_macro, r->mu_macro, r->n_macro * sizeof *r->pin_macro);
                else vec_carry_step(r, r->w_macro_prior, r->n_macro, ed_m, r->pin_macro, r->macro_lik_tmp, W, r->pin_macro);
                if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, r->pin_macro, r->n_macro * sizeof *r->mu_macro_prompt);
            }
        }
        if (poison && at_wall && r->poison_run >= CHAR_BIT && r->n_macro > 1 && r->pin_macro && r->pin_macro_n == r->n_macro && r->macro_lik_tmp)
            macro_unit_liks(r, unit, r->macro_lik_tmp), vec_carry_step(r, r->w_macro_prior, r->n_macro, ed_m, r->pin_macro, r->macro_lik_tmp, W, r->pin_macro);
        if (r->mu_live) memcpy(r->mu_live, r->mu_unit, r->n_sheets * sizeof *r->mu_live);
        r->emp_obs++;
        size_t cur_sh = res_argmax(r->mu_live, r->n_sheets);
        if (cur_sh != r->last_sheet) r->sheet_switches++, r->emp_sw++, r->last_sheet = cur_sh;
    }
    if (unit != r->idle_unit) {
        size_t cap = res_max_ep_len();
        if (r->ep_len >= cap) memmove(r->ep_units, r->ep_units + 1, (cap - 1) * sizeof *r->ep_units), r->ep_len = cap - 1;
        r->ep_units = room_for(r->ep_units, &r->ep_cap, r->ep_len + 1, sizeof *r->ep_units), r->ep_units[r->ep_len++] = unit, r->target_dirty = true;
    }
    r->chord_last_ep_len = r->ep_len, r->chord_last_unit = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE;
}

/* ---- Stage A.1: Shared upper collection (L1/L2/L3+/ResChord/Phrase/Anchors) ---- */
typedef struct {
    const Holarchy *h;
    size_t level, cur_node[CHAR_BIT], lv2_scale, wave, last_u;
    size_t *ord_u, *ord_c, *ord_k, ord_n, ord_cap, *str_u, *str_c, *str_k, str_n, str_cap;
    ResChord new_chords[CHAR_BIT];
    size_t n_new_chords;
    ResWide ord_tot, str_tot;
} UpCollect;

static void up_topk_add(size_t *us, size_t *cs, size_t *ks, size_t *pn, size_t cap, size_t u0, size_t cells, size_t key) {
    size_t n = *pn;
    for (size_t i = 0; i < n; i++) if (us[i] == u0) { cs[i] += cells, ks[i] += key; return; }
    if (n < cap) us[n] = u0, cs[n] = cells, ks[n] = key, *pn = n + 1;
    else { size_t mi = 0; for (size_t i = 1; i < n; i++) if (ks[i] < ks[mi]) mi = i; if (key > ks[mi]) us[mi] = u0, cs[mi] = cells, ks[mi] = key; }
}
static bool up_align_walk(const Holarchy *h, size_t sym_lv, size_t u_sym, const size_t *cur_node,
                          size_t *seq, size_t *seq_len, size_t seq_cap, size_t *raw_first) {
    if (!sym_lv) {
        const Level *L0 = &h->lv[0];
        if (u_sym >= L0->n_units || !L0->unit_node[u_sym]) return false;
        if (*raw_first == NONE) *raw_first = u_sym;
        if (u_sym != h->res.idle_unit && *seq_len < seq_cap) seq[(*seq_len)++] = u_sym;
        return true;
    }
    const Level *Lk = &h->lv[sym_lv];
    if (u_sym >= Lk->n_units || !Lk->unit_node[u_sym]) return false;
    size_t want = (cur_node && sym_lv < CHAR_BIT) ? cur_node[sym_lv] : 0, leaf = Lk->unit_node[u_sym], len = 0;
    for (size_t z = leaf; z; z = Lk->runs.node[z].parent) { len++; if (Lk->runs.node[z].parent == want) break; if (want && !Lk->runs.node[z].parent) return false; }
    if (!len) return false;
    size_t take = len < SPAN_PLACES ? len : SPAN_PLACES, syms[SPAN_PLACES], k = 0;
    for (size_t z = leaf; k < len; z = Lk->runs.node[z].parent, k++) if (len - 1 - k < take) syms[len - 1 - k] = Lk->runs.node[z].sym;
    for (size_t i = 0; i < take && (*raw_first == NONE || *seq_len < seq_cap); i++)
        if (!up_align_walk(h, sym_lv - 1, syms[i], i ? NULL : cur_node, seq, seq_len, seq_cap, raw_first) && !i) return false;
    return *raw_first != NONE;
}
static void up_chord_add(UpCollect *uc, const size_t *seq, size_t len, size_t weight) {
    if (len <= 1 || !weight) return;
    size_t w_cap = weight > (uc->wave >> 1) ? (uc->wave >> 1) : weight;
    for (size_t i = 0; i < uc->n_new_chords; i++)
        if (uc->new_chords[i].len == len && !memcmp(uc->new_chords[i].seq, seq, len * sizeof *seq)) {
            size_t nw = uc->new_chords[i].weight + weight;
            uc->new_chords[i].weight = nw > (uc->wave >> 1) ? (uc->wave >> 1) : nw;
            return;
        }
    ResChord ch = {.len = len, .weight = w_cap ? w_cap : 1, .level = uc->level};
    memcpy(ch.seq, seq, len * sizeof *seq);
    if (uc->n_new_chords < CHAR_BIT) { uc->new_chords[uc->n_new_chords++] = ch; return; }
    size_t mi = 0;
    for (size_t i = 1; i < CHAR_BIT; i++) if (uc->new_chords[i].weight < uc->new_chords[mi].weight) mi = i;
    if (ch.weight > uc->new_chords[mi].weight) uc->new_chords[mi] = ch;
}
static void up_collect_cb(void *ctx, size_t v, size_t unit, size_t cells) {
    UpCollect *uc = ctx;
    if (!cells) return;
    size_t u0 = unit, seq[CHAR_BIT], seq_len = 0;
    if (uc->level >= RES_PAIR) {
        size_t raw_first = NONE;
        if (!up_align_walk(uc->h, uc->level - 1, unit, uc->cur_node, seq, &seq_len, CHAR_BIT, &raw_first)) return;
        u0 = raw_first;
        if (uc->lv2_scale < uc->wave && !(cells = (size_t)(((ResWide)cells * uc->lv2_scale) / uc->wave))) return;
    }
    const Level *L0 = &uc->h->lv[0];
    if (u0 >= L0->n_units || !L0->unit_node[u0]) return;
    size_t key = (size_t)(((ResWide)cells * macro_sheet_factor(&uc->h->res, u0, uc->wave)) >> HOLD_FRACTION);
    if (!key) key = 1;
    if (v == NONE) {
        if (u0 == uc->last_u || u0 == uc->h->res.idle_unit || unit_is_sep(uc->h, u0)) return;
        uc->str_tot += cells, up_topk_add(uc->str_u, uc->str_c, uc->str_k, &uc->str_n, uc->str_cap, u0, cells, key);
    } else {
        uc->ord_tot += cells, up_topk_add(uc->ord_u, uc->ord_c, uc->ord_k, &uc->ord_n, uc->ord_cap, u0, cells, key);
        if (uc->level >= RES_PAIR && seq_len > 1) up_chord_add(uc, seq, seq_len, cells);
    }
}
static size_t res_sheet_factor(const Holarchy *h, size_t u0, const size_t *act_b, const size_t *act_w, size_t n_act, ResWide act_sum) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (h->res.ablate_basin || !n_act || !act_sum || u0 >= h->hold.n_sym) return one;
    ResWide acc = 0;
    for (size_t i = 0; i < n_act; i++) acc += (ResWide)act_w[i] * sat_sheet(hold_ratio_q16(&h->hold, act_b[i], u0));
    size_t f = (size_t)(acc / act_sum);
    return f ? f : 1;
}
static size_t res_gather_active_sheets(Holarchy *h, size_t W, size_t **act_b, size_t **act_w, ResWide *act_sum) {
    FiberedResonance *r = &h->res;
    *act_sum = 0;
    if (r->ablate_basin || r->n_sheets <= 1) return 0;
    size_t thresh = W >> (HOLD_FRACTION - (CHAR_BIT - RES_PAIR)), max_act = res_max_ent_slots(), n_act = 0;
    res_scratch_vec(r, max_act);
    *act_b = r->sc_vec_mu, *act_w = r->sc_lik;
    for (size_t b = 0; b < r->n_sheets; b++) {
        size_t mb = r->mu_live[b];
        if (mb < thresh) continue;
        if (n_act < max_act) (*act_b)[n_act] = b, (*act_w)[n_act] = mb, n_act++;
        else { size_t mi = 0; for (size_t j = 1; j < n_act; j++) if ((*act_w)[j] < (*act_w)[mi]) mi = j; if (mb > (*act_w)[mi]) (*act_b)[mi] = b, (*act_w)[mi] = mb; }
    }
    for (size_t j = 0; j < n_act; j++) *act_sum += (*act_w)[j];
    return n_act;
}
static void res_scale_pool(const Holarchy *h, size_t *us, size_t *cs, size_t n,
                           const size_t *act_b, const size_t *act_w, size_t n_act, ResWide act_sum, size_t W) {
    const FiberedResonance *r = &h->res;
    if (r->ablate_basin) return;
    size_t one_q = (size_t)1 << HOLD_FRACTION, hi_q = (size_t)1 << (HOLD_FRACTION + (CHAR_BIT >> 1));
    bool has_m = r->n_macro > 1 && r->mu_macro && r->macro_lik;
    for (size_t k = 0; k < n; k++) {
        size_t u0 = us[k], bf = (n_act && act_sum) ? res_sheet_factor(h, u0, act_b, act_w, n_act, act_sum) : one_q;
        if (has_m && u0 != r->idle_unit) {
            size_t prod = (size_t)(((ResWide)bf * macro_sheet_factor(r, u0, W)) >> HOLD_FRACTION);
            bf = prod > hi_q ? hi_q : (prod ? prod : 1);
        }
        size_t sc = (size_t)(((ResWide)cs[k] * bf) >> HOLD_FRACTION);
        cs[k] = sc ? sc : 1;
    }
}
static void res_collect_upper(Holarchy *h, size_t pending_u, bool sep_only, bool sync_chords, bool l1_depth1, UpCollect *uc) {
    FiberedResonance *r = &h->res;
    const Level *L = &h->lv[0];
    size_t W = uc->wave, last_u = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE, prev_u = r->ep_len > 1 ? r->ep_units[r->ep_len - RES_PAIR] : NONE;
    if (pending_u != NONE && pending_u != r->idle_unit) prev_u = last_u, last_u = pending_u;
    uc->h = h, uc->level = 1, uc->lv2_scale = W, uc->last_u = last_u;
    const Simplex *up1 = &h->lv[1].m;
    if (up1->n_ports > 1 && !up1->laid.card) (void)simplex_visit_after(up1, pending_u, l1_depth1, true, up_collect_cb, uc);
    bool sep_wants_idle = false;
    if (!sep_only && pending_u != NONE && pending_u != r->idle_unit && (unit_is_sep(h, pending_u) || unit_is_rest(h, pending_u))) {
        ResWide idle_c = 0;
        for (size_t i = 0; i < uc->ord_n; i++) if (uc->ord_u[i] == r->idle_unit) idle_c += uc->ord_c[i];
        sep_wants_idle = idle_c && (idle_c << 1) >= uc->ord_tot;
    }
    if (sep_wants_idle) {
        size_t wk = 0;
        ResWide nt = 0;
        for (size_t i = 0; i < uc->ord_n; i++)
            if (uc->ord_u[i] == r->idle_unit || unit_is_sep(h, uc->ord_u[i]) || unit_is_rest(h, uc->ord_u[i]))
                uc->ord_u[wk] = uc->ord_u[i], uc->ord_c[wk] = uc->ord_c[i], uc->ord_k[wk] = uc->ord_k[i], nt += uc->ord_c[i], wk++;
        if (wk) uc->ord_n = wk, uc->ord_tot = nt;
        uc->str_n = 0, uc->str_tot = 0;
        return;
    }
    if (!sep_only) {
        res_chord_sync(r);
        for (size_t i = 0; i < r->n_chords; i++) {
            const ResChord *ch = &r->chords[i];
            size_t cu = (ch->pos && ch->pos < ch->len && ch->weight) ? ch->seq[ch->pos] : NONE;
            if (cu == NONE || cu == r->idle_unit || cu == last_u || cu >= L->n_units || !L->unit_node[cu] || ep_closes_cycle(r->ep_units, r->ep_len, cu)) continue;
            uc->ord_tot += ch->weight, up_topk_add(uc->ord_u, uc->ord_c, uc->ord_k, &uc->ord_n, uc->ord_cap, cu, ch->weight, ch->weight);
            if (sync_chords && !h->rollout_probe) r->chord_hits++;
        }
    }
    size_t live_cur[CHAR_BIT] = {0};
    for (size_t k = 1; k < h->n && k < CHAR_BIT; k++) live_cur[k] = h->lv[k].places[h->here].at;
    size_t at1 = live_cur[1], cur1 = pending_u != NONE ? runs_find(&h->lv[1].runs, at1, pending_u) : at1;
    size_t p_node = pending_u != NONE ? runs_find(&h->lv[1].runs, 0, pending_u) : NONE;
    if (!r->ablate_lv2 && h->n > RES_PAIR) {
        const Level *L1 = &h->lv[1];
        const Simplex *up2 = &h->lv[RES_PAIR].m;
        size_t resid = uc->ord_tot < (ResWide)W ? W - (size_t)uc->ord_tot : 0, fl2 = up2->act_len > 1 ? (W >> RES_TRIPLE) : 0, sc2 = resid > fl2 ? resid : fl2;
        if (sc2 && up2->n_ports > 1 && !up2->laid.card) {
            bool d1_2 = resid > (W >> 1);
            uc->level = RES_PAIR, uc->lv2_scale = sc2, memcpy(uc->cur_node, live_cur, sizeof live_cur);
            if (cur1 != NONE) {
                uc->cur_node[1] = cur1, (void)simplex_visit_after(up2, NONE, d1_2, false, up_collect_cb, uc);
                if (cur1 && L1->runs.node[cur1].n < L1->n_units) uc->cur_node[1] = 0, (void)simplex_visit_after(up2, L1->runs.node[cur1].n, d1_2, false, up_collect_cb, uc);
            } else if (at1 && L1->runs.node[at1].n < L1->n_units)
                uc->cur_node[1] = p_node != NONE ? p_node : 0, (void)simplex_visit_after(up2, L1->runs.node[at1].n, d1_2, false, up_collect_cb, uc);
        }
    }
    for (size_t lv = RES_TRIPLE; !r->ablate_lv3 && lv < h->n && lv < CHAR_BIT; lv++) {
        const Simplex *upl = &h->lv[lv].m;
        if (upl->n_ports <= 1 || upl->laid.card) continue;
        size_t at_prev = live_cur[lv - 1];
        bool prev_u_ok = at_prev && h->lv[lv - 1].runs.node[at_prev].n < h->lv[lv - 1].n_units;
        bool adv3_ok = lv == RES_TRIPLE && at1 && h->lv[1].runs.node[at1].n < h->lv[1].n_units;
        size_t resid = uc->ord_tot < (ResWide)W ? W - (size_t)uc->ord_tot : 0, fll = (upl->act_len > 1 || prev_u_ok || adv3_ok) ? (W >> RES_QUAD) : 0;
        size_t scl = (size_t)(((ResWide)(resid > fll ? resid : fll) * res_cum_tpow_q16(h, lv)) >> HOLD_FRACTION);
        if (!scl) continue;
        uc->level = lv, uc->lv2_scale = scl, memcpy(uc->cur_node, live_cur, sizeof live_cur);
        uc->cur_node[1] = cur1 != NONE ? cur1 : (p_node != NONE ? p_node : 0);
        (void)simplex_visit_after(upl, NONE, true, false, up_collect_cb, uc);
        if (prev_u_ok) {
            for (size_t z = 1; z < lv; z++) uc->cur_node[z] = 0;
            (void)simplex_visit_after(upl, h->lv[lv - 1].runs.node[at_prev].n, true, false, up_collect_cb, uc);
        }
        if (adv3_ok) {
            size_t at2_adv = runs_find(&h->lv[RES_PAIR].runs, at_prev, h->lv[1].runs.node[at1].n);
            if (at2_adv != NONE) {
                memcpy(uc->cur_node, live_cur, sizeof live_cur), uc->cur_node[RES_PAIR] = at2_adv, uc->cur_node[1] = p_node != NONE ? p_node : 0;
                (void)simplex_visit_after(upl, NONE, true, false, up_collect_cb, uc);
                if (h->lv[RES_PAIR].runs.node[at2_adv].n < h->lv[RES_PAIR].n_units)
                    uc->cur_node[RES_PAIR] = uc->cur_node[1] = 0, (void)simplex_visit_after(upl, h->lv[RES_PAIR].runs.node[at2_adv].n, true, false, up_collect_cb, uc);
            }
        }
    }
    if (sync_chords && !h->rollout_probe) {
        size_t wk = 0;
        for (size_t i = 0; i < r->n_chords; i++) if (r->chords[i].pos > 0 && r->chords[i].pos < r->chords[i].len) r->chords[wk++] = r->chords[i];
        for (size_t i = 0; i < uc->n_new_chords && wk < CHAR_BIT; i++) {
            bool dup = false;
            for (size_t j = 0; j < wk && !dup; j++)
                dup = (r->chords[j].len - r->chords[j].pos == uc->new_chords[i].len) && !memcmp(r->chords[j].seq + r->chords[j].pos, uc->new_chords[i].seq, uc->new_chords[i].len * sizeof *uc->new_chords[i].seq);
            if (!dup) r->chords[wk++] = uc->new_chords[i];
        }
        r->n_chords = wk, r->chord_last_ep_len = r->ep_len, r->chord_last_unit = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE;
    }
    if (sep_only) return;
    for (size_t j = 0; r->n_anchors && last_u != NONE && j < r->n_anchors; j++) {
        size_t nxt = r->anchor_next[j];
        if (r->anchors[j] == last_u && nxt != NONE && nxt != last_u && nxt != r->idle_unit && nxt < L->n_units && L->unit_node[nxt] && !ep_closes_cycle(r->ep_units, r->ep_len, nxt))
            uc->str_tot += W >> RES_PAIR, up_topk_add(uc->str_u, uc->str_c, uc->str_k, &uc->str_n, uc->str_cap, nxt, W >> RES_PAIR, W >> RES_PAIR);
    }
    if (r->ep_len >= RES_PAIR && last_u != NONE) {
        size_t rare_th = h->units / (SPAN_PLACES << 1), end_i = (pending_u != NONE && pending_u != r->idle_unit) ? r->ep_len : (r->ep_len - 1);
        bool last_rare = !unit_is_sep(h, last_u) && !unit_is_rest(h, last_u) && res_unit_count(h, last_u) <= rare_th;
        for (size_t i = 0; i + 1 < end_i; i++) {
            size_t nxt = r->ep_units[i] == last_u ? r->ep_units[i + 1] : NONE;
            if (nxt == NONE || nxt == last_u || nxt == r->idle_unit || nxt >= L->n_units || !L->unit_node[nxt] || ep_closes_cycle(r->ep_units, r->ep_len, nxt)) continue;
            if (i > 0 && prev_u != NONE && r->ep_units[i - 1] == prev_u) uc->ord_tot += W >> RES_QUAD, up_topk_add(uc->ord_u, uc->ord_c, uc->ord_k, &uc->ord_n, uc->ord_cap, nxt, W >> RES_QUAD, W >> RES_QUAD);
            else if (last_rare && !unit_is_sep(h, nxt) && !unit_is_rest(h, nxt)) uc->str_tot += W >> RES_QUAD, up_topk_add(uc->str_u, uc->str_c, uc->str_k, &uc->str_n, uc->str_cap, nxt, W >> RES_QUAD, W >> RES_QUAD);
        }
    }
    if (r->ep_len && h->hold.past.sides.joint && uc->ord_tot < (ResWide)W) {
        hold_phrase(&h->hold, &r->phrase, r->ep_units, r->ep_len, pending_u);
        ResWide ptot = 0;
        for (size_t i = 0; i < r->phrase.n; i++) ptot += r->phrase.word[i].pairs;
        size_t avail = ptot ? (W - (size_t)uc->ord_tot) >> RES_PAIR : 0;
        for (size_t i = 0; avail && i < r->phrase.n; i++) {
            size_t u0 = r->phrase.word[i].unit, c = (size_t)(((ResWide)avail * r->phrase.word[i].pairs) / ptot);
            if (c && u0 < L->n_units && L->unit_node[u0] && u0 != last_u && u0 != r->idle_unit)
                uc->ord_tot += c, up_topk_add(uc->ord_u, uc->ord_c, uc->ord_k, &uc->ord_n, uc->ord_cap, u0, c, c);
        }
    }
}

static bool build_up_channel(const Holarchy *h, const Simplex *s, const size_t *units, const size_t *cells, size_t n,
                             const size_t *csp, size_t clen, size_t sep_sum, const size_t *drive,
                             ResWide *acc, size_t *tsp, size_t sp_cap, size_t *out_p) {
    if (!n) return false;
    size_t np = s->n_ports, W = s->wave;
    ResWide tot = 0;
    memset(acc, 0, np * sizeof *acc);
    for (size_t k = 0; k < n; k++) {
        size_t c = cells[k], tlen = c ? holarchy_spell(h, 0, units[k], tsp, sp_cap) : 0;
        if (!c || tlen < clen) continue;
        bool ok = true;
        for (size_t j = 0; j < clen && ok; j++) ok = tsp[j] == csp[j];
        if (!ok) continue;
        if (tlen > clen) {
            size_t p = tsp[clen] < s->port_of_len ? s->port_of[tsp[clen]] : NONE;
            if (p != NONE && drive[p]) acc[p] += c, tot += c;
        } else if (clen && sep_sum) {
            for (size_t p = 0; p < np; p++)
                if (drive[p] && s->port_sym[p] < h->n_cut0 && h->cut0[s->port_sym[p]] == CUT_SEP) {
                    ResWide add = ((ResWide)c * drive[p]) / sep_sum;
                    acc[p] += add, tot += add;
                }
        }
    }
    if (!tot) return false;
    res_apportion_live(acc, drive, np, W, out_p);
    return true;
}
static bool flock_opposes(const size_t *cand, const size_t *cons, const size_t *base, size_t np) {
    ResWide pos = 0, neg = 0;
    for (size_t p = 0; p < np; p++) {
        size_t cu = cand[p] > base[p] ? cand[p] - base[p] : 0, cd = base[p] > cand[p] ? base[p] - cand[p] : 0;
        size_t ru = cons[p] > base[p] ? cons[p] - base[p] : 0, rd = base[p] > cons[p] ? base[p] - cons[p] : 0;
        pos += (ResWide)cu * ru + (ResWide)cd * rd, neg += (ResWide)cu * rd + (ResWide)cd * ru;
    }
    return neg > pos;
}
static bool flock_marginal(const size_t *cand, size_t *env, const size_t *w, size_t np) {
    ResWide gain = 0;
    for (size_t p = 0; p < np; p++) if (w[p] && cand[p] > env[p]) gain += (ResWide)w[p] * (cand[p] - env[p]);
    if (!gain) return false;
    for (size_t p = 0; p < np; p++) if (cand[p] > env[p]) env[p] = cand[p];
    return true;
}
static size_t res_ent_q16(const size_t *d, size_t np, size_t W) {
    size_t lgW = hold_lg(W);
    ResWide s = 0;
    for (size_t p = 0; p < np; p++) if (d[p]) s += (ResWide)d[p] * (lgW - hold_lg(d[p]));
    return (size_t)(s / W);
}
static bool flock_fuse(const size_t *cand, size_t k_cand, const size_t *base, size_t *env,
                       ResWide *acc, size_t *k_sum, ResWide *h_sum, size_t *cons, size_t np, size_t W, bool force) {
    if (!k_cand || (!force && ((*k_sum && k_cand <= *k_sum && flock_opposes(cand, cons, base, np)) || !flock_marginal(cand, env, base, np)))) return false;
    for (size_t p = 0; p < np; p++) acc[p] += (ResWide)k_cand * cand[p];
    *k_sum += k_cand, *h_sum += (ResWide)k_cand * res_ent_q16(cand, np, W), res_apportion_live(acc, base, np, W, cons);
    return true;
}
static void trace_stage(const Simplex *s, size_t stage, const size_t *d) { if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, stage, d); }

/* SparseChordTower §5: suppress any zero-tension repeated content bigram or recent non-function echo. */
static bool ep_has_content_bigram(const Holarchy *h, const FiberedResonance *r, size_t prev_c, size_t next_c) {
    if (prev_c == NONE || next_c == NONE || !r->ep_len) return false;
    size_t prev_seen = NONE;
    for (size_t i = 0; i < r->ep_len; i++) {
        size_t eu = r->ep_units[i];
        if (eu == r->idle_unit || unit_is_sep(h, eu) || unit_is_rest(h, eu)) continue;
        if (prev_seen == prev_c && eu == next_c) return true;
        prev_seen = eu;
    }
    return false;
}
static bool ep_recent_rare_echo(const Holarchy *h, const FiberedResonance *r, size_t u) {
    size_t rare_th = h->units / (SPAN_PLACES << 1);
    if (!rare_th) rare_th = 1;
    if (res_unit_count(h, u) > rare_th) return false;
    size_t seen_c = 0;
    for (size_t i = r->ep_len; i-- > 0 && seen_c < (CHAR_BIT << 1); ) {
        size_t eu = r->ep_units[i];
        if (eu == r->idle_unit || unit_is_sep(h, eu) || unit_is_rest(h, eu)) continue;
        if (eu == u) return true;
        seen_c++;
    }
    return false;
}

/* Whole-unit candidate proposal for unified holarchy_say() emission. */
static size_t res_filter_proposed(const Holarchy *h, bool sep_only, const UpCollect *uc,
                                   size_t *out_u, size_t *out_w, size_t cap, bool *had_non_echo) {
    const FiberedResonance *r = &h->res;
    const Level *L0 = &h->lv[0];
    size_t W = uc->wave, ucap = res_up_cand_cap(), one_q = (size_t)1 << HOLD_FRACTION;
    size_t mu[SPAN_PLACES << 1], mw[SPAN_PLACES << 1], nm = 0;
    for (size_t src = 0; src < RES_PAIR; src++) {
        size_t n = src ? uc->str_n : uc->ord_n, *us = src ? uc->str_u : uc->ord_u, *cs = src ? uc->str_c : uc->ord_c;
        for (size_t i = 0; i < n; i++) {
            size_t u = us[i], w = cs[i], j = 0;
            if (!w || u >= L0->n_units || !L0->unit_node[u]) continue;
            if (sep_only ? !(unit_is_sep(h, u) || unit_is_rest(h, u)) : (u == uc->last_u && unit_is_sep(h, u))) continue;
            if (!sep_only && uc->last_u == r->idle_unit && u == r->idle_unit) continue;
            for (; j < nm && mu[j] != u; j++) {}
            if (j < nm) mw[j] += w;
            else if (nm < ucap) mu[nm] = u, mw[nm] = w, nm++;
        }
    }
    if (!nm) return *had_non_echo = false, 0;
    size_t last_content_u = NONE, kc = 0, kp = 0;
    for (size_t i = r->ep_len; !sep_only && i-- > 0; ) {
        size_t eu = r->ep_units[i];
        if (eu != r->idle_unit && !unit_is_sep(h, eu) && !unit_is_rest(h, eu)) { last_content_u = eu; break; }
    }
    res_macro_peaks(r, &kc, &kp);
    bool locked = !r->ablate_basin && res_macro_locked(r, kp);
    size_t keep_u[SPAN_PLACES << 1], keep_w[SPAN_PLACES << 1], nk = 0, fb_u[SPAN_PLACES << 1], fb_w[SPAN_PLACES << 1], nfb = 0;
    for (size_t i = 0; i < nm; i++) {
        size_t u = mu[i], w = mw[i];
        bool is_sep = unit_is_sep(h, u) || unit_is_rest(h, u);
        if (u == r->idle_unit) { keep_u[nk] = u, keep_w[nk] = w, nk++; continue; }
        if (is_sep) {
            bool sep_out = locked && macro_sheet_factor(r, u, W) < (one_q >> 1);
            if (!sep_out) keep_u[nk] = u, keep_w[nk] = w, nk++;
            else fb_u[nfb] = u, fb_w[nfb] = (w >> (CHAR_BIT >> 1)) ? (w >> (CHAR_BIT >> 1)) : 1, nfb++;
            continue;
        }
        bool echo = (u == last_content_u) || ep_closes_cycle(r->ep_units, r->ep_len, u) ||
                    ep_has_content_bigram(h, r, last_content_u, u) || ep_recent_rare_echo(h, r, u);
        bool out_basin = locked && macro_sheet_factor(r, u, W) < (one_q >> 1);
        if (!echo && !out_basin) keep_u[nk] = u, keep_w[nk] = w, nk++;
        else if (!echo) fb_u[nfb] = u, fb_w[nfb] = (w >> (CHAR_BIT >> 1)) ? (w >> (CHAR_BIT >> 1)) : 1, nfb++;
    }
    *had_non_echo = (nk + nfb) > 0;
    if (!nk && (locked || !nfb)) return 0;
    size_t *su_out = nk ? keep_u : fb_u, *sw_out = nk ? keep_w : fb_w, ns = nk ? nk : nfb, n_out = 0;
    for (size_t i = 0; i < ns && n_out < cap; i++) {
        size_t best = i;
        for (size_t j = i + 1; j < ns; j++) if (sw_out[j] > sw_out[best]) best = j;
        size_t tu = su_out[i], tw = sw_out[i];
        su_out[i] = su_out[best], sw_out[i] = sw_out[best], su_out[best] = tu, sw_out[best] = tw;
        out_u[n_out] = su_out[i], out_w[n_out] = sw_out[i], n_out++;
    }
    return n_out;
}
size_t resonance_propose_units(Holarchy *h, size_t pending_u, bool sep_only, size_t *out_u, size_t *out_w, size_t cap) {
    if (!h || h->n < RES_PAIR || !h->res.enabled || !h->res.built || !out_u || !out_w || !cap || !h->lv[0].m.wave) return 0;
    FiberedResonance *r = &h->res;
    size_t W = h->lv[0].m.wave, ucap = res_up_cand_cap();
    size_t ou[SPAN_PLACES << 1], oc[SPAN_PLACES << 1], ok[SPAN_PLACES << 1], su[SPAN_PLACES << 1], sc[SPAN_PLACES << 1], sk[SPAN_PLACES << 1];
    for (size_t pass = 0; pass < RES_PAIR; pass++) {
        bool d1 = sep_only || pass == 1;
        UpCollect uc = {.wave = W, .ord_u = ou, .ord_c = oc, .ord_k = ok, .ord_cap = ucap, .str_u = su, .str_c = sc, .str_k = sk, .str_cap = ucap};
        res_collect_upper(h, pending_u, sep_only, false, d1, &uc);
        uc.last_u = pending_u;
        if (uc.ord_n || uc.str_n) {
            /* Preserve exact L1 separator-vs-content balance: rescale content pool mean to pre-scale sum. */
            ResWide pre_ord = 0, pre_str = 0;
            for (size_t i = 0; i < uc.ord_n; i++) if (uc.ord_u[i] != r->idle_unit) pre_ord += uc.ord_c[i];
            for (size_t i = 0; i < uc.str_n; i++) if (uc.str_u[i] != r->idle_unit) pre_str += uc.str_c[i];
            size_t *act_b = NULL, *act_w = NULL;
            ResWide act_sum = 0;
            size_t n_act = res_gather_active_sheets(h, W, &act_b, &act_w, &act_sum);
            if ((n_act && act_sum) || r->n_macro > 1) {
                res_scale_pool(h, uc.ord_u, uc.ord_c, uc.ord_n, act_b, act_w, n_act, act_sum, W);
                res_scale_pool(h, uc.str_u, uc.str_c, uc.str_n, act_b, act_w, n_act, act_sum, W);
                ResWide post_ord = 0, post_str = 0;
                for (size_t i = 0; i < uc.ord_n; i++) if (uc.ord_u[i] != r->idle_unit) post_ord += uc.ord_c[i];
                for (size_t i = 0; i < uc.str_n; i++) if (uc.str_u[i] != r->idle_unit) post_str += uc.str_c[i];
                if (pre_ord && post_ord > pre_ord)
                    for (size_t i = 0; i < uc.ord_n; i++)
                        if (uc.ord_u[i] != r->idle_unit) { size_t nv = (size_t)(((ResWide)uc.ord_c[i] * pre_ord) / post_ord); uc.ord_c[i] = nv ? nv : 1; }
                if (pre_str && post_str > pre_str)
                    for (size_t i = 0; i < uc.str_n; i++)
                        if (uc.str_u[i] != r->idle_unit) { size_t nv = (size_t)(((ResWide)uc.str_c[i] * pre_str) / post_str); uc.str_c[i] = nv ? nv : 1; }
            }
        }
        bool had = false;
        size_t n_out = res_filter_proposed(h, sep_only, &uc, out_u, out_w, cap, &had);
        if (n_out || sep_only || d1) return n_out;
        (void)had;
    }
    return 0;
}

/* Unified Calibrated Doob-Telescope Pool + Sheet Tilt + Single Fibered Live (0 alloc/free per byte). */
void resonance_apply(void *self, const Simplex *s, size_t *drive) {
    Holarchy *h = self;
    if (!h || !h->n || !h->res.enabled || (h->turn_read && *h->turn_read)) return;
    resonance_ensure(h);
    FiberedResonance *r = &h->res;
    if (!r->built || !s->n_ports || r->n_ports != s->n_ports) return;
    size_t np = s->n_ports, W = s->wave, live = 0, max_d = 0;
    for (size_t p = 0; p < np; p++) { live += drive[p] != 0; if (drive[p] > max_d) max_d = drive[p]; }
    if (live <= 1) return;
    const Level *L = &h->lv[0];
    size_t at = L->places[h->here].at;
    bool at_sep = at && !L->runs.node[at].parent && L->runs.node[at].sym < h->n_cut0 && h->cut0[L->runs.node[at].sym] == CUT_SEP;
    bool at_idle = at && r->idle_unit != NONE && L->runs.node[at].n == r->idle_unit, at_start = !at || at_sep || at_idle;
    size_t lent_held = 0, lim = s->n_lent < SIMPLEX_TOLD ? s->n_lent : SIMPLEX_TOLD;
    for (size_t j = 0; j < lim; j++) if (!s->lent[j].claims && !s->lent[j].escape && s->lent[j].held) lent_held += s->lent[j].held;
    if (lent_held > W) lent_held = W;
    size_t sp_cap = res_max_spell();
    res_scratch_ports(r, np), res_scratch_spell(r, sp_cap);
    if (h->n > 1 && (at_start || !r->up_cached)) {
        size_t cap = res_up_cand_cap();
        if (r->up_ord_cap < cap) r->up_ord_unit = resized(r->up_ord_unit, cap, sizeof *r->up_ord_unit), r->up_ord_cells = resized(r->up_ord_cells, cap, sizeof *r->up_ord_cells), r->up_ord_cap = cap;
        if (r->up_str_cap < cap) r->up_str_unit = resized(r->up_str_unit, cap, sizeof *r->up_str_unit), r->up_str_cells = resized(r->up_str_cells, cap, sizeof *r->up_str_cells), r->up_str_cap = cap;
        res_scratch_up(r, cap), memset(r->sc_ord_k, 0, cap * sizeof *r->sc_ord_k), memset(r->sc_str_k, 0, cap * sizeof *r->sc_str_k);
        size_t pending_u = (at_start && at_sep && L->runs.node[at].n != NONE) ? L->runs.node[at].n : NONE;
        UpCollect uc = {.wave = W, .ord_u = r->up_ord_unit, .ord_c = r->up_ord_cells, .ord_k = r->sc_ord_k, .ord_cap = cap,
                        .str_u = r->up_str_unit, .str_c = r->up_str_cells, .str_k = r->sc_str_k, .str_cap = cap};
        res_collect_upper(h, pending_u, false, at_start, false, &uc);
        if (uc.ord_n || uc.str_n) {
            size_t *act_b = NULL, *act_w = NULL;
            ResWide act_sum = 0;
            size_t n_act = res_gather_active_sheets(h, W, &act_b, &act_w, &act_sum);
            if ((n_act && act_sum) || r->n_macro > 1) {
                res_scale_pool(h, uc.ord_u, uc.ord_c, uc.ord_n, act_b, act_w, n_act, act_sum, W);
                res_scale_pool(h, uc.str_u, uc.str_c, uc.str_n, act_b, act_w, n_act, act_sum, W);
            }
        }
        r->up_ord_n = uc.ord_n, r->up_str_n = uc.str_n, r->up_cached = !at_start;
        r->up_ord_tot = uc.ord_tot > (ResWide)W ? W : (size_t)uc.ord_tot, r->up_str_tot = uc.str_tot > (ResWide)W ? W : (size_t)uc.str_tot;
        /* Non-resetting 3-channel prior: carry (up_w_low, up_w_ord, up_w_str) continuously with 1/eps_den lubrication. */
        ResWide pr_w[RES_CH_COUNT] = {(ResWide)W, r->up_ord_n ? (ResWide)r->up_ord_tot : 0, r->up_str_n ? (ResWide)r->up_str_tot : 0};
        size_t pr[RES_CH_COUNT];
        res_apportion(pr_w, RES_CH_COUNT, W, pr);
        if (!pr[RES_CH_LOW]) pr[RES_CH_LOW] = 1;
        if (!r->up_w_low && !r->up_w_ord && !r->up_w_str) {
            r->up_w_low = pr[RES_CH_LOW], r->up_w_ord = pr[RES_CH_ORD], r->up_w_str = pr[RES_CH_STR];
        } else if (at_start) {
            size_t ed = r->eps_den > res_min_eps_den() ? r->eps_den : res_min_eps_den(), pw[RES_CH_COUNT];
            ResWide lw[RES_CH_COUNT] = {(ResWide)(ed - 1) * r->up_w_low + pr[RES_CH_LOW],
                                        (ResWide)(ed - 1) * r->up_w_ord + pr[RES_CH_ORD],
                                        (ResWide)(ed - 1) * r->up_w_str + pr[RES_CH_STR]};
            res_apportion(lw, RES_CH_COUNT, W, pw);
            r->up_w_low = pw[RES_CH_LOW] ? pw[RES_CH_LOW] : 1, r->up_w_ord = pw[RES_CH_ORD], r->up_w_str = pw[RES_CH_STR];
        }
    }
    size_t *csp = r->sc_csp, clen = 0;
    if (!at_start && at && (r->up_ord_n || r->up_str_n || r->target_unit != NONE || r->target_dirty)) {
        for (size_t z = at; z && clen < sp_cap; z = L->runs.node[z].parent) csp[clen++] = L->runs.node[z].sym;
        for (size_t i = 0; i < (clen >> 1); i++) { size_t tmp = csp[i]; csp[i] = csp[clen - 1 - i], csp[clen - 1 - i] = tmp; }
    }
    size_t *p_base = r->sc_p_base, *cons = r->sc_cons, *env = r->sc_env, *cand = r->sc_cand, k_sum = 0, one_q = (size_t)1 << HOLD_FRACTION;
    ResWide *cw_buf = r->sc_cw_buf, *acc = r->sc_acc, h_sum = 0;
    memcpy(p_base, drive, np * sizeof *p_base), memcpy(env, drive, np * sizeof *env), memset(acc, 0, np * sizeof *acc);
    r->last_up_active = r->last_has_ord = r->last_has_str = false;
    bool has_up = false;
    if (r->up_ord_n || r->up_str_n) {
        if (r->last_up_np < np)
            r->last_low_p = resized(r->last_low_p, np, sizeof *r->last_low_p), r->last_ord_p = resized(r->last_ord_p, np, sizeof *r->last_ord_p),
            r->last_str_p = resized(r->last_str_p, np, sizeof *r->last_str_p), r->last_up_np = np;
        size_t sep_sum = 0;
        for (size_t p = 0; p < np; p++) if (p_base[p] && s->port_sym[p] < h->n_cut0 && h->cut0[s->port_sym[p]] == CUT_SEP) sep_sum += p_base[p];
        bool ok_ord = r->up_w_ord && build_up_channel(h, s, r->up_ord_unit, r->up_ord_cells, r->up_ord_n, csp, clen, sep_sum, p_base, cw_buf, r->sc_tsp, sp_cap, r->last_ord_p);
        bool ok_str = r->up_w_str && build_up_channel(h, s, r->up_str_unit, r->up_str_cells, r->up_str_n, csp, clen, sep_sum, p_base, cw_buf, r->sc_tsp, sp_cap, r->last_str_p);
        if (ok_ord || ok_str) {
            memcpy(r->last_low_p, p_base, np * sizeof *p_base);
            ResWide ew[RES_CH_COUNT] = {(ResWide)(r->up_w_low ? r->up_w_low : 1) * W,
                                        ok_ord ? (ResWide)r->up_w_ord * W : 0,
                                        ok_str ? (ResWide)r->up_w_str * (W - lent_held) : 0};
            size_t mw[RES_CH_COUNT];
            res_apportion(ew, RES_CH_COUNT, W, mw);
            for (size_t p = 0; p < np; p++)
                cw_buf[p] = (ResWide)mw[RES_CH_LOW] * p_base[p] + (ok_ord ? (ResWide)mw[RES_CH_ORD] * r->last_ord_p[p] : 0) + (ok_str ? (ResWide)mw[RES_CH_STR] * r->last_str_p[p] : 0);
            res_apportion_live(cw_buf, p_base, np, W, cand);
            r->last_up_active = true, r->last_has_ord = ok_ord, r->last_has_str = ok_str, r->upper_hits++, has_up = true;
            (void)flock_fuse(cand, W, p_base, env, acc, &k_sum, &h_sum, cons, np, W, true);
        }
    }
    if (!has_up) (void)flock_fuse(p_base, W, p_base, env, acc, &k_sum, &h_sum, cons, np, W, true);
    trace_stage(s, SIMPLEX_STAGE_RES_A1, cons), trace_stage(s, SIMPLEX_STAGE_RES_A2, cons);
    bool sharp = max_d >= W - (W >> RES_PAIR), anc_active = r->prompt_anchored || r->n_anchors > 0;
    size_t kc0 = 0, kp0 = 0;
    res_macro_peaks(r, &kc0, &kp0);
    bool macro_anc = !r->ablate_basin && anc_active && res_macro_locked(r, kp0);
    if (!r->ablate_basin && at_start && (!sharp || macro_anc) && r->n_sheets > 1) {
        size_t B = r->n_sheets, k_sh = 0, k_ma = 0, kp_sh = 0, kl_sh = 0, *p0 = r->sc_p0, *pm = r->sc_pm;
        ResWide *p0_w = r->sc_p0_w;
        memset(p0_w, 0, np * sizeof *p0_w);
        for (size_t b = 0; b < B; b++) if (r->mu_live[b] > kl_sh) kl_sh = r->mu_live[b];
        if (anc_active && r->mu_prompt) for (size_t b = 0; b < B; b++) if (r->mu_prompt[b] > kp_sh) kp_sh = r->mu_prompt[b];
        for (size_t b = 0; b < B; b++) {
            size_t mb = (anc_active && r->mu_prompt) ? resonance_vocation_compromise(kl_sh, kp_sh, r->mu_live[b], r->mu_prompt[b]) : r->mu_live[b];
            if (!mb) continue;
            if (mb > k_sh) k_sh = mb;
            for (size_t p = 0; p < np; p++) p0_w[p] += (ResWide)mb * r->p_sheet_first[b * np + p];
        }
        res_apportion(p0_w, np, W, p0);
        for (size_t p = 0; p < np; p++) if (!p0[p]) p0[p] = 1;
        if (r->n_macro > 1 && r->mu_macro && r->p_macro_first) {
            memset(p0_w, 0, np * sizeof *p0_w);
            for (size_t m = 0; m < r->n_macro; m++) {
                size_t mm = res_macro_eff_at(r, m, kc0, kp0);
                if (!mm) continue;
                if (mm > k_ma) k_ma = mm;
                for (size_t p = 0; p < np; p++) p0_w[p] += (ResWide)mm * r->p_macro_first[m * np + p];
            }
            res_apportion(p0_w, np, W, pm);
            size_t k_sh_eff = (r->n_anchors && r->poison_run < CHAR_BIT && k_ma > (W >> RES_PAIR)) ? (k_sh >> 1) : k_sh;
            for (size_t p = 0; p < np; p++) { p0[p] = resonance_vocation_compromise(k_sh_eff, k_ma, p0[p], pm[p] ? pm[p] : 1); if (!p0[p]) p0[p] = 1; }
        }
        size_t k_bas = k_sh > k_ma ? k_sh : k_ma, pk = res_argmax(p_base, np);
        bool sharp_opp = sharp && (((ResWide)(p0[pk] ? p0[pk] : 1) << 1) < (ResWide)(r->p_glob_first[pk] ? r->p_glob_first[pk] : 1));
        if (!sharp || sharp_opp) {
            for (size_t p = 0; p < np; p++) {
                if (!p_base[p]) { cw_buf[p] = 0; continue; }
                ResWide pg = r->p_glob_first[p] ? r->p_glob_first[p] : 1;
                ResWide pn = p0[p] ? p0[p] : 1;
                if (has_up && !sharp_opp && pn > pg) pn = (pn + pg) >> 1;
                cw_buf[p] = ((ResWide)cons[p] * (pn ? pn : 1)) / pg;
                if (!cw_buf[p]) cw_buf[p] = 1;
            }
            res_apportion_live(cw_buf, p_base, np, W, cand);
            if (sharp_opp || flock_marginal(cand, env, p_base, np)) {
                memcpy(cons, cand, np * sizeof *cons);
                for (size_t p = 0; p < np; p++) acc[p] = (ResWide)k_bas * cons[p];
                k_sum = k_bas, h_sum = (ResWide)k_bas * res_ent_q16(cons, np, W);
            }
        }
    }
    trace_stage(s, SIMPLEX_STAGE_RES_B1, cons), trace_stage(s, SIMPLEX_STAGE_RES_B2, cons), trace_stage(s, SIMPLEX_STAGE_RES_C, cons);
    if (r->target_dirty) update_live_target(h), r->target_dirty = false;
    if (r->target_unit != NONE && r->target_unit < L->n_units && L->unit_node[r->target_unit]) {
        const size_t *p_glob = at_start ? r->p_glob_first : r->p_glob_sym;
        size_t *tsp = r->sc_tsp, tlen = holarchy_spell(h, 0, r->target_unit, tsp, sp_cap);
        size_t close_s = r->close_unit != NONE ? unit_first_sym(h, r->close_unit) : r->trail_rest_sym;
        bool match = tlen >= clen && (tlen > clen || (clen > 0 && close_s != NONE));
        for (size_t i = 0; i < clen && match; i++) match = csp[i] == tsp[i];
        if (match) {
            size_t nxt = tlen > clen ? tsp[clen] : close_s;
            size_t lp = (nxt != NONE && nxt < s->port_of_len) ? s->port_of[nxt] : NONE;
            if (lp != NONE && p_base[lp] && (!clen || clen == tlen || max_d < W - (W / SPAN_PLACES) || p_base[lp] == max_d)) {
                ResWide *cw = r->sc_cw;
                size_t *qc = r->sc_qc, sh = clen == tlen ? (CHAR_BIT + RES_PAIR) : (CHAR_BIT - RES_PAIR);
                size_t eff_o = (size_t)(((ResWide)(((size_t)1 << sh) - 1) * (r->target_cert_q16 ? r->target_cert_q16 : one_q)) >> HOLD_FRACTION);
                size_t h_c = W - W / (eff_o + 1);
                for (size_t p = 0; p < np; p++) cw[p] = (ResWide)(W - h_c) * p_glob[p] + (p == lp ? (ResWide)h_c * W : 0);
                res_apportion(cw, np, W, qc);
                for (size_t p = 0; p < np; p++) {
                    if (!p_base[p]) { cw_buf[p] = 0; continue; }
                    cw_buf[p] = ((ResWide)cons[p] * (qc[p] ? qc[p] : 1)) / p_glob[p];
                    if (!cw_buf[p]) cw_buf[p] = 1;
                }
                res_apportion_live(cw_buf, p_base, np, W, cand);
                (void)flock_fuse(cand, W * (eff_o ? eff_o : 1), p_base, env, acc, &k_sum, &h_sum, cons, np, W, true);
                r->contact_hits++;
            }
        }
    }
    size_t h_bar = res_ent_q16(cons, np, W), h_avg = k_sum ? (size_t)(h_sum / k_sum) : h_bar;
    r->flock_steps++;
    if (h_bar > h_avg) r->flock_jsd_sum_q16 += h_bar - h_avg;
    memcpy(drive, cons, np * sizeof *drive), trace_stage(s, SIMPLEX_STAGE_RES_LIVE, drive), r->steps_applied++;
}

void resonance_io(Io *io, Holarchy *h) {
    FiberedResonance *r = &h->res;
    if (io->out && r->built && r->target_dirty) update_live_target(h), r->target_dirty = false;
    io_bool(io, &r->enabled), io_bool(io, &r->built);
    if (!io->out) {
        bool en = r->enabled, bt = r->built, a2 = r->ablate_lv2, a3 = r->ablate_lv3, ab = r->ablate_basin;
        resonance_free(r), resonance_init(r);
        r->enabled = en, r->built = bt, r->ablate_lv2 = a2, r->ablate_lv3 = a3, r->ablate_basin = ab;
    }
    io_run(io, &r->rel_pool, &r->rel_pool_n, &r->rel_pool_cap, sizeof *r->rel_pool);
    size_t rel_off_n = r->n_rel_eps ? r->n_rel_eps + 1 : 0;
    io_run(io, &r->rel_off, &rel_off_n, &r->rel_off_cap, sizeof *r->rel_off);
    r->n_rel_eps = rel_off_n > 1 ? rel_off_n - 1 : 0;
    if (!r->built) return;
    io_size(io, &r->n_sheets), io_size(io, &r->n_ports), io_size(io, &r->n_units), io_size(io, &r->n_cosets);
    io_size(io, &r->eps_den), io_size(io, &r->last_sheet), io_size(io, &r->idle_unit), io_bool(io, &r->live_ready);
    size_t saved_eps = r->live_trained_eps, saved_target = r->target_unit, saved_close = r->close_unit;
    io_size(io, &saved_eps), io_size(io, &saved_target), io_size(io, &saved_close), io_size(io, &r->op_lm_th);
    io_size(io, &r->up_w_low), io_size(io, &r->up_w_ord), io_size(io, &r->up_w_str);
    size_t B = r->n_sheets, np = r->n_ports, K = r->n_cosets, b_np = hold_product(B, np, "resonance sheets"), b_k = hold_product(B, K, "resonance cosets");
    io_fixed(io, &r->w_prior, B, sizeof *r->w_prior), io_fixed(io, &r->mu_unit, B, sizeof *r->mu_unit), io_fixed(io, &r->mu_live, B, sizeof *r->mu_live);
    io_bool(io, &r->prompt_anchored), io_size(io, &r->poison_run);
    if (!io->out && B) r->mu_prompt = nought(B, sizeof *r->mu_prompt);
    if (B) io_fixed(io, &r->mu_prompt, B, sizeof *r->mu_prompt);
    io_fixed(io, &r->p_sheet_sym, b_np, sizeof *r->p_sheet_sym), io_fixed(io, &r->p_sheet_first, b_np, sizeof *r->p_sheet_first);
    io_fixed(io, &r->p_sheet_coset, b_k, sizeof *r->p_sheet_coset);
    io_fixed(io, &r->p_glob_sym, np, sizeof *r->p_glob_sym), io_fixed(io, &r->p_glob_first, np, sizeof *r->p_glob_first);
    io_fixed(io, &r->p_glob_coset, K, sizeof *r->p_glob_coset);
    io_run(io, &r->ep_units, &r->ep_len, &r->ep_cap, sizeof *r->ep_units);
    io_size(io, &r->n_anchors), io_size(io, &r->anchor_last_idx), io_bool(io, &r->anchor_last_valid);
    if (r->n_anchors > (SPAN_PLACES >> 1)) refuse("too many resonance anchors");
    for (size_t i = 0; i < r->n_anchors; i++)
        io_size(io, &r->anchors[i]), io_size(io, &r->anchor_cnt[i]), io_size(io, &r->anchor_next[i]);
    io_size(io, &r->n_chords), io_size(io, &r->chord_last_ep_len), io_size(io, &r->chord_last_unit);
    if (r->n_chords > CHAR_BIT) refuse("too many resonance chords");
    for (size_t i = 0; i < r->n_chords; i++) {
        io_size(io, &r->chords[i].len), io_size(io, &r->chords[i].pos), io_size(io, &r->chords[i].weight), io_size(io, &r->chords[i].level);
        if (r->chords[i].len > CHAR_BIT) refuse("a resonance chord past its bound");
        for (size_t j = 0; j < r->chords[i].len; j++) io_size(io, &r->chords[i].seq[j]);
    }
    size_t saved_m = r->n_macro, *saved_mu_m = NULL, *saved_mp = NULL, *saved_pm = NULL;
    io_size(io, &saved_m);
    if (io->out) {
        if (saved_m) {
            io_fixed(io, &r->mu_macro, saved_m, sizeof *r->mu_macro);
            io_fixed(io, &r->mu_macro_prompt, saved_m, sizeof *r->mu_macro_prompt);
            io_fixed(io, &r->pin_macro, saved_m, sizeof *r->pin_macro);
        }
        return;
    }
    if (saved_m) {
        io_fixed(io, &saved_mu_m, saved_m, sizeof *saved_mu_m);
        io_fixed(io, &saved_mp, saved_m, sizeof *saved_mp);
        io_fixed(io, &saved_pm, saved_m, sizeof *saved_pm);
    }
    size_t sv_nc = r->n_chords, sv_cle = r->chord_last_ep_len, sv_clu = r->chord_last_unit;
    size_t sv_na = r->n_anchors, sv_ali = r->anchor_last_idx;
    bool sv_alv = r->anchor_last_valid;
    size_t sv_anc[SPAN_PLACES >> 1], sv_acnt[SPAN_PLACES >> 1], sv_anxt[SPAN_PLACES >> 1];
    if (sv_na) {
        memcpy(sv_anc, r->anchors, sv_na * sizeof *sv_anc);
        memcpy(sv_acnt, r->anchor_cnt, sv_na * sizeof *sv_acnt);
        memcpy(sv_anxt, r->anchor_next, sv_na * sizeof *sv_anxt);
    }
    ResChord sv_ch[CHAR_BIT];
    if (sv_nc) memcpy(sv_ch, r->chords, sv_nc * sizeof *sv_ch);
    r->use_coset_m = true, r->quot_ready = false, build_macro_basins(h);
    res_update_impedance(h);
    if (r->n_sheets && r->mu_unit && r->mu_live) memcpy(r->mu_live, r->mu_unit, r->n_sheets * sizeof *r->mu_live);
    res_anchor_rebuild_from_ep(h);
    r->n_anchors = sv_na, r->anchor_last_idx = sv_ali, r->anchor_last_valid = sv_alv;
    if (sv_na) {
        memcpy(r->anchors, sv_anc, sv_na * sizeof *sv_anc);
        memcpy(r->anchor_cnt, sv_acnt, sv_na * sizeof *sv_acnt);
        memcpy(r->anchor_next, sv_anxt, sv_na * sizeof *sv_anxt);
    }
    if (saved_mu_m && r->n_macro == saved_m && r->mu_macro) {
        memcpy(r->mu_macro, saved_mu_m, saved_m * sizeof *r->mu_macro);
        if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, saved_mp, saved_m * sizeof *r->mu_macro_prompt);
        if (r->pin_macro && r->pin_macro_n == saved_m) memcpy(r->pin_macro, saved_pm, saved_m * sizeof *r->pin_macro);
    }
    free(saved_mu_m), free(saved_mp), free(saved_pm);
    if (sv_nc) r->n_chords = sv_nc, r->chord_last_ep_len = sv_cle, r->chord_last_unit = sv_clu, memcpy(r->chords, sv_ch, sv_nc * sizeof *sv_ch);
    if (r->live_ready && saved_eps) build_live(h, saved_eps);
    r->target_unit = saved_target, r->close_unit = saved_close, r->target_cert_q16 = 0, r->target_dirty = false;
    if (r->live_ready && r->ep_len && saved_target != NONE) {
        update_live_target(h);
        if (r->target_unit != saved_target) r->target_unit = saved_target, r->close_unit = saved_close, r->target_cert_q16 = 0;
    }
}
