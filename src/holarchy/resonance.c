/* resonance.c: FiberedResonance + GenerativeFlock + ContinuationEvidence + WithdrawalRadius (C23 integer-codec, dynamic-precision). */
#include "holarchy/holarchy.h"
#include "number/chart.h"
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 ResWide;
static inline size_t res_min_eps_den(void)      { return HOLD_FRACTION; }
static inline size_t res_max_eps_den(void)      { return (size_t)1 << (HOLD_FRACTION >> 1); }
static inline size_t res_max_ep_len(void)       { return SPAN_PLACES << 1; }
static inline size_t res_max_ent_slots(void)    { return SPAN_PLACES >> 1; }
static inline size_t res_live_ep_cap(void)      { return (size_t)1 << (HOLD_FRACTION >> 1); }
static inline size_t res_dyn_rel_cap(const Holarchy *h) {
    return res_live_ep_cap() + (hold_places(h->units + 1) * (SPAN_PLACES >> 1));
}
static inline size_t res_max_spell(void)        { return SPAN_PLACES; }
static inline size_t res_sheet_prior_rows(void) { return CHAR_BIT; }
static inline size_t res_min_pair_hits(void)    { return SPAN_PLACES >> (HOLD_FRACTION >> (1 + 1)); }
static inline size_t res_min_op_cnt(const Holarchy *h) {
    size_t d = (h && h->units) ? hold_places(h->units) : HOLD_FRACTION;
    return d < CHAR_BIT ? CHAR_BIT : d;
}
static inline size_t res_up_cand_cap(void)      { return SPAN_PLACES << 1; }
static size_t res_isqrt(ResWide x) {
    ResWide res = 0, bit = (ResWide)1 << ((SPAN_PLACES << 1) - (1 + 1));
    while (bit > x) bit >>= (1 + 1);
    while (bit) {
        if (x >= res + bit) x -= res + bit, res = (res >> 1) + bit;
        else res >>= 1;
        bit >>= (1 + 1);
    }
    return (size_t)res;
}
static size_t res_level_z_q16(const Holarchy *h, size_t k, size_t s0_steps) {
    const Simplex *sk = &h->lv[k].m;
    size_t sk_steps = sk->steps ? sk->steps : 1;
    size_t eps_q = sk->n_ports > 1 ? hold_lg(sk->n_ports) : ((size_t)1 << HOLD_FRACTION);
    size_t ind_q = (size_t)(((ResWide)s0_steps << HOLD_FRACTION) / sk_steps);
    if (!ind_q) ind_q = 1;
    ResWide z_sq = ((ResWide)ind_q << HOLD_FRACTION) / (ResWide)eps_q;
    size_t z = res_isqrt(z_sq << HOLD_FRACTION);
    return z ? z : 1;
}
static size_t res_junction_tpow_q16(size_t z1, size_t z2) {
    ResWide num = ((ResWide)z1 * (ResWide)z2) << (1 + 1);
    ResWide s = (ResWide)z1 + (ResWide)z2, den = s * s;
    return den ? (size_t)((num << HOLD_FRACTION) / den) : 0;
}
static void res_update_impedance(Holarchy *h) {
    FiberedResonance *r = &h->res;
    if (h->n <= 1) { r->l_tpow_min_q16 = (size_t)1 << HOLD_FRACTION; return; }
    size_t s0 = h->lv[0].m.steps ? h->lv[0].m.steps : 1;
    size_t prev_z = res_level_z_q16(h, 0, s0), min_tp = (size_t)1 << HOLD_FRACTION;
    for (size_t k = 1; k < h->n; k++) {
        size_t z = res_level_z_q16(h, k, s0), tp = res_junction_tpow_q16(prev_z, z);
        if (tp < min_tp) min_tp = tp;
        prev_z = z;
    }
    r->l_tpow_min_q16 = min_tp;
}
static size_t res_cum_tpow_q16(const Holarchy *h, size_t target_lv) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (target_lv == 0 || h->n <= 1) return one;
    size_t s0 = h->lv[0].m.steps ? h->lv[0].m.steps : 1, prev_z = res_level_z_q16(h, 0, s0), cum = one;
    for (size_t k = 1; k <= target_lv && k < h->n; k++) {
        size_t z = res_level_z_q16(h, k, s0), tp = res_junction_tpow_q16(prev_z, z);
        cum = (size_t)(((ResWide)cum * (ResWide)tp) >> HOLD_FRACTION);
        prev_z = z;
    }
    return cum ? cum : 1;
}
/* Exact WithdrawalRadius.lean (radius = (gap^2 - 1) / ((F-f)^2 * D)) & GenerativeFlock.lean compromise. */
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
/* Exact integer carried-phase apportionment summing identically to wave (zero residual phase). */
static void res_apportion(const ResWide *w, size_t n, size_t wave, size_t *out) {
    if (!n) return;
    ResWide sum = 0;
    for (size_t i = 0; i < n; i++) sum += w[i];
    if (!sum) {
        size_t q = wave / n, rem = wave % n;
        for (size_t i = 0; i < n; i++) out[i] = q + (i < rem ? 1 : 0);
        return;
    }
    ResWide acc = 0;
    size_t given = 0;
    for (size_t i = 0; i < n; i++) {
        acc += w[i];
        size_t target = (size_t)((acc * (ResWide)wave) / sum);
        out[i] = target - given;
        given = target;
    }
    if (given != wave) out[n - 1] += wave - given;
}

/* Exact support-preserving carried-phase apportionment: every positive mask port gets >= 1,
 * every zero mask port stays 0, and total sum equals wave identically. */
static void res_apportion_live(const ResWide *w, const size_t *mask, size_t n, size_t wave, size_t *out) {
    size_t live = 0;
    ResWide sum = 0;
    for (size_t i = 0; i < n; i++) {
        if (!mask[i]) { out[i] = 0; continue; }
        live++;
        sum += w[i];
    }
    if (!live || live > wave) return;
    size_t budget = wave - live;
    if (!sum) {
        size_t q = budget / live, rem = budget % live, k = 0;
        for (size_t i = 0; i < n; i++) {
            if (!mask[i]) continue;
            out[i] = 1 + q + (k < rem ? 1 : 0);
            k++;
        }
        return;
    }
    ResWide phase = 0;
    size_t given = 0;
    for (size_t i = 0; i < n; i++) {
        if (!mask[i]) { out[i] = 0; continue; }
        ResWide num = phase + (ResWide)budget * w[i];
        size_t share = (size_t)(num / sum);
        phase = num % sum;
        out[i] = 1 + share;
        given += out[i];
    }
    if (phase || given != wave) refuse("an unbalanced fibered resonance wave");
}

static size_t res_argmax(const size_t *v, size_t n) {
    size_t best = 0;
    for (size_t i = 1; i < n; i++) if (v[i] > v[best]) best = i;
    return best;
}

/* Discover the statistically dominant neutral/idle unit (e.g. space in text, 0-gap in vision/audio)
 * without hardcoding any byte value or ASCII symbol. */
static size_t discover_idle_unit(const Holarchy *h) {
    const Level *L = &h->lv[0];
    if (!L->n_units || !h->ended) return NONE;
    if (h->binder && h->binder->space != NONE) {
        size_t x = runs_find(&L->runs, 0, h->binder->space);
        if (x != NONE && L->runs.node[x].n != NONE) return L->runs.node[x].n;
    }
    size_t best_u = NONE, best_c = 0, total = 0;
    for (size_t u = 0; u < L->n_units; u++) {
        size_t nd = L->unit_node[u];
        if (!nd || nd >= h->counted_cap) continue;
        size_t c = h->ended[nd];
        total += c;
        if (c > best_c) best_c = c, best_u = u;
    }
    if (best_u != NONE && total && best_c * HOLD_FRACTION >= total) return best_u;
    return NONE;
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
    if (L->runs.node[nd].parent) return false;
    size_t sym = L->runs.node[nd].sym;
    return sym < h->n_cut0 && h->cut0[sym] == CUT_SEP;
}

/* Modality-agnostic clause/episode rest check: uses binder->rest whenever populated. */
static bool unit_is_rest(const Holarchy *h, size_t u) {
    const Level *L = &h->lv[0];
    if (u == NONE || u >= L->n_units || !L->unit_node[u]) return false;
    if (!h->binder || !h->binder->rest) return false;
    size_t nd = L->unit_node[u];
    if (L->runs.node[nd].parent) return false;
    size_t sym = L->runs.node[nd].sym;
    return sym < h->binder->kinds && h->binder->rest[sym];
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

void resonance_init(FiberedResonance *r) {
    memset(r, 0, sizeof *r);
    r->idle_unit = NONE;
    r->target_unit = NONE;
    r->close_unit = NONE;
    r->use_coset_m = true;
    simplex_init(&r->quot_m, NULL);
}

/* Exact dimensionless Q16 shard Bayes factor P_b(u) / P_global(u) = (num * 2^16) / den.
 * Unlike hold_bag() / hold_full_bag(), which include a multiplicative factor of h->hold.span
 * (saturating sat_sheet() for all non-absent shards when span >> 1), hold_ratio_q16 is
 * strictly centered at 1.0 (one_q) across tilts, rest, and measured absences. */
static inline size_t tilt_ratio_q16(size_t num, size_t den) {
    if (!den) den = 1;
    ResWide q = ((ResWide)num << HOLD_FRACTION) / (ResWide)den;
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
    if (!den) den = 1;
    if (num >= den) return (size_t)(((ResWide)cap * (ResWide)num * (ResWide)one) / ((ResWide)num + (ResWide)(cap - 1) * (ResWide)den));
    return (size_t)((((ResWide)num * (ResWide)(cap - 1) + (ResWide)den) * (ResWide)one) / ((ResWide)cap * (ResWide)den));
}
static inline size_t sat_sheet(size_t bag) { return sat_cap(bag, (size_t)1 << HOLD_FRACTION, CHAR_BIT); }
static inline size_t sat_byte(size_t num, size_t den) { return sat_cap(num, den, CHAR_BIT); }
static inline size_t sat_macro(size_t bag) { return sat_cap(bag, (size_t)1 << HOLD_FRACTION, CHAR_BIT << 1); }

static void fiber_couple(FiberedResonance *r, size_t wave) {
    (void)wave;
    if (r->n_sheets && r->mu_unit && r->mu_live) memcpy(r->mu_live, r->mu_unit, r->n_sheets * sizeof *r->mu_live);
}

static void free_macro(FiberedResonance *r) {
    free(r->basin_of), free(r->w_macro_prior), free(r->mu_macro), free(r->mu_macro_prompt), free(r->p_macro_first);
    free(r->macro_u_row), free(r->macro_lik), free(r->macro_lik_tmp), free(r->pin_macro);
    runs_free(&r->doob_runs), free(r->doob_h), free(r->doob_z);
    r->basin_of = r->w_macro_prior = r->mu_macro = r->mu_macro_prompt = r->p_macro_first = NULL;
    r->macro_u_row = r->macro_lik_tmp = r->pin_macro = NULL, r->macro_lik = NULL, r->doob_h = NULL, r->doob_z = NULL;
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
void resonance_free(FiberedResonance *r) {
    free_sheets(r), phrase_free(&r->phrase), simplex_free(&r->quot_m);
    free(r->up_ord_unit), free(r->up_ord_cells), free(r->up_str_unit), free(r->up_str_cells);
    free(r->last_low_p), free(r->last_ord_p), free(r->last_str_p);
    live_free(&r->live), live_free(&r->live_coarse), live_free(&r->live_op);
    free(r->coarse_ops), free(r->coarse_ev);
    free(r->op_unit_map), free(r->op_coset_map), free(r->op_close_map);
    free(r->ep_units), free(r->rel_pool), free(r->rel_off);
    memset(r, 0, sizeof *r), r->idle_unit = r->target_unit = r->close_unit = NONE;
    r->chord_last_unit = NONE;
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
        if (r->pin_macro && r->pin_macro_n == r->n_macro)
            memcpy(r->pin_macro, r->w_macro_prior, r->n_macro * sizeof *r->pin_macro);
    }
    r->prompt_anchored = false, r->poison_run = 0;
    if (!r->use_coset_m && r->quot_ready) simplex_reset_wave(&r->quot_m);
    r->up_ord_n = r->up_str_n = r->up_ord_tot = r->up_str_tot = 0, r->up_cached = false;
    r->up_w_low = r->up_w_ord = r->up_w_str = 0, r->ep_len = 0;
    r->last_up_active = r->last_has_ord = r->last_has_str = r->target_dirty = false;
    r->target_unit = r->close_unit = NONE;
    r->n_chords = r->chord_last_ep_len = 0, r->chord_last_unit = NONE;
    r->n_anchors = r->anchor_last_idx = 0, r->anchor_last_valid = false;
    r->reset_gen++;
}

/* Precomputed per-column spelling metadata + parallel sheet builder (eliminates hundreds of millions
 * of binary searches and pointer-chasing trie walks across Hold's absent bitfields; 100% bit-identical). */
typedef struct {
    const Holarchy *h;
    FiberedResonance *r;
    const ResWide *in_sym, *out_sym, *in_fst, *out_fst, *in_cos, *out_cos;
    const size_t *emp_s, *emp_f, *emp_c;
    const size_t *col_cnt, *col_fp, *col_cid, *col_off, *col_len, *col_ports;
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
    size_t B = sc->B, np = sc->np, K = sc->K, W = sc->W;
    size_t sp_cap = sc->sp_cap, one_q = sc->one_q, prior_rows = sc->prior_rows;
    ResWide *sym_acc = sc->sym_acc + core * np;
    ResWide *fst_acc = sc->fst_acc + core * np;
    ResWide *cos_acc = sc->cos_acc + core * K;
        size_t *abs_s = sc->abs_s + core * np, *abs_f = sc->abs_f + core * np, *abs_c = sc->abs_c + core * K;
        size_t *raw_s = sc->raw_s + core * np, *raw_f = sc->raw_f + core * np, *raw_c = sc->raw_c + core * K;
    size_t *sp_buf = sc->sp_buf + core * sp_cap;

    for (size_t b = from; b < to; b++) {
        size_t rb = (B > 1) ? hold_ratio_q16(t, b, NONE) : one_q;
        if (!rb) rb = 1;
        for (size_t p = 0; p < np; p++) {
            sym_acc[p] = (ResWide)rb * sc->in_sym[p] + (ResWide)one_q * sc->out_sym[p];
            fst_acc[p] = (ResWide)rb * sc->in_fst[p] + (ResWide)one_q * sc->out_fst[p];
        }
        for (size_t c = 0; c < K; c++)
            cos_acc[c] = (ResWide)rb * sc->in_cos[c] + (ResWide)one_q * sc->out_cos[c];

        if (B > 1 && t->cls) {
            const Class *cl = &t->cls[b];
            /* Pass 0: Paying tilt entries (sparse; direct dimensionless tilt ratio with zero binary search!). */
            for (size_t idx = 0; idx < cl->n_tilt; idx++) {
                size_t u = cl->tilt[idx].sym;
                if (u >= L->n_units || u >= t->n_sym || !L->unit_node[u]) continue;
                size_t bag = tilt_ratio_q16(cl->tilt[idx].num, cl->tilt[idx].den);
                if (bag == rb) continue;
                size_t nd = L->unit_node[u];
                size_t cnt = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1;
                size_t len = 0;
                for (size_t x = nd; x && len < sp_cap; x = L->runs.node[x].parent) sp_buf[len++] = L->runs.node[x].sym;
                if (!len) continue;
                size_t first_sym = sp_buf[len - 1];
                size_t first_p = first_sym < m->port_of_len ? m->port_of[first_sym] : NONE;
                size_t cid = unit_coset_id(h, u);
                bool inc = bag > rb;
                ResWide d = (ResWide)cnt * (ResWide)(inc ? bag - rb : rb - bag);
                if (first_p != NONE) fst_acc[first_p] = inc ? fst_acc[first_p] + d : (fst_acc[first_p] > d ? fst_acc[first_p] - d : 0);
                for (size_t j = 0; j < len; j++) {
                    size_t s0 = sp_buf[j];
                    if (s0 < m->port_of_len && m->port_of[s0] != NONE) {
                        size_t sp = m->port_of[s0];
                        sym_acc[sp] = inc ? sym_acc[sp] + d : (sym_acc[sp] > d ? sym_acc[sp] - d : 0);
                    }
                }
                if (cid < K) cos_acc[cid] = inc ? cos_acc[cid] + d : (cos_acc[cid] > d ? cos_acc[cid] - d : 0);
            }
            /* Pass 1: Absent columns — g.count cancels algebraically in absent_tilt so every absent column
             * in sheet b shares one constant dimensionless ratio_abs = floor(2^16 / (held * span + 1))! */
            if (cl->absent.words && t->n_columns) {
                size_t den_abs = hold_product(cl->held, t->span, "the class size") + 1;
                size_t bag_abs = (size_t)(((ResWide)one_q) / (ResWide)den_abs);
                if (!bag_abs) bag_abs = 1;
                if (bag_abs != rb) {
                    memset(abs_s, 0, np * sizeof *abs_s);
                    memset(abs_f, 0, np * sizeof *abs_f);
                    memset(abs_c, 0, K * sizeof *abs_c);
                    for (size_t w = 0; w < cl->absent.words; w++) {
                        span bits = cl->absent.w[w];
                        while (bits) {
                            size_t tz = (size_t)__builtin_ctzll(bits);
                            size_t col = w * SPAN_PLACES + tz;
                            bits &= bits - 1;
                            if (col >= t->n_columns) break;
                            size_t cnt = sc->col_cnt[col];
                            if (!cnt) continue;
                            size_t fp = sc->col_fp[col];
                            if (fp != NONE) abs_f[fp] += cnt;
                            size_t off = sc->col_off[col], sl = sc->col_len[col];
                            for (size_t j = 0; j < sl; j++) abs_s[sc->col_ports[off + j]] += cnt;
                            size_t cid = sc->col_cid[col];
                            if (cid < K) abs_c[cid] += cnt;
                        }
                    }
                    bool inc = bag_abs > rb;
                    size_t diff = inc ? bag_abs - rb : rb - bag_abs;
                    res_apply_diff(sym_acc, abs_s, np, diff, inc);
                    res_apply_diff(fst_acc, abs_f, np, diff, inc);
                    res_apply_diff(cos_acc, abs_c, K, diff, inc);
                }
            }
        }

        res_apportion(sym_acc, np, W, raw_s);
        res_apportion(fst_acc, np, W, raw_f);
        res_apportion(cos_acc, K, W, raw_c);

        size_t held = (B > 1 && t->cls) ? t->cls[b].held : prior_rows;
        size_t h_b = (size_t)(((ResWide)held * (ResWide)W) / (ResWide)(held + prior_rows));
        for (size_t p = 0; p < np; p++) {
            sym_acc[p] = (ResWide)(W - h_b) * (ResWide)sc->emp_s[p] + (ResWide)h_b * (ResWide)raw_s[p];
            fst_acc[p] = (ResWide)(W - h_b) * (ResWide)sc->emp_f[p] + (ResWide)h_b * (ResWide)raw_f[p];
        }
        for (size_t c = 0; c < K; c++)
            cos_acc[c] = (ResWide)(W - h_b) * (ResWide)sc->emp_c[c] + (ResWide)h_b * (ResWide)raw_c[c];

        res_apportion(sym_acc, np, W, r->p_sheet_sym + b * np);
        res_apportion(fst_acc, np, W, r->p_sheet_first + b * np);
        res_apportion(cos_acc, K, W, r->p_sheet_coset + b * K);
        for (size_t p = 0; p < np; p++) {
            if (!r->p_sheet_sym[b * np + p]) r->p_sheet_sym[b * np + p] = 1;
            if (!r->p_sheet_first[b * np + p]) r->p_sheet_first[b * np + p] = 1;
        }
        for (size_t c = 0; c < K; c++)
            if (!r->p_sheet_coset[b * K + c]) r->p_sheet_coset[b * K + c] = 1;
    }
}

/* Build Dirichlet-shrunk per-sheet bases (ZERO flat Laplace floor -> zero rare-byte singularity!).
 * Precomputes absent-column metadata once and runs across Crew cores (100% bit-identical). */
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
    /* Empirical scattering dwell time tau_scat from Hold.trans (NoiseContour; zero fixed 128 cap). */
    size_t tau = t->span ? t->span : res_min_eps_den();
    if (B > 1 && t->trans.n == B && t->trans.classes == B && t->trans.bits && t->trans.start && t->trans.count) {
        ResWide tot_tr = 0, sw_tr = 0;
        for (size_t b = 0; b < B; b++) {
            const span *row_b = t->trans.bits + b * t->trans.width;
            size_t idx = t->trans.start[b];
            for (size_t w0 = 0; w0 < t->trans.width; w0++) {
                for (span bits = row_b[w0]; bits; bits &= bits - 1) {
                    size_t col = w0 * SPAN_PLACES + (size_t)__builtin_ctzll(bits);
                    size_t cnt = t->trans.count[idx++];
                    tot_tr += cnt;
                    if (col != b) sw_tr += cnt;
                }
            }
        }
        if (tot_tr) tau = (size_t)(tot_tr / (sw_tr + 1));
    }
    size_t min_tau = (size_t)1 << (1 + 1);
    if (tau < min_tau) tau = min_tau;
    r->eps_den = tau;
    r->emp_obs = r->emp_sw = 0;

    r->w_prior = nought(B, sizeof *r->w_prior), r->mu_unit = nought(B, sizeof *r->mu_unit);
    r->mu_live = nought(B, sizeof *r->mu_live), r->mu_prompt = nought(B, sizeof *r->mu_prompt);
    r->p_sheet_sym = nought(B * np, sizeof *r->p_sheet_sym), r->p_sheet_first = nought(B * np, sizeof *r->p_sheet_first);
    r->p_sheet_coset = nought(B * K, sizeof *r->p_sheet_coset), r->p_glob_sym = nought(np, sizeof *r->p_glob_sym);
    r->p_glob_first = nought(np, sizeof *r->p_glob_first), r->p_glob_coset = nought(K, sizeof *r->p_glob_coset);
    ResWide *pw = nought(B, sizeof *pw);
    for (size_t b = 0; b < B; b++) pw[b] = (B > 1 && t->cls) ? (ResWide)t->cls[b].held + 1 : 1;
    res_apportion(pw, B, W, r->w_prior), free(pw);
    memcpy(r->mu_unit, r->w_prior, B * sizeof *r->mu_unit);
    memcpy(r->mu_live, r->w_prior, B * sizeof *r->mu_live);
    memcpy(r->mu_prompt, r->w_prior, B * sizeof *r->mu_prompt);
    r->prompt_anchored = false, r->last_sheet = res_argmax(r->mu_live, B);

    ResWide *in_sym = nought(np, sizeof *in_sym), *out_sym = nought(np, sizeof *out_sym);
    ResWide *in_fst = nought(np, sizeof *in_fst), *out_fst = nought(np, sizeof *out_fst);
    ResWide *in_cos = nought(K, sizeof *in_cos), *out_cos = nought(K, sizeof *out_cos);
    size_t sp_cap = res_max_spell();
    size_t *sp_buf = nought(sp_cap, sizeof *sp_buf);

    for (size_t u = 0; u < L->n_units; u++) {
        size_t nd = L->unit_node[u];
        if (!nd) continue;
        size_t cnt = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1;
        size_t len = 0;
        for (size_t x = nd; x && len < sp_cap; x = L->runs.node[x].parent) sp_buf[len++] = L->runs.node[x].sym;
        if (!len) continue;
        size_t first_sym = sp_buf[len - 1];
        size_t first_p = first_sym < m->port_of_len ? m->port_of[first_sym] : NONE;
        size_t cid = unit_coset_id(h, u);
        bool in_h = (B > 1 && u < t->n_sym);
        ResWide *ts = in_h ? in_sym : out_sym;
        ResWide *tf = in_h ? in_fst : out_fst;
        ResWide *tc = in_h ? in_cos : out_cos;
        if (first_p != NONE) tf[first_p] += cnt;
        for (size_t j = 0; j < len; j++) {
            size_t s0 = sp_buf[j];
            if (s0 < m->port_of_len && m->port_of[s0] != NONE) ts[m->port_of[s0]] += cnt;
        }
        if (cid < K) tc[cid] += cnt;
    }

    ResWide *tot_s = nought(np, sizeof *tot_s);
    ResWide *tot_f = nought(np, sizeof *tot_f);
    ResWide *tot_c = nought(K, sizeof *tot_c);
    for (size_t p = 0; p < np; p++) {
        tot_s[p] = in_sym[p] + out_sym[p] + 1;
        tot_f[p] = in_fst[p] + out_fst[p] + 1;
    }
    for (size_t c = 0; c < K; c++) tot_c[c] = in_cos[c] + out_cos[c] + 1;
    size_t *emp_s = nought(np, sizeof *emp_s);
    size_t *emp_f = nought(np, sizeof *emp_f);
    size_t *emp_c = nought(K, sizeof *emp_c);
    res_apportion(tot_s, np, W, emp_s);
    res_apportion(tot_f, np, W, emp_f);
    res_apportion(tot_c, K, W, emp_c);
    for (size_t p = 0; p < np; p++) {
        if (!emp_s[p]) emp_s[p] = 1;
        if (!emp_f[p]) emp_f[p] = 1;
    }
    for (size_t c = 0; c < K; c++) if (!emp_c[c]) emp_c[c] = 1;
    free(tot_s), free(tot_f), free(tot_c);

    /* Precompute compact column spelling metadata once for O(n_columns) instead of O(B * n_columns). */
    size_t ncol = (B > 1) ? t->n_columns : 0;
    size_t *col_cnt = ncol ? nought(ncol, sizeof *col_cnt) : NULL;
    size_t *col_fp = ncol ? nought(ncol, sizeof *col_fp) : NULL;
    size_t *col_cid = ncol ? nought(ncol, sizeof *col_cid) : NULL;
    size_t *col_off = ncol ? nought(ncol, sizeof *col_off) : NULL;
    size_t *col_len = ncol ? nought(ncol, sizeof *col_len) : NULL;
    size_t *col_ports = NULL, col_ports_n = 0, col_ports_cap = 0;
    for (size_t col = 0; col < ncol; col++) {
        size_t u = t->column[col].sym;
        if (u >= L->n_units || u >= t->n_sym || !L->unit_node[u]) continue;
        size_t nd = L->unit_node[u];
        size_t len = 0;
        for (size_t x = nd; x && len < sp_cap; x = L->runs.node[x].parent) sp_buf[len++] = L->runs.node[x].sym;
        if (!len) continue;
        col_cnt[col] = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1;
        size_t first_sym = sp_buf[len - 1];
        col_fp[col] = first_sym < m->port_of_len ? m->port_of[first_sym] : NONE;
        col_cid[col] = unit_coset_id(h, u);
        col_off[col] = col_ports_n;
        col_ports = room_for(col_ports, &col_ports_cap, col_ports_n + len, sizeof *col_ports);
        size_t pl = 0;
        for (size_t j = 0; j < len; j++) {
            size_t s0 = sp_buf[j];
            if (s0 < m->port_of_len && m->port_of[s0] != NONE) col_ports[col_ports_n + pl++] = m->port_of[s0];
        }
        col_len[col] = pl;
        col_ports_n += pl;
    }
    free(sp_buf);

    size_t cores = h->hold.crew ? crew_size(h->hold.crew) : 1;
    if (!cores) cores = 1;
    SheetBuildCtx sc = {
        .h = h, .r = r, .in_sym = in_sym, .out_sym = out_sym, .in_fst = in_fst, .out_fst = out_fst,
        .in_cos = in_cos, .out_cos = out_cos, .emp_s = emp_s, .emp_f = emp_f, .emp_c = emp_c,
        .col_cnt = col_cnt, .col_fp = col_fp, .col_cid = col_cid, .col_off = col_off, .col_len = col_len, .col_ports = col_ports,
        .B = B, .np = np, .K = K, .W = W, .sp_cap = sp_cap, .one_q = (size_t)1 << HOLD_FRACTION, .prior_rows = res_sheet_prior_rows(),
        .sym_acc = nought(cores * np, sizeof *sc.sym_acc), .fst_acc = nought(cores * np, sizeof *sc.fst_acc),
        .cos_acc = nought(cores * K, sizeof *sc.cos_acc), .abs_s = nought(cores * np, sizeof *sc.abs_s),
        .abs_f = nought(cores * np, sizeof *sc.abs_f), .abs_c = nought(cores * K, sizeof *sc.abs_c),
        .raw_s = nought(cores * np, sizeof *sc.raw_s), .raw_f = nought(cores * np, sizeof *sc.raw_f),
        .raw_c = nought(cores * K, sizeof *sc.raw_c), .sp_buf = nought(cores * sp_cap, sizeof *sc.sp_buf),
    };
    crew_run(h->hold.crew, B, build_sheets_part, &sc);
    free(sc.sym_acc), free(sc.fst_acc), free(sc.cos_acc);
    free(sc.abs_s), free(sc.abs_f), free(sc.abs_c);
    free(sc.raw_s), free(sc.raw_f), free(sc.raw_c), free(sc.sp_buf);
    free(col_cnt), free(col_fp), free(col_cid), free(col_off), free(col_len), free(col_ports);
    free(emp_s), free(emp_f), free(emp_c);
    free(in_sym), free(out_sym), free(in_fst), free(out_fst), free(in_cos), free(out_cos);

    ResWide *gs = nought(np, sizeof *gs);
    ResWide *gf = nought(np, sizeof *gf);
    ResWide *gc = nought(K, sizeof *gc);
    for (size_t b = 0; b < B; b++) {
        ResWide wb = r->w_prior[b];
        const size_t *rs = r->p_sheet_sym + b * np;
        const size_t *rf = r->p_sheet_first + b * np;
        const size_t *rc = r->p_sheet_coset + b * K;
        for (size_t p = 0; p < np; p++) gs[p] += wb * (ResWide)rs[p], gf[p] += wb * (ResWide)rf[p];
        for (size_t c = 0; c < K; c++) gc[c] += wb * (ResWide)rc[c];
    }
    res_apportion(gs, np, W, r->p_glob_sym);
    res_apportion(gf, np, W, r->p_glob_first);
    res_apportion(gc, K, W, r->p_glob_coset);
    for (size_t p = 0; p < np; p++) {
        if (!r->p_glob_sym[p]) r->p_glob_sym[p] = 1;
        if (!r->p_glob_first[p]) r->p_glob_first[p] = 1;
    }
    for (size_t c = 0; c < K; c++) if (!r->p_glob_coset[c]) r->p_glob_coset[c] = 1;
    free(gs), free(gf), free(gc);
}

/* Two-scale macroscopic sheet coagulation and exact harmonic Doob h-potential trie. */
static inline size_t res_doob_sh(void) { return (CHAR_BIT >> 1) + 1; }
static inline size_t res_doob_one(void) { return (size_t)1 << (HOLD_FRACTION - res_doob_sh()); }
static void macro_unit_liks(const FiberedResonance *r, size_t u, size_t *lik_out);
static void build_macro_trie(Holarchy *h) {
    FiberedResonance *r = &h->res;
    const Hold *t = &h->hold;
    const Level *L = &h->lv[0];
    size_t M = r->n_macro, U = r->n_units, nc = t->n_columns;
    if (M <= 1 || !nc || !r->macro_lik || !r->macro_u_row) return;
    runs_free(&r->doob_runs), free(r->doob_h), free(r->doob_z);
    r->doob_h = NULL, r->doob_z = NULL;
    runs_init(&r->doob_runs, NONE);
    size_t sp_cap = res_max_spell(), *sp = nought(sp_cap, sizeof *sp), *col_v = nought(nc, sizeof *col_v);
    for (size_t c = 0; c < nc; c++) {
        col_v[c] = NONE;
        size_t u = t->column[c].sym;
        if (u >= U || !L->unit_node[u] || u == r->idle_unit || unit_is_sep(h, u)) continue;
        size_t slen = holarchy_spell(h, 0, u, sp, sp_cap);
        if (!slen) continue;
        size_t v = 0;
        for (size_t i = 0; i < slen; i++) v = runs_child(&r->doob_runs, v, sp[i], NONE);
        r->doob_runs.node[v].n = u, col_v[c] = v;
    }
    free(sp);
    size_t V = r->doob_runs.n_nodes;
    if (V <= 1) { free(col_v), runs_free(&r->doob_runs); return; }
    size_t *tr_g = nought(V, sizeof *tr_g), *tr_m = nought(V * M, sizeof *tr_m);
    ResWide *tot_raw = nought(M, sizeof *tot_raw);
    enum : size_t { DOOB_CLAMP_SHIFT = 4 }; size_t tot_g = 0, q11_one = res_doob_one(), q11_max = q11_one << DOOB_CLAMP_SHIFT, q11_min = q11_one >> DOOB_CLAMP_SHIFT;
    for (size_t c = 0; c < nc; c++) {
        if (col_v[c] == NONE) continue;
        size_t u = t->column[c].sym;
        size_t g = t->column[c].count ? t->column[c].count : 1;
        size_t row_id = u < U ? r->macro_u_row[u] : NONE;
        const unsigned short *row = row_id != NONE ? r->macro_lik + row_id * M : NULL;
        tot_g += g;
        for (size_t m = 0; m < M; m++) {
            size_t lq = row ? (size_t)row[m] : q11_one;
            if (lq < q11_min) lq = q11_min; else if (lq > q11_max) lq = q11_max;
            tot_raw[m] += (ResWide)g * (ResWide)lq;
        }
    }
    r->doob_z = nought(M << 1, sizeof *r->doob_z);
    for (size_t m = 0; m < M; m++) { size_t zm = tot_g ? (size_t)(tot_raw[m] / (ResWide)tot_g) : q11_one; r->doob_z[m] = zm ? zm : 1; }
    free(tot_raw);
    for (size_t c = 0; c < nc; c++) {
        size_t v = col_v[c];
        if (v == NONE) continue;
        size_t u = t->column[c].sym;
        size_t g = t->column[c].count ? t->column[c].count : 1;
        size_t row_id = u < U ? r->macro_u_row[u] : NONE;
        const unsigned short *row = row_id != NONE ? r->macro_lik + row_id * M : NULL;
        tr_g[v] += g;
        for (size_t m = 0; m < M; m++) {
            size_t lq = row ? (size_t)row[m] : q11_one;
            if (lq < q11_min) lq = q11_min; else if (lq > q11_max) lq = q11_max;
            size_t hl = (size_t)(((ResWide)lq * (ResWide)q11_one) / (ResWide)r->doob_z[m]);
            if (hl < q11_min) hl = q11_min; else if (hl > q11_max) hl = q11_max;
            tr_m[v * M + m] += g * hl;
        }
    }
    free(col_v);
    for (size_t v = V; --v > 0; ) {
        size_t par = r->doob_runs.node[v].parent, gv = tr_g[v];
        if (!gv) continue;
        tr_g[par] += gv;
        for (size_t m = 0; m < M; m++) tr_m[par * M + m] += tr_m[v * M + m];
    }
    size_t g0 = tr_g[0], *root_h = r->doob_z + M;
    for (size_t m = 0; m < M; m++) { size_t rh = g0 ? (tr_m[m] / g0) : q11_one; root_h[m] = rh ? rh : 1; }
    r->doob_h = nought(V * M, sizeof *r->doob_h);
    for (size_t m = 0; m < M; m++) r->doob_h[m] = (unsigned)q11_one;
    for (size_t v = 1; v < V; v++) {
        size_t gv = tr_g[v];
        for (size_t m = 0; m < M; m++) {
            size_t val = gv ? (size_t)(((ResWide)(tr_m[v * M + m] / gv) * (ResWide)q11_one) / (ResWide)root_h[m]) : q11_one;
            r->doob_h[v * M + m] = val ? (val > ~(unsigned)0 ? ~(unsigned)0 : (unsigned)val) : 1;
        }
    }
    free(tr_g), free(tr_m);
}

typedef struct {
    const Hold *t;
    const FiberedResonance *r;
    const size_t *m_mass;
    const size_t *col_row;
    size_t B, M, U, n_rows, one_q;
    ResWide *acc_num;
    size_t *acc_cov;
    size_t *raw_r;
} MacroLikCtx;

static void macro_lik_part(void *ctx, size_t core, size_t from, size_t to) {
    MacroLikCtx *mc = ctx;
    const Hold *t = mc->t;
    const FiberedResonance *r = mc->r;
    size_t B = mc->B, U = mc->U, n_rows = mc->n_rows, one_q = mc->one_q;
    ResWide *acc_num = mc->acc_num + core * n_rows;
    size_t *acc_cov = mc->acc_cov + core * n_rows;
    for (size_t m = from; m < to; m++) {
        memset(acc_num, 0, n_rows * sizeof *acc_num);
        memset(acc_cov, 0, n_rows * sizeof *acc_cov);
        size_t wm = mc->m_mass[m];
        for (size_t b = 0; b < B; b++) {
            if (r->basin_of[b] != m) continue;
            const Class *cl = &t->cls[b];
            size_t wb = cl->held + 1;
            for (size_t i = 0; i < cl->n_tilt; i++) {
                size_t u = cl->tilt[i].sym;
                if (u >= U) continue;
                size_t row = r->macro_u_row[u];
                if (row == NONE) continue;
                size_t den_t = cl->tilt[i].den ? cl->tilt[i].den : 1;
                ResWide rb = ((ResWide)cl->tilt[i].num << HOLD_FRACTION) / (ResWide)den_t;
                acc_num[row] += (ResWide)wb * rb;
                acc_cov[row] += wb;
            }
            for (size_t w0 = 0; w0 < cl->absent.words; w0++) {
                span bits = cl->absent.w[w0];
                while (bits) {
                    size_t tz = (size_t)__builtin_ctzll(bits);
                    size_t c = w0 * SPAN_PLACES + tz;
                    bits &= bits - 1;
                    if (c < t->n_columns) {
                        size_t row = mc->col_row[c];
                        if (row != NONE) acc_cov[row] += wb;
                    }
                }
            }
        }
        size_t *dst = mc->raw_r + m * n_rows;
        size_t den = wm + 1;
        for (size_t row = 0; row < n_rows; row++) {
            size_t uncov = wm > acc_cov[row] ? wm - acc_cov[row] : 0;
            ResWide num = acc_num[row] + (ResWide)(uncov + 1) * (ResWide)one_q;
            size_t rv = (size_t)(num / (ResWide)den);
            dst[row] = rv ? rv : 1;
        }
    }
}

static void build_macro_basins(Holarchy *h) {
    FiberedResonance *r = &h->res;
    free_macro(r);
    const Hold *t = &h->hold;
    const Level *L = &h->lv[0];
    size_t B = r->n_sheets, np = r->n_ports, U = r->n_units < L->n_units ? r->n_units : L->n_units, W = h->lv[0].m.wave;
    if (B <= 1 || !t->cls || !np || !W || !U) return;

    /* Dynamic basin count M = O(sqrt(B)) — removes hardcoded M <= 32 clique collapse ceiling. */
    size_t m_nat = transport_root(B);
    size_t M_cap = m_nat > res_max_ent_slots() ? m_nat : res_max_ent_slots();
    size_t M = B < M_cap ? B : M_cap;
    size_t one_q = (size_t)1 << HOLD_FRACTION;
    size_t sig_cap = SPAN_PLACES; /* top 64 paying units per shard (shared TF-IDF first, df==1 fallback for moderate B) */

    r->basin_of = nought(B, sizeof *r->basin_of);
    if (B <= M_cap) {
        for (size_t b = 0; b < B; b++) r->basin_of[b] = b;
    } else {
        /* 1. Compute corpus-wide positive-lift document frequency FIRST so top-32 shard signatures
         *    exclusively select shared discriminating vocabulary (2 <= df <= B/2) by exact TF-IDF,
         *    never wasting slots on single-shard hapax tokens. */
        size_t *sig_off = nought(B + 1, sizeof *sig_off);
        size_t *sig_u = nought(B * sig_cap + 1, sizeof *sig_u);
        size_t *sig_w = nought(B * sig_cap + 1, sizeof *sig_w);
        size_t *df = nought(U, sizeof *df);
        for (size_t b = 0; b < B; b++) {
            const Class *cl = &t->cls[b];
            for (size_t i = 0; i < cl->n_tilt; i++) {
                size_t u = cl->tilt[i].sym;
                if (u >= U || u >= t->n_sym || !L->unit_node[u]) continue;
                if (u == r->idle_unit || unit_is_sep(h, u) || unit_is_rest(h, u)) continue;
                if (cl->tilt[i].num > cl->tilt[i].den) df[u]++;
            }
        }
        size_t tot_sig = 0;
        size_t *loc_u = nought(sig_cap, sizeof *loc_u);
        size_t *loc_w = nought(sig_cap, sizeof *loc_w);
        size_t *loc_sc = nought(sig_cap, sizeof *loc_sc);
        bool keep_df1 = B <= (SPAN_PLACES << 1);
        for (size_t b = 0; b < B; b++) {
            const Class *cl = &t->cls[b];
            size_t nl = 0;
            for (size_t i = 0; i < cl->n_tilt; i++) {
                size_t u = cl->tilt[i].sym;
                if (u >= U || u >= t->n_sym || !L->unit_node[u]) continue;
                if (u == r->idle_unit || unit_is_sep(h, u) || unit_is_rest(h, u)) continue;
                if (cl->tilt[i].num <= cl->tilt[i].den) continue;
                if (df[u] < (1 + 1) || (df[u] << 1) > B) continue;
                size_t bag = tilt_ratio_q16(cl->tilt[i].num, cl->tilt[i].den);
                if (bag <= one_q) continue;
                size_t ex = sat_sheet(bag) - one_q;
                size_t sc = (ex >> (HOLD_FRACTION >> 1)) * hold_places(B / df[u]) + 1;
                if (nl < sig_cap) {
                    loc_u[nl] = u, loc_w[nl] = ex, loc_sc[nl] = sc, nl++;
                } else {
                    size_t mi = 0;
                    for (size_t j = 1; j < nl; j++) if (loc_sc[j] < loc_sc[mi]) mi = j;
                    if (sc > loc_sc[mi]) loc_u[mi] = u, loc_w[mi] = ex, loc_sc[mi] = sc;
                }
            }
            if (keep_df1 && nl < sig_cap) {
                for (size_t i = 0; i < cl->n_tilt && nl < sig_cap; i++) {
                    size_t u = cl->tilt[i].sym;
                    if (u >= U || u >= t->n_sym || !L->unit_node[u]) continue;
                    if (u == r->idle_unit || unit_is_sep(h, u) || unit_is_rest(h, u)) continue;
                    if (cl->tilt[i].num <= cl->tilt[i].den || df[u] != 1) continue;
                    size_t bag = tilt_ratio_q16(cl->tilt[i].num, cl->tilt[i].den);
                    if (bag <= one_q) continue;
                    size_t ex = sat_sheet(bag) - one_q;
                    loc_u[nl] = u, loc_w[nl] = ex, loc_sc[nl] = ex >> (HOLD_FRACTION >> 1), nl++;
                }
            }
            sig_off[b] = tot_sig;
            for (size_t j = 0; j < nl; j++) {
                sig_u[tot_sig] = loc_u[j];
                sig_w[tot_sig] = loc_w[j];
                tot_sig++;
            }
        }
        free(loc_u), free(loc_w), free(loc_sc);
        sig_off[B] = tot_sig;
        /* Recompute signature-level df for exact inverted-index sizing. */
        memset(df, 0, U * sizeof *df);
        for (size_t k = 0; k < tot_sig; k++) df[sig_u[k]]++;

        /* 2. Build sparse inverted index for discriminating units (2 <= df <= B/2). */
        size_t *inv_off = nought(U + 1, sizeof *inv_off);
        size_t inv_tot = 0;
        for (size_t u = 0; u < U; u++) {
            inv_off[u] = inv_tot;
            if (df[u] >= (1 + 1) && (df[u] << 1) <= B) inv_tot += df[u];
        }
        inv_off[U] = inv_tot;
        size_t *inv_b = nought(inv_tot + 1, sizeof *inv_b);
        size_t *inv_cur = nought(U, sizeof *inv_cur);
        memcpy(inv_cur, inv_off, U * sizeof *inv_cur);
        for (size_t b = 0; b < B; b++) {
            for (size_t k = sig_off[b]; k < sig_off[b + 1]; k++) {
                size_t u = sig_u[k];
                if (df[u] >= (1 + 1) && (df[u] << 1) <= B) inv_b[inv_cur[u]++] = b;
            }
        }
        free(inv_cur);

        /* 3. Deterministic coverage-weighted farthest-first hub seeding across B shards
         *    (selects dense, high-mass distinct regimes rather than tiny zero-overlap outliers). */
        size_t *seeds = nought(M, sizeof *seeds);
        bool *is_seed = nought(B, sizeof *is_seed);
        size_t *hub = nought(B, sizeof *hub);
        size_t *max_sim = nought(B, sizeof *max_sim);
        size_t *tmp_sim = nought(B, sizeof *tmp_sim);
        size_t *touched = nought(B, sizeof *touched);
        for (size_t b = 0; b < B; b++) {
            size_t deg = 0;
            for (size_t k = sig_off[b]; k < sig_off[b + 1]; k++) {
                size_t u = sig_u[k];
                if (df[u] >= (1 + 1) && (df[u] << 1) <= B) deg += df[u] - 1;
            }
            hub[b] = deg;
        }
        size_t s0 = 0;
        ResWide best_hub = 0;
        for (size_t b = 0; b < B; b++) {
            ResWide sc = (ResWide)(hub[b] + 1) * (ResWide)(t->cls[b].held + 1);
            if (sig_off[b + 1] > sig_off[b] && sc > best_hub) best_hub = sc, s0 = b;
        }
        seeds[0] = s0, is_seed[s0] = true;
        for (size_t m = 1; m < M; m++) {
            size_t prev = seeds[m - 1], nt = 0;
            for (size_t k = sig_off[prev]; k < sig_off[prev + 1]; k++) {
                size_t u = sig_u[k];
                if (df[u] < (1 + 1) || (df[u] << 1) > B) continue;
                size_t idf = hold_places(B / df[u]);
                for (size_t p = inv_off[u]; p < inv_off[u + 1]; p++) {
                    size_t b = inv_b[p];
                    if (!tmp_sim[b]) touched[nt++] = b;
                    tmp_sim[b] += idf;
                }
            }
            for (size_t i = 0; i < nt; i++) {
                size_t b = touched[i];
                if (tmp_sim[b] > max_sim[b]) max_sim[b] = tmp_sim[b];
                tmp_sim[b] = 0;
            }
            size_t best_b = NONE;
            ResWide best_sc = 0;
            size_t min_sig = 1 + 1 + 1 + 1;
            for (size_t pass = 0; pass < (1 + 1) && best_b == NONE; pass++) {
                for (size_t b = 0; b < B; b++) {
                    if (is_seed[b]) continue;
                    size_t slen = sig_off[b + 1] - sig_off[b];
                    if (!pass && slen < min_sig) continue;
                    ResWide num = (ResWide)(hub[b] + 1) * (ResWide)(t->cls[b].held + 1);
                    ResWide den = (ResWide)max_sim[b] + 1;
                    ResWide sc = num / den;
                    if (best_b == NONE || sc > best_sc) best_b = b, best_sc = sc;
                }
            }
            if (best_b == NONE) { M = m; break; }
            seeds[m] = best_b, is_seed[best_b] = true;
        }
        free(is_seed), free(hub), free(max_sim), free(tmp_sim), free(touched);

        /* 4. Initial assignment to nearest medoid seed (zero-overlap shards stay unassigned on iter 0
         *    so orphan shards never pollute M00's centroid). */
        size_t *b_score = nought(B * M, sizeof *b_score);
        for (size_t m = 0; m < M; m++) {
            size_t s = seeds[m];
            for (size_t k = sig_off[s]; k < sig_off[s + 1]; k++) {
                size_t u = sig_u[k];
                if (df[u] < (1 + 1) || (df[u] << 1) > B) continue;
                size_t idf = hold_places(B / df[u]);
                for (size_t p = inv_off[u]; p < inv_off[u + 1]; p++)
                    b_score[inv_b[p] * M + m] += idf;
            }
        }
        for (size_t b = 0; b < B; b++) {
            size_t best_m = NONE, best_v = 0;
            for (size_t m = 0; m < M; m++) {
                size_t v = b_score[b * M + m];
                if (v > best_v) best_v = v, best_m = m;
            }
            r->basin_of[b] = best_m;
        }
        for (size_t m = 0; m < M; m++) r->basin_of[seeds[m]] = m;
        free(b_score), free(seeds), free(inv_off), free(inv_b);

        /* 5. Sparse centroid coagulation + Hold.trans episode continuity. */
        size_t cent_cap = SPAN_PLACES << 1;
        size_t *top_u = nought(cent_cap, sizeof *top_u);
        size_t *top_w = nought(cent_cap, sizeof *top_w);
        size_t *acc_u = nought(U, sizeof *acc_u);
        size_t *acc_mark = nought(U, sizeof *acc_mark);
        size_t *u_list = nought(U, sizeof *u_list);
        size_t *c_u = nought(M * cent_cap + 1, sizeof *c_u);
        size_t *c_w = nought(M * cent_cap + 1, sizeof *c_w);
        size_t *c_off = nought(M + 1, sizeof *c_off);
        size_t *u_m_off = nought(U + 1, sizeof *u_m_off);
        size_t *u_m_cnt = nought(U, sizeof *u_m_cnt);
        size_t *u_m_id = nought(M * cent_cap + 1, sizeof *u_m_id);
        size_t *u_m_wt = nought(M * cent_cap + 1, sizeof *u_m_wt);
        ResWide *m_sc = nought(M, sizeof *m_sc);
        size_t mark_gen = 1;
        for (size_t iter = 0; iter < (1 + 1 + 1 + 1 + 1); iter++) {
            size_t tot_c = 0;
            memset(u_m_cnt, 0, U * sizeof *u_m_cnt);
            for (size_t m = 0; m < M; m++) {
                size_t nu = 0, b_mass = 0;
                mark_gen++;
                for (size_t b = 0; b < B; b++) {
                    if (r->basin_of[b] != m) continue;
                    size_t wb = t->cls[b].held + 1;
                    b_mass += wb;
                    for (size_t k = sig_off[b]; k < sig_off[b + 1]; k++) {
                        size_t u = sig_u[k];
                        if (df[u] < (1 + 1) || (df[u] << 1) > B) continue;
                        if (acc_mark[u] != mark_gen) acc_mark[u] = mark_gen, acc_u[u] = 0, u_list[nu++] = u;
                        size_t add = (wb * (sig_w[k] >> (HOLD_FRACTION >> 1))) + 1;
                        acc_u[u] += add;
                    }
                }
                if (!b_mass) b_mass = 1;
                size_t nt = 0;
                for (size_t i = 0; i < nu; i++) {
                    size_t u = u_list[i];
                    size_t wv = ((acc_u[u] << (HOLD_FRACTION >> 1)) / b_mass) * hold_places(B / df[u]);
                    if (!wv) wv = 1;
                    if (nt < cent_cap) {
                        top_u[nt] = u, top_w[nt] = wv, nt++;
                    } else {
                        size_t mi = 0;
                        for (size_t j = 1; j < nt; j++) if (top_w[j] < top_w[mi]) mi = j;
                        if (wv > top_w[mi]) top_u[mi] = u, top_w[mi] = wv;
                    }
                }
                c_off[m] = tot_c;
                for (size_t j = 0; j < nt; j++) {
                    c_u[tot_c] = top_u[j], c_w[tot_c] = top_w[j], u_m_cnt[top_u[j]]++, tot_c++;
                }
            }
            c_off[M] = tot_c;
            size_t run = 0;
            for (size_t u = 0; u < U; u++) u_m_off[u] = run, run += u_m_cnt[u], u_m_cnt[u] = u_m_off[u];
            u_m_off[U] = run;
            for (size_t m = 0; m < M; m++) {
                for (size_t k = c_off[m]; k < c_off[m + 1]; k++) {
                    size_t u = c_u[k], pos = u_m_cnt[u]++;
                    u_m_id[pos] = m, u_m_wt[pos] = c_w[k];
                }
            }
            size_t *next_basin = nought(B, sizeof *next_basin);
            bool has_trans = t->trans.n == B && t->trans.classes == B && t->trans.bits && t->trans.start && t->trans.count;
            for (size_t b = 0; b < B; b++) {
                memset(m_sc, 0, M * sizeof *m_sc);
                for (size_t k = sig_off[b]; k < sig_off[b + 1]; k++) {
                    size_t u = sig_u[k];
                    for (size_t p = u_m_off[u]; p < u_m_off[u + 1]; p++)
                        m_sc[u_m_id[p]] += (ResWide)u_m_wt[p] * (ResWide)(sig_w[k] >> (HOLD_FRACTION >> 1));
                }
                /* Markov episode continuity from Hold.trans: consecutive stretches in same doc pull together. */
                if (has_trans) {
                    const span *row_b = t->trans.bits + b * t->trans.width;
                    size_t idx = t->trans.start[b];
                    for (size_t w0 = 0; w0 < t->trans.width; w0++) {
                        span bits = row_b[w0];
                        while (bits) {
                            size_t tz = (size_t)__builtin_ctzll(bits);
                            size_t col = w0 * SPAN_PLACES + tz;
                            bits &= bits - 1;
                            if (col < B && col != b && r->basin_of[col] < M)
                                m_sc[r->basin_of[col]] += (ResWide)t->trans.count[idx] << (HOLD_FRACTION >> 1);
                            idx++;
                        }
                    }
                }
                size_t best_m = r->basin_of[b];
                ResWide best_v = 0;
                for (size_t m = 0; m < M; m++) {
                    if (m_sc[m] > best_v) best_v = m_sc[m], best_m = m;
                }
                next_basin[b] = best_m;
            }
            memcpy(r->basin_of, next_basin, B * sizeof *r->basin_of);
            free(next_basin);
        }
        for (size_t b = 0; b < B; b++) if (r->basin_of[b] >= M) r->basin_of[b] = 0;
        free(top_u), free(top_w);
        free(acc_u), free(acc_mark), free(u_list), free(c_u), free(c_w), free(c_off);
        free(u_m_off), free(u_m_cnt), free(u_m_id), free(u_m_wt), free(m_sc);
        free(sig_off), free(sig_u), free(sig_w), free(df);
    }

    /* Compact out any empty basins so 0..M-1 are strictly populated. */
    size_t *b_cnt = nought(M, sizeof *b_cnt);
    size_t *remap = nought(M, sizeof *remap);
    for (size_t b = 0; b < B; b++) b_cnt[r->basin_of[b]]++;
    size_t M_live = 0;
    for (size_t m = 0; m < M; m++) remap[m] = b_cnt[m] ? M_live++ : NONE;
    for (size_t b = 0; b < B; b++) r->basin_of[b] = remap[r->basin_of[b]];
    free(b_cnt), free(remap);
    M = M_live;
    if (M <= 1) { free_macro(r); return; }

    /* 6. Build exact macroscopic priors, first-byte bases, and sparse CSR unit excess table! */
    r->n_macro = M;
    r->w_macro_prior = nought(M, sizeof *r->w_macro_prior);
    r->mu_macro = nought(M, sizeof *r->mu_macro);
    r->mu_macro_prompt = nought(M, sizeof *r->mu_macro_prompt);
    r->pin_macro = nought(M, sizeof *r->pin_macro);
    r->pin_macro_n = r->pin_macro_cap = M;
    r->p_macro_first = nought(M * np, sizeof *r->p_macro_first);
    r->macro_lik_tmp = nought(M, sizeof *r->macro_lik_tmp);

    ResWide *mw = nought(M, sizeof *mw);
    size_t *m_mass = nought(M, sizeof *m_mass);
    for (size_t b = 0; b < B; b++) {
        size_t m = r->basin_of[b];
        mw[m] += (ResWide)r->w_prior[b];
        m_mass[m] += t->cls[b].held + 1;
    }
    res_apportion(mw, M, W, r->w_macro_prior);
    memcpy(r->mu_macro, r->w_macro_prior, M * sizeof *r->mu_macro);
    memcpy(r->mu_macro_prompt, r->w_macro_prior, M * sizeof *r->mu_macro_prompt);
    memcpy(r->pin_macro, r->w_macro_prior, M * sizeof *r->pin_macro);
    free(mw);

    ResWide *pf_acc = nought(M * np, sizeof *pf_acc);
    for (size_t b = 0; b < B; b++) {
        size_t m = r->basin_of[b];
        ResWide wb = r->w_prior[b];
        const size_t *rf = r->p_sheet_first + b * np;
        ResWide *dst = pf_acc + m * np;
        for (size_t p = 0; p < np; p++) dst[p] += wb * (ResWide)rf[p];
    }
    for (size_t m = 0; m < M; m++) {
        res_apportion(pf_acc + m * np, np, W, r->p_macro_first + m * np);
        for (size_t p = 0; p < np; p++)
            if (!r->p_macro_first[m * np + p]) r->p_macro_first[m * np + p] = 1;
    }
    free(pf_acc);

    /* Exact bilateral (presence + measured absence) macroscopic basin likelihood table L_m(u).
     * Combines positive tilts, negative tilts, and measured zero-count absences (cl->absent)
     * across all shards b in basin m, then normalizes by prior mean so sum_m w_m L_m(u) == 1. */
    r->macro_u_row = nought(U, sizeof *r->macro_u_row);
    for (size_t u = 0; u < U; u++) r->macro_u_row[u] = NONE;
    size_t *col_row = nought(t->n_columns + 1, sizeof *col_row);
    size_t n_rows = 0;
    for (size_t c = 0; c < t->n_columns; c++) {
        size_t u = t->column[c].sym;
        if (u < U && u < t->n_sym && L->unit_node[u]) {
            if (r->macro_u_row[u] == NONE) r->macro_u_row[u] = n_rows++;
            col_row[c] = r->macro_u_row[u];
        } else {
            col_row[c] = NONE;
        }
    }
    for (size_t b = 0; b < B; b++) {
        const Class *cl = &t->cls[b];
        for (size_t i = 0; i < cl->n_tilt; i++) {
            size_t u = cl->tilt[i].sym;
            if (u < U && u < t->n_sym && L->unit_node[u] && r->macro_u_row[u] == NONE)
                r->macro_u_row[u] = n_rows++;
        }
    }
    r->n_macro_u = n_rows;
    if (n_rows) {
        size_t cores = crew_size(h->hold.crew);
        size_t *raw_r = nought(M * n_rows, sizeof *raw_r);
        MacroLikCtx mc = {
            .t = t, .r = r, .m_mass = m_mass, .col_row = col_row, .B = B, .M = M, .U = U,
            .n_rows = n_rows, .one_q = one_q, .raw_r = raw_r,
            .acc_num = nought(cores * n_rows, sizeof *mc.acc_num),
            .acc_cov = nought(cores * n_rows, sizeof *mc.acc_cov),
        };
        crew_run(h->hold.crew, M, macro_lik_part, &mc);
        free(mc.acc_num), free(mc.acc_cov);

        r->macro_lik = nought(n_rows * M, sizeof *r->macro_lik);
        size_t sh = res_doob_sh();
        for (size_t row = 0; row < n_rows; row++) {
            ResWide mean_w = 0;
            for (size_t m = 0; m < M; m++)
                mean_w += (ResWide)r->w_macro_prior[m] * (ResWide)raw_r[m * n_rows + row];
            size_t mean = (size_t)(mean_w / (ResWide)W);
            if (!mean) mean = 1;
            unsigned short *dst = r->macro_lik + row * M;
            for (size_t m = 0; m < M; m++) {
                size_t ratio = (size_t)(((ResWide)raw_r[m * n_rows + row] * (ResWide)one_q) / (ResWide)mean);
                size_t lq = sat_macro(ratio) >> sh;
                dst[m] = (unsigned short)(lq ? lq : 1);
            }
        }
        free(raw_r);
    }
    free(col_row), free(m_mass);
    build_macro_trie(h);
}

/* ---- Paired opening-landmark -> closing-landmark observation table (modality-agnostic) ---- */
typedef struct {
    size_t open_key;
    size_t close_unit;
    size_t count;
} PairVote;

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
        size_t ok = v[i].open_key;
        bool seen = false;
        for (size_t j = 0; j < *out_n; j++) if (map[j].open_key == ok) { seen = true; break; }
        if (seen) continue;
        size_t best_u = NONE, best_c = 0, tot = 0;
        for (size_t j = i; j < nv; j++) {
            if (v[j].open_key != ok) continue;
            tot += v[j].count;
            if (v[j].count > best_c) best_c = v[j].count, best_u = v[j].close_unit;
        }
        bool ok_ratio = strict_maj ? ((best_c << 1) > tot) : ((best_c * (1 + 1 + 1)) >= tot);
        if (best_u != NONE && best_c >= res_min_pair_hits() && ok_ratio) {
            map = room_for(map, &cap, *out_n + 1, sizeof *map);
            map[(*out_n)++] = (ResOpPair){ok, best_u, best_c, tot};
        }
    }
    return map;
}

static size_t pair_map_lookup(const ResOpPair *map, size_t n, size_t key) {
    for (size_t i = 0; i < n; i++) if (map[i].open_key == key) return map[i].close_unit;
    return NONE;
}

/* Train modality-agnostic Fibered Live (entity return + opening-operator pointer) across ALL
 * Hold places using scale-invariant relative operator/participant frequency (cnt_op >= 2 * cnt_ent)
 * and per-place caps so every domain (including minority relational blocks!) is covered! */
static void rel_pool_add(FiberedResonance *r, const size_t *ep, size_t elen, size_t max_eps) {
    if (!elen || r->n_rel_eps >= max_eps) return;
    for (size_t e = 0; e < r->n_rel_eps; e++) {
        size_t s = r->rel_off[e], len = r->rel_off[e + 1] - s;
        if (len == elen && !memcmp(r->rel_pool + s, ep, elen * sizeof *ep)) return;
    }
    if (!r->n_rel_eps) {
        r->rel_off = room_for(r->rel_off, &r->rel_off_cap, 1 + 1, sizeof *r->rel_off);
        r->rel_off[0] = 0;
    }
    r->rel_pool = room_for(r->rel_pool, &r->rel_pool_cap, r->rel_pool_n + elen, sizeof *r->rel_pool);
    memcpy(r->rel_pool + r->rel_pool_n, ep, elen * sizeof *ep);
    r->rel_pool_n += elen;
    r->rel_off = room_for(r->rel_off, &r->rel_off_cap, r->n_rel_eps + 1 + 1, sizeof *r->rel_off);
    r->rel_off[++r->n_rel_eps] = r->rel_pool_n;
}

typedef struct {
    size_t *prow, *oprow, *ent_u;
    size_t ep_cap, max_slots, min_op, max_rel_eps, K;
    size_t rel_done, op_done, min_open_cnt, pair_cap;
    PairVote *u_votes, *c_votes, *cl_votes;
    size_t nu_v, cu_v, nc_v, cc_v, ncl_v, ccl_v;
} LiveBuildCtx;

static size_t coarse_op_slot(FiberedResonance *r, size_t op, bool create) {
    size_t cap_ops = r->live_k;
    for (size_t i = 0; i < r->n_coarse_ops; i++)
        if (r->coarse_ops[i] == op) return i;
    if (!create || r->n_coarse_ops >= cap_ops) return NONE;
    if (r->n_coarse_ops >= r->coarse_ops_cap) {
        size_t old_cap = r->coarse_ops_cap;
        r->coarse_ops = room_for(r->coarse_ops, &r->coarse_ops_cap, r->n_coarse_ops + 1, sizeof *r->coarse_ops);
        size_t ev_cap = old_cap;
        r->coarse_ev = nought_for(r->coarse_ev, &ev_cap, r->coarse_ops_cap, sizeof *r->coarse_ev);
    }
    size_t slot = r->n_coarse_ops++;
    r->coarse_ops[slot] = op;
    r->coarse_ev[slot] = (ResOpEv){0};
    return slot;
}

static bool op_certified(const FiberedResonance *r, size_t op, size_t *cert_q16_out) {
    size_t slot = NONE;
    for (size_t i = 0; i < r->n_coarse_ops; i++)
        if (r->coarse_ops[i] == op) { slot = i; break; }
    if (slot == NONE) return false;
    const ResOpEv *oe = &r->coarse_ev[slot];
    if (!preserve(oe->ev) || oe->lower_hits <= oe->missed) return false;
    size_t tot = oe->upper_hits + oe->missed;
    if (r->live_places > 1 && oe->diag &&
        resonance_withdrawal_radius(1 + 1, 1, tot, oe->upper_hits, oe->diag) < 1)
        return false;
    if (cert_q16_out) {
        size_t one = (size_t)1 << HOLD_FRACTION;
        size_t q = (size_t)(((ResWide)oe->lower_hits << HOLD_FRACTION) / (ResWide)(tot + 1));
        if (q < (one >> 1)) q = one >> 1;
        if (q > one) q = one;
        *cert_q16_out = q;
    }
    return true;
}

bool resonance_op_certified(const FiberedResonance *r, size_t op) { return r && op_certified(r, op, NULL); }
static bool pair_certified(const FiberedResonance *r, size_t open_u, size_t close_u, size_t *cert_q16_out) {
    if (!r || open_u == NONE || close_u == NONE) return false;
    const ResOpPair *pr = NULL;
    for (size_t i = 0; i < r->n_op_unit; i++)
        if (r->op_unit_map[i].open_key == open_u && r->op_unit_map[i].close_unit == close_u) { pr = &r->op_unit_map[i]; break; }
    if (!pr || pr->hits < res_min_pair_hits() || (pr->hits < pr->total && pr->total - pr->hits > (pr->total >> 1 >> 1))) return false;
    if (op_certified(r, close_u, cert_q16_out)) return true;
    size_t slot = NONE;
    for (size_t i = 0; i < r->n_coarse_ops; i++) if (r->coarse_ops[i] == close_u) { slot = i; break; }
    if (slot != NONE && r->coarse_ev[slot].upper_hits < res_min_pair_hits()) return false;
    if (cert_q16_out) {
        size_t one = (size_t)1 << HOLD_FRACTION;
        size_t q = (size_t)(((ResWide)pr->hits << HOLD_FRACTION) / (ResWide)(pr->total + 1));
        *cert_q16_out = q < (one >> 1) ? (one >> 1) : (q > one ? one : q);
    }
    return true;
}
bool resonance_pair_certified(const FiberedResonance *r, size_t open_u, size_t close_u) {
    return pair_certified(r, open_u, close_u, NULL);
}

static bool train_live_episode(Holarchy *h, LiveBuildCtx *bc, const size_t *ep, size_t elen,
                               size_t place_id, size_t *pl_rel, size_t per_place_cap, bool *paired_out) {
    FiberedResonance *r = &h->res;
    bool trained_any = false, has_pair = false;
    for (size_t q = 1 + 1 + 1; q < elen && bc->rel_done < bc->max_rel_eps && *pl_rel < per_place_cap; q++) {
        size_t ans = ep[q];
        size_t op = ep[q - 1];
        size_t cue = ep[q - (1 + 1)];
        if (ans == cue || unit_is_sep(h, ans) || unit_is_sep(h, cue) ||
            unit_is_sep(h, op) || unit_is_rest(h, op))
            continue;
        size_t c_ans = res_unit_count(h, ans), c_cue = res_unit_count(h, cue), c_op = res_unit_count(h, op);
        size_t c_max_ent = c_ans > c_cue ? c_ans : c_cue;
        if (op == ans || op == cue || c_op < bc->min_op || (c_op << 1) < c_max_ent) continue;

        size_t ans_first = NONE, cue_first = NONE;
        for (size_t j = 0; j + (1 + 1) < q; j++) {
            if (ans_first == NONE && ep[j] == ans) ans_first = j;
            if (cue_first == NONE && ep[j] == cue) cue_first = j;
        }
        if (ans_first == NONE || cue_first == NONE) continue;
        bool has_rest = false;
        for (size_t j = ans_first + 1; j < q - (1 + 1); j++)
            if (unit_is_rest(h, ep[j])) { has_rest = true; break; }
        if (!has_rest) continue;

        size_t open_pos = NONE, open_u = NONE;
        for (size_t j = 0; j + (1 + 1) < q && open_pos == NONE; j++) {
            if (ep[j] != ans) continue;
            size_t cand_u = ep[j + 1];
            if (cand_u == ans || cand_u == cue || unit_is_sep(h, cand_u) || unit_is_rest(h, cand_u)) continue;
            size_t c_open = res_unit_count(h, cand_u);
            if (c_open < bc->min_op || (c_open << 1) < c_max_ent) continue;
            for (size_t k = j + (1 + 1); k < q && !unit_is_rest(h, ep[k]); k++)
                if (ep[k] == cue) { open_pos = j + 1, open_u = cand_u; break; }
        }
        if (c_op < (c_max_ent << 1) && open_pos == NONE) continue;

        size_t ep_lm_th = c_op >= (c_max_ent << 1) ? (c_op >> 1) : (c_max_ent << 1);
        if (ep_lm_th < bc->min_op) ep_lm_th = bc->min_op;

        size_t op_slot = coarse_op_slot(r, op, true);
        size_t n_ent = 0, cn = 0;
        bc->oprow[cn++] = r->live_rest;
        for (size_t j = 0; j <= q; j++) {
            size_t u = ep[j];
            size_t ctok = 0;
            if (u == cue) {
                bc->prow[j] = r->live_coincide;
                ctok = r->live_coincide;
            } else if (unit_is_rest(h, u)) {
                bc->prow[j] = r->live_rest;
                ctok = r->live_rest;
            } else if (j == q - 1 || j == open_pos || unit_is_sep(h, u) || res_unit_count(h, u) >= ep_lm_th) {
                bc->prow[j] = 1 + unit_coset_id(h, u);
                ctok = (j == q - 1 && op_slot != NONE) ? (1 + op_slot) : r->live_other;
            } else {
                size_t slot = NONE;
                for (size_t s0 = 0; s0 < n_ent; s0++)
                    if (bc->ent_u[s0] == u) { slot = s0; break; }
                if (slot == NONE) {
                    slot = n_ent < bc->max_slots ? n_ent++ : (n_ent - 1);
                    bc->ent_u[slot] = u;
                }
                size_t ent_id = r->live_first_ent + ((bc->rel_done + slot) % bc->max_slots);
                bc->prow[j] = ent_id;
                ctok = ent_id;
            }
            /* Collapse contiguous interior landmarks/rests into a single structural bridge so every
             * participant keeps its exact (-REST, +LM) / (-LM, +REST) boundary orientation regardless
             * of intervening clause length or fine coset splitting. */
            if (ctok == r->live_other && cn && bc->oprow[cn - 1] == r->live_other) continue;
            if (ctok == r->live_rest && cn && bc->oprow[cn - 1] == r->live_rest) continue;
            bc->oprow[cn++] = ctok;
        }
        if (open_pos != NONE) {
            size_t open_seen = 0;
            for (size_t vi = 0; vi < bc->nu_v; vi++)
                if (bc->u_votes[vi].open_key == open_u) open_seen += bc->u_votes[vi].count;
            if (bc->pair_cap && open_seen >= bc->pair_cap) continue;
        }
        live_hear(&r->live, bc->prow, q + 1);
        if (op_slot != NONE && cn >= (1 + 1 + 1)) {
            live_hear(&r->live_coarse, bc->oprow, cn);
            ResOpEv *oe = &r->coarse_ev[op_slot];
            witness(&oe->ev, true, false);
            /* ContinuationEvidence [L(H), U(H)]: count unambiguous single-partner clause returns in L(H),
             * all compatible returns in U(H), and exact multi-place diagonal D for WithdrawalRadius. */
            size_t cue_occ = 0;
            for (size_t j = 0; j + (1 + 1) < q; j++) if (ep[j] == cue) cue_occ++;
            oe->upper_hits++;
            if (cue_occ == 1 || open_pos != NONE) oe->lower_hits++;
            if (oe->last_place != place_id + 1) oe->last_place = place_id + 1, oe->place_hits = 0;
            oe->diag += (oe->place_hits << 1) + 1;
            oe->place_hits++;
        }
        if (q + 1 < elen && unit_is_sep(h, ep[q + 1]))
            pair_vote_add(&bc->cl_votes, &bc->ncl_v, &bc->ccl_v, op, ep[q + 1]);
        bc->rel_done++;
        (*pl_rel)++;
        trained_any = true;

        if (open_pos != NONE) {
            has_pair = true;
            size_t c_op_open = res_unit_count(h, open_u);
            if (c_op_open && (!bc->min_open_cnt || c_op_open < bc->min_open_cnt)) bc->min_open_cnt = c_op_open;
            pair_vote_add(&bc->u_votes, &bc->nu_v, &bc->cu_v, open_u, op);
            size_t oc = coset_of(&h->cosets, open_u);
            if (oc != NONE && oc < bc->K) pair_vote_add(&bc->c_votes, &bc->nc_v, &bc->cc_v, oc, op);
            size_t op_slots = 0, target_slot = NONE;
            for (size_t j = 0; j <= q - (1 + 1); j++) {
                size_t u = ep[j];
                if (u == cue) bc->oprow[j] = r->live_coincide;
                else if (unit_is_rest(h, u)) bc->oprow[j] = r->live_rest;
                else if (j == open_pos || (j > 0 && !unit_is_sep(h, ep[j - 1]) && res_unit_count(h, ep[j - 1]) < ep_lm_th &&
                         !unit_is_sep(h, u) && res_unit_count(h, u) >= ep_lm_th)) {
                    size_t sl = r->live_first_ent + ((bc->op_done + (op_slots++)) % bc->max_slots);
                    bc->oprow[j] = sl;
                    if (j == open_pos) target_slot = sl;
                } else if (unit_is_sep(h, u) || res_unit_count(h, u) >= ep_lm_th) bc->oprow[j] = 1 + unit_coset_id(h, u);
                else bc->oprow[j] = r->live_other;
            }
            if (target_slot != NONE && q - 1 < bc->ep_cap) {
                bc->oprow[q - 1] = target_slot, live_hear(&r->live_op, bc->oprow, q), bc->op_done++;
            }
        }
    }
    if (paired_out) *paired_out = has_pair;
    return trained_any;
}

static void build_live(Holarchy *h, size_t max_rel_eps) {
    FiberedResonance *r = &h->res;
    live_free(&r->live);
    live_free(&r->live_coarse);
    live_free(&r->live_op);
    free(r->coarse_ops), free(r->coarse_ev);
    r->coarse_ops = NULL, r->coarse_ev = NULL, r->n_coarse_ops = r->coarse_ops_cap = 0;
    free(r->op_unit_map), free(r->op_coset_map), free(r->op_close_map);
    r->op_unit_map = r->op_coset_map = r->op_close_map = NULL;
    r->n_op_unit = r->n_op_coset = r->n_op_close = 0;
    r->live_ready = r->live_op_ready = false, r->live_trained_eps = 0;
    const Hold *t = &h->hold;
    if (h->n < 1 + 1 || h->cosets.n_cosets <= 1 || !max_rel_eps) return;
    size_t K = h->cosets.n_cosets, max_slots = res_max_ent_slots();
    r->live_k = K, r->live_coincide = K + 1, r->live_rest = K + 1 + 1;
    r->live_other = r->live_rest + 1, r->live_first_ent = r->live_other + 1;
    size_t seed_n = r->live_first_ent + max_slots;
    live_preserve(&r->live, 1 + 1, false), live_preserve(&r->live_coarse, 1 + 1, false), live_preserve(&r->live_op, 1 + 1, false);
    size_t *seed = nought(seed_n, sizeof *seed);
    for (size_t k = 0; k < seed_n; k++) seed[k] = k;
    live_hear(&r->live, seed, seed_n), live_hear(&r->live_coarse, seed, seed_n), live_hear(&r->live_op, seed, seed_n), free(seed);

    size_t ep_cap = res_max_ep_len();
    size_t *ep = nought(ep_cap, sizeof *ep);
    LiveBuildCtx bc = {
        .prow = nought(ep_cap, sizeof *bc.prow), .oprow = nought(ep_cap + 1 + 1, sizeof *bc.oprow),
        .ent_u = nought(max_slots, sizeof *bc.ent_u), .ep_cap = ep_cap, .max_slots = max_slots,
        .min_op = res_min_op_cnt(h), .max_rel_eps = max_rel_eps, .K = K,
    };
    size_t n_places = t->n_place + 1, max_neg = SPAN_PLACES;
    r->live_places = n_places;
    const Level *L0 = &h->lv[0];
    size_t *pl_pos = nought(n_places, sizeof *pl_pos), init_rel = 0, dcap = res_dyn_rel_cap(h);
    if (r->n_rel_eps && r->rel_pool && r->rel_off) {
        size_t w_ep = 0, w_pos = 0;
        for (size_t e = 0; e < r->n_rel_eps; e++) {
            size_t s0 = r->rel_off[e], len = r->rel_off[e + 1] - s0;
            bool alive = len >= (1 + 1 + 1 + 1) && len <= ep_cap;
            for (size_t j = 0; j < len && alive; j++)
                if (r->rel_pool[s0 + j] >= L0->n_units || !L0->unit_node[r->rel_pool[s0 + j]]) alive = false;
            if (!alive) continue;
            if (w_pos != s0) memmove(r->rel_pool + w_pos, r->rel_pool + s0, len * sizeof *r->rel_pool);
            r->rel_off[w_ep] = w_pos, w_pos += len, r->rel_off[++w_ep] = w_pos;
        }
        r->n_rel_eps = w_ep, r->rel_pool_n = w_pos, init_rel = w_ep;
    }
    bool *seen_rel = init_rel ? nought(init_rel, sizeof *seen_rel) : NULL;
    size_t cap_ref = max_rel_eps > dcap ? max_rel_eps : dcap;
    size_t p_cap0 = n_places > 1 ? (cap_ref / n_places) : cap_ref;
    enum : size_t { LIVE_MIN_PLACE_EPS = 4 }; if (p_cap0 < LIVE_MIN_PLACE_EPS) p_cap0 = LIVE_MIN_PLACE_EPS;
    for (size_t sweep = 0; sweep < (1 + 1) && bc.rel_done < max_rel_eps; sweep++) {
        size_t per_place_cap = sweep ? max_rel_eps : p_cap0;
        bc.pair_cap = sweep ? 0 : (dcap >> (1 + 1));
        for (size_t p = 0; p < n_places && bc.rel_done < max_rel_eps; p++) {
            size_t len = p < t->n_place ? t->place[p].n : t->n_seq;
            const size_t *seq = p < t->n_place ? t->place[p].seq : t->seq;
            if (!len || pl_pos[p] >= len) continue;
            size_t i = pl_pos[p], pl_rel = 0;
            while (i < len && bc.rel_done < max_rel_eps && pl_rel < per_place_cap) {
                size_t elen = 0, rests = 0;
                while (i < len && elen < ep_cap) {
                    size_t u = seq[i++];
                    if (u == r->idle_unit) continue;
                    ep[elen++] = u;
                    if (unit_is_rest(h, u)) {
                        rests++;
                        bool para = elen > 1 && unit_is_rest(h, ep[elen - (1 + 1)]);
                        enum : size_t { LIVE_EP_MAX_RESTS = 16, LIVE_EP_MIN_LEN = 4 }; if ((para || rests >= LIVE_EP_MAX_RESTS) && elen >= LIVE_EP_MIN_LEN) break;
                    }
                }
                if (elen < (1 + 1 + 1 + 1)) continue;
                for (size_t e = 0; e < init_rel; e++) {
                    size_t s0 = r->rel_off[e];
                    if (r->rel_off[e + 1] - s0 == elen && !memcmp(r->rel_pool + s0, ep, elen * sizeof *ep)) { seen_rel[e] = true; break; }
                }
                bool has_pair = false;
                (void)train_live_episode(h, &bc, ep, elen, n_places + p, &pl_rel, per_place_cap, &has_pair);
                if (has_pair) rel_pool_add(r, ep, elen, max_rel_eps);
            }
            pl_pos[p] = i;
        }
    }
    bc.pair_cap = 0;
    for (size_t e = 0; e < init_rel && bc.rel_done < max_rel_eps; e++) {
        if (seen_rel[e]) continue;
        size_t dummy = 0, s0 = r->rel_off[e];
        (void)train_live_episode(h, &bc, r->rel_pool + s0, r->rel_off[e + 1] - s0, e, &dummy, max_rel_eps, NULL);
    }
    free(seen_rel), free(pl_pos);

    /* Mode-1 Negative Audit Pass: score every registered coarse_ops[] against Mode-1 non-return
     * prose triggers across Hold so prose function words (in, to, of, the, is) accumulate exact
     * losses and fail preserve(coarse_ev[slot]) while genuine closing operators survive cleanly. */
    if (r->n_coarse_ops) {
        size_t neg_heard = 0;
        for (size_t p = 0; p < n_places; p++) {
            size_t len = p < t->n_place ? t->place[p].n : t->n_seq;
            const size_t *seq = p < t->n_place ? t->place[p].seq : t->seq;
            if (!len) continue;
            size_t i = 0;
            while (i < len) {
                size_t elen = 0, rests = 0;
                while (i < len && elen < ep_cap) {
                    size_t u = seq[i++];
                    if (u == r->idle_unit) continue;
                    ep[elen++] = u;
                    if (unit_is_rest(h, u)) {
                        rests++;
                        enum : size_t { NEG_EP_MAX_RESTS = 8, NEG_EP_MIN_LEN = 4 }; if (rests >= NEG_EP_MAX_RESTS && elen >= NEG_EP_MIN_LEN) break;
                    }
                }
                if (elen < (1 + 1 + 1 + 1)) continue;
                for (size_t q = 1 + 1 + 1; q < elen; q++) {
                    size_t op = ep[q - 1];
                    size_t op_slot = coarse_op_slot(r, op, false);
                    if (op_slot == NONE) continue;
                    size_t cue = ep[q - (1 + 1)];
                    size_t ans = ep[q];
                    if (unit_is_sep(h, cue) || unit_is_rest(h, cue) ||
                        unit_is_sep(h, op) || unit_is_rest(h, op))
                        continue;
                    size_t c_cue = res_unit_count(h, cue), c_op = res_unit_count(h, op);
                    if (c_op < bc.min_op || (c_op << 1) < c_cue) continue;
                    size_t cue_first = NONE;
                    bool rest_between = false;
                    for (size_t j = 0; j + (1 + 1) < q; j++) {
                        if (ep[j] == cue && cue_first == NONE) cue_first = j;
                        if (cue_first != NONE && unit_is_rest(h, ep[j])) rest_between = true;
                    }
                    if (cue_first == NONE || !rest_between) continue;
                    bool is_pos = false;
                    if (ans != cue && !unit_is_sep(h, ans) && !unit_is_rest(h, ans) &&
                        (c_op << 1) >= res_unit_count(h, ans)) {
                        size_t ans_first = NONE;
                        for (size_t j = 0; j + (1 + 1) < q; j++)
                            if (ep[j] == ans) { ans_first = j; break; }
                        if (ans_first != NONE) {
                            for (size_t j = ans_first + 1; j < q - (1 + 1); j++)
                                if (unit_is_rest(h, ep[j])) { is_pos = true; break; }
                        }
                    }
                    if (!is_pos) {
                        witness(&r->coarse_ev[op_slot].ev, false, true);
                        r->coarse_ev[op_slot].missed++;
                        if (neg_heard < max_neg) {
                            size_t n_ent = 0, cn = 0, lm_th = c_op >> 1;
                            if (lm_th < bc.min_op) lm_th = bc.min_op;
                            bc.oprow[cn++] = r->live_rest;
                            for (size_t j = 0; j < q; j++) {
                                size_t u = ep[j], ctok = 0;
                                if (u == cue) ctok = r->live_coincide;
                                else if (unit_is_rest(h, u)) ctok = r->live_rest;
                                else if (j == q - 1) ctok = 1 + op_slot;
                                else if (unit_is_sep(h, u) || res_unit_count(h, u) >= lm_th) ctok = r->live_other;
                                else {
                                    size_t slot = NONE;
                                    for (size_t s0 = 0; s0 < n_ent; s0++)
                                        if (bc.ent_u[s0] == u) { slot = s0; break; }
                                    if (slot == NONE) {
                                        slot = n_ent < max_slots ? n_ent++ : (n_ent - 1);
                                        bc.ent_u[slot] = u;
                                    }
                                    ctok = r->live_first_ent + ((neg_heard + slot) % max_slots);
                                }
                                if (ctok == r->live_other && cn && bc.oprow[cn - 1] == r->live_other) continue;
                                if (ctok == r->live_rest && cn && bc.oprow[cn - 1] == r->live_rest) continue;
                                bc.oprow[cn++] = ctok;
                            }
                            /* Append an entity slot absent from prefix -> exact Silence witness in live.c! */
                            size_t sil = r->live_first_ent + ((neg_heard + max_slots - 1) % max_slots);
                            for (size_t off = 0; off < max_slots; off++) {
                                size_t cand = r->live_first_ent + ((neg_heard + max_slots - 1 - off) % max_slots);
                                bool used = false;
                                for (size_t j = 0; j < cn; j++) if (bc.oprow[j] == cand) { used = true; break; }
                                if (!used) { sil = cand; break; }
                            }
                            bc.oprow[cn++] = sil;
                            live_hear(&r->live_coarse, bc.oprow, cn);
                            neg_heard++;
                        }
                    }
                }
            }
        }
    }

    r->op_unit_map = pair_vote_pack(bc.u_votes, bc.nu_v, true, &r->n_op_unit);
    r->op_coset_map = pair_vote_pack(bc.c_votes, bc.nc_v, false, &r->n_op_coset);
    r->op_close_map = pair_vote_pack(bc.cl_votes, bc.ncl_v, true, &r->n_op_close);
    size_t max_votes = 0;
    for (size_t i = 0; i < r->n_op_unit; i++)
        if (r->op_unit_map[i].hits > max_votes) max_votes = r->op_unit_map[i].hits;
    size_t win_min_cnt = 0;
    for (size_t i = 0; i < r->n_op_unit; i++) {
        if ((r->op_unit_map[i].hits << (1 + 1)) < max_votes) continue;
        size_t c_op = res_unit_count(h, r->op_unit_map[i].open_key);
        if (c_op && (!win_min_cnt || c_op < win_min_cnt)) win_min_cnt = c_op;
    }
    if (!win_min_cnt) win_min_cnt = bc.min_open_cnt;
    r->op_lm_th = (win_min_cnt >> 1) >= bc.min_op ? (win_min_cnt >> 1) : bc.min_op;
    free(bc.u_votes), free(bc.c_votes), free(bc.cl_votes);
    free(ep), free(bc.prow), free(bc.oprow), free(bc.ent_u);
    r->live_trained_eps = bc.rel_done;
    r->live_ready = bc.rel_done > 0;
    r->live_op_ready = bc.op_done > 0 && (r->n_op_unit > 0 || r->n_op_coset > 0);
}

/* Unify quotient Simplex directly with h->coset_m (zero duplicate quotient Simplex/RAM). */
static void build_quot_and_live(Holarchy *h) {
    FiberedResonance *r = &h->res;
    simplex_free(&r->quot_m), simplex_init(&r->quot_m, NULL);
    live_free(&r->live), live_free(&r->live_coarse), live_free(&r->live_op);
    free(r->coarse_ops), free(r->coarse_ev), free(r->op_unit_map), free(r->op_coset_map), free(r->op_close_map);
    r->coarse_ops = NULL, r->coarse_ev = NULL, r->n_coarse_ops = r->coarse_ops_cap = 0;
    r->op_unit_map = r->op_coset_map = r->op_close_map = NULL;
    r->n_op_unit = r->n_op_coset = r->n_op_close = r->live_trained_eps = 0;
    r->quot_ready = r->live_ready = r->live_op_ready = false, r->idle_unit = discover_idle_unit(h);
    if (h->n < 1 + 1 || h->cosets.n_cosets <= 1) return;
    r->use_coset_m = (h->coset_escape && h->coset_m.n_ports > 1), r->quot_ready = r->use_coset_m;
    build_live(h, res_dyn_rel_cap(h));
}

void resonance_rebuild(Holarchy *h) {
    if (!h || !h->n || !h->res.enabled) return;
    Hold *t = &h->hold;
    if (!t->past.start && t->span && t->n_sym) hold_index(t, h->asking ? h->asked_from : t->n_seq);
    if (!t->past.sides.joint && t->past.start) hold_interfaces(t);
    build_sheets(h);
    build_macro_basins(h);
    build_quot_and_live(h);
    res_update_impedance(h);
    h->res.built = true;
    resonance_reset(&h->res);
}

/* Zero-reset in-place port extension when an unseen symbol arrives during a live prompt. */
static void extend_ports(FiberedResonance *r, size_t new_np) {
    size_t old_np = r->n_ports, B = r->n_sheets;
    if (new_np <= old_np || !B) return;
    size_t *ns = nought(B * new_np, sizeof *ns);
    size_t *nf = nought(B * new_np, sizeof *nf);
    size_t *gs = nought(new_np, sizeof *gs);
    size_t *gf = nought(new_np, sizeof *gf);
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
        free(r->p_macro_first);
        r->p_macro_first = nmf;
    }
    memcpy(gs, r->p_glob_sym, old_np * sizeof *gs);
    memcpy(gf, r->p_glob_first, old_np * sizeof *gf);
    for (size_t p = old_np; p < new_np; p++) gs[p] = gf[p] = 1;
    free(r->p_sheet_sym), free(r->p_sheet_first), free(r->p_glob_sym), free(r->p_glob_first);
    r->p_sheet_sym = ns, r->p_sheet_first = nf, r->p_glob_sym = gs, r->p_glob_first = gf;
    r->n_ports = new_np;
}

void resonance_ensure(Holarchy *h) {
    if (!h || !h->n || !h->res.enabled) return;
    FiberedResonance *r = &h->res;
    size_t B = h->hold.n_cls > 1 ? h->hold.n_cls : 1;
    size_t K = h->cosets.n_cosets > 1 ? h->cosets.n_cosets : 1;
    size_t np = h->lv[0].m.n_ports;
    if (!r->built || r->n_sheets != B || r->n_cosets != K || np < r->n_ports) {
        resonance_rebuild(h);
    } else if (np > r->n_ports) {
        extend_ports(r, np);
    }
}

/* Exact lubricated Bayesian carry on an arbitrary sheet/basin vector. */
static void vec_carry_step(const size_t *w_prior, size_t len, size_t ed,
                           const size_t *mu_in, const size_t *lik, size_t wave, size_t *mu_out) {
    if (len <= 1 || !w_prior) return;
    ResWide *mt = nought(len, sizeof *mt);
    size_t *mu_t = nought(len, sizeof *mu_t);
    for (size_t b = 0; b < len; b++)
        mt[b] = (ResWide)(ed - 1) * mu_in[b] + (ResWide)w_prior[b];
    res_apportion(mt, len, wave, mu_t);
    for (size_t b = 0; b < len; b++)
        mt[b] = (ResWide)mu_t[b] * (ResWide)(lik[b] ? lik[b] : 1);
    res_apportion(mt, len, wave, mu_out);
    free(mt), free(mu_t);
}

static void macro_unit_liks(const FiberedResonance *r, size_t u, size_t *lik_out) {
    size_t M = r->n_macro, one = (size_t)1 << HOLD_FRACTION;
    if (!M) return;
    if (!r->macro_lik || !r->macro_u_row || u >= r->n_units || r->macro_u_row[u] == NONE) {
        for (size_t m = 0; m < M; m++) lik_out[m] = one;
        return;
    }
    size_t sh = res_doob_sh();
    const unsigned short *row = r->macro_lik + r->macro_u_row[u] * M;
    for (size_t m = 0; m < M; m++) lik_out[m] = (size_t)row[m] << sh;
}

/* Exact O(M <= 32) expected bilateral prompt macro-basin Bayes factor B_macro(u | mu_macro_prompt) in Q16. */
size_t resonance_macro_prompt_support(const FiberedResonance *r, size_t unit, size_t wave) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!r || !wave || r->n_macro <= 1 || !r->macro_lik || !r->macro_u_row || unit >= r->n_units || r->macro_u_row[unit] == NONE)
        return one;
    const size_t *mu = (r->prompt_anchored && r->mu_macro_prompt) ? r->mu_macro_prompt : r->mu_macro;
    if (!mu) return one;
    const unsigned short *row = r->macro_lik + r->macro_u_row[unit] * r->n_macro;
    ResWide acc = 0;
    for (size_t m = 0; m < r->n_macro; m++) acc += (ResWide)mu[m] * (ResWide)row[m];
    size_t f = (size_t)((acc << res_doob_sh()) / (ResWide)wave);
    return f ? f : 1;
}

static bool macro_is_neutral(const FiberedResonance *r, size_t u) {
    if (!r || r->n_macro <= 1 || !r->macro_lik || !r->macro_u_row || u >= r->n_units || r->macro_u_row[u] == NONE)
        return false;
    const unsigned short *row = r->macro_lik + r->macro_u_row[u] * r->n_macro;
    size_t lo = row[0], hi = row[0];
    for (size_t m = 1; m < r->n_macro; m++) {
        if (row[m] < lo) lo = row[m];
        if (row[m] > hi) hi = row[m];
    }
    return hi < ((lo ? lo : 1) << 1);
}
static size_t res_macro_eff_at(const FiberedResonance *r, size_t m, size_t k_cur, size_t k_pin) {
    if (!r->mu_macro) return 0;
    if (!(r->prompt_anchored || r->n_anchors) || !r->pin_macro || r->pin_macro_n != r->n_macro) return r->mu_macro[m];
    if (r->n_anchors && r->poison_run < CHAR_BIT && r->w_macro_prior &&
        k_pin > r->w_macro_prior[res_argmax(r->w_macro_prior, r->n_macro)])
        return r->pin_macro[m];
    size_t kc = (r->poison_run < CHAR_BIT && k_cur > k_pin) ? k_pin : k_cur;
    return resonance_vocation_compromise(kc, k_pin, r->mu_macro[m], r->pin_macro[m]);
}
static void res_macro_peaks(const FiberedResonance *r, size_t *k_cur, size_t *k_pin) {
    size_t kc = 0, kp = 0;
    if (r->mu_macro) for (size_t m = 0; m < r->n_macro; m++) if (r->mu_macro[m] > kc) kc = r->mu_macro[m];
    if ((r->prompt_anchored || r->n_anchors) && r->pin_macro && r->pin_macro_n == r->n_macro)
        for (size_t m = 0; m < r->n_macro; m++) if (r->pin_macro[m] > kp) kp = r->pin_macro[m];
    *k_cur = kc, *k_pin = kp;
}
/* Exact O(M) expected bilateral macroscopic basin Bayes factor B_macro(u | mu_eff) in Q16. */
static size_t macro_sheet_factor(const FiberedResonance *r, size_t u, size_t wave) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (r->n_macro <= 1 || !r->mu_macro || !r->macro_lik || !r->macro_u_row ||
        u >= r->n_units || r->macro_u_row[u] == NONE)
        return one;
    size_t M = r->n_macro, sh = res_doob_sh(), kc = 0, kp = 0;
    res_macro_peaks(r, &kc, &kp);
    const unsigned short *row = r->macro_lik + r->macro_u_row[u] * M;
    ResWide acc = 0;
    for (size_t m = 0; m < M; m++) acc += (ResWide)res_macro_eff_at(r, m, kc, kp) * (ResWide)row[m];
    size_t f = (size_t)((acc << sh) / (ResWide)wave);
    return f ? f : 1;
}

static size_t doob_trie_eval(const FiberedResonance *r, size_t v, size_t wave) {
    size_t q11_one = res_doob_one();
    if (v == NONE || !r->doob_h || v >= r->doob_runs.n_nodes || r->n_macro <= 1 || !r->mu_macro)
        return q11_one;
    size_t kc = 0, kp = 0;
    res_macro_peaks(r, &kc, &kp);
    const unsigned *row = r->doob_h + v * r->n_macro;
    ResWide acc = 0;
    for (size_t m = 0; m < r->n_macro; m++) acc += (ResWide)res_macro_eff_at(r, m, kc, kp) * (ResWide)row[m];
    size_t hv = (size_t)(acc / (ResWide)wave);
    return hv ? hv : 1;
}

static size_t doob_end_eval(const FiberedResonance *r, size_t v, size_t wave) {
    size_t q11_one = res_doob_one();
    if (v == NONE || !r->doob_h || !r->doob_z || v >= r->doob_runs.n_nodes || r->doob_runs.node[v].n == NONE)
        return q11_one;
    size_t u = r->doob_runs.node[v].n, M = r->n_macro, kc = 0, kp = 0;
    res_macro_peaks(r, &kc, &kp);
    enum : size_t { DOOB_CLAMP_SHIFT = 4 }; size_t q11_max = q11_one << DOOB_CLAMP_SHIFT, q11_min = q11_one >> DOOB_CLAMP_SHIFT;
    size_t row_id = (r->macro_lik && r->macro_u_row && u < r->n_units) ? r->macro_u_row[u] : NONE;
    const unsigned short *row = row_id != NONE ? r->macro_lik + row_id * M : NULL;
    ResWide acc = 0;
    for (size_t m = 0; m < M; m++) {
        size_t lq = row ? (size_t)row[m] : q11_one;
        if (lq < q11_min) lq = q11_min;
        if (lq > q11_max) lq = q11_max;
        size_t lm = (size_t)(((ResWide)lq * (ResWide)q11_one) / (ResWide)r->doob_z[m]);
        if (lm < q11_min) lm = q11_min;
        if (lm > q11_max) lm = q11_max;
        lm = (size_t)(((ResWide)lm * (ResWide)q11_one) / (ResWide)r->doob_z[M + m]);
        acc += (ResWide)res_macro_eff_at(r, m, kc, kp) * (ResWide)(lm ? lm : 1);
    }
    size_t hv = (size_t)(acc / (ResWide)wave);
    return hv ? hv : 1;
}

/* Online bilateral flank coset resolution for an unseen operator at position i in ep_units. */
static size_t ep_online_op_coset(const Holarchy *h, const size_t *ep, size_t n, size_t i, size_t min_cnt) {
    if (h->cosets.n_cosets <= 1) return NONE;
    size_t lctx[1 + 1], rctx[1 + 1 + 1], nl = 0, nr = 0;
    for (size_t k = i; k > 0 && nl < (1 + 1); k--) lctx[nl++] = ep[k - 1];
    for (size_t k = i + 1; k < n && nr < (1 + 1 + 1); k++) rctx[nr++] = ep[k];
    size_t cand = holarchy_online_coset(h, lctx, nl, rctx, nr);
    if (cand == NONE || cand >= h->res.live_k) return NONE;
    /* Accept if cand is a known paired operator coset OR its emission mass is operator-dense! */
    if (pair_map_lookup(h->res.op_coset_map, h->res.n_op_coset, cand) != NONE) return cand;
    size_t e0 = h->cosets.emit_off[cand], e1 = h->cosets.emit_off[cand + 1];
    ResWide hi = 0, tot = 0;
    for (size_t e = e0; e < e1; e++) {
        size_t c = h->cosets.emit_cnt[e];
        tot += c;
        if (res_unit_count(h, h->cosets.emit_unit[e]) >= min_cnt) hi += c;
    }
    return (tot && (hi << 1) > tot) ? cand : NONE;
}

static void update_live_target(Holarchy *h) {
    FiberedResonance *r = &h->res;
    r->target_unit = NONE;
    r->close_unit = NONE;
    r->target_cert_q16 = 0;
    if (r->ep_len < (1 + 1)) return;
    size_t n = r->ep_len;
    const size_t *ep = r->ep_units;
    size_t min_op = res_min_op_cnt(h);

    if (r->live_ready && n >= (1 + 1 + 1)) {
        size_t last = ep[n - 1], prev = ep[n - (1 + 1)];
        size_t c_last = res_unit_count(h, last), c_prev = res_unit_count(h, prev), cert = 0;
        bool last_is_op = false;
        if (!unit_is_sep(h, last) && !unit_is_rest(h, last) && c_last >= min_op) {
            if (c_last >= (c_prev << 1) && op_certified(r, last, &cert)) last_is_op = true;
            else if ((c_last << 1) >= c_prev) {
                for (size_t j = 0; j + (1 + 1) < n && !last_is_op; j++)
                    if (pair_certified(r, ep[j], last, &cert)) last_is_op = true;
            }
        }
        bool prev_is_cue = !unit_is_sep(h, prev) && !unit_is_rest(h, prev) && last_is_op;
        if (prev_is_cue) {
            size_t first_p = NONE;
            bool rest_between = false;
            for (size_t j = 0; j + (1 + 1) < n; j++) {
                if (ep[j] == prev && first_p == NONE) first_p = j;
                if (first_p != NONE && unit_is_rest(h, ep[j])) rest_between = true;
            }
            prev_is_cue = (first_p != NONE) && rest_between;
        }
        if (prev_is_cue) {
            size_t lm_th = c_last >= (c_prev << 1) ? (c_last >> 1) : (c_prev << 1);
            if (lm_th < min_op) lm_th = min_op;
            size_t *proj = nought(n + 1, sizeof *proj);
            size_t base_unseen = r->live.n + 1;
            for (size_t i = 0; i < n; i++) {
                size_t u = ep[i];
                if (u == prev) proj[i] = r->live_coincide;
                else if (unit_is_rest(h, u)) proj[i] = r->live_rest;
                else if (i == n - 1 || pair_map_lookup(r->op_unit_map, r->n_op_unit, u) == last ||
                         unit_is_sep(h, u) || res_unit_count(h, u) >= lm_th) proj[i] = 1 + unit_coset_id(h, u);
                else {
                    bool repeated = false;
                    for (size_t j = 0; j < n; j++) if (j != i && ep[j] == u) { repeated = true; break; }
                    bool after_ent = i > 0 && !unit_is_sep(h, ep[i - 1]) && !unit_is_rest(h, ep[i - 1]) &&
                                     res_unit_count(h, ep[i - 1]) < lm_th;
                    size_t oc = (!repeated && after_ent) ? ep_online_op_coset(h, ep, n, i, lm_th) : NONE;
                    if (oc != NONE) proj[i] = 1 + oc;
                    else {
                        size_t first_idx = i;
                        for (size_t j = 0; j < i; j++) if (ep[j] == u) { first_idx = j; break; }
                        proj[i] = base_unseen + first_idx;
                    }
                }
            }
            LiveTrace tr = {0};
            Reply rep = live_trace(&r->live, proj, n, true, &tr);
            if (rep.say == NONE || rep.say < base_unseen || rep.say >= base_unseen + n) {
                size_t op_slot = coarse_op_slot(r, last, false);
                if (op_slot != NONE) {
                    size_t base_c = r->live_coarse.n + 1, cn = 0;
                    proj[cn++] = r->live_rest;
                    for (size_t i = 0; i < n; i++) {
                        size_t u = ep[i], ctok = 0;
                        if (u == prev) ctok = r->live_coincide;
                        else if (unit_is_rest(h, u)) ctok = r->live_rest;
                        else if (i == n - 1) ctok = 1 + op_slot;
                        else if (pair_map_lookup(r->op_unit_map, r->n_op_unit, u) == last ||
                                 unit_is_sep(h, u) || res_unit_count(h, u) >= lm_th) ctok = r->live_other;
                        else {
                            bool repeated = false;
                            for (size_t j = 0; j < n; j++) if (j != i && ep[j] == u) { repeated = true; break; }
                            bool after_ent = i > 0 && !unit_is_sep(h, ep[i - 1]) && !unit_is_rest(h, ep[i - 1]) &&
                                             res_unit_count(h, ep[i - 1]) < lm_th;
                            bool before_lm = i + 1 < n - 1 && !unit_is_sep(h, ep[i + 1]) && !unit_is_rest(h, ep[i + 1]) &&
                                             res_unit_count(h, ep[i + 1]) >= lm_th;
                            if (!repeated && after_ent && (before_lm || ep_online_op_coset(h, ep, n, i, lm_th) != NONE))
                                ctok = r->live_other;
                            else {
                                size_t first_idx = i;
                                for (size_t j = 0; j < i; j++) if (ep[j] == u) { first_idx = j; break; }
                                ctok = base_c + first_idx;
                            }
                        }
                        if (ctok == r->live_other && cn && proj[cn - 1] == r->live_other) continue;
                        if (ctok == r->live_rest && cn && proj[cn - 1] == r->live_rest) continue;
                        proj[cn++] = ctok;
                    }
                    rep = live_trace(&r->live_coarse, proj, cn, true, &tr);
                    base_unseen = base_c;
                }
            }
            if (rep.say != NONE && rep.say >= base_unseen && rep.say < base_unseen + n) {
                size_t idx = rep.say - base_unseen;
                if (idx < n && ep[idx] != prev) {
                    r->target_unit = ep[idx];
                    r->close_unit = pair_map_lookup(r->op_close_map, r->n_op_close, last);
                    if (r->close_unit == NONE && rep.close == r->live_rest && h->binder && h->binder->rest) {
                        for (size_t j = n; j-- > 0; )
                            if (unit_is_rest(h, ep[j])) { r->close_unit = ep[j]; break; }
                    }
                    r->target_cert_q16 = cert;
                }
            }
            free(proj);
            if (r->target_unit != NONE) return;
        }

        size_t op_th = r->op_lm_th >= min_op ? r->op_lm_th : min_op;
        if ((c_last << 1) > op_th) op_th = c_last << 1;
        if (r->live_op_ready && !unit_is_sep(h, last) && !unit_is_rest(h, last) &&
            c_last < op_th && unit_is_rest(h, prev)) {
            size_t first_c = NONE;
            bool rest_between = false;
            for (size_t j = 0; j + 1 < n; j++) {
                if (ep[j] == last && first_c == NONE) first_c = j;
                if (first_c != NONE && unit_is_rest(h, ep[j])) rest_between = true;
            }
            if (first_c != NONE && rest_between) {
                size_t *opproj = nought(n, sizeof *opproj);
                size_t base_unseen = r->live_op.n + 1;
                for (size_t i = 0; i < n; i++) {
                    size_t u = ep[i];
                    if (u == last) opproj[i] = r->live_coincide;
                    else if (unit_is_rest(h, u)) opproj[i] = r->live_rest;
                    else if (i > 0 && !unit_is_sep(h, ep[i - 1]) && !unit_is_rest(h, ep[i - 1]) &&
                             res_unit_count(h, ep[i - 1]) < op_th && !unit_is_sep(h, u) && !unit_is_rest(h, u) &&
                             (pair_map_lookup(r->op_unit_map, r->n_op_unit, u) != NONE ||
                              res_unit_count(h, u) >= op_th || ep_online_op_coset(h, ep, n, i, op_th) != NONE))
                        opproj[i] = base_unseen + i;
                    else if (unit_is_sep(h, u) || res_unit_count(h, u) >= op_th) {
                        size_t cid = unit_coset_id(h, u);
                        opproj[i] = 1 + (cid < r->live_k ? cid : 0);
                    } else opproj[i] = r->live_other;
                }
                LiveTrace tr = {0};
                Reply rep = live_trace(&r->live_op, opproj, n, true, &tr);
                if (rep.say != NONE && rep.say >= base_unseen && rep.say < base_unseen + n) {
                    size_t idx = rep.say - base_unseen;
                    if (idx < n) {
                        size_t open_u = ep[idx];
                        size_t cl = pair_map_lookup(r->op_unit_map, r->n_op_unit, open_u);
                        if (cl == NONE) {
                            size_t oc = coset_of(&h->cosets, open_u);
                            if (oc == NONE) oc = ep_online_op_coset(h, ep, n, idx, op_th);
                            if (oc != NONE) cl = pair_map_lookup(r->op_coset_map, r->n_op_coset, oc);
                        }
                        size_t cert2 = 0;
                        if (cl != NONE && (op_certified(r, cl, &cert2) || pair_certified(r, open_u, cl, &cert2))) {
                            r->target_unit = cl;
                            r->close_unit = r->idle_unit;
                            r->target_cert_q16 = cert2;
                        }
                    }
                }
                free(opproj);
                if (r->target_unit != NONE) return;
            }
        }
    }

    /* Stage 35 Crossing + Relation corroboration fallback (hold_complete): exact leave-one-passage
     * and leave-one-cell certified relational frame completion when Live did not trigger. */
    const Hold *t = &h->hold;
    if (t->past.start && t->span > (1 + 1) && n >= (1 + 1 + 1)) {
        size_t clen = n - 1 < t->span - 1 ? n - 1 : t->span - 1;
        Completion comp = hold_complete(t, ep + (n - 1 - clen), clen, ep[n - 1]);
        if (comp.tests > 1 && comp.unit < h->lv[0].n_units && h->lv[0].unit_node[comp.unit]) {
            r->target_unit = comp.unit;
            r->close_unit = comp.boundary < h->lv[0].n_units ? comp.boundary : NONE;
            r->target_cert_q16 = (size_t)(((ResWide)comp.tests << HOLD_FRACTION) / (ResWide)(comp.tests + 1));
        }
    }
}

/* Exact intra-word 3-channel Bayesian evidence update (Age0DoobTelescope.lean) on each committed/clamped byte. */
void resonance_observe_sym(Holarchy *h, size_t sym) {
    if (!h || !h->n || !h->res.enabled || !h->res.built) return;
    FiberedResonance *r = &h->res;
    if (!r->last_up_active) return;
    r->last_up_active = false;
    const Simplex *m = &h->lv[0].m;
    if (sym >= m->port_of_len || m->port_of[sym] == NONE) return;
    size_t p = m->port_of[sym];
    if (p >= r->last_up_np) return;
    size_t W = m->wave;
    ResWide mt[1 + 1 + 1];
    size_t mu_out[1 + 1 + 1];
    size_t ll = r->last_low_p[p] ? r->last_low_p[p] : 1;
    size_t lo = r->last_has_ord ? (r->last_ord_p[p] ? r->last_ord_p[p] : 1) : 0;
    size_t ls = r->last_has_str ? (r->last_str_p[p] ? r->last_str_p[p] : 1) : 0;
    mt[0] = (ResWide)(r->up_w_low ? r->up_w_low : 1) * (ResWide)ll;
    mt[1] = r->last_has_ord ? (ResWide)r->up_w_ord * (ResWide)lo : 0;
    mt[1 + 1] = r->last_has_str ? (ResWide)r->up_w_str * (ResWide)ls : 0;
    res_apportion(mt, 1 + 1 + 1, W, mu_out);
    r->up_w_low = mu_out[0] ? mu_out[0] : 1;
    r->up_w_ord = mu_out[1];
    r->up_w_str = mu_out[1 + 1];
}

/* Exact sparse active-sheet whole-unit Bayes factor B_sheet(u0 | mu) in Q16 (1..31 active sheets). */
static size_t unit_sheet_factor(const Holarchy *h, size_t u0, const size_t *act_b,
                                const size_t *act_w, size_t n_act, ResWide act_sum) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!n_act || !act_sum || u0 >= h->hold.n_sym) return one;
    const Hold *t = &h->hold;
    ResWide acc = 0;
    for (size_t i = 0; i < n_act; i++)
        acc += (ResWide)act_w[i] * (ResWide)sat_sheet(hold_ratio_q16(t, act_b[i], u0));
    size_t f = (size_t)(acc / act_sum);
    return f ? f : 1;
}

/* Pure periodic-orbit detector on ep_units: true if appending `nxt` would enter a 3rd consecutive
 * cycle of period p in 2..8 (preserves genuine 2-fold parallel templates in wiki/code while
 * breaking runaway limit-cycle echoes under Born readout). */
static bool ep_closes_cycle(const size_t *ep, size_t n, size_t nxt) {
    size_t max_p = CHAR_BIT;
    for (size_t p = 1 + 1; p <= max_p && n >= (p << 1); p++) {
        if (ep[n - p] != nxt || ep[n - (p << 1)] != nxt) continue;
        if (ep[n - 1] != ep[n - 1 - p]) continue;
        if (p == (1 + 1) || ep[n - (1 + 1)] == ep[n - (1 + 1) - p])
            return true;
    }
    return false;
}

static void res_chord_sync(FiberedResonance *r) {
    if (!r->n_chords) return;
    size_t tail = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE;
    if (r->chord_last_ep_len != r->ep_len || r->chord_last_unit != tail) r->n_chords = 0;
}

static bool res_anchor_record(Holarchy *h, size_t unit) {
    FiberedResonance *r = &h->res;
    if (r->anchor_last_valid && unit != r->idle_unit && r->anchor_last_idx < r->n_anchors) {
        r->anchor_next[r->anchor_last_idx] = unit;
        r->anchor_last_valid = false;
    }
    if (unit == NONE || unit == r->idle_unit || unit_is_sep(h, unit) || unit_is_rest(h, unit)) return false;
    if (r->n_macro > 1 && (!r->macro_u_row || unit >= r->n_units || r->macro_u_row[unit] == NONE || macro_is_neutral(r, unit))) return false;
    size_t rare_th = h->units / (SPAN_PLACES << (1 + 1));
    if (!rare_th) rare_th = 1;
    size_t cnt = res_unit_count(h, unit);
    if (!cnt || cnt > rare_th) return false;
    for (size_t i = 0; i < r->n_anchors; i++) {
        if (r->anchors[i] == unit) {
            r->anchor_last_idx = i, r->anchor_last_valid = true;
            return true;
        }
    }
    size_t cap = SPAN_PLACES >> 1;
    if (r->n_anchors < cap) {
        size_t idx = r->n_anchors++;
        r->anchors[idx] = unit, r->anchor_cnt[idx] = cnt, r->anchor_next[idx] = NONE;
        r->anchor_last_idx = idx, r->anchor_last_valid = true;
        return true;
    }
    size_t worst = 0;
    for (size_t i = 1; i < cap; i++) if (r->anchor_cnt[i] > r->anchor_cnt[worst]) worst = i;
    if (cnt < r->anchor_cnt[worst]) {
        r->anchors[worst] = unit, r->anchor_cnt[worst] = cnt, r->anchor_next[worst] = NONE;
        r->anchor_last_idx = worst, r->anchor_last_valid = true;
        return true;
    }
    return false;
}

static void res_anchor_rebuild_from_ep(Holarchy *h) {
    FiberedResonance *r = &h->res;
    const Hold *t = &h->hold;
    const Simplex *m = &h->lv[0].m;
    r->n_anchors = r->anchor_last_idx = 0, r->anchor_last_valid = false;
    r->n_chords = r->chord_last_ep_len = 0, r->chord_last_unit = NONE;
    if (!r->ep_len) return;
    bool can_replay = r->ep_len <= res_max_ep_len() && r->n_macro > 1 && r->pin_macro &&
                      r->pin_macro_n == r->n_macro && r->w_macro_prior && r->macro_lik_tmp && m->wave;
    size_t *mu_tmp = can_replay ? nought(r->n_macro, sizeof *mu_tmp) : NULL;
    if (can_replay) {
        memcpy(mu_tmp, r->w_macro_prior, r->n_macro * sizeof *mu_tmp);
        memcpy(r->pin_macro, r->w_macro_prior, r->n_macro * sizeof *r->pin_macro);
    }
    size_t ed_base = r->eps_den ? r->eps_den : res_min_eps_den();
    size_t prev_u = NONE;
    for (size_t i = 0; i < r->ep_len; i++) {
        size_t u = r->ep_units[i];
        bool is_anc = res_anchor_record(h, u);
        if (can_replay && r->n_sheets > 1 && u != r->idle_unit && u < t->n_sym) {
            bool m_neu = macro_is_neutral(r, u);
            bool at_wall = prev_u != NONE && t->past.sides.joint && hold_wall(t, prev_u, u);
            size_t ed_eff = at_wall ? ed_base : (ed_base << 1);
            size_t ed_m = ed_eff > res_max_eps_den() ? ed_eff : res_max_eps_den();
            bool locked = r->n_anchors > 0 &&
                          r->pin_macro[res_argmax(r->pin_macro, r->n_macro)] > r->w_macro_prior[res_argmax(r->w_macro_prior, r->n_macro)];
            if (!m_neu && prev_u != u) {
                macro_unit_liks(r, u, r->macro_lik_tmp);
                vec_carry_step(locked ? r->pin_macro : r->w_macro_prior, r->n_macro, ed_m, mu_tmp, r->macro_lik_tmp, m->wave, mu_tmp);
                if (!r->n_anchors || is_anc) {
                    if (!r->n_anchors) memcpy(r->pin_macro, mu_tmp, r->n_macro * sizeof *r->pin_macro);
                    else vec_carry_step(r->w_macro_prior, r->n_macro, ed_m, r->pin_macro, r->macro_lik_tmp, m->wave, r->pin_macro);
                    if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, r->pin_macro, r->n_macro * sizeof *r->mu_macro_prompt);
                }
            }
        }
        prev_u = u;
    }
    free(mu_tmp);
    r->anchor_last_valid = false;
}

void resonance_observe_unit(Holarchy *h, size_t unit, bool from_say) {
    if (!h || !h->n || !h->res.enabled || !h->res.built) return;
    FiberedResonance *r = &h->res;
    const Simplex *m = &h->lv[0].m;
    r->up_ord_n = r->up_str_n = 0, r->up_ord_tot = r->up_str_tot = 0, r->up_cached = false;

    /* Advance or dissolve (ABSENCE_BREAK) active top-down chords on every observed unit. */
    res_chord_sync(r);
    if (r->n_chords) {
        size_t wk = 0;
        for (size_t i = 0; i < r->n_chords; i++) {
            ResChord *c = &r->chords[i];
            if (c->pos >= c->len) continue;
            if (unit == r->idle_unit) {
                if (c->seq[c->pos] == unit) c->pos++;
                if (c->pos < c->len) r->chords[wk++] = *c;
            } else if (c->seq[c->pos] == unit) {
                c->pos++;
                if (c->pos < c->len) r->chords[wk++] = *c;
            }
        }
        r->n_chords = wk;
    }

    bool is_anchor = !from_say && res_anchor_record(h, unit);
    if (r->n_sheets > 1 && h->hold.cls && r->n_sheets <= h->hold.n_cls && unit != r->idle_unit && unit < h->hold.n_sym) {
        const Hold *t = &h->hold;
        size_t prev_u = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE;
        bool at_wall = prev_u != NONE && t->past.sides.joint && hold_wall(t, prev_u, unit);
        bool is_sep_u = unit_is_sep(h, unit), recent_dup = false;
        size_t dup_win = (size_t)1 << (1 + 1);
        for (size_t k = 0; k < dup_win && k < r->ep_len; k++)
            if (r->ep_units[r->ep_len - 1 - k] == unit) { recent_dup = true; break; }
        if (!from_say) r->prompt_anchored = false, r->poison_run = 0;
        else if (!r->prompt_anchored) {
            if (r->mu_prompt) memcpy(r->mu_prompt, r->mu_unit, r->n_sheets * sizeof *r->mu_prompt);
            if (r->mu_macro_prompt && r->mu_macro && r->n_macro)
                memcpy(r->mu_macro_prompt, r->mu_macro, r->n_macro * sizeof *r->mu_macro_prompt);
            if (r->pin_macro && r->mu_macro && r->pin_macro_n == r->n_macro && !r->n_anchors)
                memcpy(r->pin_macro, r->mu_macro, r->n_macro * sizeof *r->pin_macro);
            r->prompt_anchored = true, r->poison_run = 0;
        }
        size_t ed_base = r->eps_den ? r->eps_den : res_min_eps_den(), ed_eff = at_wall ? ed_base : (ed_base << 1);
        /* Closed-mode persistence: hold pin_macro & mu_prompt across neutral text and >128-unit bridges;
         * release only after sustained consecutive strongly-contradicting content units at a Hold wall. */
        bool has_pin = ((from_say && r->prompt_anchored) || (!from_say && r->n_anchors != 0)) && r->n_macro > 1 && r->pin_macro && r->pin_macro_n == r->n_macro && m->wave;
        bool locked = has_pin && r->w_macro_prior &&
                      r->pin_macro[res_argmax(r->pin_macro, r->n_macro)] > r->w_macro_prior[res_argmax(r->w_macro_prior, r->n_macro)];
        bool m_neutral = (r->n_macro > 1) && macro_is_neutral(r, unit);
        bool poison = false;
        if (from_say && locked && !is_sep_u && !m_neutral && r->macro_lik && r->macro_u_row && unit < r->n_units && r->macro_u_row[unit] != NONE) {
            const unsigned short *row = r->macro_lik + r->macro_u_row[unit] * r->n_macro;
            ResWide msup = 0;
            for (size_t mm = 0; mm < r->n_macro; mm++) msup += (ResWide)r->pin_macro[mm] * (ResWide)row[mm];
            if ((size_t)((msup << res_doob_sh()) / (ResWide)m->wave) < ((size_t)1 << (HOLD_FRACTION - (CHAR_BIT >> 1)))) poison = true;
        }
        if (poison) r->poison_run++;
        else if (!is_sep_u && !m_neutral) r->poison_run = 0;
        if (!poison && !is_sep_u && !recent_dup && !(m_neutral && (locked || r->n_anchors))) {
            size_t *lik = nought(r->n_sheets, sizeof *lik);
            for (size_t b = 0; b < r->n_sheets; b++) lik[b] = sat_sheet(hold_ratio_q16(t, b, unit));
            vec_carry_step((locked || r->n_anchors) && r->mu_prompt ? r->mu_prompt : r->w_prior, r->n_sheets, ed_eff, r->mu_unit, lik, m->wave, r->mu_unit);
            free(lik);
            if (!from_say && r->mu_prompt)
                memcpy(r->mu_prompt, r->mu_unit, r->n_sheets * sizeof *r->mu_prompt);
        }
        if (!poison && !m_neutral && r->n_macro > 1 && r->mu_macro && r->macro_lik_tmp && prev_u != unit) {
            macro_unit_liks(r, unit, r->macro_lik_tmp);
            size_t ed_m = ed_eff > res_max_eps_den() ? ed_eff : res_max_eps_den();
            vec_carry_step(locked ? r->pin_macro : r->w_macro_prior, r->n_macro, ed_m, r->mu_macro, r->macro_lik_tmp, m->wave, r->mu_macro);
            if (!from_say && r->pin_macro && r->pin_macro_n == r->n_macro && (!r->n_anchors || is_anchor)) {
                if (!r->n_anchors) memcpy(r->pin_macro, r->mu_macro, r->n_macro * sizeof *r->pin_macro);
                else vec_carry_step(r->w_macro_prior, r->n_macro, ed_m, r->pin_macro, r->macro_lik_tmp, m->wave, r->pin_macro);
                if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, r->pin_macro, r->n_macro * sizeof *r->mu_macro_prompt);
            }
        }
        if (poison && at_wall && r->poison_run >= CHAR_BIT && r->n_macro > 1 && r->pin_macro && r->pin_macro_n == r->n_macro && r->macro_lik_tmp) {
            macro_unit_liks(r, unit, r->macro_lik_tmp);
            size_t ed_m = ed_eff > res_max_eps_den() ? ed_eff : res_max_eps_den();
            vec_carry_step(r->w_macro_prior, r->n_macro, ed_m, r->pin_macro, r->macro_lik_tmp, m->wave, r->pin_macro);
        }
        fiber_couple(r, m->wave), r->emp_obs++;
        size_t cur_sh = res_argmax(r->mu_live, r->n_sheets);
        if (cur_sh != r->last_sheet) r->sheet_switches++, r->emp_sw++, r->last_sheet = cur_sh;
    }

    /* 2. Advance quotient clock only when not merged with h->coset_m (coset_step_unit owns it). */
    if (!r->use_coset_m && r->quot_ready) {
        size_t qsym = 0;
        if (unit != r->idle_unit) {
            size_t cid = coset_of(&h->cosets, unit);
            if (cid == NONE) cid = (h->coset_last != NONE && h->coset_last < r->n_cosets) ? h->coset_last : 0;
            qsym = 1 + cid;
        }
        if (qsym < r->quot_m.port_of_len && r->quot_m.port_of[qsym] != NONE)
            simplex_follow(&r->quot_m, qsym);
    }

    /* 3. Maintain ephemeral episode unit buffer for Fibered Live (skips idle separator; lazy eval!). */
    if (unit != r->idle_unit) {
        size_t cap = res_max_ep_len();
        if (r->ep_len >= cap) {
            memmove(r->ep_units, r->ep_units + 1, (cap - 1) * sizeof *r->ep_units);
            r->ep_len = cap - 1;
        }
        r->ep_units = room_for(r->ep_units, &r->ep_cap, r->ep_len + 1, sizeof *r->ep_units);
        r->ep_units[r->ep_len++] = unit;
        r->target_dirty = true;
    }
    r->chord_last_ep_len = r->ep_len;
    r->chord_last_unit = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE;
}

/* ---- Chart 2b: Age-0 + Prefix-Conditioned 3-Channel Upper Doob-Telescope Collector ---- */
typedef struct {
    const Holarchy *h;
    size_t level;
    size_t cur_node[CHAR_BIT]; /* live trie prefix cursor at each level 1..h->n-1 (0 = fresh unit) */
    size_t lv2_scale; /* residual wave factor (0..W) scaling lv[2+] contributions */
    size_t wave;
    size_t last_u;
    size_t *ord_u, *ord_c, *ord_k;
    size_t ord_n, ord_cap;
    size_t *str_u, *str_c, *str_k;
    size_t str_n, str_cap;
    ResChord new_chords[CHAR_BIT];
    size_t n_new_chords;
    ResWide ord_tot, str_tot;
} UpCollect;

static void up_topk_add(size_t *us, size_t *cs, size_t *ks, size_t *pn, size_t cap, size_t u0, size_t cells, size_t key) {
    size_t n = *pn;
    for (size_t i = 0; i < n; i++) {
        if (us[i] == u0) { cs[i] += cells, ks[i] += key; return; }
    }
    if (n < cap) {
        us[n] = u0, cs[n] = cells, ks[n] = key, *pn = n + 1;
    } else {
        size_t min_i = 0;
        for (size_t i = 1; i < n; i++) if (ks[i] < ks[min_i]) min_i = i;
        if (key > ks[min_i]) us[min_i] = u0, cs[min_i] = cells, ks[min_i] = key;
    }
}

/* Recursive multi-level L3 -> L2 -> L1 -> L0 alignment keeping every live cursor respected
 * and capturing up to CHAR_BIT non-idle continuation units as an ActiveChord trajectory. */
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
    size_t want = (cur_node && sym_lv < CHAR_BIT) ? cur_node[sym_lv] : 0;
    size_t leaf = Lk->unit_node[u_sym], len = 0;
    for (size_t z = leaf; z; z = Lk->runs.node[z].parent) {
        len++;
        if (Lk->runs.node[z].parent == want) break;
        if (want && !Lk->runs.node[z].parent) return false;
    }
    if (!len) return false;
    size_t take = len < SPAN_PLACES ? len : SPAN_PLACES;
    size_t syms[SPAN_PLACES], k = 0;
    for (size_t z = leaf; k < len; z = Lk->runs.node[z].parent, k++) {
        size_t pos = len - 1 - k;
        if (pos < take) syms[pos] = Lk->runs.node[z].sym;
    }
    for (size_t i = 0; i < take && (*raw_first == NONE || *seq_len < seq_cap); i++) {
        bool ok = up_align_walk(h, sym_lv - 1, syms[i], i ? NULL : cur_node, seq, seq_len, seq_cap, raw_first);
        if (!i && !ok) return false;
    }
    return *raw_first != NONE;
}

static void up_chord_add(UpCollect *uc, const size_t *seq, size_t len, size_t weight) {
    if (len <= 1 || !weight) return;
    for (size_t i = 0; i < uc->n_new_chords; i++) {
        if (uc->new_chords[i].len == len && !memcmp(uc->new_chords[i].seq, seq, len * sizeof *seq)) {
            size_t nw = uc->new_chords[i].weight + weight;
            uc->new_chords[i].weight = nw > (uc->wave >> 1) ? (uc->wave >> 1) : nw;
            return;
        }
    }
    size_t w_cap = weight > (uc->wave >> 1) ? (uc->wave >> 1) : weight;
    ResChord ch = {.len = len, .pos = 0, .weight = w_cap ? w_cap : 1, .level = uc->level};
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
    if (uc->level >= 1 + 1) {
        size_t raw_first = NONE;
        if (!up_align_walk(uc->h, uc->level - 1, unit, uc->cur_node, seq, &seq_len, CHAR_BIT, &raw_first)) return;
        u0 = raw_first;
        if (uc->lv2_scale < uc->wave) {
            cells = (size_t)(((ResWide)cells * (ResWide)uc->lv2_scale) / (ResWide)uc->wave);
            if (!cells) return;
        }
    }
    const Level *L0 = &uc->h->lv[0];
    if (u0 >= L0->n_units || !L0->unit_node[u0]) return;
    /* Rank top-K admission by macro-basin lift so in-basin L1 candidates survive truncation,
     * while storing raw cells so the Harmonic Doob Trie applies beta=1 macro lift exactly once! */
    size_t bf_m = macro_sheet_factor(&uc->h->res, u0, uc->wave);
    size_t key = (size_t)(((ResWide)cells * (ResWide)bf_m) >> HOLD_FRACTION);
    if (!key) key = 1;
    if (v == NONE) {
        /* Prompt-stretch recurrence (echo-guarded: skip immediately preceding unit & separators). */
        if (u0 == uc->last_u || u0 == uc->h->res.idle_unit || unit_is_sep(uc->h, u0)) return;
        uc->str_tot += cells;
        up_topk_add(uc->str_u, uc->str_c, uc->str_k, &uc->str_n, uc->str_cap, u0, cells, key);
    } else {
        uc->ord_tot += cells;
        up_topk_add(uc->ord_u, uc->ord_c, uc->ord_k, &uc->ord_n, uc->ord_cap, u0, cells, key);
        if (uc->level >= (1 + 1) && seq_len > 1) up_chord_add(uc, seq, seq_len, cells);
    }
}

static bool build_up_channel(const Holarchy *h, const Simplex *s,
                             const size_t *units, const size_t *cells, size_t n,
                             const size_t *csp, size_t clen, size_t sep_mask_sum,
                             const size_t *drive, size_t *out_p) {
    if (!n) return false;
    size_t np = s->n_ports, W = s->wave, sp_cap = res_max_spell();
    ResWide *acc = nought(np, sizeof *acc);
    ResWide tot = 0;
    size_t *tsp = nought(sp_cap, sizeof *tsp);
    for (size_t k = 0; k < n; k++) {
        size_t u0 = units[k], c = cells[k];
        if (!c) continue;
        size_t tlen = holarchy_spell(h, 0, u0, tsp, sp_cap);
        if (tlen < clen) continue;
        bool ok = true;
        for (size_t j = 0; j < clen; j++) if (tsp[j] != csp[j]) { ok = false; break; }
        if (!ok) continue;
        if (tlen > clen) {
            size_t nxt = tsp[clen];
            if (nxt < s->port_of_len && s->port_of[nxt] != NONE) {
                size_t lp = s->port_of[nxt];
                if (drive[lp]) acc[lp] += c, tot += c;
            }
        } else if (clen && sep_mask_sum) {
            for (size_t p = 0; p < np; p++) {
                size_t sym = s->port_sym[p];
                if (drive[p] && sym < h->n_cut0 && h->cut0[sym] == CUT_SEP) {
                    ResWide add = ((ResWide)c * (ResWide)drive[p]) / (ResWide)sep_mask_sum;
                    if (add) acc[p] += add, tot += add;
                }
            }
        }
    }
    free(tsp);
    bool ok = false;
    if (tot) {
        res_apportion_live(acc, drive, np, W, out_p);
        ok = true;
    }
    free(acc);
    return ok;
}

/* ---- Pending-Separator Virtual Quotient Lift (ZERO double-space injection!) ---- */
typedef struct {
    const Holarchy *h;
    const Simplex *m0;
    size_t idle_p;
    bool skip_idle;
    bool block_idle;
    ResWide *q_acc;
    ResWide total;
} QuotVisit;

static void quot_visit_cb(void *ctx, size_t v, size_t qsym, size_t cells) {
    QuotVisit *qv = ctx;
    (void)v;
    if (!cells) return;
    if (!qv->skip_idle && qsym == 0) { if (!qv->block_idle && qv->idle_p != NONE) qv->q_acc[qv->idle_p] += cells, qv->total += cells; return; }
    size_t cid = qv->skip_idle ? qsym : (qsym - 1);
    if (cid >= qv->h->cosets.n_cosets) return;
    const Level *L = &qv->h->lv[0];
    size_t e0 = qv->h->cosets.emit_off[cid], e1 = qv->h->cosets.emit_off[cid + 1];
    ResWide tot = 0;
    for (size_t e = e0; e < e1; e++) tot += qv->h->cosets.emit_cnt[e];
    if (!tot) return;
    for (size_t e = e0; e < e1; e++) {
        size_t u = qv->h->cosets.emit_unit[e];
        if (u >= L->n_units || !L->unit_node[u]) continue;
        size_t sym = unit_first_sym(qv->h, u);
        if (sym == NONE || sym >= qv->m0->port_of_len || qv->m0->port_of[sym] == NONE) continue;
        size_t lp = qv->m0->port_of[sym];
        if (qv->block_idle && lp == qv->idle_p) continue;
        ResWide ec = (ResWide)qv->h->cosets.emit_cnt[e];
        if (qv->h->res.n_macro > 1 && qv->h->res.mu_macro && qv->h->res.macro_lik)
            ec = (ec * (ResWide)macro_sheet_factor(&qv->h->res, u, qv->m0->wave)) >> HOLD_FRACTION;
        ResWide add = ((ResWide)cells * (ec ? ec : 1)) / tot;
        if (add) qv->q_acc[lp] += add, qv->total += add;
    }
}

static size_t res_quot_max_depth(const Simplex *qm) {
    size_t max_d = 0;
    for (size_t i = 0; i < qm->act_len; i++) {
        size_t d = field_of(&qm->vx, qm->act_list[i], V_DEPTH);
        if (d > max_d) max_d = d;
    }
    return max_d;
}
static bool flock_opposes(const size_t *cand, const size_t *cons, const size_t *base, size_t np) {
    ResWide pos = 0, neg = 0;
    for (size_t p = 0; p < np; p++) {
        size_t cu = cand[p] > base[p] ? cand[p] - base[p] : 0, cd = base[p] > cand[p] ? base[p] - cand[p] : 0;
        size_t ru = cons[p] > base[p] ? cons[p] - base[p] : 0, rd = base[p] > cons[p] ? base[p] - cons[p] : 0;
        pos += (ResWide)cu * ru + (ResWide)cd * rd;
        neg += (ResWide)cu * rd + (ResWide)cd * ru;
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
    if (!k_cand) return false;
    if (!force && *k_sum && k_cand <= *k_sum && flock_opposes(cand, cons, base, np)) return false;
    if (!force && !flock_marginal(cand, env, base, np)) return false;
    for (size_t p = 0; p < np; p++) acc[p] += (ResWide)k_cand * (ResWide)cand[p];
    *k_sum += k_cand;
    *h_sum += (ResWide)k_cand * (ResWide)res_ent_q16(cand, np, W);
    res_apportion_live(acc, base, np, W, cons);
    return true;
}
static void trace_stage(const Simplex *s, size_t stage, const size_t *d) {
    if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, stage, d);
}

static bool mix_quot_after(const Holarchy *h, const Simplex *qm, bool skip_idle, size_t pend_qsym,
                           bool block_idle, size_t np, ResWide *q_out) {
    if (!qm || qm->n_ports <= 1 || h->cosets.n_cosets <= 1) return false;
    const Simplex *m0 = &h->lv[0].m;
    size_t idle_p = NONE;
    if (h->res.idle_unit != NONE) {
        size_t isym = unit_first_sym(h, h->res.idle_unit);
        if (isym != NONE && isym < m0->port_of_len) idle_p = m0->port_of[isym];
    }
    memset(q_out, 0, np * sizeof *q_out);
    QuotVisit qv = {h, m0, idle_p, skip_idle, block_idle, q_out, 0};
    (void)simplex_visit_after(qm, pend_qsym, true, false, quot_visit_cb, &qv);
    return qv.total != 0;
}

/* ---- Closing-boundary prospective quotient lift (mid-unit !at_start, stretches=false) ---- */
typedef struct {
    const Holarchy *h;
    const Simplex *m0;
    const bool *is_sep;
    size_t idle_p;
    bool skip_idle;
    ResWide *q_acc;
    ResWide total;
} CloseQuotVisit;

static void close_quot_cb(void *ctx, size_t v, size_t qsym, size_t cells) {
    CloseQuotVisit *qv = ctx;
    (void)v;
    if (!cells) return;
    qv->total += cells;
    if (!qv->skip_idle && qsym == 0) { if (qv->idle_p != NONE && qv->is_sep[qv->idle_p]) qv->q_acc[qv->idle_p] += cells; return; }
    size_t cid = qv->skip_idle ? qsym : (qsym - 1);
    if (cid >= qv->h->cosets.n_cosets) return;
    const Level *L = &qv->h->lv[0];
    size_t e0 = qv->h->cosets.emit_off[cid], e1 = qv->h->cosets.emit_off[cid + 1];
    ResWide tot = 0;
    for (size_t e = e0; e < e1; e++) tot += qv->h->cosets.emit_cnt[e];
    if (!tot) return;
    for (size_t e = e0; e < e1; e++) {
        size_t u = qv->h->cosets.emit_unit[e];
        if (u >= L->n_units || !L->unit_node[u] || L->runs.node[L->unit_node[u]].parent) continue;
        size_t sym = L->runs.node[L->unit_node[u]].sym;
        if (sym >= qv->m0->port_of_len || qv->m0->port_of[sym] == NONE || !qv->is_sep[qv->m0->port_of[sym]]) continue;
        ResWide ec = (ResWide)qv->h->cosets.emit_cnt[e];
        if (qv->h->res.n_macro > 1 && qv->h->res.mu_macro && qv->h->res.macro_lik)
            ec = (ec * (ResWide)macro_sheet_factor(&qv->h->res, u, qv->m0->wave)) >> HOLD_FRACTION;
        ResWide add = ((ResWide)cells * (ec ? ec : 1)) / tot;
        if (add) qv->q_acc[qv->m0->port_of[sym]] += add;
    }
}

static bool apply_closing_quot_chart(const Holarchy *h, const Simplex *qm, bool skip_idle,
                                     size_t cur_cid, const size_t *p_glob_first,
                                     size_t np, size_t wave, ResWide *gc) {
    if (!qm || qm->n_ports <= 1 || cur_cid >= h->cosets.n_cosets || !h->n_cut0) return false;
    const Simplex *m0 = &h->lv[0].m;
    bool *is_sep = nought(np, sizeof *is_sep);
    size_t n_sep = 0, idle_p = NONE;
    if (h->res.idle_unit != NONE) {
        size_t isym = unit_first_sym(h, h->res.idle_unit);
        if (isym != NONE && isym < m0->port_of_len) idle_p = m0->port_of[isym];
    }
    for (size_t p = 0; p < np; p++) {
        size_t sym = m0->port_sym[p];
        if (sym < h->n_cut0 && h->cut0[sym] == CUT_SEP) is_sep[p] = true, n_sep++;
    }
    if (n_sep <= 1) { free(is_sep); return false; }

    ResWide *q_acc = nought(np, sizeof *q_acc);
    CloseQuotVisit qv = {h, m0, is_sep, idle_p, skip_idle, q_acc, 0};
    size_t qsym = skip_idle ? cur_cid : (1 + cur_cid);
    (void)simplex_visit_after(qm, qsym, true, false, close_quot_cb, &qv);

    if (skip_idle && idle_p != NONE) is_sep[idle_p] = false;

    ResWide sep_q = 0, sep_p = 0;
    size_t active_sep = 0;
    for (size_t p = 0; p < np; p++) {
        if (!is_sep[p]) continue;
        active_sep++;
        sep_q += q_acc[p];
        sep_p += p_glob_first[p];
    }
    bool applied = false;
    if (active_sep > 1 && qv.total && sep_q && sep_p) {
        const FiberedResonance *r = &h->res;
        ResWide *pw = nought(np, sizeof *pw);
        ResWide *qw = nought(np, sizeof *qw);
        size_t *p_sep = nought(np, sizeof *p_sep);
        size_t *q_sep = nought(np, sizeof *q_sep);
        size_t *q_hat = nought(np, sizeof *q_hat);
        for (size_t p = 0; p < np; p++) {
            if (!is_sep[p]) continue;
            pw[p] = p_glob_first[p] ? p_glob_first[p] : 1;
            qw[p] = q_acc[p];
        }
        res_apportion(pw, np, wave, p_sep);
        res_apportion(qw, np, wave, q_sep);
        size_t h_max = wave >> 1;
        size_t h_u = (qv.total >> 1) < (ResWide)h_max ? (size_t)(qv.total >> 1) : h_max;
        for (size_t p = 0; p < np; p++) {
            if (!is_sep[p]) { qw[p] = 0; continue; }
            qw[p] = (ResWide)(wave - h_u) * (p_sep[p] ? p_sep[p] : 1) + (ResWide)h_u * q_sep[p];
        }
        res_apportion(qw, np, wave, q_hat);

        /* Couple with active macroscopic basin's closing-separator distribution (e.g. Python '(' / '\n'
         * vs C/Java ';') bounded symmetrically by sat_byte and conserved strictly within CUT_SEP! */
        size_t *m_sep = NULL;
        if (r->n_macro > 1 && r->mu_macro && r->p_macro_first) {
            ResWide *mw = nought(np, sizeof *mw);
            size_t M = r->n_macro, edm = res_max_eps_den(), kc = 0, kp = 0;
            res_macro_peaks(r, &kc, &kp);
            for (size_t p = 0; p < np; p++)
                if (is_sep[p]) mw[p] = (ResWide)wave * (ResWide)(p_glob_first[p] ? p_glob_first[p] : 1);
            for (size_t m = 0; m < M; m++) {
                size_t mm = res_macro_eff_at(r, m, kc, kp);
                if (!mm) continue;
                ResWide coef = (ResWide)(edm - 1) * (ResWide)mm;
                const size_t *row = r->p_macro_first + m * np;
                for (size_t p = 0; p < np; p++) if (is_sep[p]) mw[p] += coef * (ResWide)row[p];
            }
            m_sep = nought(np, sizeof *m_sep);
            res_apportion(mw, np, wave, m_sep), free(mw);
        }

        ResWide *gc_sep = nought(np, sizeof *gc_sep);
        ResWide sep_before = 0, sep_after = 0;
        size_t one_q = (size_t)1 << HOLD_FRACTION;
        for (size_t p = 0; p < np; p++) {
            if (!is_sep[p] || !gc[p]) continue;
            sep_before += gc[p];
            size_t pv = p_sep[p] ? p_sep[p] : 1;
            size_t qh = q_hat[p] ? q_hat[p] : 1;
            size_t lq = sat_byte(qh, pv);
            size_t lm = one_q;
            if (m_sep) {
                size_t mv = (m_sep[p] + pv) >> 1;
                lm = sat_byte(mv ? mv : 1, pv);
            }
            ResWide lcomb = ((ResWide)lq * (ResWide)lm) >> HOLD_FRACTION;
            size_t lc = sat_sheet(lcomb ? (size_t)lcomb : 1);
            ResWide g2 = (gc[p] * (ResWide)lc) >> HOLD_FRACTION;
            if (!g2) g2 = 1;
            gc_sep[p] = g2;
            sep_after += g2;
        }
        if (sep_before && sep_after) {
            for (size_t p = 0; p < np; p++) {
                if (!is_sep[p] || !gc[p]) continue;
                ResWide g = (gc_sep[p] * sep_before) / sep_after;
                gc[p] = g ? g : 1;
            }
            applied = true;
        }
        free(gc_sep), free(m_sep);
        free(pw), free(qw), free(p_sep), free(q_sep), free(q_hat);
    }
    free(is_sep), free(q_acc);
    return applied;
}

static void res_scale_pool(const Holarchy *h, size_t *us, size_t *cs, size_t n,
                           const size_t *act_b, const size_t *act_w, size_t n_act, ResWide act_sum, size_t W) {
    const FiberedResonance *r = &h->res;
    size_t one_q = (size_t)1 << HOLD_FRACTION;
    bool has_m = r->n_macro > 1 && r->mu_macro && r->macro_lik;
    for (size_t k = 0; k < n; k++) {
        size_t u0 = us[k];
        size_t bf_f = (n_act && act_sum) ? unit_sheet_factor(h, u0, act_b, act_w, n_act, act_sum) : one_q;
        size_t bf = has_m ? ((bf_f + one_q) >> 1) : bf_f;
        if (has_m && u0 != r->idle_unit)
            bf = sat_macro((size_t)(((ResWide)bf * (ResWide)macro_sheet_factor(r, u0, W)) >> HOLD_FRACTION));
        size_t sc = (size_t)(((ResWide)cs[k] * (ResWide)bf) >> HOLD_FRACTION);
        cs[k] = sc ? sc : 1;
    }
}

/* LogChartEnclosure.lean: gcWave_eq_logChart_softmax + logAdd_tail_certificate.
 * Evaluates gcLog2Score(p) = log2(cons[p]) + (log2(p0[p]) - log2(p_glob[p])) via outward
 * dyadic enclosures from src/number/chart.{h,c} (zero linear clamps, zero IEEE floats,
 * strictly positive support on mask[p] != 0). */
static void res_logchart_tilt(const size_t *cons, const size_t *p0, const size_t *p_glob,
                              const size_t *mask, size_t np, size_t wave, size_t *out) {
    const GrainShift g = grain_shift(HOLD_FRACTION);
    SignedDyadic *sc = nought(np, sizeof *sc);
    bool *has = nought(np, sizeof *has);
    bool *is_tail = nought(np, sizeof *is_tail);
    Count lead_num = {0}, lead_den = {0};
    size_t lead = NONE;
    for (size_t p = 0; p < np; p++) {
        if (!mask[p]) continue;
        Count cc = {0}, cp0 = {0}, cnum = {0}, cpg = {0};
        count_of(&cc, cons[p] ? cons[p] : 1);
        count_of(&cp0, p0[p] ? p0[p] : 1);
        count_of(&cpg, p_glob[p] ? p_glob[p] : 1);
        if (p0[p] != p_glob[p]) count_multiply(&cnum, &cc, &cp0);
        else count_copy(&cnum, &cc), count_of(&cpg, 1);
        chart_log2_ratio(&sc[p], &cnum, &cpg, g);
        has[p] = true;
        bool take = lead == NONE;
        if (!take) {
            EncOrder ord = signed_dyadic_order(&sc[p], &sc[lead]);
            if (ord == ENC_OVERLAP)
                ord = chart_ziv_log2_cmp(&cnum, &cpg, &lead_num, &lead_den,
                                         grain_shift(HOLD_FRACTION << 1), grain_shift(SPAN_PLACES), NULL);
            take = ord == ENC_ABOVE || (ord == ENC_OVERLAP && chart_pair_order(&sc[p].hi, &sc[lead].hi) == ABOVE);
        }
        if (take) {
            lead = p;
            count_copy(&lead_num, &cnum), count_copy(&lead_den, &cpg);
        }
        count_free(&cc), count_free(&cp0), count_free(&cnum), count_free(&cpg);
    }
    count_free(&lead_num), count_free(&lead_den);
    if (lead == NONE) {
        free(sc), free(has), free(is_tail);
        memcpy(out, cons, np * sizeof *out);
        return;
    }
    /* Pass 2: Certified Grand-Canonical log-partition log_z = log2(sum_p 2^(sc[p]))
     * via chart64_log2_add_tail (O(1) tail fast-path) and chart_log2_add (exact outward carry). */
    SignedDyadic log_z = {0};
    signed_dyadic_copy(&log_z, &sc[lead]);
    bool have_z64 = !log_z.lo.back.n && !log_z.hi.back.n && log_z.lo.fore.n <= 1 && log_z.hi.fore.n <= 1;
    bool z64_ahead = false;
    DyadicEnc64 z64 = {0};
    if (have_z64) {
        z64 = (DyadicEnc64){
            .lo = log_z.lo.fore.n ? (size_t)log_z.lo.fore.limb[0] : 0,
            .hi = log_z.hi.fore.n ? (size_t)log_z.hi.fore.limb[0] : 0,
            .g = log_z.g
        };
    }
    for (size_t p = 0; p < np; p++) {
        if (!has[p] || p == lead) continue;
        if (have_z64 && !sc[p].lo.back.n && !sc[p].hi.back.n && sc[p].lo.fore.n <= 1 && sc[p].hi.fore.n <= 1) {
            DyadicEnc64 sp64 = {
                .lo = sc[p].lo.fore.n ? (size_t)sc[p].lo.fore.limb[0] : 0,
                .hi = sc[p].hi.fore.n ? (size_t)sc[p].hi.fore.limb[0] : 0,
                .g = sc[p].g
            };
            DyadicEnc64 z_next = {0};
            if (chart64_log2_add_tail(z64, sp64, g, &z_next)) {
                z64 = z_next, z64_ahead = true, is_tail[p] = true;
                continue;
            }
        }
        if (z64_ahead) {
            count_of(&log_z.lo.fore, z64.lo), count_of(&log_z.hi.fore, z64.hi);
            z64_ahead = false;
        }
        SignedDyadic lz_next = {0};
        chart_log2_add(&lz_next, &log_z, &sc[p], g);
        signed_dyadic_free(&log_z);
        log_z = lz_next;
        have_z64 = !log_z.lo.back.n && !log_z.hi.back.n && log_z.lo.fore.n <= 1 && log_z.hi.fore.n <= 1;
        if (have_z64) {
            z64 = (DyadicEnc64){
                .lo = log_z.lo.fore.n ? (size_t)log_z.lo.fore.limb[0] : 0,
                .hi = log_z.hi.fore.n ? (size_t)log_z.hi.fore.limb[0] : 0,
                .g = log_z.g
            };
        }
    }
    if (z64_ahead) count_of(&log_z.lo.fore, z64.lo), count_of(&log_z.hi.fore, z64.hi);
    /* Pass 3: Normalized Boltzmann weights w[p] = 2^(-(log_z - sc[p])) at grain g. */
    ResWide *w = nought(np, sizeof *w);
    size_t thresh_full = g.v + 1;
    for (size_t p = 0; p < np; p++) {
        if (!has[p]) continue;
        if (is_tail[p]) { w[p] = (ResWide)1; continue; }
        SignedDyadic d = {0};
        signed_dyadic_sub(&d, &log_z, &sc[p], g);
        if (d.lo.back.n) { pair_free(&d.lo); count_of(&d.lo.fore, 0); count_of(&d.lo.back, 0); }
        if (d.hi.back.n) { pair_free(&d.hi); count_of(&d.hi.fore, 0); count_of(&d.hi.back, 0); }
        if (!d.lo.back.n && d.lo.fore.n && (d.lo.fore.n > 1 || (size_t)d.lo.fore.limb[0] >= (thresh_full << g.v))) {
            w[p] = (ResWide)1;
            signed_dyadic_free(&d);
            continue;
        }
        SignedDyadic wp = {0};
        chart_pow2_neg(&wp, &d, g);
        size_t wv = wp.hi.fore.n ? (wp.hi.fore.n > 1 ? ~(size_t)0 : (size_t)wp.hi.fore.limb[0]) : 1;
        w[p] = wv ? (ResWide)wv : (ResWide)1;
        signed_dyadic_free(&d), signed_dyadic_free(&wp);
    }
    res_apportion_live(w, mask, np, wave, out);
    for (size_t p = 0; p < np; p++) if (has[p]) signed_dyadic_free(&sc[p]);
    signed_dyadic_free(&log_z);
    free(sc), free(has), free(is_tail), free(w);
}

/* Unified Calibrated Doob-Telescope Pool + Grand Canonical Cross-Partial Resonance resolver. */
void resonance_apply(void *self, const Simplex *s, size_t *drive) {
    Holarchy *h = self;
    if (!h || !h->n || !h->res.enabled) return;
    if (h->turn_read && *h->turn_read) return; /* Rings owns raster turn interior */
    resonance_ensure(h);
    FiberedResonance *r = &h->res;
    if (!r->built || !s->n_ports || r->n_ports != s->n_ports) return;

    size_t np = s->n_ports, W = s->wave;
    size_t live = 0;
    for (size_t p = 0; p < np; p++) live += drive[p] != 0;
    if (live <= 1) return;

    const Level *L = &h->lv[0];
    size_t at = L->places[h->here].at;
    bool at_sep = at && !L->runs.node[at].parent &&
                  L->runs.node[at].sym < h->n_cut0 && h->cut0[L->runs.node[at].sym] == CUT_SEP;
    bool at_idle = at && r->idle_unit != NONE && L->runs.node[at].n == r->idle_unit;
    bool at_start = !at || at_sep || at_idle;

    size_t max_d = 0;
    for (size_t p = 0; p < np; p++) if (drive[p] > max_d) max_d = drive[p];

    /* Exact orthogonal Flock precision against L1_LENT (GenerativeFlock.lean). */
    size_t lent_held = 0;
    size_t lim = s->n_lent < SIMPLEX_TOLD ? s->n_lent : SIMPLEX_TOLD;
    for (size_t j = 0; j < lim; j++) {
        const Lent *lt = &s->lent[j];
        if (!lt->claims && !lt->escape && lt->held) lent_held += lt->held;
    }
    if (lent_held > W) lent_held = W;

    /* ---- Stage A.1: Age-0 + Prefix-Conditioned 3-Channel Doob-Telescope Forecast ----
     * Refresh separate ordered (v!=NONE) and prompt-stretch (v==NONE, echo-guarded) candidate
     * pools at word start (virtual pending sep) and once at clen=1 (post-sep lv[1]), then hold
     * across the entire word with exact per-word 3-channel Bayesian evidence (w_low, w_ord, w_str)! */
    if (h->n > 1 && (at_start || !r->up_cached)) {
        size_t cap = res_up_cand_cap();
        if (r->up_ord_cap < cap) {
            r->up_ord_unit = resized(r->up_ord_unit, cap, sizeof *r->up_ord_unit);
            r->up_ord_cells = resized(r->up_ord_cells, cap, sizeof *r->up_ord_cells);
            r->up_ord_cap = cap;
        }
        if (r->up_str_cap < cap) {
            r->up_str_unit = resized(r->up_str_unit, cap, sizeof *r->up_str_unit);
            r->up_str_cells = resized(r->up_str_cells, cap, sizeof *r->up_str_cells);
            r->up_str_cap = cap;
        }
        size_t pending_u = (at_start && at_sep && L->runs.node[at].n != NONE) ? L->runs.node[at].n : NONE;
        size_t last_u = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE;
        size_t prev_u = r->ep_len > 1 ? r->ep_units[r->ep_len - (1 + 1)] : NONE;
        if (pending_u != NONE && pending_u != r->idle_unit) {
            prev_u = last_u;
            last_u = pending_u;
        }
        size_t *ord_k = nought(cap, sizeof *ord_k);
        size_t *str_k = nought(cap, sizeof *str_k);
        UpCollect uc = {.h = h, .level = 1, .lv2_scale = W, .wave = W, .last_u = last_u,
                        .ord_u = r->up_ord_unit, .ord_c = r->up_ord_cells, .ord_k = ord_k, .ord_cap = cap,
                        .str_u = r->up_str_unit, .str_c = r->up_str_cells, .str_k = str_k, .str_cap = cap};
        res_chord_sync(r);
        /* Replay surviving multi-word ActiveChord trajectories (pos > 0) before fresh upper queries. */
        for (size_t i = 0; i < r->n_chords; i++) {
            const ResChord *ch = &r->chords[i];
            if (!ch->pos || ch->pos >= ch->len || !ch->weight) continue;
            size_t cu = ch->seq[ch->pos];
            if (cu == r->idle_unit || cu == last_u || cu >= L->n_units || !L->unit_node[cu]) continue;
            if (ep_closes_cycle(r->ep_units, r->ep_len, cu)) continue;
            uc.ord_tot += ch->weight;
            up_topk_add(uc.ord_u, uc.ord_c, uc.ord_k, &uc.ord_n, uc.ord_cap, cu, ch->weight, ch->weight);
            if (!h->rollout_probe) r->chord_hits++;
        }
        const Simplex *up1 = &h->lv[1].m;
        if (up1->n_ports > 1 && !up1->laid.card)
            (void)simplex_visit_after(up1, pending_u, false, true, up_collect_cb, &uc);

        /* Aligned multi-level L2..Lk cursor projection (preserves EVERY live trie cursor at1, at2, ...). */
        size_t live_cur[CHAR_BIT] = {0};
        for (size_t k = 1; k < h->n && k < CHAR_BIT; k++) live_cur[k] = h->lv[k].places[h->here].at;
        size_t at1 = live_cur[1];
        size_t cur1 = (pending_u != NONE) ? runs_find(&h->lv[1].runs, at1, pending_u) : at1;
        size_t p_node = (pending_u != NONE) ? runs_find(&h->lv[1].runs, 0, pending_u) : NONE;
        if (h->n > (1 + 1)) {
            const Level *L1 = &h->lv[1];
            const Simplex *up2 = &h->lv[1 + 1].m;
            size_t resid = uc.ord_tot < (ResWide)W ? W - (size_t)uc.ord_tot : 0;
            size_t floor2 = up2->act_len > 1 ? (W >> (1 + 1)) : 0;
            size_t sc2 = resid > floor2 ? resid : floor2;
            if (sc2 && up2->n_ports > 1 && !up2->laid.card) {
                uc.level = 1 + 1, uc.lv2_scale = sc2;
                memcpy(uc.cur_node, live_cur, sizeof live_cur);
                if (cur1 != NONE) {
                    uc.cur_node[1] = cur1;
                    (void)simplex_visit_after(up2, NONE, false, false, up_collect_cb, &uc);
                    if (cur1 && L1->runs.node[cur1].n != NONE) {
                        uc.cur_node[1] = 0;
                        (void)simplex_visit_after(up2, L1->runs.node[cur1].n, false, false, up_collect_cb, &uc);
                    }
                } else if (at1 && L1->runs.node[at1].n != NONE) {
                    uc.cur_node[1] = (p_node != NONE) ? p_node : 0;
                    (void)simplex_visit_after(up2, L1->runs.node[at1].n, false, false, up_collect_cb, &uc);
                }
            }
        }
        /* Higher-level (Level 3+) aligned compounding attenuated by cumulative L0..Lk impedance power transmission. */
        for (size_t lv = 1 + 1; ++lv < h->n && lv < CHAR_BIT; ) {
            const Simplex *upl = &h->lv[lv].m;
            if (upl->n_ports <= 1 || upl->laid.card) continue;
            size_t resid = uc.ord_tot < (ResWide)W ? W - (size_t)uc.ord_tot : 0;
            size_t floorl = upl->act_len > 1 ? (W / CHAR_BIT) : 0;
            size_t scl = resid > floorl ? resid : floorl;
            size_t tp_q = res_cum_tpow_q16(h, lv);
            scl = (size_t)(((ResWide)scl * (ResWide)tp_q) >> HOLD_FRACTION);
            if (!scl) continue;
            uc.level = lv, uc.lv2_scale = scl;
            memcpy(uc.cur_node, live_cur, sizeof live_cur);
            uc.cur_node[1] = (cur1 != NONE) ? cur1 : ((p_node != NONE) ? p_node : 0);
            size_t at_prev = live_cur[lv - 1];
            (void)simplex_visit_after(upl, NONE, false, false, up_collect_cb, &uc);
            if (at_prev && h->lv[lv - 1].runs.node[at_prev].n != NONE) {
                uc.cur_node[lv - 1] = 0;
                (void)simplex_visit_after(upl, h->lv[lv - 1].runs.node[at_prev].n, false, false, up_collect_cb, &uc);
            }
            if (lv - 1 == (1 + 1) && at1 && h->lv[1].runs.node[at1].n != NONE) {
                size_t at2_adv = runs_find(&h->lv[1 + 1].runs, at_prev, h->lv[1].runs.node[at1].n);
                if (at2_adv != NONE) {
                    uc.cur_node[1 + 1] = at2_adv;
                    uc.cur_node[1] = (p_node != NONE) ? p_node : 0;
                    (void)simplex_visit_after(upl, NONE, false, false, up_collect_cb, &uc);
                }
            }
        }
        /* Merge newly extracted aligned chords (pos == 0) while preserving active pos > 0 chords (idempotent!). */
        if (at_start && !h->rollout_probe) {
            size_t wk = 0;
            for (size_t i = 0; i < r->n_chords; i++)
                if (r->chords[i].pos > 0 && r->chords[i].pos < r->chords[i].len) r->chords[wk++] = r->chords[i];
            for (size_t i = 0; i < uc.n_new_chords && wk < CHAR_BIT; i++) {
                bool dup = false;
                for (size_t j = 0; j < wk; j++) {
                    size_t rem = r->chords[j].len - r->chords[j].pos;
                    if (rem == uc.new_chords[i].len &&
                        !memcmp(r->chords[j].seq + r->chords[j].pos, uc.new_chords[i].seq, rem * sizeof *uc.new_chords[i].seq))
                        { dup = true; break; }
                }
                if (!dup) r->chords[wk++] = uc.new_chords[i];
            }
            r->n_chords = wk;
            r->chord_last_ep_len = r->ep_len;
            r->chord_last_unit = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE;
        }

        /* Persistent salient-anchor transition recall (survives >128-unit ep_units rollover). */
        if (r->n_anchors && last_u != NONE) {
            for (size_t j = 0; j < r->n_anchors; j++) {
                if (r->anchors[j] != last_u || r->anchor_next[j] == NONE) continue;
                size_t nxt = r->anchor_next[j];
                if (nxt == last_u || nxt == r->idle_unit || nxt >= L->n_units || !L->unit_node[nxt]) continue;
                if (ep_closes_cycle(r->ep_units, r->ep_len, nxt)) continue;
                size_t wa = W >> (1 + 1);
                uc.str_tot += wa;
                up_topk_add(uc.str_u, uc.str_c, uc.str_k, &uc.str_n, uc.str_cap, nxt, wa, wa);
            }
        }

        /* Modality-agnostic episodic transition resonance from r->ep_units:
         * accumulates natural multiplicity (repeated document structures earn stronger weight)
         * while blocking immediate period-2..8 limit cycles so Born readout never loops. */
        if (r->ep_len >= (1 + 1) && last_u != NONE) {
            size_t rare_th = h->units / (SPAN_PLACES << 1);
            bool last_rare = !unit_is_sep(h, last_u) && !unit_is_rest(h, last_u) &&
                             res_unit_count(h, last_u) <= rare_th;
            size_t end_i = r->ep_len - 1;
            if (pending_u != NONE && pending_u != r->idle_unit) end_i = r->ep_len;
            for (size_t i = 0; i + 1 < end_i; i++) {
                if (r->ep_units[i] != last_u) continue;
                size_t nxt = r->ep_units[i + 1];
                if (nxt == last_u || nxt == r->idle_unit || nxt >= L->n_units || !L->unit_node[nxt]) continue;
                if (ep_closes_cycle(r->ep_units, r->ep_len, nxt)) continue;
                bool bi = (i > 0 && prev_u != NONE && r->ep_units[i - 1] == prev_u);
                if (bi) {
                    size_t w2 = W >> 1;
                    uc.ord_tot += w2;
                    up_topk_add(uc.ord_u, uc.ord_c, uc.ord_k, &uc.ord_n, uc.ord_cap, nxt, w2, w2);
                } else if (last_rare && !unit_is_sep(h, nxt) && !unit_is_rest(h, nxt)) {
                    size_t w1 = W >> (1 + 1);
                    uc.str_tot += w1;
                    up_topk_add(uc.str_u, uc.str_c, uc.str_k, &uc.str_n, uc.str_cap, nxt, w1, w1);
                }
            }
        }
        if (r->ep_len && h->hold.past.sides.joint && uc.ord_tot < (ResWide)W) {
            hold_phrase(&h->hold, &r->phrase, r->ep_units, r->ep_len, pending_u);
            if (r->phrase.n) {
                ResWide ptot = 0;
                for (size_t i = 0; i < r->phrase.n; i++) ptot += r->phrase.word[i].pairs;
                if (ptot) {
                    size_t avail = (W - (size_t)uc.ord_tot) >> (1 + 1);
                    for (size_t i = 0; i < r->phrase.n && avail; i++) {
                        if (!r->phrase.word[i].pairs) continue;
                        size_t u0 = r->phrase.word[i].unit;
                        if (u0 >= L->n_units || !L->unit_node[u0] || u0 == last_u || u0 == r->idle_unit) continue;
                        size_t c = (size_t)(((ResWide)avail * (ResWide)r->phrase.word[i].pairs) / ptot);
                        if (!c) continue;
                        uc.ord_tot += c;
                        up_topk_add(uc.ord_u, uc.ord_c, uc.ord_k, &uc.ord_n, uc.ord_cap, u0, c, c);
                    }
                }
            }
        }
        free(ord_k), free(str_k);

        if (r->n_sheets > 1 && (uc.ord_n || uc.str_n)) {
            size_t thresh = W >> (HOLD_FRACTION - (CHAR_BIT - (1 + 1))), max_act = res_max_ent_slots();
            size_t *act_b = nought(max_act, sizeof *act_b), *act_w = nought(max_act, sizeof *act_w), n_act = 0;
            ResWide act_sum = 0;
            for (size_t b = 0; b < r->n_sheets; b++) {
                size_t mb = r->mu_live[b];
                if (mb < thresh) continue;
                if (n_act < max_act) act_b[n_act] = b, act_w[n_act] = mb, n_act++;
                else {
                    size_t mi = 0;
                    for (size_t j = 1; j < n_act; j++) if (act_w[j] < act_w[mi]) mi = j;
                    if (mb > act_w[mi]) act_b[mi] = b, act_w[mi] = mb;
                }
            }
            for (size_t j = 0; j < n_act; j++) act_sum += act_w[j];
            if ((n_act && act_sum) || r->n_macro > 1) {
                res_scale_pool(h, uc.ord_u, uc.ord_c, uc.ord_n, act_b, act_w, n_act, act_sum, W);
                res_scale_pool(h, uc.str_u, uc.str_c, uc.str_n, act_b, act_w, n_act, act_sum, W);
            }
            free(act_b), free(act_w);
        }

        r->up_ord_n = uc.ord_n;
        r->up_str_n = uc.str_n;
        r->up_ord_tot = uc.ord_tot > (ResWide)W ? W : (size_t)uc.ord_tot;
        r->up_str_tot = uc.str_tot > (ResWide)W ? W : (size_t)uc.str_tot;
        r->up_cached = !at_start;
        if (at_start || (!r->up_w_low && !r->up_w_ord && !r->up_w_str)) {
            /* Fresh per-word prior (TransferPrice.lean): lower holds W base against half-weighted
             * ord/str (50/25/25 split when both full), bounding COMMIT_FORK miss to <= 1 bit while
             * letting byte-0 hits jump w_ord/w_str to >90% across letters 1..end! */
            ResWide rw[1 + 1 + 1];
            size_t pw[1 + 1 + 1];
            rw[0] = (ResWide)W + (ResWide)(max_d > (W >> 1) ? max_d : 0);
            rw[1] = r->up_ord_n ? (ResWide)(r->up_ord_tot >> 1) : 0;
            rw[1 + 1] = r->up_str_n ? (ResWide)(r->up_str_tot >> 1) : 0;
            res_apportion(rw, 1 + 1 + 1, W, pw);
            r->up_w_low = pw[0] ? pw[0] : 1;
            r->up_w_ord = pw[1];
            r->up_w_str = pw[1 + 1];
        }
    }

    size_t sp_cap = res_max_spell();
    size_t *csp = NULL;
    size_t clen = 0;
    if (!at_start && at && (r->up_ord_n || r->up_str_n || r->target_unit != NONE || r->target_dirty || r->doob_h)) {
        csp = nought(sp_cap, sizeof *csp);
        for (size_t z = at; z && clen < sp_cap; z = L->runs.node[z].parent) csp[clen++] = L->runs.node[z].sym;
        for (size_t i = 0; i < (clen >> 1); i++) {
            size_t tmp = csp[i];
            csp[i] = csp[clen - 1 - i], csp[clen - 1 - i] = tmp;
        }
    }

    /* ---- L18 Precision-Weighted Pythagorean Flock Consensus + L09 Submodular Marginal Gating ----
     * Evaluate each calibrated sub-chart independently against p_base (no sequential A->B->C fighting),
     * gate opposing low-precision charts (ChartSubmodularity), and fuse via Flock mean p* = sum pi_a q_a. */
    size_t *p_base = nought(np, sizeof *p_base), *cons = nought(np, sizeof *cons), *env = nought(np, sizeof *env);
    size_t *cand = nought(np, sizeof *cand);
    ResWide *cw_buf = nought(np, sizeof *cw_buf), *acc = nought(np, sizeof *acc);
    memcpy(p_base, drive, np * sizeof *p_base), memcpy(env, drive, np * sizeof *env);
    size_t k_sum = 0, one_q = (size_t)1 << HOLD_FRACTION;
    ResWide h_sum = 0;

    /* Chart A.1: Age-0 + Prefix-Conditioned 3-Channel Doob-Telescope Pool */
    r->last_up_active = r->last_has_ord = r->last_has_str = false;
    bool has_up = false;
    if (r->up_ord_n || r->up_str_n) {
        if (r->last_up_np < np) {
            r->last_low_p = resized(r->last_low_p, np, sizeof *r->last_low_p);
            r->last_ord_p = resized(r->last_ord_p, np, sizeof *r->last_ord_p);
            r->last_str_p = resized(r->last_str_p, np, sizeof *r->last_str_p);
            r->last_up_np = np;
        }
        size_t sep_mask_sum = 0;
        for (size_t p = 0; p < np; p++)
            if (p_base[p] && s->port_sym[p] < h->n_cut0 && h->cut0[s->port_sym[p]] == CUT_SEP) sep_mask_sum += p_base[p];
        bool ok_ord = r->up_w_ord && build_up_channel(h, s, r->up_ord_unit, r->up_ord_cells, r->up_ord_n, csp, clen, sep_mask_sum, p_base, r->last_ord_p);
        bool ok_str = r->up_w_str && build_up_channel(h, s, r->up_str_unit, r->up_str_cells, r->up_str_n, csp, clen, sep_mask_sum, p_base, r->last_str_p);
        if (ok_ord || ok_str) {
            memcpy(r->last_low_p, p_base, np * sizeof *p_base);
            enum : size_t { CH_LOW, CH_ORD, CH_STR, CH_COUNT };
            ResWide ew[CH_COUNT] = {(ResWide)(r->up_w_low ? r->up_w_low : 1) * (ResWide)(W + lent_held),
                                    ok_ord ? (ResWide)r->up_w_ord * (ResWide)W : 0, ok_str ? (ResWide)r->up_w_str * (ResWide)(W - lent_held) : 0};
            size_t mw[CH_COUNT]; res_apportion(ew, CH_COUNT, W, mw);
            for (size_t p = 0; p < np; p++) {
                ResWide v = (ResWide)mw[0] * (ResWide)p_base[p];
                if (ok_ord) v += (ResWide)mw[1] * (ResWide)r->last_ord_p[p];
                if (ok_str) v += (ResWide)mw[1 + 1] * (ResWide)r->last_str_p[p];
                cw_buf[p] = v;
            }
            res_apportion_live(cw_buf, p_base, np, W, cand);
            r->last_up_active = true, r->last_has_ord = ok_ord, r->last_has_str = ok_str, r->upper_hits++, has_up = true;
            (void)flock_fuse(cand, W, p_base, env, acc, &k_sum, &h_sum, cons, np, W, true);
        }
    }
    if (!has_up) (void)flock_fuse(p_base, W, p_base, env, acc, &k_sum, &h_sum, cons, np, W, true);
    trace_stage(s, SIMPLEX_STAGE_RES_A1, cons);

    /* Chart A.2: Unified Quotient Coset Transition (single-damped posterior in Flock consensus) */
    if (at_start && max_d < (W >> 1) && h->cosets.n_cosets > 1 && r->up_ord_tot < W) {
        const Simplex *qm = r->use_coset_m ? &h->coset_m : &r->quot_m;
        bool q_skip = r->use_coset_m;
        size_t qd = (r->quot_ready && qm->n_ports > 1) ? res_quot_max_depth(qm) : 0;
        size_t resid = W - r->up_ord_tot, pend_q = NONE;
        if (at_idle) pend_q = q_skip ? NONE : 0;
        else if (at_sep && L->runs.node[at].n != NONE) {
            size_t sc = coset_of(&h->cosets, L->runs.node[at].n);
            if (sc != NONE && sc < h->cosets.n_cosets) pend_q = q_skip ? sc : (1 + sc);
        }
        size_t wt = (qd >= (1 + 1) || q_skip) ? (resid / CHAR_BIT) : (resid / (CHAR_BIT << 1));
        if (wt && qd >= 1 && mix_quot_after(h, qm, q_skip, pend_q, at_idle, np, cw_buf)) {
            res_apportion_live(cw_buf, p_base, np, W, cand);
            (void)flock_fuse(cand, wt, p_base, env, acc, &k_sum, &h_sum, cons, np, W, false);
        }
    }
    trace_stage(s, SIMPLEX_STAGE_RES_A2, cons);

    /* Chart B.1: Two-Scale Lubricated Byte-0 Sheet + Closed-Mode Pinned Macro Basin Log-Chart Tilt */
    bool sharp = max_d >= W - (W >> (1 + 1));
    bool anc_active = r->prompt_anchored || r->n_anchors > 0;
    bool macro_anc = anc_active && r->n_macro > 1 && r->mu_macro && r->p_macro_first && r->pin_macro && r->pin_macro_n == r->n_macro &&
                     r->w_macro_prior && r->pin_macro[res_argmax(r->pin_macro, r->n_macro)] > r->w_macro_prior[res_argmax(r->w_macro_prior, r->n_macro)];
    if (at_start && (!sharp || macro_anc) && r->n_sheets > 1) {
        size_t B = r->n_sheets, k_sh = 0, k_ma = 0, k_pm = 0, kp_sh = 0, kl_sh = 0;
        ResWide *p0_w = nought(np, sizeof *p0_w);
        size_t *p0 = nought(np, sizeof *p0);
        for (size_t b = 0; b < B; b++) if (r->mu_live[b] > kl_sh) kl_sh = r->mu_live[b];
        if (anc_active && r->mu_prompt) for (size_t b = 0; b < B; b++) if (r->mu_prompt[b] > kp_sh) kp_sh = r->mu_prompt[b];
        /* mu_live / mu_macro are already lubricated in vec_carry_step and each sheet row is Dirichlet-shrunk
         * toward emp_f with positive support; avoid redundant p_glob_first double-lubrication. */
        for (size_t b = 0; b < B; b++) {
            size_t mb = (anc_active && r->mu_prompt) ? resonance_vocation_compromise(kl_sh, kp_sh, r->mu_live[b], r->mu_prompt[b]) : r->mu_live[b];
            if (!mb) continue;
            if (mb > k_sh) k_sh = mb;
            const size_t *row = r->p_sheet_first + b * np;
            for (size_t p = 0; p < np; p++) p0_w[p] += (ResWide)mb * (ResWide)row[p];
        }
        res_apportion(p0_w, np, W, p0);
        for (size_t p = 0; p < np; p++) if (!p0[p]) p0[p] = 1;
        if (r->n_macro > 1 && r->mu_macro && r->p_macro_first) {
            size_t M = r->n_macro, kc = 0;
            res_macro_peaks(r, &kc, &k_pm);
            memset(p0_w, 0, np * sizeof *p0_w);
            for (size_t m = 0; m < M; m++) {
                size_t mm = res_macro_eff_at(r, m, kc, k_pm);
                if (!mm) continue;
                if (mm > k_ma) k_ma = mm;
                const size_t *row = r->p_macro_first + m * np;
                for (size_t p = 0; p < np; p++) p0_w[p] += (ResWide)mm * (ResWide)row[p];
            }
            size_t *pm = nought(np, sizeof *pm);
            res_apportion(p0_w, np, W, pm);
            size_t k_sh_eff = (r->n_anchors && r->poison_run < CHAR_BIT && k_ma > (W >> (1 + 1))) ? (k_sh >> 1) : k_sh;
            for (size_t p = 0; p < np; p++) {
                if (!pm[p]) pm[p] = 1;
                p0[p] = resonance_vocation_compromise(k_sh_eff, k_ma, p0[p], pm[p]);
                if (!p0[p]) p0[p] = 1;
            }
            free(pm);
        }
        size_t k_bas = k_sh > k_ma ? k_sh : k_ma, pk = res_argmax(p_base, np);
        bool sharp_opp = false;
        if (sharp) {
            Count cp0 = {0}, cpg = {0}, c1 = {0};
            count_of(&cp0, p0[pk] ? p0[pk] : 1);
            count_of(&cpg, r->p_glob_first[pk] ? r->p_glob_first[pk] : 1);
            count_of(&c1, 1);
            sharp_opp = chart_ziv_log2_cmp(&cp0, &c1, &cpg, &c1,
                                           grain_shift(HOLD_FRACTION >> 1), grain_shift(HOLD_FRACTION), NULL) == ENC_BELOW;
            count_free(&cp0), count_free(&cpg), count_free(&c1);
        }
        if (!sharp || sharp_opp) {
            res_logchart_tilt(cons, p0, r->p_glob_first, p_base, np, W, cand);
            if (sharp_opp || flock_marginal(cand, env, p_base, np)) {
                memcpy(cons, cand, np * sizeof *cons);
                for (size_t p = 0; p < np; p++) acc[p] = (ResWide)k_bas * (ResWide)cons[p];
                k_sum = k_bas;
                h_sum = (ResWide)k_bas * (ResWide)res_ent_q16(cons, np, W);
            }
        }
        free(p0_w), free(p0);
    }
    trace_stage(s, SIMPLEX_STAGE_RES_B1, cons);

    /* Chart B.2: Mid-Word Harmonic Macro-Basin Doob h-Transform (exact Bayesian h-transform of cons) */
    if (!at_start && clen && r->n_macro > 1 && r->doob_h && r->doob_runs.n_nodes > 1) {
        size_t cur_v = 0;
        for (size_t i = 0; i < clen && cur_v != NONE; i++) cur_v = runs_find(&r->doob_runs, cur_v, csp[i]);
        if (cur_v != NONE) {
            size_t h_cur = doob_trie_eval(r, cur_v, W), kc = 0, kp = 0;
            if (!h_cur) h_cur = 1;
            res_macro_peaks(r, &kc, &kp);
            size_t k_doob = kc > kp ? kc : kp;
            for (size_t p = 0; p < np; p++) {
                if (!p_base[p]) { cw_buf[p] = 0; continue; }
                size_t sym = s->port_sym[p];
                bool is_sep_s = sym < h->n_cut0 && h->cut0[sym] == CUT_SEP;
                size_t ch = is_sep_s ? NONE : runs_find(&r->doob_runs, cur_v, sym);
                if (!is_sep_s && ch == NONE) { cw_buf[p] = cons[p]; continue; }
                size_t h_nxt = is_sep_s ? doob_end_eval(r, cur_v, W) : doob_trie_eval(r, ch, W);
                cw_buf[p] = ((ResWide)cons[p] * (ResWide)(h_nxt ? h_nxt : 1)) / (ResWide)h_cur;
                if (!cw_buf[p]) cw_buf[p] = 1;
            }
            res_apportion_live(cw_buf, p_base, np, W, cand);
            (void)flock_fuse(cand, k_doob ? k_doob : (W >> 1), p_base, env, acc, &k_sum, &h_sum, cons, np, W, false);
        }
    }
    trace_stage(s, SIMPLEX_STAGE_RES_B2, cons);

    /* Chart C: Mid-Unit Closing Boundary Quotient Tilt over cons (CUT_SEP only) */
    if (!has_up && !at_start && at && max_d < (W >> 1) && h->n_cut0 && h->cosets.n_cosets > 1) {
        size_t cur_cid = (L->runs.node[at].n != NONE) ? coset_of(&h->cosets, L->runs.node[at].n) : NONE;
        const Simplex *qm = r->use_coset_m ? &h->coset_m : &r->quot_m;
        if (cur_cid != NONE && cur_cid < h->cosets.n_cosets && r->quot_ready && qm->n_ports > 1) {
            for (size_t p = 0; p < np; p++) cw_buf[p] = cons[p];
            if (apply_closing_quot_chart(h, qm, r->use_coset_m, cur_cid, r->p_glob_first, np, W, cw_buf)) {
                res_apportion_live(cw_buf, p_base, np, W, cand);
                (void)flock_fuse(cand, W, p_base, env, acc, &k_sum, &h_sum, cons, np, W, false);
            }
        }
    }
    trace_stage(s, SIMPLEX_STAGE_RES_C, cons);

    /* Chart D: Orthogonal Pointed Levy-Area Contact Q_contact (lazy Fibered Live) */
    if (r->target_dirty) { update_live_target(h); r->target_dirty = false; }
    if (r->target_unit != NONE && r->target_unit < L->n_units && L->unit_node[r->target_unit]) {
        const size_t *p_glob = at_start ? r->p_glob_first : r->p_glob_sym;
        size_t *tsp = nought(sp_cap, sizeof *tsp);
        size_t tlen = holarchy_spell(h, 0, r->target_unit, tsp, sp_cap);
        bool match = tlen >= clen && (tlen > clen || (clen > 0 && r->close_unit != NONE));
        for (size_t i = 0; i < clen && match; i++) match = (csp[i] == tsp[i]);
        if (match) {
            size_t nxt = (tlen > clen) ? tsp[clen] : unit_first_sym(h, r->close_unit);
            if (nxt != NONE && nxt < s->port_of_len && s->port_of[nxt] != NONE && p_base[s->port_of[nxt]]) {
                size_t lp = s->port_of[nxt], lam_hi = W - (W / SPAN_PLACES);
                if (clen == 0 || clen == tlen || max_d < lam_hi || p_base[lp] == max_d) {
                    ResWide *cw = nought(np, sizeof *cw);
                    size_t *qc = nought(np, sizeof *qc);
                    size_t sh = (clen == tlen) ? (CHAR_BIT + 1 + 1) : (CHAR_BIT - (1 + 1));
                    size_t odds = ((size_t)1 << sh) - 1;
                    size_t cert = r->target_cert_q16 ? r->target_cert_q16 : one_q;
                    size_t eff_o = (size_t)(((ResWide)odds * (ResWide)cert) >> HOLD_FRACTION);
                    size_t h_c = W - W / (eff_o + 1);
                    for (size_t p = 0; p < np; p++) cw[p] = (ResWide)(W - h_c) * p_glob[p] + (p == lp ? (ResWide)h_c * W : 0);
                    res_apportion(cw, np, W, qc);
                    for (size_t p = 0; p < np; p++) {
                        if (!p_base[p]) { cw_buf[p] = 0; continue; }
                        cw_buf[p] = ((ResWide)cons[p] * (ResWide)(qc[p] ? qc[p] : 1)) / (ResWide)p_glob[p];
                        if (!cw_buf[p]) cw_buf[p] = 1;
                    }
                    free(cw), free(qc);
                    res_apportion_live(cw_buf, p_base, np, W, cand);
                    /* Exact Bayesian odds precision stiffness (GenerativeFlock.lean k2 / k1). */
                    size_t k_live = W * (eff_o ? eff_o : 1);
                    (void)flock_fuse(cand, k_live, p_base, env, acc, &k_sum, &h_sum, cons, np, W, true);
                    r->contact_hits++;
                }
            }
        }
        free(tsp);
    }
    free(csp);

    /* Exact Flock mutual-loss JSD_pi(q) = H(p*) - sum pi_a H(q_a) >= 0 (GenerativeFlock.lean). */
    size_t h_bar = res_ent_q16(cons, np, W);
    size_t h_avg = k_sum ? (size_t)(h_sum / (ResWide)k_sum) : h_bar;
    r->flock_steps++;
    if (h_bar > h_avg) r->flock_jsd_sum_q16 += h_bar - h_avg;
    memcpy(drive, cons, np * sizeof *drive);
    /* Legacy locale_veto_drive retired in Holonics v2 Phase 1 (replaced by native ScaleHolon basin carry). */
    trace_stage(s, SIMPLEX_STAGE_RES_LIVE, drive);
    free(p_base), free(cons), free(env), free(cand), free(cw_buf), free(acc);
    r->steps_applied++;
}
void resonance_io(Io *io, Holarchy *h) {
    FiberedResonance *r = &h->res;
    if (io->out && r->built && r->target_dirty) update_live_target(h), r->target_dirty = false;
    io_bool(io, &r->enabled), io_bool(io, &r->built);
    if (!io->out) {
        bool en = r->enabled, bt = r->built;
        resonance_free(r), resonance_init(r), r->enabled = en, r->built = bt;
    }
    io_run(io, &r->rel_pool, &r->rel_pool_n, &r->rel_pool_cap, sizeof *r->rel_pool);
    size_t rel_off_n = r->n_rel_eps ? r->n_rel_eps + 1 : 0;
    io_run(io, &r->rel_off, &rel_off_n, &r->rel_off_cap, sizeof *r->rel_off);
    r->n_rel_eps = rel_off_n > 1 ? rel_off_n - 1 : 0;
    if (!r->built) return;
    io_size(io, &r->n_sheets), io_size(io, &r->n_ports), io_size(io, &r->n_units), io_size(io, &r->n_cosets);
    io_size(io, &r->eps_den), io_size(io, &r->last_sheet), io_size(io, &r->idle_unit);
    io_bool(io, &r->quot_ready), io_bool(io, &r->live_ready);
    size_t saved_eps = r->live_trained_eps, saved_target = r->target_unit, saved_close = r->close_unit;
    io_size(io, &saved_eps), io_size(io, &saved_target), io_size(io, &saved_close), io_size(io, &r->op_lm_th);
    io_size(io, &r->up_w_low), io_size(io, &r->up_w_ord), io_size(io, &r->up_w_str);
    size_t B = r->n_sheets, np = r->n_ports, K = r->n_cosets;
    size_t b_np = hold_product(B, np, "resonance sheets"), b_k = hold_product(B, K, "resonance cosets");
    io_fixed(io, &r->w_prior, B, sizeof *r->w_prior), io_fixed(io, &r->mu_unit, B, sizeof *r->mu_unit), io_fixed(io, &r->mu_live, B, sizeof *r->mu_live);
    if (!io->out && B) r->mu_prompt = nought(B, sizeof *r->mu_prompt), memcpy(r->mu_prompt, r->mu_unit, B * sizeof *r->mu_prompt), r->prompt_anchored = false;
    io_fixed(io, &r->p_sheet_sym, b_np, sizeof *r->p_sheet_sym), io_fixed(io, &r->p_sheet_first, b_np, sizeof *r->p_sheet_first);
    io_fixed(io, &r->p_sheet_coset, b_k, sizeof *r->p_sheet_coset);
    io_fixed(io, &r->p_glob_sym, np, sizeof *r->p_glob_sym), io_fixed(io, &r->p_glob_first, np, sizeof *r->p_glob_first);
    io_fixed(io, &r->p_glob_coset, K, sizeof *r->p_glob_coset);
    if (io->out) simplex_save(&r->quot_m, io->file); else {
        simplex_load(&r->quot_m, io->file);
        r->use_coset_m = (h->coset_escape && h->coset_m.n_ports > 1);
        if (r->use_coset_m) simplex_free(&r->quot_m), simplex_init(&r->quot_m, NULL), r->quot_ready = true;
    }
    io_run(io, &r->ep_units, &r->ep_len, &r->ep_cap, sizeof *r->ep_units);
    size_t saved_m = r->n_macro, *saved_mu_m = NULL;
    io_size(io, &saved_m);
    if (io->out) {
        if (saved_m) io_fixed(io, &r->mu_macro, saved_m, sizeof *r->mu_macro);
    } else {
        if (saved_m) io_fixed(io, &saved_mu_m, saved_m, sizeof *saved_mu_m);
        build_macro_basins(h);
        if (saved_mu_m) {
            if (r->n_macro == saved_m && r->mu_macro) {
                memcpy(r->mu_macro, saved_mu_m, saved_m * sizeof *r->mu_macro);
                if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, saved_mu_m, saved_m * sizeof *r->mu_macro_prompt);
                if (r->pin_macro && r->pin_macro_n == saved_m) memcpy(r->pin_macro, saved_mu_m, saved_m * sizeof *r->pin_macro);
            }
            free(saved_mu_m);
        }
        res_update_impedance(h);
        fiber_couple(r, h->lv[0].m.wave);
        res_anchor_rebuild_from_ep(h);
        if (r->live_ready && saved_eps) build_live(h, saved_eps);
        r->target_unit = saved_target, r->close_unit = saved_close, r->target_cert_q16 = 0, r->target_dirty = false;
        if (r->live_ready && r->ep_len && saved_target != NONE) {
            update_live_target(h);
            if (r->target_unit != saved_target)
                r->target_unit = saved_target, r->close_unit = saved_close, r->target_cert_q16 = 0;
        }
    }
}
