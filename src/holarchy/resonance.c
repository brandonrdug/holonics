/* resonance.c: Unified FiberedResonance + ScaleHolon whole-unit/chord proposal.
 * Phase 2: zero per-byte bignums (chart_log2_ratio precomputed once at build_macro_basins),
 * non-resetting 3-channel Doob-telescope evidence, sharp macro basin weighting (no 0.5 floor),
 * runtime-only L2/L3/basin ablation flags, and shared res_collect_upper(). */
#include "holarchy/holarchy.h"
#include "holarchy/pins.h"
#include "number/chart.h"
#include <stdlib.h>
#include <string.h>

enum : size_t {
    RES_PAIR = 1 + 1, RES_TRIPLE = RES_PAIR + 1, RES_QUAD = RES_PAIR << 1, RES_CENT_ITERS = RES_QUAD + 1,
    RES_CH_LOW = 0, RES_CH_ORD, RES_CH_STR, RES_CH_COUNT,
    RES_MIN_PLACE_EPS = RES_QUAD
};

static inline size_t res_min_eps_den(void)      { return HOLD_FRACTION; }
static inline size_t res_max_eps_den(void)      { return (size_t)1 << (HOLD_FRACTION >> 1); }
static inline size_t res_max_ep_len(const Holarchy *h) {
    size_t fl = SPAN_PLACES << RES_TRIPLE, cl = SPAN_PLACES << CHAR_BIT, v = h ? hold_places(h->units + 1) : 0;
    return v = v * v * CHAR_BIT, v < fl ? fl : (v > cl ? cl : v);
}
static inline size_t res_max_ent_slots(void)    { return SPAN_PLACES >> 1; }
static inline size_t res_rel_slot_lim(const RelFrame *rf) { size_t b = SPAN_PLACES << RES_PAIR, s = hold_places(rf->units_seen + 1) * (SPAN_PLACES >> 1); return s > b ? s : b; }
static inline size_t res_rel_edge_lim(const RelFrame *rf) { return res_rel_slot_lim(rf) << 1; }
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
    r->sc_qc = resized(r->sc_qc, cap, sizeof *r->sc_qc), r->sc_cf_p = resized(r->sc_cf_p, cap, sizeof *r->sc_cf_p);
    r->sc_cw_buf = resized(r->sc_cw_buf, cap, sizeof(ResWide)), r->sc_cf_w = resized(r->sc_cf_w, cap, sizeof(ResWide));
    r->sc_acc = resized(r->sc_acc, cap, sizeof(ResWide)), r->sc_p0_w = resized(r->sc_p0_w, cap, sizeof(ResWide));
    r->sc_cw = resized(r->sc_cw, cap, sizeof(ResWide)), r->sc_np_cap = cap;
}
static void res_scratch_qcos(FiberedResonance *r, size_t K) { if (K > r->sc_qcos_cap) r->sc_qcos_cap = room_past(K), r->sc_qcos = resized(r->sc_qcos, r->sc_qcos_cap, sizeof *r->sc_qcos); }
static void res_scratch_spell(FiberedResonance *r, size_t len) { if (len > r->sc_sp_cap) r->sc_sp_cap = room_past(len), r->sc_csp = resized(r->sc_csp, r->sc_sp_cap, sizeof *r->sc_csp), r->sc_tsp = resized(r->sc_tsp, r->sc_sp_cap, sizeof *r->sc_tsp); }
static void res_scratch_up(FiberedResonance *r, size_t n) { if (n > r->sc_up_cap) r->sc_up_cap = room_past(n), r->sc_ord_k = resized(r->sc_ord_k, r->sc_up_cap, sizeof *r->sc_ord_k), r->sc_str_k = resized(r->sc_str_k, r->sc_up_cap, sizeof *r->sc_str_k); }
static void res_scratch_vec(FiberedResonance *r, size_t n) {
    if (n <= r->sc_vec_cap) return;
    size_t cap = room_past(n);
    r->sc_vec_mt = resized(r->sc_vec_mt, cap, sizeof(ResWide)), r->sc_vec_mu = resized(r->sc_vec_mu, cap, sizeof *r->sc_vec_mu);
    r->sc_lik = resized(r->sc_lik, cap, sizeof *r->sc_lik), r->sc_anc_mu = resized(r->sc_anc_mu, cap, sizeof *r->sc_anc_mu), r->sc_vec_cap = cap;
}
static void res_scratch_sw(FiberedResonance *r, size_t n) { if (n > r->sc_sw_cap) r->sc_sw_cap = room_past(n), r->sc_sw = resized(r->sc_sw, r->sc_sw_cap, sizeof(ResWide)); }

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

static inline ResGS res_gs_of(ResWide mag, bool neg) { return (ResGS){mag, mag ? neg : false}; }
static inline ResGS res_gs_add(ResGS a, ResGS b) {
    if (a.neg == b.neg) return res_gs_of(a.mag + b.mag, a.neg);
    return a.mag >= b.mag ? res_gs_of(a.mag - b.mag, a.neg) : res_gs_of(b.mag - a.mag, b.neg);
}
static inline ResGComp res_gc_unit(bool neg, bool imag) {
    return imag ? (ResGComp){res_gs_of(0, false), res_gs_of(1, neg)}
                : (ResGComp){res_gs_of(1, neg), res_gs_of(0, false)};
}
void res_phase_encode(size_t q, size_t W, size_t *a_out, size_t *r_out) {
    ResWide qw = (ResWide)q * (ResWide)W;
    size_t a = res_isqrt(qw);
    ResWide rem = qw - (ResWide)a * (ResWide)a;
    if (a_out) *a_out = a;
    if (r_out) *r_out = rem > SIZE_MAX ? SIZE_MAX : (size_t)rem;
}
/* Square-free Gaussian-rational amplitude superposition (H.0216):
 *   G == 1 -> |A_p|^2 + r_{0,p} === q_{0,p} * W identically (zero beta=2 distortion).
 *   G >= 2 -> sums signed Z[i] amplitudes BEFORE squaring so opposing equal routes cancel to 0. */
ResWide res_phase_superpose(const ResPhaseChart *charts, size_t G, size_t np, size_t W,
                            ResWide *out_w, size_t *cancel_out, size_t *pos_q16_out,
                            size_t *neg_q16_out, bool clamp_anti) {
    if (cancel_out) *cancel_out = 0;
    if (pos_q16_out) *pos_q16_out = 0;
    if (neg_q16_out) *neg_q16_out = 0;
    if (!charts || !G || !np || !W) return 0;
    if (G == 1) {
        const size_t *q0 = charts[0].q;
        ResWide tot = 0;
        for (size_t p = 0; p < np; p++) {
            size_t a = 0, rem = 0;
            res_phase_encode(q0 ? q0[p] : 0, W, &a, &rem);
            ResWide v = (ResWide)a * (ResWide)a + (ResWide)rem;
            if (out_w) out_w[p] = v;
            tot += v;
        }
        return tot;
    }
    ResWide k_sum = 0;
    for (size_t c = 0; c < G; c++) k_sum += charts[c].k;
    if (!k_sum) { if (out_w) memset(out_w, 0, np * sizeof *out_w); return 0; }
    size_t one_q = (size_t)1 << HOLD_FRACTION, sh2 = HOLD_FRACTION << 1, canc = 0;
    size_t kq_stk[CHAR_BIT], *kq = G <= CHAR_BIT ? kq_stk : nought(G, sizeof *kq);
    for (size_t c = 0; c < G; c++) {
        size_t kw = (size_t)(((ResWide)charts[c].k << HOLD_FRACTION) / k_sum);
        kq[c] = kw ? kw : (charts[c].k ? 1 : 0);
    }
    ResWide tot = 0, pos_acc = 0, neg_acc = 0, incoh_tot = 0;
    for (size_t p = 0; p < np; p++) {
        ResGS re = res_gs_of(0, false), im = res_gs_of(0, false);
        ResWide incoh = 0;
        for (size_t c = 0; c < G; c++) {
            if (!kq[c] || !charts[c].q) continue;
            size_t a = 0;
            res_phase_encode(charts[c].q[p], W, &a, NULL);
            if (!a) continue;
            ResWide mag = (ResWide)kq[c] * (ResWide)a;
            incoh += mag * mag;
            if (charts[c].u.re.mag) {
                ResWide rm = mag * charts[c].u.re.mag;
                re = res_gs_add(re, res_gs_of(rm, charts[c].u.re.neg));
            }
            if (charts[c].u.im.mag) {
                ResWide im_m = mag * charts[c].u.im.mag;
                im = res_gs_add(im, res_gs_of(im_m, charts[c].u.im.neg));
            }
        }
        ResWide re_m = (clamp_anti && re.neg) ? 0 : re.mag;
        ResWide coh = re_m * re_m + im.mag * im.mag;
        ResWide coh_s = coh >> sh2, incoh_s = incoh >> sh2;
        if (coh == 0 && incoh > 0) canc++;
        if (coh_s > incoh_s) pos_acc += coh_s - incoh_s;
        else if (incoh_s > coh_s) neg_acc += incoh_s - coh_s;
        incoh_tot += incoh_s;
        if (out_w) out_w[p] = coh_s;
        tot += coh_s;
    }
    if (kq != kq_stk) free(kq);
    if (cancel_out) *cancel_out = canc;
    if (incoh_tot) {
        if (pos_q16_out) {
            ResWide pq = (pos_acc * (ResWide)one_q) / incoh_tot;
            *pos_q16_out = pq > one_q ? one_q : (size_t)pq;
        }
        if (neg_q16_out) {
            ResWide nq = (neg_acc * (ResWide)one_q) / incoh_tot;
            *neg_q16_out = nq > one_q ? one_q : (size_t)nq;
        }
    }
    return tot;
}
size_t res_millman_meet_q16(const size_t *a, const size_t *b, size_t n, size_t W) {
    if (!a || !b || !n || !W) return 0;
    ResWide l1 = 0;
    for (size_t i = 0; i < n; i++) l1 += a[i] >= b[i] ? (ResWide)(a[i] - b[i]) : (ResWide)(b[i] - a[i]);
    ResWide q = ((l1 >> 1) << HOLD_FRACTION) / (ResWide)W, one_q = (ResWide)1 << HOLD_FRACTION;
    return q > one_q ? (size_t)one_q : (size_t)q;
}
void res_millman_observe(FiberedResonance *r, size_t pair_id, size_t h_meet_q16) {
    if (!r || pair_id >= MILL_PAIRS) return;
    ResMillman *mm = &r->millman[pair_id];
    mm->dwell_steps++;
    /* Passive dwell NEVER decays heat_q16 (monotonic unless a real structural deposit fires). */
    if (h_meet_q16 > mm->heat_q16) mm->heat_q16 = h_meet_q16;
    if (mm->heat_q16 > mm->heat_peak_q16) mm->heat_peak_q16 = mm->heat_q16;
}
void resonance_record_deposit(Holarchy *h, size_t pair_id) {
    if (!h || pair_id >= MILL_PAIRS) return;
    ResMillman *mm = &h->res.millman[pair_id];
    size_t tau = RES_QUAD + 1; /* cool by (1 - 1/tau)^2 strictly on real deposits */
    size_t num = (tau - 1) * (tau - 1), den = tau * tau;
    mm->heat_q16 = (size_t)(((ResWide)mm->heat_q16 * (ResWide)num) / (ResWide)den);
    mm->deposits++;
}
size_t res_turn_damp_compromise(size_t k_cur, size_t k_pin, size_t a_cur, size_t a_pin,
                                size_t h_meet_q16, size_t gamma_turn_q16, bool ablate_turn_damp) {
    if (ablate_turn_damp) return resonance_vocation_compromise(k_cur, k_pin, a_cur, a_pin);
    size_t one_q = (size_t)1 << HOLD_FRACTION;
    size_t h_cl = h_meet_q16 > one_q ? one_q : h_meet_q16;
    size_t g_cl = gamma_turn_q16 > one_q ? one_q : gamma_turn_q16;
    /* Exact half-step on 180-deg flip (gamma=1 -> damp=1/2); straight motion (gamma=0 -> damp=1). */
    size_t damp_q = one_q - (g_cl >> 1);
    size_t meet_q = one_q - (h_cl >> 1);
    size_t k1 = (size_t)(((((ResWide)k_cur * (ResWide)meet_q) >> HOLD_FRACTION) * (ResWide)damp_q) >> HOLD_FRACTION);
    return resonance_vocation_compromise(k1, k_pin, a_cur, a_pin);
}
void resonance_set_smith(FiberedResonance *r, size_t tpow_q16, size_t spiral_out_streak, size_t open_pins) {
    if (!r) return;
    r->smith_have = true, r->smith_tpow_q16 = tpow_q16;
    r->smith_spiral_out_streak = spiral_out_streak, r->smith_open_pins = open_pins;
}
static size_t res_update_turn_gamma(FiberedResonance *r, const size_t *mu_old, const size_t *mu_new, size_t n) {
    if (!r || !mu_old || !mu_new || !n) return 0;
    if (r->prev_macro_n != n) {
        free(r->prev_mu_macro), free(r->prev_dv_mag), free(r->prev_dv_neg);
        r->prev_mu_macro = nought(n, sizeof *r->prev_mu_macro);
        r->prev_dv_mag = nought(n, sizeof *r->prev_dv_mag);
        r->prev_dv_neg = nought(n, sizeof *r->prev_dv_neg);
        r->prev_macro_n = n;
    }
    size_t max_d = 0;
    for (size_t i = 0; i < n; i++) {
        size_t d = mu_new[i] >= mu_old[i] ? mu_new[i] - mu_old[i] : mu_old[i] - mu_new[i];
        if (d > max_d) max_d = d;
        if (r->prev_dv_mag[i] > max_d) max_d = r->prev_dv_mag[i];
    }
    size_t sh = 0;
    while (max_d && (max_d >> sh) >= ((size_t)1 << (HOLD_FRACTION << 1 >> 1))) sh++;
    ResWide ip_pos = 0, ip_neg = 0, n1 = 0, n2 = 0;
    for (size_t i = 0; i < n; i++) {
        bool c_neg = mu_new[i] < mu_old[i];
        size_t c_mag = c_neg ? mu_old[i] - mu_new[i] : mu_new[i] - mu_old[i];
        size_t p_mag = r->prev_dv_mag[i];
        bool p_neg = r->prev_dv_neg[i];
        size_t cm = c_mag >> sh, pm = p_mag >> sh;
        n1 += (ResWide)pm * (ResWide)pm;
        n2 += (ResWide)cm * (ResWide)cm;
        if (p_neg == c_neg) ip_pos += (ResWide)pm * (ResWide)cm;
        else ip_neg += (ResWide)pm * (ResWide)cm;
        r->prev_dv_mag[i] = c_mag, r->prev_dv_neg[i] = c_neg, r->prev_mu_macro[i] = mu_new[i];
    }
    size_t one_q = (size_t)1 << HOLD_FRACTION, gamma = 0;
    if (ip_neg > ip_pos && n1 && n2) {
        ResWide den = (ResWide)res_isqrt(n1) * (ResWide)res_isqrt(n2);
        if (den) {
            ResWide q = ((ip_neg - ip_pos) << HOLD_FRACTION) / den;
            gamma = q > one_q ? one_q : (size_t)q;
        }
    }
    if (gamma) r->gamma_turn_q16 = gamma;
    else if (r->smith_have && r->smith_tpow_q16 < (one_q >> 1)) r->gamma_turn_q16 = one_q - r->smith_tpow_q16;
    else r->gamma_turn_q16 = 0;
    return r->gamma_turn_q16;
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
static void res_apportion_live(const ResWide *w, const size_t *mask, size_t n, size_t wave, size_t *out, bool zero_floor) {
    size_t live = 0;
    ResWide sum = 0;
    for (size_t i = 0; i < n; i++) {
        if (!mask[i] || (zero_floor && !w[i])) { out[i] = 0; continue; }
        live++, sum += w[i];
    }
    if (!live || live > wave) {
        if (!zero_floor) return;
        live = 0, sum = 0;
        for (size_t i = 0; i < n; i++) { if (!mask[i]) { out[i] = 0; continue; } live++, sum += w[i]; }
        if (!live || live > wave) return;
        zero_floor = false;
    }
    size_t budget = wave - live, given = 0;
    if (!sum) {
        size_t q = budget / live, rem = budget % live, k = 0;
        for (size_t i = 0; i < n; i++) if (mask[i] && (!zero_floor || w[i])) out[i] = 1 + q + (k < rem ? 1 : 0), k++;
        return;
    }
    ResWide phase = 0;
    for (size_t i = 0; i < n; i++) {
        if (!mask[i] || (zero_floor && !w[i])) { out[i] = 0; continue; }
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
    free(r->macro_port_abs), r->macro_port_abs = NULL;
    r->basin_of = r->w_macro_prior = r->mu_macro = r->mu_macro_prompt = r->p_macro_first = NULL;
    r->macro_u_row = r->macro_log_q16 = r->macro_lik_tmp = r->pin_macro = NULL, r->macro_lik = NULL;
    r->n_macro = r->n_macro_u = r->pin_macro_n = r->pin_macro_cap = 0;
}
static void free_coset_fibers(FiberedResonance *r) {
    free(r->p_coset_first), free(r->p_coset_prior), free(r->p_coset_glob_first), free(r->coset_port_seen);
    r->p_coset_first = r->p_coset_prior = r->p_coset_glob_first = NULL, r->coset_port_seen = NULL;
}
static void free_sheets(FiberedResonance *r) {
    free_macro(r), free_coset_fibers(r), free(r->prev_mu_macro), free(r->prev_dv_mag), free(r->prev_dv_neg);
    r->prev_mu_macro = r->prev_dv_mag = NULL, r->prev_dv_neg = NULL, r->prev_macro_n = 0;
    free(r->w_prior), free(r->mu_unit), free(r->mu_live), free(r->mu_prompt);
    free(r->p_sheet_first), free(r->p_glob_sym), free(r->p_glob_first);
    r->w_prior = r->mu_unit = r->mu_live = r->mu_prompt = r->p_sheet_first = r->p_glob_sym = r->p_glob_first = NULL;
    r->n_sheets = r->n_ports = r->n_units = r->n_cosets = 0, r->prompt_anchored = false;
}
void resonance_init(FiberedResonance *r) {
    memset(r, 0, sizeof *r);
    r->idle_unit = r->target_unit = r->close_unit = r->trail_rest_sym = NONE;
}
void resonance_free(FiberedResonance *r) {
    free_sheets(r), phrase_free(&r->phrase), rel_frame_free(&r->frame);
    free(r->up_ord_unit), free(r->up_ord_cells), free(r->up_str_unit), free(r->up_str_cells);
    free(r->last_low_p), free(r->last_ord_p), free(r->last_str_p);
    live_free(&r->live), free(r->coarse_ops), free(r->coarse_ev);
    free(r->op_unit_map), free(r->op_coset_map), free(r->op_close_map), free(r->ep_units), free(r->rel_pool), free(r->rel_off);
    free(r->sc_p_base), free(r->sc_cons), free(r->sc_env), free(r->sc_cand), free(r->sc_p0), free(r->sc_pm), free(r->sc_qc), free(r->sc_qcos), free(r->sc_cf_p), free(r->sc_cf_w), free(r->sc_sw), free(r->sc_cw_buf), free(r->sc_acc), free(r->sc_p0_w), free(r->sc_cw), free(r->sc_csp), free(r->sc_tsp), free(r->sc_ord_k), free(r->sc_str_k), free(r->sc_vec_mt), free(r->sc_vec_mu), free(r->sc_lik), free(r->sc_anc_mu);
    memset(r, 0, sizeof *r);
    r->idle_unit = r->target_unit = r->close_unit = r->trail_rest_sym = NONE;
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
    r->prompt_anchored = false, r->poison_run = 0, r->gamma_turn_q16 = 0, r->last_h_meet_q16 = 0, r->inh_loss_q16 = 0, r->fresh_loss_q16 = 0;
    r->smith_have = false, r->smith_tpow_q16 = r->smith_spiral_out_streak = r->smith_open_pins = 0;
    if (r->prev_dv_mag && r->prev_macro_n) {
        memset(r->prev_dv_mag, 0, r->prev_macro_n * sizeof *r->prev_dv_mag);
        memset(r->prev_dv_neg, 0, r->prev_macro_n * sizeof *r->prev_dv_neg);
    }
    r->up_ord_n = r->up_str_n = r->up_ord_tot = r->up_str_tot = 0, r->up_cached = r->last_up_active = r->last_has_ord = r->last_has_str = r->target_dirty = false;
    r->up_w_low = r->up_w_ord = r->up_w_str = r->ep_len = r->n_anchors = r->anchor_last_idx = 0, r->anchor_last_valid = false, r->target_unit = r->close_unit = NONE;
    rel_frame_reset_live(&r->frame), r->reset_gen++;
}

/* ---- Stage B.1: Parallel Dirichlet-shrunk sheets + O(sqrt(B)) macro basins + chart_log2_ratio ---- */
typedef struct {
    const Holarchy *h;
    FiberedResonance *r;
    const ResWide *in_fst, *out_fst;
    const size_t *emp_f, *col_cnt, *col_fp;
    size_t B, np, W, sp_cap, one_q, prior_rows;
    ResWide *fst_acc;
    size_t *abs_f, *raw_f, *sp_buf;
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
    size_t B = sc->B, np = sc->np, W = sc->W, sp_cap = sc->sp_cap, one_q = sc->one_q, pr = sc->prior_rows;
    ResWide *fa = sc->fst_acc + core * np;
    size_t *af = sc->abs_f + core * np, *rf = sc->raw_f + core * np, *sb = sc->sp_buf + core * sp_cap;
    for (size_t b = from; b < to; b++) {
        size_t rb = (B > 1) ? hold_ratio_q16(t, b, NONE) : one_q;
        if (!rb) rb = 1;
        for (size_t p = 0; p < np; p++) fa[p] = (ResWide)rb * sc->in_fst[p] + (ResWide)one_q * sc->out_fst[p];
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
                size_t fp = sb[len - 1] < m->port_of_len ? m->port_of[sb[len - 1]] : NONE;
                bool inc = bag > rb;
                ResWide d = (ResWide)cnt * (ResWide)(inc ? bag - rb : rb - bag);
                if (fp != NONE) fa[fp] = inc ? fa[fp] + d : (fa[fp] > d ? fa[fp] - d : 0);
            }
            if (cl->absent.words && t->n_columns) {
                size_t ba = (size_t)((ResWide)one_q / (ResWide)(hold_product(cl->held, t->span, "the class size") + 1));
                if (!ba) ba = 1;
                if (ba != rb) {
                    memset(af, 0, np * sizeof *af);
                    for (size_t w = 0; w < cl->absent.words; w++)
                        for (span bits = cl->absent.w[w]; bits; bits &= bits - 1) {
                            size_t col = w * SPAN_PLACES + (size_t)__builtin_ctzll(bits);
                            if (col >= t->n_columns) break;
                            size_t cnt = sc->col_cnt[col];
                            if (cnt && sc->col_fp[col] != NONE) af[sc->col_fp[col]] += cnt;
                        }
                    res_apply_diff(fa, af, np, ba > rb ? ba - rb : rb - ba, ba > rb);
                }
            }
        }
        res_apportion(fa, np, W, rf);
        size_t held = (B > 1 && t->cls) ? t->cls[b].held : pr;
        size_t hb = (size_t)(((ResWide)held * (ResWide)W) / (ResWide)(held + pr));
        for (size_t p = 0; p < np; p++) fa[p] = (ResWide)(W - hb) * sc->emp_f[p] + (ResWide)hb * rf[p];
        res_apportion(fa, np, W, r->p_sheet_first + b * np);
        for (size_t p = 0; p < np; p++) if (!r->p_sheet_first[b * np + p]) r->p_sheet_first[b * np + p] = 1;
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
    r->p_sheet_first = nought(B * np, sizeof *r->p_sheet_first);
    r->p_glob_sym = nought(np, sizeof *r->p_glob_sym), r->p_glob_first = nought(np, sizeof *r->p_glob_first);
    ResWide *pw = nought(B, sizeof *pw);
    for (size_t b = 0; b < B; b++) pw[b] = (B > 1 && t->cls) ? (ResWide)t->cls[b].held + 1 : 1;
    res_apportion(pw, B, W, r->w_prior), free(pw);
    memcpy(r->mu_unit, r->w_prior, B * sizeof *r->mu_unit), memcpy(r->mu_live, r->w_prior, B * sizeof *r->mu_live);
    memcpy(r->mu_prompt, r->w_prior, B * sizeof *r->mu_prompt), r->prompt_anchored = false, r->last_sheet = res_argmax(r->mu_live, B);
    ResWide *ts = nought(np, sizeof *ts), *in_f = nought(np, sizeof *in_f), *out_f = nought(np, sizeof *out_f);
    size_t sp_cap = res_max_spell(), *sp_buf = nought(sp_cap, sizeof *sp_buf);
    for (size_t u = 0; u < L->n_units; u++) {
        size_t nd = L->unit_node[u], len = 0;
        if (!nd) continue;
        size_t cnt = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1;
        for (size_t x = nd; x && len < sp_cap; x = L->runs.node[x].parent) sp_buf[len++] = L->runs.node[x].sym;
        if (!len) continue;
        bool in_h = B > 1 && u < t->n_sym;
        size_t fp = sp_buf[len - 1] < m->port_of_len ? m->port_of[sp_buf[len - 1]] : NONE;
        if (fp != NONE) (in_h ? in_f : out_f)[fp] += cnt;
        for (size_t j = 0; j < len; j++) if (sp_buf[j] < m->port_of_len && m->port_of[sp_buf[j]] != NONE) ts[m->port_of[sp_buf[j]]] += cnt;
    }
    ResWide *tf = nought(np, sizeof *tf);
    for (size_t p = 0; p < np; p++) ts[p]++, tf[p] = in_f[p] + out_f[p] + 1;
    size_t *ef = nought(np, sizeof *ef);
    res_apportion(ts, np, W, r->p_glob_sym), res_apportion(tf, np, W, ef), free(ts), free(tf);
    for (size_t p = 0; p < np; p++) { if (!r->p_glob_sym[p]) r->p_glob_sym[p] = 1; if (!ef[p]) ef[p] = 1; }
    size_t ncol = B > 1 ? t->n_columns : 0;
    size_t *cc = ncol ? nought(ncol, sizeof *cc) : NULL, *cf = ncol ? nought(ncol, sizeof *cf) : NULL;
    for (size_t col = 0; col < ncol; col++) {
        size_t u = t->column[col].sym, len = 0;
        if (u >= L->n_units || u >= t->n_sym || !L->unit_node[u]) continue;
        size_t nd = L->unit_node[u];
        for (size_t x = nd; x && len < sp_cap; x = L->runs.node[x].parent) sp_buf[len++] = L->runs.node[x].sym;
        if (!len) continue;
        cc[col] = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1;
        cf[col] = sp_buf[len - 1] < m->port_of_len ? m->port_of[sp_buf[len - 1]] : NONE;
    }
    free(sp_buf);
    size_t cores = h->hold.crew ? crew_size(h->hold.crew) : 1;
    if (!cores) cores = 1;
    SheetBuildCtx sc = {
        .h = h, .r = r, .in_fst = in_f, .out_fst = out_f, .emp_f = ef, .col_cnt = cc, .col_fp = cf,
        .B = B, .np = np, .W = W, .sp_cap = sp_cap, .one_q = (size_t)1 << HOLD_FRACTION, .prior_rows = res_sheet_prior_rows(),
        .fst_acc = nought(cores * np, sizeof *sc.fst_acc), .abs_f = nought(cores * np, sizeof *sc.abs_f),
        .raw_f = nought(cores * np, sizeof *sc.raw_f), .sp_buf = nought(cores * sp_cap, sizeof *sc.sp_buf),
    };
    crew_run(h->hold.crew, B, build_sheets_part, &sc);
    free(sc.fst_acc), free(sc.abs_f), free(sc.raw_f), free(sc.sp_buf), free(cc), free(cf), free(ef), free(in_f), free(out_f);
    ResWide *gf = nought(np, sizeof *gf);
    for (size_t b = 0; b < B; b++) {
        ResWide wb = r->w_prior[b];
        for (size_t p = 0; p < np; p++) gf[p] += wb * r->p_sheet_first[b * np + p];
    }
    res_apportion(gf, np, W, r->p_glob_first), free(gf);
    for (size_t p = 0; p < np; p++) if (!r->p_glob_first[p]) r->p_glob_first[p] = 1;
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
            /* bilateralMacro_absence_vanishes: exact 0 when measured strictly absent across a basin with mass >= CHAR_BIT. */
            if (!an[row] && !uncov && wm >= CHAR_BIT) { dst[row] = 0; continue; }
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
        for (size_t b = 0; b < B; b++) {
            const Class *cl = &t->cls[b];
            size_t nl = 0;
            for (size_t i = 0; i < cl->n_tilt; i++) {
                size_t u = cl->tilt[i].sym;
                if (!macro_sig_keep(h, r, u, U) || cl->tilt[i].num <= cl->tilt[i].den || !df[u] || (df[u] << 1) > B) continue;
                size_t bag = tilt_ratio_q16(cl->tilt[i].num, cl->tilt[i].den);
                if (bag <= one_q) continue;
                size_t ex = sat_sheet(bag) - one_q, sc = (ex >> (HOLD_FRACTION >> 1)) * hold_places(B / df[u]) + 1;
                if (nl < sig_cap) lu[nl] = u, lw[nl] = ex, ls[nl] = sc, nl++;
                else { size_t mi = 0; for (size_t j = 1; j < nl; j++) if (ls[j] < ls[mi]) mi = j; if (sc > ls[mi]) lu[mi] = u, lw[mi] = ex, ls[mi] = sc; }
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
                        if (!df[u] || (df[u] << 1) > B) continue;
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
    if (M <= 1) {
        for (size_t b = 0; b < B; b++) r->basin_of[b] = b;
        M = B;
    }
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
    /* Precompute certified dyadic log-ratios, nonnegative log2Add partition sum, and peak order once per rebuild (0 bignums/byte). */
    const GrainShift g = grain_shift(HOLD_FRACTION), g_hi = grain_shift(SPAN_PLACES);
    Count cW = {0}, c1 = {0}, cm = {0}, cp_hi = {0};
    count_of(&cW, W), count_of(&c1, 1);
    SignedDyadic log_wsum = {0}, log_W = {0}, log_z = {0};
    chart_log2_ratio(&log_W, &cW, &c1, g);
    size_t peak_m = 0;
    count_of(&cp_hi, r->w_macro_prior[0] ? r->w_macro_prior[0] : 1);
    for (size_t m = 0; m < M; m++) {
        size_t wm = r->w_macro_prior[m] ? r->w_macro_prior[m] : 1;
        SignedDyadic lr = {0}, lw = {0}, lz_next = {0};
        count_of(&cm, wm);
        chart_log2_ratio(&lr, &cW, &cm, g);
        chart_log2_ratio(&lw, &cm, &c1, g);
        if (!m) signed_dyadic_copy(&log_wsum, &lw);
        else chart_log2_add(&lz_next, &log_wsum, &lw, g), signed_dyadic_free(&log_wsum), log_wsum = lz_next;
        if (m && chart_ziv_log2_cmp(&cm, &cW, &cp_hi, &cW, g, g_hi, NULL) == ENC_ABOVE)
            peak_m = m, count_of(&cp_hi, wm);
        r->macro_log_q16[m] = (!lr.hi.back.n && lr.hi.fore.n) ? (lr.hi.fore.n > 1 ? SIZE_MAX : (size_t)lr.hi.fore.limb[0]) : 0;
        signed_dyadic_free(&lr), signed_dyadic_free(&lw);
    }
    signed_dyadic_sub(&log_z, &log_wsum, &log_W, g);
    if (log_z.hi.fore.n && !log_z.hi.back.n) {
        size_t shift = log_z.hi.fore.n > 1 ? 0 : (size_t)log_z.hi.fore.limb[0];
        if (shift > 0 && peak_m < M) r->macro_log_q16[peak_m] += shift;
    }
    signed_dyadic_free(&log_wsum), signed_dyadic_free(&log_W), signed_dyadic_free(&log_z), count_free(&cW), count_free(&c1), count_free(&cm), count_free(&cp_hi);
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
                size_t raw_v = raw_r[m * n_rows + row];
                if (!raw_v) dst[m] = 0;
                else { size_t lq = sat_macro((size_t)(((ResWide)raw_v * one_q) / mean)) >> sh; dst[m] = (unsigned short)(lq ? lq : 1); }
            }
        }
        bool *mp_abs = nought(M * np, sizeof *mp_abs), *mp_live = nought(M * np, sizeof *mp_live);
        size_t *tot_fp = nought(np, sizeof *tot_fp), *trk_fp = nought(np, sizeof *trk_fp);
        const Simplex *m0 = &L->m;
        for (size_t u = 0; u < L->n_units; u++) {
            size_t nd = L->unit_node[u];
            if (!nd) continue;
            while (L->runs.node[nd].parent) nd = L->runs.node[nd].parent;
            size_t s0 = L->runs.node[nd].sym, fp = s0 < m0->port_of_len ? m0->port_of[s0] : NONE;
            if (fp == NONE || fp >= np) continue;
            size_t uc = res_unit_count(h, u);
            if (!uc) uc = 1;
            tot_fp[fp] += uc;
            size_t row = u < U ? r->macro_u_row[u] : NONE;
            if (row == NONE) continue;
            trk_fp[fp] += uc;
            for (size_t m = 0; m < M; m++) if (raw_r[m * n_rows + row] != 0) mp_live[m * np + fp] = true;
        }
        for (size_t m = 0; m < M; m++)
            for (size_t p = 0; p < np; p++)
                mp_abs[m * np + p] = (m_mass[m] >= CHAR_BIT && trk_fp[p] && !mp_live[m * np + p] &&
                                      (trk_fp[p] << RES_PAIR) >= tot_fp[p] * RES_TRIPLE &&
                                      r->p_macro_first[m * np + p] < r->p_glob_first[p]);
        r->macro_port_abs = mp_abs, free(mp_live), free(tot_fp), free(trk_fp);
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
    /* Train Live on compact relation episodes (O(n^2) balance); runtime ep_units uses full dynamic res_max_ep_len(h). */
    size_t ep_cap = SPAN_PLACES << RES_PAIR, exp_cap = ep_cap << 1, max_rests = SPAN_PLACES >> 1;
    size_t *ep = nought(ep_cap, sizeof *ep), *exp = nought(exp_cap, sizeof *exp), n_places = t->n_place + 1;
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
                    if (unit_is_rest(h, u) && (++rests >= max_rests || (elen > 1 && unit_is_rest(h, ep[elen - RES_PAIR]))) && elen >= RES_QUAD) break;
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
                if (unit_is_rest(h, u) && ++rests >= max_rests && elen >= RES_QUAD) break;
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
    r->trail_rest_sym = NONE, r->live_ready = false, r->idle_unit = discover_idle_unit(h);
    if (h->n >= RES_PAIR && h->cosets.n_cosets > 1) build_live(h, res_dyn_rel_cap(h));
}
static void build_coset_fibers(Holarchy *h) {
    FiberedResonance *r = &h->res;
    free_coset_fibers(r);
    const CosetAtlas *ca = &h->cosets;
    const Level *L = &h->lv[0];
    const Simplex *m = &L->m;
    size_t K = ca->n_cosets, np = r->n_ports, W = m->wave;
    if (K <= 1 || !np || !W || !r->p_glob_first) return;
    r->p_coset_first = nought(K * np, sizeof *r->p_coset_first);
    r->p_coset_prior = nought(K, sizeof *r->p_coset_prior);
    r->p_coset_glob_first = nought(np, sizeof *r->p_coset_glob_first);
    r->coset_port_seen = nought(K * np, sizeof *r->coset_port_seen);
    ResWide *pw = nought(K, sizeof *pw), *cf = nought(K * np, sizeof *cf), *cg = nought(np, sizeof *cg);
    size_t *ctot = nought(K, sizeof *ctot);
    for (size_t c = 0; c < K; c++) pw[c] = (ResWide)ca->coset_obs[c] + 1;
    res_apportion(pw, K, W, r->p_coset_prior);
    for (size_t c = 0; c < K; c++) if (!r->p_coset_prior[c]) r->p_coset_prior[c] = 1;
    for (size_t u = 0; u < L->n_units; u++) {
        size_t nd = L->unit_node[u], cid = nd ? coset_of(ca, u) : NONE;
        if (cid == NONE || cid >= K) continue;
        size_t x = nd;
        while (L->runs.node[x].parent) x = L->runs.node[x].parent;
        size_t s0 = L->runs.node[x].sym, fp = s0 < m->port_of_len ? m->port_of[s0] : NONE;
        if (fp == NONE || fp >= np) continue;
        size_t cnt = (h->ended && nd < h->counted_cap && h->ended[nd]) ? h->ended[nd] : 1;
        cf[cid * np + fp] += cnt, ctot[cid] += cnt;
    }
    size_t pr = res_sheet_prior_rows(), *raw = nought(np, sizeof *raw);
    ResWide *sm = nought(np, sizeof *sm);
    for (size_t c = 0; c < K; c++) {
        size_t hc = ctot[c], hb = (size_t)(((ResWide)hc * (ResWide)W) / (ResWide)(hc + pr));
        if (hc) res_apportion(cf + c * np, np, W, raw);
        else memcpy(raw, r->p_glob_first, np * sizeof *raw);
        for (size_t p = 0; p < np; p++) sm[p] = (ResWide)(W - hb) * r->p_glob_first[p] + (ResWide)hb * raw[p];
        res_apportion(sm, np, W, r->p_coset_first + c * np);
        ResWide pc = r->p_coset_prior[c];
        for (size_t p = 0; p < np; p++) {
            if (!r->p_coset_first[c * np + p]) r->p_coset_first[c * np + p] = 1;
            r->coset_port_seen[c * np + p] = cf[c * np + p] != 0;
            cg[p] += pc * r->p_coset_first[c * np + p];
        }
    }
    res_apportion(cg, np, W, r->p_coset_glob_first);
    for (size_t p = 0; p < np; p++) if (!r->p_coset_glob_first[p]) r->p_coset_glob_first[p] = 1;
    free(pw), free(cf), free(cg), free(ctot), free(raw), free(sm);
}
void resonance_rebuild(Holarchy *h) {
    if (!h || !h->n || !h->res.enabled) return;
    Hold *t = &h->hold;
    if (!t->past.start && t->span && t->n_sym) hold_index(t, h->asking ? h->asked_from : t->n_seq);
    if (!t->past.sides.joint && t->past.start) hold_interfaces(t);
    h->res.idle_unit = discover_idle_unit(h);
    build_sheets(h), build_macro_basins(h), build_coset_fibers(h), build_live_only(h), res_update_impedance(h);
    h->res.built = true, resonance_reset(&h->res);
}
static void extend_mat(size_t **pm, size_t rows, size_t old_np, size_t new_np) {
    if (!*pm || !rows) return;
    size_t *nm = nought(rows * new_np, sizeof *nm);
    for (size_t i = 0; i < rows; i++) { memcpy(nm + i * new_np, *pm + i * old_np, old_np * sizeof *nm); for (size_t p = old_np; p < new_np; p++) nm[i * new_np + p] = 1; }
    free(*pm), *pm = nm;
}
static void extend_bmat(bool **pm, size_t rows, size_t old_np, size_t new_np) {
    if (!*pm || !rows) return;
    bool *nm = nought(rows * new_np, sizeof *nm);
    for (size_t i = 0; i < rows; i++) memcpy(nm + i * new_np, *pm + i * old_np, old_np * sizeof *nm);
    free(*pm), *pm = nm;
}
static void extend_ports(FiberedResonance *r, size_t new_np) {
    size_t old_np = r->n_ports;
    if (new_np <= old_np || !r->n_sheets) return;
    extend_mat(&r->p_sheet_first, r->n_sheets, old_np, new_np);
    extend_mat(&r->p_glob_sym, 1, old_np, new_np), extend_mat(&r->p_glob_first, 1, old_np, new_np);
    if (r->n_macro) extend_mat(&r->p_macro_first, r->n_macro, old_np, new_np), extend_bmat(&r->macro_port_abs, r->n_macro, old_np, new_np);
    if (r->n_cosets > 1) extend_mat(&r->p_coset_first, r->n_cosets, old_np, new_np), extend_mat(&r->p_coset_glob_first, 1, old_np, new_np), extend_bmat(&r->coset_port_seen, r->n_cosets, old_np, new_np);
    r->n_ports = new_np;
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
static bool res_macro_locked(const FiberedResonance *r, size_t k_pin) {
    if (r->ablate_basin || r->n_macro <= 1 || !r->w_macro_prior || !r->pin_macro || r->pin_macro_n != r->n_macro) return false;
    size_t best_pi = res_argmax(r->pin_macro, r->n_macro);
    return k_pin > r->w_macro_prior[best_pi] && (!r->macro_log_q16 || r->macro_log_q16[best_pi] > 0);
}
static bool res_pin_active(const FiberedResonance *r) {
    if (!r || !r->pin_macro || r->pin_macro_n != r->n_macro || r->n_macro <= 1) return false;
    if (r->prompt_anchored || r->n_anchors) return true;
    return r->ep_len > 0 && res_macro_locked(r, r->pin_macro[res_argmax(r->pin_macro, r->n_macro)]);
}
static void res_macro_peaks(const FiberedResonance *r, size_t *k_cur, size_t *k_pin) {
    size_t kc = 0, kp = 0;
    if (r->mu_macro) for (size_t m = 0; m < r->n_macro; m++) if (r->mu_macro[m] > kc) kc = r->mu_macro[m];
    if (res_pin_active(r))
        for (size_t m = 0; m < r->n_macro; m++) if (r->pin_macro[m] > kp) kp = r->pin_macro[m];
    *k_cur = kc, *k_pin = kp;
}
static size_t res_macro_eff_at(const FiberedResonance *r, size_t m, size_t k_cur, size_t k_pin) {
    if (!r->mu_macro) return 0;
    if (!res_pin_active(r)) return r->mu_macro[m];
    if (r->ablate_turn_damp) {
        if (r->n_anchors && r->poison_run < CHAR_BIT && res_macro_locked(r, k_pin)) return r->pin_macro[m];
        return resonance_vocation_compromise((r->poison_run < CHAR_BIT && k_cur > k_pin) ? k_pin : k_cur, k_pin, r->mu_macro[m], r->pin_macro[m]);
    }
    size_t one_q = (size_t)1 << HOLD_FRACTION;
    /* L46 competing (inherited, fresh) 50/50 Bayes log-mixture bounded by <= 1-bit regret. */
    size_t w_inh = one_q, w_fr = one_q;
    if (r->fresh_loss_q16 > r->inh_loss_q16) {
        size_t adv = (r->fresh_loss_q16 - r->inh_loss_q16) >> HOLD_FRACTION;
        w_fr = adv >= CHAR_BIT ? 1 : (one_q >> adv);
        if (!w_fr) w_fr = 1;
    } else if (r->inh_loss_q16 > r->fresh_loss_q16) {
        size_t adv = (r->inh_loss_q16 - r->fresh_loss_q16) >> HOLD_FRACTION;
        w_inh = adv >= CHAR_BIT ? 1 : (one_q >> adv);
        if (!w_inh) w_inh = 1;
    }
    size_t k_cur_w = (size_t)(((ResWide)k_cur * w_fr) / one_q);
    size_t k_pin_w = (size_t)(((ResWide)k_pin * w_inh) / one_q);
    if (r->n_anchors && res_macro_locked(r, k_pin)) {
        size_t k_eff = (size_t)(((ResWide)k_cur_w * (ResWide)r->last_h_meet_q16) / (ResWide)one_q);
        return res_turn_damp_compromise(k_eff, k_pin_w ? k_pin_w : 1, r->mu_macro[m], r->pin_macro[m], r->last_h_meet_q16, r->gamma_turn_q16, false);
    }
    return res_turn_damp_compromise(k_cur_w ? k_cur_w : 1, k_pin_w ? k_pin_w : 1, r->mu_macro[m], r->pin_macro[m], r->last_h_meet_q16, r->gamma_turn_q16, false);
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
    size_t n = r->ep_len, min_op = res_min_op_cnt(h), exp_cap = SPAN_PLACES << RES_PAIR, exp_stk[SPAN_PLACES << RES_PAIR], *exp_heap = NULL;
    const size_t *ep = r->ep_units;
    if (r->trail_rest_sym != NONE) {
        size_t need = r->ep_len << 1;
        size_t *eb = need <= exp_cap ? exp_stk : (exp_heap = nought(need, sizeof *exp_heap));
        n = res_expand_ep(h, r->ep_units, r->ep_len, r->trail_rest_sym, eb, need <= exp_cap ? exp_cap : need), ep = eb;
    }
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
            size_t hcap = room_past(n << 1), *hk = nought(hcap, sizeof *hk), *hfi = nought(hcap, sizeof *hfi), *hcnt = nought(hcap, sizeof *hcnt);
            for (size_t i = 0; i < n; i++) {
                size_t u = ep[i];
                if (u == NONE) continue;
                size_t sl = ((u ^ (u >> CHAR_BIT)) * (((size_t)1 << CHAR_BIT) | 1)) % hcap;
                while (hcnt[sl] && hk[sl] != u) if (++sl == hcap) sl = 0;
                if (!hcnt[sl]) hk[sl] = u, hfi[sl] = i;
                hcnt[sl]++;
            }
            for (size_t i = 0; i < n; i++) {
                size_t u = ep[i];
                if (u == prev) proj[i] = r->live_coincide;
                else if (ep_is_rest(h, u)) proj[i] = r->live_rest;
                else if (i == n - 1 || pair_map_lookup(r->op_unit_map, r->n_op_unit, u) == last || unit_is_sep(h, u) || res_unit_count(h, u) >= lm_th) proj[i] = 1 + unit_coset_id(h, u);
                else {
                    size_t sl = ((u ^ (u >> CHAR_BIT)) * (((size_t)1 << CHAR_BIT) | 1)) % hcap;
                    while (hk[sl] != u) if (++sl == hcap) sl = 0;
                    bool rep = hcnt[sl] > 1, after_e = i > 0 && !unit_is_sep(h, ep[i - 1]) && !ep_is_rest(h, ep[i - 1]) && res_unit_count(h, ep[i - 1]) < lm_th;
                    size_t oc = (!rep && after_e) ? ep_online_op_coset(h, ep, n, i, lm_th) : NONE;
                    proj[i] = oc != NONE ? (1 + oc) : (base_u + hfi[sl]);
                }
            }
            free(hk), free(hfi), free(hcnt);
            LiveTrace tr = {0};
            Reply rep = live_trace(&r->live, proj, n, true, &tr);
            if (rep.say != NONE && rep.say >= base_u && rep.say < base_u + n && ep[rep.say - base_u] != prev) {
                r->target_unit = ep[rep.say - base_u], r->close_unit = pair_map_lookup(r->op_close_map, r->n_op_close, last);
                if (r->close_unit == NONE && r->trail_rest_sym == NONE && rep.close == r->live_rest && h->binder && h->binder->rest)
                    for (size_t j = n; j-- > 0; ) if (unit_is_rest(h, ep[j])) { r->close_unit = ep[j]; break; }
                r->target_cert_q16 = cert;
                free(exp_heap);
                return;
            }
        }
    }
    free(exp_heap);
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
    size_t lp0 = r->last_low_p[p] ? r->last_low_p[p] : 1;
    ResWide mt[RES_CH_COUNT] = {
        (ResWide)(r->up_w_low ? r->up_w_low : 1) * lp0,
        (ResWide)r->up_w_ord * (r->last_has_ord ? (r->last_ord_p[p] ? r->last_ord_p[p] : 1) : lp0),
        (ResWide)r->up_w_str * (r->last_has_str ? (r->last_str_p[p] ? r->last_str_p[p] : 1) : lp0)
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
static bool res_unit_closed_class(const Holarchy *h, size_t u) {
    size_t cnt = res_unit_count(h, u), cid = cnt ? coset_of(&h->cosets, u) : NONE;
    if (!cnt) return false;
    if (h->units && cnt > (h->units >> (CHAR_BIT + RES_PAIR))) return true;
    const CosetAtlas *ca = &h->cosets;
    return cid != NONE && cid < ca->n_cosets && (ca->coset_members[cid] < CHAR_BIT || cnt * CHAR_BIT >= ca->coset_obs[cid]);
}
static void rel_frame_add_edge(RelFrame *rf, size_t src_slot, size_t dst_slot, size_t src_id, size_t dst_id,
                               size_t rel_unit, size_t rel_facet, size_t parity, size_t arg_ord, size_t scope_id, bool count_obs) {
    if (src_id == dst_id) return;
    size_t idx = NONE;
    for (size_t i = 0; i < rf->n_edges; i++) {
        RelEdge *e = &rf->edges[i];
        if (e->alive && e->src_id == src_id && e->dst_id == dst_id && e->rel_facet == rel_facet && e->hand_parity == parity) {
            e->origin_pos = rf->clock, e->scope_id = scope_id, e->arg_ord = arg_ord; return;
        }
        if (!e->alive && idx == NONE) idx = i;
    }
    if (idx == NONE) {
        size_t lim = res_rel_edge_lim(rf);
        if (rf->n_edges < lim) {
            rf->edges = room_for(rf->edges, &rf->edges_cap, rf->n_edges + 1, sizeof *rf->edges);
            idx = rf->n_edges++;
        } else {
            size_t b = 0;
            bool b_tr = rf->edges[0].hand_parity == REL_PAR_BIND || rf->edges[0].hand_parity == REL_PAR_TEMP;
            for (size_t i = 1; i < rf->n_edges; i++) {
                bool i_tr = rf->edges[i].hand_parity == REL_PAR_BIND || rf->edges[i].hand_parity == REL_PAR_TEMP;
                if ((i_tr && !b_tr) || (i_tr == b_tr && rf->edges[i].origin_pos < rf->edges[b].origin_pos)) b = i, b_tr = i_tr;
            }
            if ((parity == REL_PAR_BIND || parity == REL_PAR_TEMP) && !b_tr) return;
            idx = b;
        }
    }
    rf->edges[idx] = (RelEdge){src_slot, dst_slot, src_id, dst_id, rel_unit, rel_facet, parity, arg_ord, scope_id, rf->clock, true};
    if (count_obs) {
        rf->obs_edges_born++;
        if (parity == REL_PAR_FWD) {
            bool has_opp = false;
            for (size_t i = 0; i < rf->n_edges && !has_opp; i++)
                has_opp = rf->edges[i].alive && rf->edges[i].hand_parity == REL_PAR_FWD && rf->edges[i].rel_facet == rel_facet && rf->edges[i].src_id == dst_id && rf->edges[i].dst_id == src_id;
            if (!has_opp) rf->obs_chiral_asym++;
        }
    }
}
void rel_frame_bind_temp(RelFrame *rf, size_t unit, size_t tax_facet, size_t scope_depth, size_t scope_id, bool is_temp, bool count_obs) {
    if (!rf || unit == NONE) return;
    size_t found = NONE, idx = NONE;
    for (size_t i = 0; i < rf->n_slots; i++) {
        if (rf->slots[i].alive && rf->slots[i].unit == unit) { found = i; break; }
        if (!rf->slots[i].alive && idx == NONE) idx = i;
    }
    if (found != NONE) {
        RelSlot *sl = &rf->slots[found];
        sl->tax_facet = tax_facet != NONE ? tax_facet : sl->tax_facet;
        if (scope_depth < sl->scope_depth) sl->scope_depth = scope_depth, sl->scope_id = scope_id;
        sl->hits++, sl->last_pos = rf->clock, sl->is_temp = sl->is_temp || is_temp;
        if (is_temp && rf->clause_last_slot != NONE && rf->clause_last_slot != sl->slot_id)
            for (size_t j = 0; j < rf->n_slots; j++) if (rf->slots[j].alive && rf->slots[j].slot_id == rf->clause_last_slot) {
                rel_frame_add_edge(rf, j, found, rf->clause_last_slot, sl->slot_id, rf->clause_rel_unit, rf->clause_rel_facet, REL_PAR_BIND, sl->arg_ord, scope_id, count_obs); break;
            }
        return;
    }
    if (idx == NONE) {
        size_t lim = res_rel_slot_lim(rf);
        if (rf->n_slots < lim) {
            rf->slots = room_for(rf->slots, &rf->slots_cap, rf->n_slots + 1, sizeof *rf->slots);
            idx = rf->n_slots++;
        } else {
            for (size_t i = 1, b = idx = 0; i < rf->n_slots; i++)
                if (rf->slots[i].hits < rf->slots[b].hits || (rf->slots[i].hits == rf->slots[b].hits && rf->slots[i].last_pos < rf->slots[b].last_pos)) idx = b = i;
        }
    }
    if (!rf->next_slot_id) rf->next_slot_id = 1;
    rf->slots[idx] = (RelSlot){rf->next_slot_id++, unit, tax_facet, scope_depth, scope_id, rf->clock, rf->clock, 1, rf->clause_arg_ord, is_temp, true};
}
size_t rel_frame_close_scope(RelFrame *rf, size_t closed_scope_id, size_t parent_scope_id, size_t parent_depth, size_t *retired_out, size_t *export_kind_out) {
    size_t promoted = 0, retired = 0, exp_kind = export_kind_out ? *export_kind_out : 0;
    if (!rf || !closed_scope_id) { if (retired_out) *retired_out = 0; return 0; }
    for (size_t i = 0; i < rf->n_slots; i++) {
        RelSlot *sl = &rf->slots[i];
        if (!sl->alive || sl->scope_id != closed_scope_id) continue;
        bool cross = false, has_bind = false;
        for (size_t e = 0; e < rf->n_edges; e++) {
            const RelEdge *ed = &rf->edges[e];
            if (!ed->alive || (ed->src_id != sl->slot_id && ed->dst_id != sl->slot_id)) continue;
            if (ed->hand_parity == REL_PAR_BIND) has_bind = true;
            size_t other_id = ed->src_id == sl->slot_id ? ed->dst_id : ed->src_id;
            for (size_t j = 0; j < rf->n_slots && !cross; j++) cross = rf->slots[j].alive && rf->slots[j].slot_id == other_id && rf->slots[j].scope_id != closed_scope_id;
        }
        if (sl->is_temp || cross || has_bind) {
            sl->scope_id = parent_scope_id, sl->scope_depth = parent_depth, promoted++, rf->obs_scope_exports++;
            if (sl->is_temp) exp_kind |= 1;
            if (has_bind) exp_kind |= RES_PAIR;
            if (cross) exp_kind |= RES_QUAD;
        } else {
            sl->alive = false, retired++;
            for (size_t e = 0; e < rf->n_edges; e++) if (rf->edges[e].alive && (rf->edges[e].src_id == sl->slot_id || rf->edges[e].dst_id == sl->slot_id)) rf->edges[e].alive = false;
        }
    }
    if (retired_out) *retired_out = retired;
    if (export_kind_out) *export_kind_out = exp_kind;
    return promoted;
}
static void rel_frame_record(Holarchy *h, size_t unit, size_t cid, bool from_say, bool count_obs) {
    FiberedResonance *r = &h->res;
    RelFrame *rf = &r->frame;
    if (unit == NONE || unit == r->idle_unit) return;
    bool obs = count_obs && !from_say && !h->rollout_probe;
    if (obs) rf->units_seen++;
    rf->clock++;
    if (unit_is_rest(h, unit)) {
        rf->clause_arg_ord = 0, rf->clause_last_slot = rf->clause_rel_unit = rf->clause_rel_facet = NONE, rf->clause_bind_pending = false; return;
    }
    size_t cf = coset_cf_of(&h->cosets, unit);
    if (cf & (CF_SHAPE_OP | CF_BRACKET_OPEN)) {
        rf->clause_bind_pending = true, rf->clause_rel_unit = unit, rf->clause_rel_facet = cid;
        if (rf->clause_last_slot != NONE) rf->clause_arg_ord = 1;
        return;
    }
    if (cf & CF_BRACKET_CLOS) { rf->clause_bind_pending = false; return; }
    if (unit_is_sep(h, unit)) return;
    if (res_unit_closed_class(h, unit)) {
        const CosetAtlas *ca = &h->cosets;
        size_t cnt = res_unit_count(h, unit), cc = coset_of(ca, unit);
        if (((h->units && cnt > (h->units >> (CHAR_BIT - 1))) && cc != NONE && cc < ca->n_cosets && (ca->coset_members[cc] <= 1 || cnt * RES_PAIR >= ca->coset_obs[cc])) || (cf & (CF_CUT_SEP | CF_SPACE))) {
            rf->clause_rel_unit = unit, rf->clause_rel_facet = cid, rf->clause_bind_pending = false;
            if (rf->clause_last_slot != NONE) rf->clause_arg_ord = 1;
            return;
        }
    }
    size_t dep = h->scope_tab.depth, sid = holarchy_scope_current_id(h), prev_id = rf->clause_last_slot, prev_idx = NONE, dst_idx = NONE;
    bool bind_now = rf->clause_bind_pending;
    for (size_t i = 0; i < rf->n_slots; i++) if (rf->slots[i].alive && rf->slots[i].slot_id == prev_id) { prev_idx = i; break; }
    rel_frame_bind_temp(rf, unit, cid, dep, sid, bind_now, obs);
    for (size_t i = 0; i < rf->n_slots; i++) if (rf->slots[i].alive && rf->slots[i].unit == unit) { dst_idx = i; break; }
    if (dst_idx == NONE) return;
    RelSlot *dsl = &rf->slots[dst_idx];
    if (prev_idx != NONE && rf->slots[prev_idx].slot_id != dsl->slot_id) {
        rel_frame_add_edge(rf, prev_idx, dst_idx, rf->slots[prev_idx].slot_id, dsl->slot_id, rf->clause_rel_unit, rf->clause_rel_facet, bind_now ? REL_PAR_BIND : REL_PAR_FWD, dsl->arg_ord, sid, obs);
        rel_frame_add_edge(rf, dst_idx, prev_idx, dsl->slot_id, rf->slots[prev_idx].slot_id, rf->clause_rel_unit, rf->clause_rel_facet, bind_now ? REL_PAR_TEMP : REL_PAR_REV, rf->slots[prev_idx].arg_ord, sid, false);
        if (bind_now && dep) h->scope_tab.frames[dep - 1].export_kind |= RES_PAIR;
    }
    rf->clause_last_slot = dsl->slot_id, rf->clause_bind_pending = false;
}
void rel_frame_seed_unit(Holarchy *h, size_t unit, size_t cid, bool count_obs) { if (h && h->res.enabled) rel_frame_record(h, unit, cid, false, count_obs); }
void rel_frame_free(RelFrame *rf) { if (rf) free(rf->slots), free(rf->edges), memset(rf, 0, sizeof *rf), rf->clause_last_slot = rf->clause_rel_unit = rf->clause_rel_facet = NONE; }
void rel_frame_copy(RelFrame *dst, const RelFrame *src) {
    if (!dst || !src || dst == src) return;
    RelSlot *sbuf = dst->slots; size_t scap = dst->slots_cap;
    RelEdge *ebuf = dst->edges; size_t ecap = dst->edges_cap;
    *dst = *src, dst->slots = sbuf, dst->slots_cap = scap, dst->edges = ebuf, dst->edges_cap = ecap;
    if (src->n_slots) dst->slots = room_for(dst->slots, &dst->slots_cap, src->n_slots, sizeof *dst->slots), memcpy(dst->slots, src->slots, src->n_slots * sizeof *dst->slots);
    if (src->n_edges) dst->edges = room_for(dst->edges, &dst->edges_cap, src->n_edges, sizeof *dst->edges), memcpy(dst->edges, src->edges, src->n_edges * sizeof *dst->edges);
}
void rel_frame_reset_live(RelFrame *rf) { if (rf) rf->n_slots = rf->n_edges = rf->clock = rf->clause_arg_ord = 0, rf->clause_last_slot = rf->clause_rel_unit = rf->clause_rel_facet = NONE, rf->clause_bind_pending = false; }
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
    r->n_anchors = r->anchor_last_idx = 0, r->anchor_last_valid = false;
    rel_frame_reset_live(&r->frame);
    if (!r->ep_len) return;
    bool replay = r->ep_len <= res_max_ep_len(h) && r->n_macro > 1 && r->pin_macro && r->pin_macro_n == r->n_macro && r->w_macro_prior && r->macro_lik_tmp && W;
    size_t *mu_tmp = NULL, ed_base = r->eps_den ? r->eps_den : res_min_eps_den(), prev_u = NONE;
    if (replay) {
        res_scratch_vec(r, r->n_macro), mu_tmp = r->sc_anc_mu;
        memcpy(mu_tmp, r->w_macro_prior, r->n_macro * sizeof *mu_tmp), memcpy(r->pin_macro, r->w_macro_prior, r->n_macro * sizeof *r->pin_macro);
    }
    for (size_t i = 0; i < r->ep_len; i++) {
        size_t u = r->ep_units[i];
        bool is_anc = res_anchor_record(h, u);
        rel_frame_record(h, u, coset_of(&h->cosets, u), false, false);
        if (replay && r->n_sheets > 1 && u != r->idle_unit && !unit_is_sep(h, u) && !unit_is_rest(h, u) && u < t->n_sym && !macro_is_neutral(r, u) && prev_u != u) {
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
static size_t res_unseen_proxy(const Holarchy *h, size_t unit) {
    const Level *L = &h->lv[0];
    const FiberedResonance *r = &h->res;
    if (unit >= L->n_units || !L->unit_node[unit]) return NONE;
    for (size_t z = L->runs.node[L->unit_node[unit]].parent; z; z = L->runs.node[z].parent) {
        size_t pu = L->runs.node[z].n;
        if (pu != NONE && pu < h->hold.n_sym && pu < r->n_units && r->macro_u_row && r->macro_u_row[pu] != NONE) return pu;
    }
    return NONE;
}
void resonance_observe_unit(Holarchy *h, size_t unit, bool from_say) {
    if (!h || !h->n || !h->res.enabled || !h->res.built) return;
    FiberedResonance *r = &h->res;
    size_t W = h->lv[0].m.wave;
    r->up_ord_n = r->up_str_n = r->up_ord_tot = r->up_str_tot = 0, r->up_cached = false;
    bool is_anc = !from_say && res_anchor_record(h, unit);
    rel_frame_record(h, unit, h->coset_last != NONE ? h->coset_last : coset_of(&h->cosets, unit), from_say, true);
    if (r->n_sheets > 1 && h->hold.cls && r->n_sheets <= h->hold.n_cls && unit != r->idle_unit && unit < h->lv[0].n_units) {
        const Hold *t = &h->hold;
        bool seen_u = unit < t->n_sym;
        size_t eff_u = seen_u ? unit : res_unseen_proxy(h, unit);
        size_t fp_sym = (eff_u == NONE) ? unit_first_sym(h, unit) : NONE;
        size_t fp = (fp_sym != NONE && fp_sym < h->lv[0].m.port_of_len && h->lv[0].m.port_of[fp_sym] < r->n_ports) ? h->lv[0].m.port_of[fp_sym] : NONE;
        size_t prev_u = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE, ed_base = r->eps_den ? r->eps_den : res_min_eps_den();
        bool at_wall = seen_u && prev_u != NONE && prev_u < t->n_sym && t->past.sides.joint && hold_wall(t, prev_u, unit), is_sep_u = unit_is_sep(h, unit), dup = false;
        for (size_t k = 0; k < RES_QUAD && k < r->ep_len && !dup; k++) dup = r->ep_units[r->ep_len - 1 - k] == unit;
        if (!from_say) r->prompt_anchored = false, r->poison_run = 0, r->inh_loss_q16 = 0, r->fresh_loss_q16 = 0;
        else if (!r->prompt_anchored) {
            if (r->mu_prompt) memcpy(r->mu_prompt, r->mu_unit, r->n_sheets * sizeof *r->mu_prompt);
            if (r->mu_macro_prompt && r->mu_macro && r->n_macro) memcpy(r->mu_macro_prompt, r->mu_macro, r->n_macro * sizeof *r->mu_macro_prompt);
            if (r->pin_macro && r->mu_macro && r->pin_macro_n == r->n_macro && !r->n_anchors) memcpy(r->pin_macro, r->mu_macro, r->n_macro * sizeof *r->pin_macro);
            r->prompt_anchored = true, r->poison_run = 0, r->inh_loss_q16 = 0, r->fresh_loss_q16 = 0;
        }
        size_t ed_eff = at_wall ? ed_base : (ed_base << 1), ed_m = ed_eff > res_max_eps_den() ? ed_eff : res_max_eps_den();
        bool has_pin = ((from_say && r->prompt_anchored) || (!from_say && r->n_anchors != 0)) && r->n_macro > 1 && r->pin_macro && r->pin_macro_n == r->n_macro && W;
        bool locked = has_pin && res_macro_locked(r, r->pin_macro[res_argmax(r->pin_macro, r->n_macro)]);
        bool m_neu = r->n_macro > 1 && eff_u != NONE && macro_is_neutral(r, eff_u), poison = false;
        if (from_say && locked && !is_sep_u && !unit_is_rest(h, unit) && !m_neu && eff_u != NONE && r->macro_lik && r->macro_u_row && eff_u < r->n_units && r->macro_u_row[eff_u] != NONE) {
            const unsigned short *row = r->macro_lik + r->macro_u_row[eff_u] * r->n_macro;
            ResWide msup = 0, fsup = 0;
            for (size_t mm = 0; mm < r->n_macro; mm++) msup += (ResWide)r->pin_macro[mm] * row[mm], fsup += (ResWide)r->mu_macro[mm] * row[mm];
            size_t si = (size_t)((msup << res_doob_sh()) / (ResWide)W), sf = (size_t)((fsup << res_doob_sh()) / (ResWide)W);
            poison = si < ((size_t)1 << (HOLD_FRACTION - (CHAR_BIT >> 1)));
            if (!h->rollout_probe) {
                size_t l_i = hold_lg(si ? si : 1), l_f = hold_lg(sf ? sf : 1);
                if (l_f > l_i) r->inh_loss_q16 += l_f - l_i;
                else if (l_i > l_f) r->fresh_loss_q16 += l_i - l_f;
                size_t mn = r->inh_loss_q16 < r->fresh_loss_q16 ? r->inh_loss_q16 : r->fresh_loss_q16;
                r->inh_loss_q16 -= mn, r->fresh_loss_q16 -= mn;
            }
        }
        if (poison) { r->poison_run++; if (!h->rollout_probe) r->poison_events++; }
        else if (!is_sep_u && !m_neu) r->poison_run = 0;
        if (!poison && !is_sep_u && !dup && !(m_neu && (locked || r->n_anchors)) && (eff_u != NONE || fp != NONE)) {
            res_scratch_vec(r, r->n_sheets);
            if (eff_u != NONE && eff_u < t->n_sym)
                for (size_t b = 0; b < r->n_sheets; b++) r->sc_lik[b] = sat_sheet(hold_ratio_q16(t, b, eff_u));
            else if (r->p_sheet_first && r->p_glob_first)
                for (size_t b = 0; b < r->n_sheets; b++) r->sc_lik[b] = sat_sheet(tilt_ratio_q16(r->p_sheet_first[b * r->n_ports + fp], r->p_glob_first[fp]));
            vec_carry_step(r, (locked || r->n_anchors) && r->mu_prompt ? r->mu_prompt : r->w_prior, r->n_sheets, ed_eff, r->mu_unit, r->sc_lik, W, r->mu_unit);
            if (!from_say && r->mu_prompt) memcpy(r->mu_prompt, r->mu_unit, r->n_sheets * sizeof *r->mu_prompt);
        }
        if (!poison && !is_sep_u && !unit_is_rest(h, unit) && !m_neu && r->n_macro > 1 && r->mu_macro && r->macro_lik_tmp && prev_u != unit && (eff_u != NONE || fp != NONE)) {
            res_scratch_vec(r, r->n_macro);
            memcpy(r->sc_anc_mu, r->mu_macro, r->n_macro * sizeof *r->sc_anc_mu);
            if (eff_u != NONE && eff_u < r->n_units && r->macro_u_row && r->macro_u_row[eff_u] != NONE)
                macro_unit_liks(r, eff_u, r->macro_lik_tmp);
            else if (fp != NONE && r->p_macro_first && r->p_glob_first)
                for (size_t mm = 0; mm < r->n_macro; mm++) r->macro_lik_tmp[mm] = sat_macro(tilt_ratio_q16(r->p_macro_first[mm * r->n_ports + fp], r->p_glob_first[fp]));
            else macro_unit_liks(r, eff_u != NONE ? eff_u : unit, r->macro_lik_tmp);
            vec_carry_step(r, locked ? r->pin_macro : r->w_macro_prior, r->n_macro, ed_m, r->mu_macro, r->macro_lik_tmp, W, r->mu_macro);
            (void)res_update_turn_gamma(r, r->sc_anc_mu, r->mu_macro, r->n_macro);
            if (!from_say && r->pin_macro && r->pin_macro_n == r->n_macro && (!r->n_anchors || is_anc)) {
                if (!r->n_anchors) memcpy(r->pin_macro, r->mu_macro, r->n_macro * sizeof *r->pin_macro);
                else vec_carry_step(r, r->w_macro_prior, r->n_macro, ed_m, r->pin_macro, r->macro_lik_tmp, W, r->pin_macro);
                if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, r->pin_macro, r->n_macro * sizeof *r->mu_macro_prompt);
            }
            if (r->pin_macro && r->pin_macro_n == r->n_macro) {
                size_t hm = res_millman_meet_q16(r->mu_macro, r->pin_macro, r->n_macro, W);
                r->last_h_meet_q16 = hm;
                if (!h->rollout_probe) res_millman_observe(r, MILL_MACRO_PIN, hm);
            }
        }
        if (poison && at_wall && r->n_macro > 1 && r->pin_macro && r->pin_macro_n == r->n_macro && r->macro_lik_tmp) {
            if (r->ablate_turn_damp) {
                if (r->poison_run >= CHAR_BIT)
                    macro_unit_liks(r, unit, r->macro_lik_tmp), vec_carry_step(r, r->w_macro_prior, r->n_macro, ed_m, r->pin_macro, r->macro_lik_tmp, W, r->pin_macro);
            } else {
                size_t one_q = (size_t)1 << HOLD_FRACTION;
                size_t ed_d = ed_m + (size_t)(((ResWide)ed_m * (one_q - (r->gamma_turn_q16 >> 1))) >> HOLD_FRACTION);
                macro_unit_liks(r, unit, r->macro_lik_tmp);
                vec_carry_step(r, r->w_macro_prior, r->n_macro, ed_d ? ed_d : 1, r->pin_macro, r->macro_lik_tmp, W, r->pin_macro);
            }
        }
        if (r->mu_live) memcpy(r->mu_live, r->mu_unit, r->n_sheets * sizeof *r->mu_live);
        r->emp_obs++;
        size_t cur_sh = res_argmax(r->mu_live, r->n_sheets);
        if (cur_sh != r->last_sheet) r->sheet_switches++, r->emp_sw++, r->last_sheet = cur_sh;
    }
    if (unit != r->idle_unit) {
        size_t cap = res_max_ep_len(h);
        if (r->ep_len >= cap) {
            size_t drop = r->ep_len - cap + 1;
            memmove(r->ep_units, r->ep_units + drop, (r->ep_len - drop) * sizeof *r->ep_units), r->ep_len -= drop;
        }
        r->ep_units = room_for(r->ep_units, &r->ep_cap, r->ep_len + 1, sizeof *r->ep_units), r->ep_units[r->ep_len++] = unit, r->target_dirty = true;
    }
}

/* ---- Stage A.1: Shared upper collection (L1/L2/L3+/Phrase/Anchors/Quotient) ---- */
typedef struct {
    const Holarchy *h;
    size_t level, cur_node[CHAR_BIT], lv2_scale, wave, last_u;
    size_t *ord_u, *ord_c, *ord_k, ord_n, ord_cap, *str_u, *str_c, *str_k, str_n, str_cap;
    ResWide ord_tot, str_tot;
} UpCollect;

static void up_topk_add(size_t *us, size_t *cs, size_t *ks, size_t *pn, size_t cap, size_t u0, size_t cells, size_t key) {
    size_t n = *pn;
    for (size_t i = 0; i < n; i++) if (us[i] == u0) { cs[i] += cells, ks[i] += key; return; }
    if (n < cap) us[n] = u0, cs[n] = cells, ks[n] = key, *pn = n + 1;
    else { size_t mi = 0; for (size_t i = 1; i < n; i++) if (ks[i] < ks[mi]) mi = i; if (key > ks[mi]) us[mi] = u0, cs[mi] = cells, ks[mi] = key; }
}
static bool up_align_walk(const Holarchy *h, size_t sym_lv, size_t u_sym, const size_t *cur_node, size_t *raw_first) {
    if (!sym_lv) {
        const Level *L0 = &h->lv[0];
        if (u_sym >= L0->n_units || !L0->unit_node[u_sym]) return false;
        if (*raw_first == NONE) *raw_first = u_sym;
        return true;
    }
    const Level *Lk = &h->lv[sym_lv];
    if (u_sym >= Lk->n_units || !Lk->unit_node[u_sym]) return false;
    size_t want = (cur_node && sym_lv < CHAR_BIT) ? cur_node[sym_lv] : 0, leaf = Lk->unit_node[u_sym], len = 0;
    for (size_t z = leaf; z; z = Lk->runs.node[z].parent) { len++; if (Lk->runs.node[z].parent == want) break; if (want && !Lk->runs.node[z].parent) return false; }
    if (!len) return false;
    size_t take = len < SPAN_PLACES ? len : SPAN_PLACES, syms[SPAN_PLACES], k = 0;
    for (size_t z = leaf; k < len; z = Lk->runs.node[z].parent, k++) if (len - 1 - k < take) syms[len - 1 - k] = Lk->runs.node[z].sym;
    return up_align_walk(h, sym_lv - 1, syms[0], cur_node, raw_first);
}
static void up_collect_cb(void *ctx, size_t v, size_t unit, size_t cells) {
    UpCollect *uc = ctx;
    if (!cells) return;
    size_t u0 = unit;
    if (uc->level >= RES_PAIR) {
        size_t raw_first = NONE;
        if (!up_align_walk(uc->h, uc->level - 1, unit, uc->cur_node, &raw_first)) return;
        u0 = raw_first;
        if (uc->lv2_scale < uc->wave && !(cells = (size_t)(((ResWide)cells * uc->lv2_scale) / uc->wave))) return;
    }
    const Level *L0 = &uc->h->lv[0];
    if (u0 >= L0->n_units || !L0->unit_node[u0]) return;
    size_t mf = macro_sheet_factor(&uc->h->res, u0, uc->wave), key = (size_t)(((ResWide)cells * mf) >> HOLD_FRACTION);
    if (!key) key = 1;
    if (v == NONE) {
        if (u0 == uc->last_u || u0 == uc->h->res.idle_unit || unit_is_sep(uc->h, u0)) return;
        uc->str_tot += cells, up_topk_add(uc->str_u, uc->str_c, uc->str_k, &uc->str_n, uc->str_cap, u0, cells, key);
    } else {
        uc->ord_tot += cells, up_topk_add(uc->ord_u, uc->ord_c, uc->ord_k, &uc->ord_n, uc->ord_cap, u0, cells, key);
    }
}
typedef struct {
    const Holarchy *h;
    size_t K;
    ResWide *cells, tot;
} CosetVisit;

static void coset_visit_cb(void *ctx, size_t v, size_t unit, size_t cells) {
    (void)v;
    CosetVisit *cv = ctx;
    if (!cells) return;
    if (unit < cv->K) cv->cells[unit] += cells, cv->tot += cells;
    else if (cv->h && unit - cv->K < cv->h->scope_tab.n_portals) {
        size_t oc = cv->h->scope_tab.portals[unit - cv->K].dom_facet;
        if (oc < cv->K) cv->cells[oc] += cells, cv->tot += cells;
    }
}
static size_t res_query_coset_wave(Holarchy *h, size_t pending_u, size_t *q_out) {
    FiberedResonance *r = &h->res;
    const CosetAtlas *ca = &h->cosets;
    size_t K = ca->n_cosets, W = h->lv[0].m.wave;
    if (K <= 1 || !W || !r->p_coset_prior || h->coset_m.n_ports <= 1 || h->coset_m.laid.card) return 0;
    size_t pcid = NONE;
    if (pending_u != NONE && pending_u != r->idle_unit) {
        size_t lctx[RES_PAIR], nl = 0;
        for (size_t i = r->ep_len; i > 0 && nl < RES_PAIR; i--) if (r->ep_units[i - 1] != r->idle_unit && r->ep_units[i - 1] != pending_u) lctx[nl++] = r->ep_units[i - 1];
        if (nl == RES_PAIR) { size_t t = lctx[0]; lctx[0] = lctx[1], lctx[1] = t; }
        pcid = coset_assign_phase_online(ca, pending_u, lctx, nl, NULL, 0, NULL, 0);
    }
    res_scratch_vec(r, K); ResWide *acc = r->sc_vec_mt; memset(acc, 0, K * sizeof *acc);
    CosetVisit cv = {.K = K, .cells = acc}; (void)simplex_visit_after(&h->coset_m, pcid, false, false, coset_visit_cb, &cv);
    ResWide base_tot = cv.tot; const ScopeTable *st_tab = &h->scope_tab;
    if (!r->ablate_scope && h->scope_m.n_ports > 1 && !h->scope_m.laid.card && st_tab->len) {
        size_t suf[SCOPE_BUF_CAP], slen = 0, dr = pending_u != NONE ? holarchy_unit_delim(h, pending_u) : 0, dm = h->scope_m.deep_most ? h->scope_m.deep_most : CHAR_BIT;
        bool condensed = false;
        if (dr && !(dr & 1)) {
            size_t let = (dr >> 1) - 1;
            for (size_t j = st_tab->depth; j-- > 0; ) if (st_tab->frames[j].open_let == let) {
                size_t pos = st_tab->frames[j].open_pos, st = pos > dm ? pos - dm : 0, pidx = 0;
                for (size_t i = st; i < pos && slen + 1 < SCOPE_BUF_CAP; i++) suf[slen++] = st_tab->buf[i];
                for (size_t p = 0; p < st_tab->n_portals; p++) if (st_tab->portals[p].let == let) { pidx = p; break; }
                if (pidx < st_tab->n_portals) suf[slen++] = K + pidx, condensed = true;
                break;
            }
        }
        if (!condensed) {
            for (size_t i = st_tab->len > dm ? st_tab->len - dm : 0; i < st_tab->len && slen + 1 < SCOPE_BUF_CAP; i++) { suf[slen++] = st_tab->buf[i]; condensed |= st_tab->buf[i] >= K; }
            if (condensed && pcid != NONE) suf[slen++] = pcid;
        }
        if (condensed && slen >= RES_PAIR) {
            CosetVisit sv = {.h = h, .K = K, .cells = acc}; (void)simplex_visit_seq(&h->scope_m, suf, slen, false, coset_visit_cb, &sv);
            if (sv.tot > base_tot) base_tot = sv.tot;
            cv.tot += sv.tot;
            if (!h->rollout_probe) res_millman_observe(r, MILL_L0_SCOPE, (size_t)(((ResWide)sv.tot << HOLD_FRACTION) / (cv.tot ? cv.tot : 1)));
        }
    }
    if (!cv.tot) { memcpy(q_out, r->p_coset_prior, K * sizeof *q_out); return 0; }
    size_t match = base_tot > (ResWide)W ? W : (size_t)base_tot, rem = W > match ? W - match : 0;
    for (size_t c = 0; c < K; c++) acc[c] = ((acc[c] * (ResWide)match) / cv.tot) * W + (ResWide)rem * r->p_coset_prior[c];
    res_apportion(acc, K, W, q_out); for (size_t c = 0; c < K; c++) if (!q_out[c]) q_out[c] = 1;
    return match;
}
/* Single-chart scaling (gc_single_chart: zero sheet*macro self-squaring) + non-space-conserving quotient fiber lift. */
static void res_scale_pool(const Holarchy *h, size_t *us, size_t *cs, size_t n, const size_t *q_cos, size_t W) {
    const FiberedResonance *r = &h->res; size_t one_q = (size_t)1 << HOLD_FRACTION, K = h->cosets.n_cosets;
    bool has_m = !r->ablate_basin && r->n_macro > 1 && r->mu_macro && r->macro_lik, has_q = q_cos && r->p_coset_prior && K > 1;
    if (!has_m && !has_q) return;
    ResWide pre_ns = 0, post_ns = 0;
    for (size_t k = 0; k < n; k++) {
        size_t u0 = us[k]; if (u0 == r->idle_unit) continue;
        size_t base_c = (size_t)(((ResWide)cs[k] * (has_m ? sat_sheet(macro_sheet_factor(r, u0, W)) : one_q)) >> HOLD_FRACTION);
        if (!base_c) base_c = 1; pre_ns += base_c;
        if (has_q) {
            size_t cid = coset_of(&h->cosets, u0);
            if (cid != NONE && cid < K && r->p_coset_prior[cid]) {
                size_t qc = (size_t)(((ResWide)base_c * sat_cap((size_t)(((ResWide)q_cos[cid] << HOLD_FRACTION) / r->p_coset_prior[cid]), one_q, RES_QUAD)) >> HOLD_FRACTION);
                base_c = qc ? qc : 1;
            }
        }
        cs[k] = base_c, post_ns += base_c;
    }
    if (has_q && pre_ns && post_ns) for (size_t k = 0; k < n; k++) if (us[k] != r->idle_unit) { size_t nv = (size_t)(((ResWide)cs[k] * pre_ns) / post_ns); cs[k] = nv ? nv : 1; }
}
static size_t res_laid_visit_seq(const Simplex *s, const size_t *seq, size_t len, FaceVisit visit, void *ctx) {
    if (!s || !visit || s->n_ports <= 1 || !len) return 0;
    if (!s->laid.card) return simplex_visit_seq(s, seq, len, false, visit, ctx);
    size_t cap = res_up_cand_cap(), take = len < SPAN_PLACES ? len : SPAN_PLACES, pseq[SPAN_PLACES], pl = 0;
    for (size_t i = len - take; i < len; i++) if (seq[i] < s->port_of_len && s->port_of[seq[i]] != NONE) pseq[pl++] = s->port_of[seq[i]];
    if (!pl) return 0;
    Card *card = s->laid.card; MomentOps o = s->laid.o;
    size_t *out_p = nought(cap + 1, sizeof *out_p), *out_c = nought(cap + 1, sizeof *out_c);
    o.stage_at = card_alloc(card, pl * sizeof(size_t)), o.stage_e = card_alloc(card, (cap + 1) * sizeof(size_t)), o.stage_f = card_alloc(card, (cap + 1) * sizeof(size_t));
    o.from = pl, o.to = cap, o.np = o.ports = s->n_ports, o.n_v = s->n_v;
    card_put(card, o.stage_at, pseq, pl * sizeof(size_t)), card_run(card, "simplex_moment_outgoing", 1, (void *[]){&o});
    card_get(card, out_p, o.stage_e, (cap + 1) * sizeof(size_t)), card_get(card, out_c, o.stage_f, (cap + 1) * sizeof(size_t));
    card_free(card, o.stage_at), card_free(card, o.stage_e), card_free(card, o.stage_f);
    size_t n = out_p[cap] <= cap ? out_p[cap] : cap, tot = 0;
    for (size_t i = 0; i < n; i++) if (out_p[i] < s->n_ports && out_c[i]) visit(ctx, 1, s->port_sym[out_p[i]], out_c[i]), tot += out_c[i];
    return free(out_p), free(out_c), tot;
}
typedef struct { UpCollect *uc; Holarchy *h; size_t hits; } QLiftCtx;
static void q_lift_cb(void *ctx, size_t v, size_t qsym, size_t cells) {
    (void)v; QLiftCtx *ql = ctx; Holarchy *h = ql->h; UpCollect *uc = ql->uc;
    if (!cells || (uc->lv2_scale < uc->wave && !(cells = (size_t)(((ResWide)cells * uc->lv2_scale) / uc->wave)))) return;
    size_t tag = q_tag(qsym), val = q_val(qsym); const Level *L0 = &h->lv[0];
    if (tag == Q_TAG_LIT) {
        size_t u0 = val < h->q_lit_n ? h->q_lit_unit[val] : NONE;
        if (u0 < L0->n_units && L0->unit_node[u0] && u0 != uc->last_u) {
            size_t key = (size_t)(((ResWide)cells * macro_sheet_factor(&h->res, u0, uc->wave)) >> HOLD_FRACTION);
            uc->ord_tot += cells, up_topk_add(uc->ord_u, uc->ord_c, uc->ord_k, &uc->ord_n, uc->ord_cap, u0, cells, key ? key : 1), ql->hits++;
        }
        return;
    }
    size_t cid = tag == Q_TAG_FACET ? val : (tag == Q_TAG_PORTAL && val < h->scope_tab.n_portals ? h->scope_tab.portals[val].ret_class : NONE);
    const CosetAtlas *ca = &h->cosets;
    if (cid == NONE || cid >= ca->n_cosets || !ca->coset_obs[cid]) return;
    for (size_t e = ca->emit_off[cid], em = 0; e < ca->emit_off[cid + 1] && em < CHAR_BIT; e++) {
        size_t u0 = ca->emit_unit[e];
        if (u0 >= L0->n_units || !L0->unit_node[u0] || u0 == uc->last_u || u0 == h->res.idle_unit) continue;
        size_t wu = (size_t)(((ResWide)cells * ca->emit_cnt[e]) / ca->coset_obs[cid]); if (!wu) wu = 1;
        size_t key = (size_t)(((ResWide)wu * macro_sheet_factor(&h->res, u0, uc->wave)) >> HOLD_FRACTION);
        uc->ord_tot += wu, up_topk_add(uc->ord_u, uc->ord_c, uc->ord_k, &uc->ord_n, uc->ord_cap, u0, wu, key ? key : 1), em++, ql->hits++;
    }
}

static void res_collect_upper(Holarchy *h, size_t pending_u, bool sep_only, bool l1_depth1,
                              const size_t *q_cos, size_t q_match, UpCollect *uc) {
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
    size_t live_cur[CHAR_BIT] = {0};
    for (size_t k = 1; k < h->n && k < CHAR_BIT; k++) live_cur[k] = h->lv[k].places[h->here].at;
    size_t at1 = live_cur[1], cur1 = pending_u != NONE ? runs_find(&h->lv[1].runs, at1, pending_u) : at1;
    size_t p_node = pending_u != NONE ? runs_find(&h->lv[1].runs, 0, pending_u) : NONE;
    if (!r->ablate_lv2 && h->n > RES_PAIR) {
        const Level *L1 = &h->lv[1];
        const Simplex *up2 = &h->lv[RES_PAIR].m;
        size_t sc2 = uc->ord_tot < (ResWide)W ? W - (size_t)uc->ord_tot : 0;
        if (sc2 && up2->n_ports > 1) {
            uc->level = RES_PAIR, uc->lv2_scale = sc2, memcpy(uc->cur_node, live_cur, sizeof live_cur);
            if (h->lv[RES_PAIR].quotient_ports) {
                size_t qseq[SCOPE_BUF_CAP], qlen = 0;
                for (size_t i = 0; i < h->q_ctx_len && qlen + 1 < SCOPE_BUF_CAP; i++) qseq[qlen++] = h->q_ctx_buf[i];
                if (pending_u != NONE && pending_u != r->idle_unit) {
                    size_t pq = holarchy_quot_sym(h, pending_u, NONE);
                    if (pq != NONE && (!qlen || qseq[qlen - 1] != pq)) qseq[qlen++] = pq;
                }
                if (qlen) {
                    QLiftCtx ql = {.uc = uc, .h = h, .hits = 0};
                    (void)res_laid_visit_seq(up2, qseq, qlen, q_lift_cb, &ql);
                    if (ql.hits && !h->rollout_probe) h->quot_stats.q_l2_ablate_hit++;
                }
            } else if (up2->laid.card) {
                size_t sseq[RES_PAIR], sl = 0;
                if (at1 && L1->runs.node[at1].n < L1->n_units) sseq[sl++] = L1->runs.node[at1].n;
                if (cur1 != NONE && cur1 != at1 && L1->runs.node[cur1].n < L1->n_units) sseq[sl++] = L1->runs.node[cur1].n;
                if (sl) (void)res_laid_visit_seq(up2, sseq, sl, up_collect_cb, uc);
            } else if (cur1 != NONE) {
                uc->cur_node[1] = cur1, (void)simplex_visit_after(up2, NONE, false, false, up_collect_cb, uc);
                if (cur1 && L1->runs.node[cur1].n < L1->n_units) uc->cur_node[1] = 0, (void)simplex_visit_after(up2, L1->runs.node[cur1].n, false, false, up_collect_cb, uc);
            } else if (at1 && L1->runs.node[at1].n < L1->n_units)
                uc->cur_node[1] = p_node != NONE ? p_node : 0, (void)simplex_visit_after(up2, L1->runs.node[at1].n, false, false, up_collect_cb, uc);
        }
    }
    for (size_t lv = RES_TRIPLE; !r->ablate_lv3 && lv < h->n && lv < CHAR_BIT; lv++) {
        const Simplex *upl = &h->lv[lv].m;
        if (upl->n_ports <= 1) continue;
        size_t at_prev = live_cur[lv - 1];
        bool prev_u_ok = at_prev && h->lv[lv - 1].runs.node[at_prev].n < h->lv[lv - 1].n_units;
        bool adv3_ok = lv == RES_TRIPLE && at1 && h->lv[1].runs.node[at1].n < h->lv[1].n_units;
        size_t resid = uc->ord_tot < (ResWide)W ? W - (size_t)uc->ord_tot : 0;
        size_t scl = (size_t)(((ResWide)resid * res_cum_tpow_q16(h, lv)) >> HOLD_FRACTION);
        if (!scl) continue;
        uc->level = lv, uc->lv2_scale = scl, memcpy(uc->cur_node, live_cur, sizeof live_cur);
        uc->cur_node[1] = cur1 != NONE ? cur1 : (p_node != NONE ? p_node : 0);
        if (upl->laid.card) {
            if (prev_u_ok) {
                size_t pu = h->lv[lv - 1].runs.node[at_prev].n;
                if (h->lv[lv].quotient_ports) {
                    QLiftCtx ql = {.uc = uc, .h = h, .hits = 0};
                    (void)res_laid_visit_seq(upl, &pu, 1, q_lift_cb, &ql);
                } else (void)res_laid_visit_seq(upl, &pu, 1, up_collect_cb, uc);
            }
            continue;
        }
        (void)simplex_visit_after(upl, NONE, false, false, up_collect_cb, uc);
        if (prev_u_ok) {
            for (size_t z = 1; z < lv; z++) uc->cur_node[z] = 0;
            (void)simplex_visit_after(upl, h->lv[lv - 1].runs.node[at_prev].n, false, false, up_collect_cb, uc);
        }
        if (adv3_ok) {
            size_t at2_adv = runs_find(&h->lv[RES_PAIR].runs, at_prev, h->lv[1].runs.node[at1].n);
            if (at2_adv != NONE) {
                memcpy(uc->cur_node, live_cur, sizeof live_cur), uc->cur_node[RES_PAIR] = at2_adv, uc->cur_node[1] = p_node != NONE ? p_node : 0;
                (void)simplex_visit_after(upl, NONE, false, false, up_collect_cb, uc);
                if (h->lv[RES_PAIR].runs.node[at2_adv].n < h->lv[RES_PAIR].n_units)
                    uc->cur_node[RES_PAIR] = uc->cur_node[1] = 0, (void)simplex_visit_after(upl, h->lv[RES_PAIR].runs.node[at2_adv].n, false, false, up_collect_cb, uc);
            }
        }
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
    /* Wire 2: Zero-shot closed-class quotient emission from enriched cosets when literal L1 misses. */
    if (q_cos && q_match >= (W >> RES_PAIR) && !r->ablate_coset && r->p_coset_prior && h->cosets.n_cosets > 1 && uc->ord_tot < (ResWide)W) {
        const CosetAtlas *ca = &h->cosets;
        size_t K = ca->n_cosets, resid = (size_t)(((ResWide)(W - (size_t)uc->ord_tot) * q_match) / W) >> RES_PAIR;
        if (resid) {
            size_t tc[CHAR_BIT], tw[CHAR_BIT], ntc = 0;
            for (size_t c = 0; c < K; c++) {
                if (q_cos[c] <= r->p_coset_prior[c] || ca->emit_off[c + 1] <= ca->emit_off[c]) continue;
                size_t w = q_cos[c];
                if (ntc < CHAR_BIT) tc[ntc] = c, tw[ntc] = w, ntc++;
                else { size_t mi = 0; for (size_t j = 1; j < CHAR_BIT; j++) if (tw[j] < tw[mi]) mi = j; if (w > tw[mi]) tc[mi] = c, tw[mi] = w; }
            }
            for (size_t i = 0; i < ntc; i++) {
                size_t c = tc[i], obs = ca->coset_obs[c] ? ca->coset_obs[c] : 1, emitted = 0;
                size_t cmass = (size_t)(((ResWide)resid * q_cos[c]) / W);
                if (!cmass) continue;
                for (size_t e = ca->emit_off[c]; e < ca->emit_off[c + 1] && emitted < CHAR_BIT; e++) {
                    if (ca->emit_cnt[e] * CHAR_BIT < obs) break; /* closed-class member only: P(u|c) >= 1/8 */
                    size_t u0 = ca->emit_unit[e];
                    if (u0 >= L->n_units || !L->unit_node[u0] || u0 == r->idle_unit || u0 == last_u || ep_closes_cycle(r->ep_units, r->ep_len, u0)) continue;
                    size_t wu = (size_t)(((ResWide)cmass * ca->emit_cnt[e]) / obs);
                    if (!wu) wu = 1;
                    size_t key = (size_t)(((ResWide)wu * sat_sheet(macro_sheet_factor(r, u0, W))) >> HOLD_FRACTION);
                    uc->str_tot += wu, up_topk_add(uc->str_u, uc->str_c, uc->str_k, &uc->str_n, uc->str_cap, u0, wu, key ? key : 1);
                    emitted++;
                }
            }
        }
    }
    /* Layer 2: Chiral edge-factorized RelFrame scoring (8x = 3 full bits margin across t=1..63). */
    RelFrame *rf = &r->frame;
    bool after_move = pending_u != NONE || last_u == NONE || unit_is_sep(h, last_u) || unit_is_rest(h, last_u) || res_unit_closed_class(h, last_u);
    if (!r->ablate_slots && (after_move || rf->n_edges) && q_cos && q_match >= (W >> RES_PAIR) && !r->ablate_coset && r->p_coset_prior && h->cosets.n_cosets > 1 && rf->n_slots) {
        const CosetAtlas *ca = &h->cosets;
        size_t K = ca->n_cosets, prev_cid = (pending_u != NONE && pending_u != r->idle_unit) ? coset_of(ca, pending_u) : h->coset_last;
        size_t anc_id = rf->clause_last_slot, rel_fac = rf->clause_rel_facet;
        bool pend_bind = rf->clause_bind_pending ||
                         (pending_u != NONE && (coset_cf_of(ca, pending_u) & (CF_SHAPE_OP | CF_BRACKET_OPEN)));
        size_t q_par = (anc_id != NONE && (rf->clause_arg_ord || pend_bind)) ? REL_PAR_FWD : REL_PAR_REV;
        size_t alive_n = 0;
        for (size_t i = 0; i < rf->n_slots; i++) if (rf->slots[i].alive) alive_n++;
        ResWide open_q = 0, sw_tot = 0;
        res_scratch_sw(r, rf->n_slots);
        ResWide *sw = r->sc_sw;
        for (size_t c = 0; c < K; c++) if (ca->coset_obs[c] && ca->coset_members[c] >= CHAR_BIT) {
            size_t cl = 0;
            for (size_t e = ca->emit_off[c]; e < ca->emit_off[c + 1] && ca->emit_cnt[e] * CHAR_BIT >= ca->coset_obs[c]; e++) cl += ca->emit_cnt[e];
            if (ca->coset_obs[c] > cl) open_q += ((ResWide)q_cos[c] * (ca->coset_obs[c] - cl)) / ca->coset_obs[c];
        }
        size_t slot_mass = alive_n ? (size_t)((((open_q * (ResWide)q_match) / W) * alive_n) / (alive_n + RES_QUAD)) : 0;
        if (slot_mass && !h->rollout_probe) rf->obs_role_queries++;
        bool any_hit = false;
        size_t cur_dep = h->scope_tab.depth, cur_sid = holarchy_scope_current_id(h);
        for (size_t i = 0; slot_mass && i < rf->n_slots; i++) {
            const RelSlot *sl = &rf->slots[i];
            sw[i] = 0;
            if (!sl->alive || sl->unit == last_u || sl->unit >= L->n_units || !L->unit_node[sl->unit] || ep_closes_cycle(r->ep_units, r->ep_len, sl->unit)) continue;
            size_t age = rf->clock > sl->last_pos ? rf->clock - sl->last_pos : 1;
            /* Log-age retention keeps early-clause role/var bindings causally alive through t=1..63. */
            size_t age_eff = (sl->is_temp || sl->scope_id == cur_sid) ? (hold_places(age + 1) + 1) : (hold_places(age + 1) + RES_PAIR);
            ResWide w = ((ResWide)sl->hits << HOLD_FRACTION) / (ResWide)age_eff;
            if (sl->scope_depth <= cur_dep + 1) w <<= 1;
            if (sl->tax_facet < K && r->p_coset_prior[sl->tax_facet])
                w = (w * sat_cap(q_cos[sl->tax_facet], r->p_coset_prior[sl->tax_facet], RES_QUAD)) >> HOLD_FRACTION;
            /* Chiral edge-factorized scoring: 4x exact (anchor, rel_facet, parity), 2x orientation, 0.5x opposite-role collision. */
            size_t edge_bonus = 0;
            for (size_t e = 0; e < rf->n_edges; e++) {
                const RelEdge *ed = &rf->edges[e];
                if (!ed->alive) continue;
                bool is_dst = ed->dst_id == sl->slot_id, is_src = ed->src_id == sl->slot_id;
                if (!is_dst && !is_src) continue;
                bool fac_ok = (ed->rel_facet == rel_fac) || pend_bind;
                if (ed->hand_parity == REL_PAR_BIND && is_dst) {
                    if (anc_id != NONE && ed->src_id == anc_id) { if (edge_bonus < RES_QUAD) edge_bonus = RES_QUAD; any_hit = true; }
                    else if (!pend_bind && edge_bonus < RES_PAIR) edge_bonus = RES_PAIR, any_hit = true;
                } else if (is_dst && anc_id != NONE && ed->src_id == anc_id && fac_ok && ed->hand_parity == q_par) {
                    if (edge_bonus < RES_QUAD) edge_bonus = RES_QUAD;
                    any_hit = true;
                } else if (is_dst && (ed->rel_facet == rel_fac || (!pend_bind && ed->hand_parity == q_par))) {
                    if (edge_bonus < RES_PAIR) edge_bonus = RES_PAIR;
                    any_hit = true;
                } else if (is_src && anc_id != NONE && ed->dst_id == anc_id && fac_ok && ed->hand_parity == q_par) {
                    if (!edge_bonus) edge_bonus = 1; /* marks opposite-role collision (0.5x!) */
                }
            }
            if (edge_bonus == RES_QUAD) w <<= RES_PAIR;      /* 4x */
            else if (edge_bonus == RES_PAIR) w <<= 1;        /* 2x */
            else if (edge_bonus == 1) w = w > 1 ? w >> 1 : 1;/* 0.5x -> 8x = 3 full bits margin! */
            else if (prev_cid != NONE && sl->tax_facet == prev_cid) w <<= 1;
            sw[i] = w ? w : 1, sw_tot += sw[i];
        }
        if (any_hit && !h->rollout_probe) rf->obs_role_hits++;
        bool disambig = false;
        for (size_t i = 0; i < rf->n_slots && !disambig; i++) {
            if (!sw[i]) continue;
            for (size_t j = i + 1; j < rf->n_slots; j++)
                if (sw[j] && rf->slots[i].tax_facet == rf->slots[j].tax_facet && sw[i] != sw[j]) { disambig = true; break; }
        }
        if (disambig && !h->rollout_probe) rf->obs_role_disambig++;
        for (size_t i = 0; slot_mass && sw_tot && i < rf->n_slots; i++) if (sw[i]) {
            size_t wu = (size_t)(((ResWide)slot_mass * sw[i]) / sw_tot);
            uc->str_tot += wu ? wu : 1, up_topk_add(uc->str_u, uc->str_c, uc->str_k, &uc->str_n, uc->str_cap, rf->slots[i].unit, wu ? wu : 1, wu ? wu : 1);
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
    res_apportion_live(acc, drive, np, W, out_p, false);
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
static void gc_shift_lim(ResWide *w, size_t np) {
    ResWide hi = 0, lim = (ResWide)1 << (HOLD_FRACTION + (SPAN_PLACES >> 1));
    for (size_t p = 0; p < np; p++) if (w[p] > hi) hi = w[p];
    if (hi > lim) { size_t sh = 0; while ((hi >> sh) > lim) sh++; for (size_t p = 0; p < np; p++) w[p] >>= sh; }
}
/* Passive H.0216 phase-interference modulation on gc_w[] (strict zero on destructive cancellation). */
static void res_phase_apply(const ResPhaseChart *charts, size_t G, size_t np, size_t W,
                            const ResWide *coh_w, ResWide *gc_w, ResWide *tmp, size_t k_q) {
    if (!charts || G < RES_PAIR || !np || !W || !coh_w || !gc_w || !tmp || !k_q) return;
    ResWide k_sum = 0, hi = 0;
    for (size_t c = 0; c < G; c++) k_sum += charts[c].k;
    if (!k_sum) return;
    size_t one_q = (size_t)1 << HOLD_FRACTION, inv_k = one_q > k_q ? one_q - k_q : 0, sh2 = HOLD_FRACTION << 1;
    size_t kq_stk[CHAR_BIT], *kq = G <= CHAR_BIT ? kq_stk : nought(G, sizeof *kq);
    for (size_t c = 0; c < G; c++) { size_t kw = (size_t)(((ResWide)charts[c].k << HOLD_FRACTION) / k_sum); kq[c] = kw ? kw : (charts[c].k ? 1 : 0); }
    ResWide cap_q = (ResWide)G << HOLD_FRACTION;
    for (size_t p = 0; p < np; p++) {
        if (!gc_w[p]) { tmp[p] = 0; continue; }
        ResWide inc = 0;
        for (size_t c = 0; c < G; c++) {
            if (!kq[c] || !charts[c].q) continue;
            size_t a = 0;
            res_phase_encode(charts[c].q[p], W, &a, NULL);
            ResWide m = (ResWide)kq[c] * (ResWide)a;
            inc += m * m;
        }
        ResWide inc_s = inc >> sh2;
        if (!inc_s) tmp[p] = gc_w[p] * one_q;
        else if (!coh_w[p] && k_q >= one_q) tmp[p] = 0;
        else {
            ResWide fac_q = ((ResWide)inv_k * inc_s + (ResWide)k_q * coh_w[p]) / inc_s;
            if (fac_q > cap_q) fac_q = cap_q;
            tmp[p] = gc_w[p] * (fac_q ? fac_q : 1);
        }
        if (tmp[p] > hi) hi = tmp[p];
    }
    if (kq != kq_stk) free(kq);
    if (hi) memcpy(gc_w, tmp, np * sizeof *gc_w), gc_shift_lim(gc_w, np);
}
/* Multiplicative gc_odds_form + gc_shared_ground_neutral update (zero linear-space floors on bans). */
static bool gc_mul_chart(ResWide *gc_w, const size_t *p_base, const size_t *q, const size_t *pbar,
                         size_t np, ResWide *tmp, size_t k_eff_q, size_t skip_port) {
    if (!k_eff_q || !q || !pbar) return false;
    size_t one_q = (size_t)1 << HOLD_FRACTION, inv_k = one_q > k_eff_q ? one_q - k_eff_q : 0;
    size_t ratio_cap = one_q << HOLD_FRACTION;
    ResWide hi = 0, pre_ns = 0, post_ns = 0, lim = (ResWide)1 << (HOLD_FRACTION + (SPAN_PLACES >> 1));
    for (size_t p = 0; p < np; p++) {
        if (!p_base[p] || !gc_w[p]) { tmp[p] = 0; continue; }
        if (p == skip_port) { tmp[p] = gc_w[p]; continue; }
        pre_ns += gc_w[p];
        ResWide pb = pbar[p] ? pbar[p] : 1, fac_q = ((ResWide)inv_k * pb + (ResWide)k_eff_q * q[p]) / pb;
        if (fac_q > ratio_cap) fac_q = ratio_cap;
        tmp[p] = gc_w[p] * fac_q;
        post_ns += tmp[p];
        if (tmp[p] > hi) hi = tmp[p];
    }
    if (!hi) return false;
    if (skip_port != NONE && skip_port < np && pre_ns && post_ns) {
        if (hi > lim) {
            size_t sh = 0;
            while ((hi >> sh) > lim) sh++;
            post_ns = 0;
            for (size_t p = 0; p < np; p++) if (p != skip_port) tmp[p] >>= sh, post_ns += tmp[p];
        }
        while (pre_ns > lim || post_ns > lim) pre_ns >>= 1, post_ns >>= 1;
        if (!post_ns) post_ns = 1;
        for (size_t p = 0; p < np; p++) gc_w[p] = (p == skip_port) ? tmp[p] : (tmp[p] ? (tmp[p] * pre_ns) / post_ns : 0);
    } else memcpy(gc_w, tmp, np * sizeof *gc_w);
    gc_shift_lim(gc_w, np);
    return true;
}
static size_t res_heat_damp(const FiberedResonance *r, size_t pair_id, size_t k_q) {
    size_t one_q = (size_t)1 << HOLD_FRACTION;
    size_t ht = r->millman[pair_id].heat_q16 > one_q ? one_q : r->millman[pair_id].heat_q16;
    return (size_t)(((ResWide)k_q * (one_q - ht)) >> HOLD_FRACTION);
}
static size_t res_unit_first_port(const Holarchy *h, const Simplex *s, size_t u) {
    size_t sy = unit_first_sym(h, u);
    return (sy != NONE && sy < s->port_of_len && s->port_of[sy] < s->n_ports) ? s->port_of[sy] : NONE;
}
static void trace_stage(const Simplex *s, size_t stage, const size_t *d) { if (s->stage_traced) s->stage_traced(s->stage_trace_self, s, stage, d); }

/* L44_ADELIC_DIFFUSION: couple Archimedean (|.|_inf) and I-adic (|.|_p) faces on the same gc_w[] fiber. */
bool adelic_couple_faces(Holarchy *h, const Simplex *s, ResWide *gc_w, const size_t *p_base,
                         const size_t *p_glob, const size_t *cons, size_t np, size_t W) {
    if (!h || !h->arch_face || !s || !gc_w || !p_base || !p_glob || !cons || !np || !W) return false;
    FiberedResonance *r = &h->res;
    res_scratch_ports(r, np);
    size_t one_q = (size_t)1 << HOLD_FRACTION, prec_q16 = one_q, *q_arch = r->sc_qc;
    memcpy(q_arch, p_glob, np * sizeof *q_arch);
    if (!h->arch_face(h->arch_face_of, s->port_sym, np, q_arch, &prec_q16) || !prec_q16) return false;
    size_t hm = res_millman_meet_q16(cons, q_arch, np, W);
    if (!h->rollout_probe) res_millman_observe(r, MILL_ARCH_MEMBRANE, hm);
    SmithPoint sp;
    smith_cayley_q32(one_q, hm, false, one_q, &sp);
    size_t t_amp = res_isqrt((ResWide)one_q * (ResWide)sp.tpow_q16);
    size_t k_arch = (size_t)(((ResWide)prec_q16 * (t_amp > one_q ? one_q : t_amp)) >> HOLD_FRACTION);
    if (!k_arch) return false;
    if (k_arch < one_q) {
        for (size_t p = 0; p < np; p++) {
            size_t lo = p_glob[p] ? p_glob[p] : 1, hi = q_arch[p] ? q_arch[p] : 1;
            for (size_t b = 0; b < RES_QUAD; b++) {
                size_t mid = res_isqrt((ResWide)lo * (ResWide)hi);
                if (k_arch & (one_q >> (b + 1))) lo = mid; else hi = mid;
            }
            q_arch[p] = hi;
        }
    }
    return gc_mul_chart(gc_w, p_base, q_arch, p_glob, np, r->sc_cw, one_q, NONE);
}

/* Unified Calibrated Doob-Telescope Pool + Multiplicative gcLogScore Confinement (0 alloc/free per byte). */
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
    size_t sp_cap = res_max_spell(), q_match = 0;
    res_scratch_ports(r, np), res_scratch_spell(r, sp_cap);
    size_t pending_u = (at_start && at_sep && L->runs.node[at].n != NONE) ? L->runs.node[at].n : NONE;
    bool has_qcos = (at_start || !r->up_cached) && !r->ablate_coset && r->p_coset_prior && h->cosets.n_cosets > 1 && h->coset_m.n_ports > 1 && !h->coset_m.laid.card;
    if (has_qcos) { res_scratch_qcos(r, h->cosets.n_cosets); q_match = res_query_coset_wave(h, pending_u, r->sc_qcos); }
    const size_t *q_cos = (has_qcos && q_match) ? r->sc_qcos : NULL;
    if (h->n > 1 && (at_start || !r->up_cached)) {
        size_t cap = res_up_cand_cap();
        if (r->up_ord_cap < cap) r->up_ord_unit = resized(r->up_ord_unit, cap, sizeof *r->up_ord_unit), r->up_ord_cells = resized(r->up_ord_cells, cap, sizeof *r->up_ord_cells), r->up_ord_cap = cap;
        if (r->up_str_cap < cap) r->up_str_unit = resized(r->up_str_unit, cap, sizeof *r->up_str_unit), r->up_str_cells = resized(r->up_str_cells, cap, sizeof *r->up_str_cells), r->up_str_cap = cap;
        res_scratch_up(r, cap), memset(r->sc_ord_k, 0, cap * sizeof *r->sc_ord_k), memset(r->sc_str_k, 0, cap * sizeof *r->sc_str_k);
        UpCollect uc = {.wave = W, .ord_u = r->up_ord_unit, .ord_c = r->up_ord_cells, .ord_k = r->sc_ord_k, .ord_cap = cap,
                        .str_u = r->up_str_unit, .str_c = r->up_str_cells, .str_k = r->sc_str_k, .str_cap = cap};
        res_collect_upper(h, pending_u, false, false, q_cos, q_match, &uc);
        if (uc.ord_n) res_scale_pool(h, uc.ord_u, uc.ord_c, uc.ord_n, q_cos, W);
        if (uc.str_n) res_scale_pool(h, uc.str_u, uc.str_c, uc.str_n, NULL, W);
        r->up_ord_n = uc.ord_n, r->up_str_n = uc.str_n, r->up_cached = !at_start;
        r->up_ord_tot = uc.ord_tot > (ResWide)W ? W : (size_t)uc.ord_tot, r->up_str_tot = uc.str_tot > (ResWide)W ? W : (size_t)uc.str_tot;
        /* Carry telescoping channel weights across words within an episode; reset only on rest closure. */
        bool at_rest_ep = at_start && ((at && unit_is_rest(h, L->runs.node[at].n)) || (r->ep_len && unit_is_rest(h, r->ep_units[r->ep_len - 1])));
        bool init_w = at_rest_ep || (!r->up_w_low && !r->up_w_ord && !r->up_w_str);
        if (init_w || (r->up_ord_n && !r->up_w_ord) || (r->up_str_n && !r->up_w_str)) {
            ResWide pr_w[RES_CH_COUNT] = {init_w ? (ResWide)W : (ResWide)(r->up_w_low ? r->up_w_low : 1),
                                          (!init_w && r->up_w_ord) ? (ResWide)r->up_w_ord : (r->up_ord_n ? (ResWide)r->up_ord_tot : 0),
                                          (!init_w && r->up_w_str) ? (ResWide)r->up_w_str : (r->up_str_n ? (ResWide)r->up_str_tot : 0)};
            size_t pr[RES_CH_COUNT];
            res_apportion(pr_w, RES_CH_COUNT, W, pr);
            r->up_w_low = pr[RES_CH_LOW] ? pr[RES_CH_LOW] : 1, r->up_w_ord = pr[RES_CH_ORD], r->up_w_str = pr[RES_CH_STR];
        }
    }
    size_t *csp = r->sc_csp, clen = 0;
    if (!at_start && at && (r->up_ord_n || r->up_str_n || r->target_unit != NONE || r->target_dirty)) {
        for (size_t z = at; z && clen < sp_cap; z = L->runs.node[z].parent) csp[clen++] = L->runs.node[z].sym;
        for (size_t i = 0; i < (clen >> 1); i++) { size_t tmp = csp[i]; csp[i] = csp[clen - 1 - i], csp[clen - 1 - i] = tmp; }
    }
    size_t *p_base = r->sc_p_base, *cons = r->sc_cons, *ban = r->sc_env, *cand = r->sc_cand, *p_low = r->sc_pm;
    ResWide *cw_buf = r->sc_cw_buf, *gc_w = r->sc_acc;
    size_t one_q = (size_t)1 << HOLD_FRACTION, peak_p = res_argmax(drive, np);
    size_t sp_port = res_unit_first_port(h, s, r->idle_unit);
    bool sharp = max_d >= W - (W >> RES_PAIR), anc_active = res_pin_active(r);
    size_t slack_q = W > max_d ? (size_t)(((ResWide)(W - max_d) << HOLD_FRACTION) / W) : 0;
    size_t stiff_allow_q = sharp ? ((slack_q << RES_PAIR) > one_q ? one_q : (slack_q << RES_PAIR)) : one_q;
    size_t kc0 = 0, kp0 = 0;
    res_macro_peaks(r, &kc0, &kp0);
    bool macro_anc = !r->ablate_basin && anc_active && res_macro_locked(r, kp0), free_start = at_start && !r->cut_sr_open_trig;
    memcpy(p_base, drive, np * sizeof *p_base), memset(ban, 0, np * sizeof *ban);

    /* Certified ban[p] mask: coset PMI<-1b repulsion + bilateralMacro absence + ScopeTable closed-frame conflict. */
    if (!r->ablate_scope && h->delim_role && h->scope_tab.depth > 0) {
        size_t top_let = h->scope_tab.frames[h->scope_tab.depth - 1].open_let;
        for (size_t p = 0; p < np; p++) {
            if (!p_base[p]) continue;
            size_t dr = h->delim_role(h->delim_role_of, s->port_sym[p]);
            if (dr && !(dr & 1) && (dr >> 1) - 1 != top_let && (!h->forbids || h->forbids(h->forbids_of, s->port_sym[p]) < one_q)) ban[p] = 1;
        }
    }
    if (macro_anc && free_start && r->macro_port_abs && r->pin_macro && r->pin_macro_n == r->n_macro) {
        size_t m_star = res_argmax(r->pin_macro, r->n_macro);
        for (size_t p = 0; p < np; p++)
            if (p_base[p] && p != sp_port && r->macro_port_abs[m_star * np + p]) ban[p] = 1;
    }
    if (free_start && !r->ablate_coset && h->cosets.n_cosets > 1 && r->coset_port_seen && (r->ep_len || pending_u != NONE)) {
        size_t K = h->cosets.n_cosets, lctx[RES_PAIR], nl = 0;
        for (size_t i = r->ep_len; i > 0 && nl < RES_PAIR; i--)
            if (r->ep_units[i - 1] != r->idle_unit) lctx[nl++] = r->ep_units[i - 1];
        if (nl == RES_PAIR) { size_t tmp = lctx[0]; lctx[0] = lctx[1], lctx[1] = tmp; }
        if (pending_u != NONE && pending_u != r->idle_unit && (!nl || lctx[nl - 1] != pending_u)) {
            if (nl == RES_PAIR) lctx[0] = lctx[1], lctx[1] = pending_u;
            else lctx[nl++] = pending_u;
        }
        if (nl) {
            res_scratch_vec(r, K);
            bool any_rep = false;
            for (size_t c = 0; c < K; c++) { r->sc_vec_mu[c] = coset_port_repulsive(&h->cosets, c, lctx, nl) ? 1 : 0; any_rep |= r->sc_vec_mu[c] != 0; }
            for (size_t p = 0; any_rep && p < np; p++) {
                if (!p_base[p] || p == sp_port) continue;
                bool saw_rep = false, saw_ok = false;
                for (size_t c = 0; c < K; c++) {
                    if (!r->coset_port_seen[c * np + p]) continue;
                    if (r->sc_vec_mu[c]) saw_rep = true; else saw_ok = true;
                }
                if (saw_rep && !saw_ok) ban[p] = 1;
            }
        }
    }
    size_t unbanned = 0;
    for (size_t p = 0; p < np; p++) if (p_base[p] && !ban[p]) unbanned++;
    if (!unbanned) ban[peak_p] = 0;
    for (size_t p = 0; p < np; p++) gc_w[p] = (p_base[p] && !ban[p]) ? (ResWide)p_base[p] : 0;

    /* Chart 1: Macroscopic basin first-byte ratio (own ground p_glob_first, damped by MILL_MACRO_PIN). */
    if (!r->ablate_basin && free_start && (!sharp || macro_anc) && r->n_macro > 1 && r->mu_macro && r->p_macro_first) {
        size_t *p0 = r->sc_p0;
        ResWide *p0_w = r->sc_p0_w;
        memset(p0_w, 0, np * sizeof *p0_w);
        for (size_t m = 0; m < r->n_macro; m++) {
            size_t mm = res_macro_eff_at(r, m, kc0, kp0);
            if (mm) for (size_t p = 0; p < np; p++) p0_w[p] += (ResWide)mm * r->p_macro_first[m * np + p];
        }
        res_apportion(p0_w, np, W, p0);
        size_t last_ep_u = r->ep_len ? r->ep_units[r->ep_len - 1] : NONE;
        bool non_rest_sep = (at_sep && !unit_is_rest(h, L->runs.node[at].n)) ||
                            (at_idle && last_ep_u != NONE && unit_is_sep(h, last_ep_u) && !unit_is_rest(h, last_ep_u));
        bool sharp_opp = sharp && (non_rest_sep || (((ResWide)(p0[peak_p] ? p0[peak_p] : 1) << 1) < (ResWide)(r->p_glob_first[peak_p] ? r->p_glob_first[peak_p] : 1)));
        if (!sharp || sharp_opp) {
            size_t damp_m = res_heat_damp(r, MILL_MACRO_PIN, one_q);
            if (macro_anc && non_rest_sep) {
                /* Out-of-basin interior-separator backoff (L46): when local separator p_base conflicts with locked macro basin p0,
                 * smoothly back off to the basin's own word-start distribution with quadratic Millman meet beta = hm^2. */
                size_t hm = res_millman_meet_q16(p_base, p0, np, W);
                if (hm < (one_q >> 1) || (hm < (one_q - (one_q >> RES_PAIR)) && p0[peak_p] < r->p_glob_first[peak_p])) {
                    size_t beta = (size_t)(((ResWide)hm * hm) >> HOLD_FRACTION);
                    beta = (size_t)(((ResWide)beta * hm) >> HOLD_FRACTION);
                    size_t alpha = (size_t)(((ResWide)(one_q > beta ? one_q - beta : 0) * damp_m) >> HOLD_FRACTION);
                    size_t keep_b = one_q > alpha ? one_q - alpha : 0;
                    for (size_t p = 0; p < np; p++)
                        if (!ban[p]) gc_w[p] = (ResWide)keep_b * p_base[p] + (ResWide)alpha * p0[p];
                    gc_shift_lim(gc_w, np);
                }
            }
            (void)gc_mul_chart(gc_w, p_base, p0, r->p_glob_first, np, r->sc_cw, damp_m, NONE);
        }
    }
    res_apportion_live(gc_w, p_base, np, W, p_low, true);

    /* Chart 2: Non-space-conserving quotient first-byte fiber lift (own ground p_coset_glob_first, damped by MILL_L0_COSET). */
    if (free_start && q_cos && q_match >= (W >> RES_PAIR) && r->p_coset_first && r->p_coset_glob_first) {
        size_t K = h->cosets.n_cosets, *cf_p = r->sc_cf_p;
        ResWide *cf_w = r->sc_cf_w;
        memset(cf_w, 0, np * sizeof *cf_w);
        for (size_t c = 0; c < K; c++) if (q_cos[c]) {
            const size_t *row = r->p_coset_first + c * np;
            for (size_t p = 0; p < np; p++) cf_w[p] += (ResWide)q_cos[c] * row[p];
        }
        res_apportion(cf_w, np, W, cf_p);
        if (gc_mul_chart(gc_w, p_base, cf_p, r->p_coset_glob_first, np, r->sc_cw, res_heat_damp(r, MILL_L0_COSET, one_q), sp_port)) {
            res_apportion_live(gc_w, p_base, np, W, r->sc_qc, true);
            if (!h->rollout_probe) res_millman_observe(r, MILL_L0_COSET, res_millman_meet_q16(p_low, r->sc_qc, np, W));
            memcpy(p_low, r->sc_qc, np * sizeof *p_low);
        }
    }

    const size_t *p_glob = at_start ? r->p_glob_first : r->p_glob_sym;
    r->last_up_active = r->last_has_ord = r->last_has_str = false;
    size_t low_pk = res_argmax(p_low, np), h_low = res_ent_q16(p_low, np, W);

    /* Charts 3-4: Telescoping up_ord & up_str multiplicative odds (damped by stiffness & MILL_L0_UPPER). */
    if (r->up_ord_n || r->up_str_n) {
        if (r->last_up_np < np)
            r->last_low_p = resized(r->last_low_p, np, sizeof *r->last_low_p), r->last_ord_p = resized(r->last_ord_p, np, sizeof *r->last_ord_p),
            r->last_str_p = resized(r->last_str_p, np, sizeof *r->last_str_p), r->last_up_np = np;
        size_t sep_sum = 0;
        for (size_t p = 0; p < np; p++) if (p_base[p] && s->port_sym[p] < h->n_cut0 && h->cut0[s->port_sym[p]] == CUT_SEP) sep_sum += p_base[p];
        bool ok_ord = r->up_w_ord && build_up_channel(h, s, r->up_ord_unit, r->up_ord_cells, r->up_ord_n, csp, clen, sep_sum, p_base, cw_buf, r->sc_tsp, sp_cap, r->last_ord_p);
        bool ok_str = r->up_w_str && build_up_channel(h, s, r->up_str_unit, r->up_str_cells, r->up_str_n, csp, clen, sep_sum, p_base, cw_buf, r->sc_tsp, sp_cap, r->last_str_p);
        if (ok_ord || ok_str) {
            memcpy(r->last_low_p, p_low, np * sizeof *p_low);
            bool ord_anti = false, str_anti = ok_str && r->cut_sr_open_trig && (res_argmax(r->last_str_p, np) != low_pk);
            if (ok_ord && r->cut_sr_open_trig) ord_anti = res_argmax(r->last_ord_p, np) != low_pk;
            else if (ok_ord) ord_anti = flock_opposes(r->last_ord_p, p_low, r->p_glob_sym, np);
            ResWide wsum = (ResWide)(r->up_w_low ? r->up_w_low : 1) + (ok_ord ? (ResWide)r->up_w_ord : 0) + (ok_str ? (ResWide)r->up_w_str : 0);
            size_t damp_u = (size_t)(((ResWide)res_heat_damp(r, MILL_L0_UPPER, one_q) * stiff_allow_q) >> HOLD_FRACTION);
            size_t k_ord = ok_ord ? (size_t)(((ResWide)r->up_w_ord * damp_u) / wsum) : 0;
            size_t k_str = ok_str ? (size_t)((((ResWide)r->up_w_str * slack_q) >> HOLD_FRACTION) * damp_u / wsum) : 0;
            if (!r->ablate_phase) {
                size_t n_ch = 0, canc = 0, pq = 0, nq = 0, mw[RES_CH_COUNT];
                ResPhaseChart ch[RES_CH_COUNT];
                ResWide ew[RES_CH_COUNT] = {(ResWide)(r->up_w_low ? r->up_w_low : 1) * W, ok_ord ? (ResWide)r->up_w_ord * W : 0, ok_str ? (ResWide)r->up_w_str * (W - max_d) : 0};
                res_apportion(ew, RES_CH_COUNT, W, mw);
                ch[n_ch++] = (ResPhaseChart){p_low, r->cut_sr_open_trig ? W : (mw[RES_CH_LOW] ? mw[RES_CH_LOW] : 1), res_gc_unit(false, false)};
                if (ok_ord) ch[n_ch++] = (ResPhaseChart){r->last_ord_p, (r->cut_sr_open_trig && ord_anti && mw[RES_CH_ORD] < (W >> 1)) ? (W >> 1) : mw[RES_CH_ORD], res_gc_unit(ord_anti, false)};
                if (ok_str) ch[n_ch++] = (ResPhaseChart){r->last_str_p, (str_anti && mw[RES_CH_STR] < (W >> 1)) ? (W >> 1) : mw[RES_CH_STR], res_gc_unit(str_anti, !str_anti)};
                (void)res_phase_superpose(ch, n_ch, np, W, cw_buf, &canc, &pq, &nq, r->cut_sr_open_trig);
                if (!h->rollout_probe) { r->interf_pos_q16 += pq, r->interf_neg_q16 += nq, r->cancel_ports += canc; }
                if (r->cut_sr_open_trig && sharp && (canc || nq || pq)) res_phase_apply(ch, n_ch, np, W, cw_buf, gc_w, r->sc_cw, one_q);
            }
            if (r->cut_sr_open_trig && r->cut_sr_echo_damp_q16 && r->cut_sr_echo_damp_q16 < one_q) {
                if (ord_anti) k_ord = (size_t)(((ResWide)k_ord * r->cut_sr_echo_damp_q16) >> HOLD_FRACTION);
                if (str_anti) k_str = (size_t)(((ResWide)k_str * r->cut_sr_echo_damp_q16) >> HOLD_FRACTION);
            }
            size_t *env = r->sc_cf_p; memcpy(env, p_low, np * sizeof *env);
            if (k_ord && flock_marginal(r->last_ord_p, env, p_base, np)) (void)gc_mul_chart(gc_w, p_base, r->last_ord_p, p_glob, np, r->sc_cw, k_ord, NONE);
            if (k_str && flock_marginal(r->last_str_p, env, p_base, np)) (void)gc_mul_chart(gc_w, p_base, r->last_str_p, p_glob, np, r->sc_cw, k_str, NONE);
            res_apportion_live(gc_w, p_base, np, W, cand, true);
            if (!h->rollout_probe) res_millman_observe(r, MILL_L0_UPPER, res_millman_meet_q16(p_low, cand, np, W));
            r->last_up_active = true, r->last_has_ord = ok_ord, r->last_has_str = ok_str, r->upper_hits++;
        }
    }
    res_apportion_live(gc_w, p_base, np, W, cons, true);
    trace_stage(s, SIMPLEX_STAGE_RES_A1, cons), trace_stage(s, SIMPLEX_STAGE_RES_A2, cons);
    trace_stage(s, SIMPLEX_STAGE_RES_B1, cons), trace_stage(s, SIMPLEX_STAGE_RES_B2, cons), trace_stage(s, SIMPLEX_STAGE_RES_C, cons);

    /* Chart 5: Target relational binding / closing pin (own ground p_glob, damped by MILL_CLOSE_PIN). */
    size_t tgt_lp = NONE;
    if (r->target_dirty) update_live_target(h), r->target_dirty = false;
    if (r->target_unit != NONE && r->target_unit < L->n_units && L->unit_node[r->target_unit]) {
        size_t *tsp = r->sc_tsp, tlen = holarchy_spell(h, 0, r->target_unit, tsp, sp_cap);
        size_t close_s = r->close_unit != NONE ? unit_first_sym(h, r->close_unit) : r->trail_rest_sym;
        bool match = tlen >= clen && (tlen > clen || (clen > 0 && close_s != NONE));
        for (size_t i = 0; i < clen && match; i++) match = csp[i] == tsp[i];
        if (match) {
            size_t nxt = tlen > clen ? tsp[clen] : close_s;
            size_t lp = (nxt != NONE && nxt < s->port_of_len) ? s->port_of[nxt] : NONE;
            if (lp != NONE && p_base[lp] && !ban[lp] && (!clen || clen == tlen || max_d < W - (W / SPAN_PLACES) || p_base[lp] == max_d)) {
                tgt_lp = lp;
                ResWide *cw = r->sc_cw;
                size_t *qc = r->sc_qc, sh = clen == tlen ? (CHAR_BIT + RES_PAIR) : (CHAR_BIT - RES_PAIR);
                size_t eff_o = (size_t)(((ResWide)(((size_t)1 << sh) - 1) * (r->target_cert_q16 ? r->target_cert_q16 : one_q)) >> HOLD_FRACTION);
                if (r->cut_sr_open_trig && r->cut_sr_echo_damp_q16 && r->cut_sr_echo_damp_q16 < one_q)
                    eff_o = (size_t)(((ResWide)eff_o * r->cut_sr_echo_damp_q16) >> HOLD_FRACTION);
                size_t h_c = W - W / (eff_o + 1);
                for (size_t p = 0; p < np; p++) cw[p] = (ResWide)(W - h_c) * p_glob[p] + (p == lp ? (ResWide)h_c * W : 0);
                res_apportion(cw, np, W, qc);
                if (!h->rollout_probe) res_millman_observe(r, MILL_CLOSE_PIN, res_millman_meet_q16(cons, qc, np, W));
                if (!r->ablate_phase && r->cut_sr_open_trig && lp != low_pk) {
                    ResPhaseChart ch[RES_PAIR] = {{cons, W, res_gc_unit(false, false)}, {qc, W >> 1, res_gc_unit(true, false)}};
                    size_t canc = 0, pq = 0, nq = 0;
                    (void)res_phase_superpose(ch, RES_PAIR, np, W, cw_buf, &canc, &pq, &nq, true);
                    if (!h->rollout_probe) { r->interf_pos_q16 += pq, r->interf_neg_q16 += nq, r->cancel_ports += canc; }
                    if (sharp && (canc || nq || pq)) res_phase_apply(ch, RES_PAIR, np, W, cw_buf, gc_w, r->sc_cw, one_q);
                }
                (void)gc_mul_chart(gc_w, p_base, qc, p_glob, np, r->sc_cw, res_heat_damp(r, MILL_CLOSE_PIN, one_q), NONE);
                r->contact_hits++;
            }
        }
    }
    if (h->arch_face) (void)adelic_couple_faces(h, s, gc_w, p_base, p_glob, cons, np, W);

    /* SparseChordTower.tension_guided_circulation_escapes: identical in single-pass say and beam4. */
    if (!r->ablate_smith_j && r->smith_have && (r->smith_tpow_q16 < (one_q >> 1) || r->smith_spiral_out_streak >= RES_PAIR)) {
        size_t tp = r->smith_tpow_q16 < one_q ? r->smith_tpow_q16 : one_q;
        size_t lam_q = (one_q - tp) + (r->smith_spiral_out_streak >= RES_PAIR ? (one_q >> 1) : 0);
        size_t echo_p = (at_start && r->ep_len >= RES_PAIR && r->ep_units[r->ep_len - 1] == r->ep_units[r->ep_len - RES_PAIR] &&
                         !unit_is_sep(h, r->ep_units[r->ep_len - 1]) && !unit_is_rest(h, r->ep_units[r->ep_len - 1]))
                        ? res_unit_first_port(h, s, r->ep_units[r->ep_len - 1]) : NONE;
        bool has_sc_close = r->smith_open_pins > 0 && h->delim_role && h->scope_tab.depth > 0;
        size_t top_let = has_sc_close ? h->scope_tab.frames[h->scope_tab.depth - 1].open_let : 0;
        if (lam_q && (tgt_lp != NONE || has_sc_close || echo_p != NONE)) {
            for (size_t p = 0; p < np; p++) {
                if (!gc_w[p]) continue;
                bool discharges = r->smith_open_pins > 0 && (p == tgt_lp || (has_sc_close && h->delim_role(h->delim_role_of, s->port_sym[p]) == ((top_let + 1) << 1)));
                if (discharges) gc_w[p] *= (one_q + (lam_q << 1));
                else if (echo_p != NONE && p != echo_p) gc_w[p] *= (one_q + lam_q);
                else gc_w[p] *= one_q;
            }
            gc_shift_lim(gc_w, np);
        }
    }

    res_apportion_live(gc_w, p_base, np, W, cons, true);
    size_t h_bar = res_ent_q16(cons, np, W);
    r->flock_steps++;
    if (h_bar > h_low) r->flock_jsd_sum_q16 += h_bar - h_low;
    memcpy(drive, cons, np * sizeof *drive), trace_stage(s, SIMPLEX_STAGE_RES_LIVE, drive), r->steps_applied++;
}

static void io_rel_frame(Io *io, RelFrame *rf) {
    if (!io->out) rel_frame_free(rf);
    size_t *fw[] = {&rf->n_slots, &rf->n_edges, &rf->next_slot_id, &rf->clock, &rf->clause_arg_ord, &rf->clause_last_slot, &rf->clause_rel_unit, &rf->clause_rel_facet,
                    &rf->units_seen, &rf->obs_edges_born, &rf->obs_role_queries, &rf->obs_role_hits, &rf->obs_role_disambig, &rf->obs_chiral_asym, &rf->obs_scope_exports};
    for (size_t i = 0; i < sizeof fw / sizeof *fw; i++) io_size(io, fw[i]);
    io_bool(io, &rf->clause_bind_pending);
    if (!io->out && rf->n_slots) rf->slots = nought(rf->n_slots, sizeof *rf->slots), rf->slots_cap = rf->n_slots;
    if (!io->out && rf->n_edges) rf->edges = nought(rf->n_edges, sizeof *rf->edges), rf->edges_cap = rf->n_edges;
    for (size_t i = 0; i < rf->n_slots; i++) {
        RelSlot *sl = &rf->slots[i];
        size_t *sw[] = {&sl->slot_id, &sl->unit, &sl->tax_facet, &sl->scope_depth, &sl->scope_id, &sl->origin_pos, &sl->last_pos, &sl->hits, &sl->arg_ord};
        for (size_t j = 0; j < sizeof sw / sizeof *sw; j++) io_size(io, sw[j]);
        io_bool(io, &sl->is_temp), io_bool(io, &sl->alive);
    }
    for (size_t i = 0; i < rf->n_edges; i++) {
        RelEdge *e = &rf->edges[i];
        size_t *ew[] = {&e->src_slot, &e->dst_slot, &e->src_id, &e->dst_id, &e->rel_unit, &e->rel_facet, &e->hand_parity, &e->arg_ord, &e->scope_id, &e->origin_pos};
        for (size_t j = 0; j < sizeof ew / sizeof *ew; j++) io_size(io, ew[j]);
        io_bool(io, &e->alive);
    }
}

void resonance_io(Io *io, Holarchy *h) {
    FiberedResonance *r = &h->res;
    if (io->out && r->built && r->target_dirty) update_live_target(h), r->target_dirty = false;
    io_bool(io, &r->enabled), io_bool(io, &r->built);
    if (!io->out) {
        bool en = r->enabled, bt = r->built, a2 = r->ablate_lv2, a3 = r->ablate_lv3, ab = r->ablate_basin, ac = r->ablate_coset, as = r->ablate_scope, asl = r->ablate_slots;
        bool ap = r->ablate_phase, atd = r->ablate_turn_damp, asj = r->ablate_smith_j;
        resonance_free(r), resonance_init(r);
        r->enabled = en, r->built = bt, r->ablate_lv2 = a2, r->ablate_lv3 = a3, r->ablate_basin = ab, r->ablate_coset = ac, r->ablate_scope = as, r->ablate_slots = asl;
        r->ablate_phase = ap, r->ablate_turn_damp = atd, r->ablate_smith_j = asj;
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
    size_t B = r->n_sheets, np = r->n_ports, b_np = hold_product(B, np, "resonance sheets");
    io_fixed(io, &r->w_prior, B, sizeof *r->w_prior), io_fixed(io, &r->mu_unit, B, sizeof *r->mu_unit), io_fixed(io, &r->mu_live, B, sizeof *r->mu_live);
    io_bool(io, &r->prompt_anchored), io_size(io, &r->poison_run);
    io_size(io, &r->poison_events), io_size(io, &r->interf_pos_q16), io_size(io, &r->interf_neg_q16), io_size(io, &r->cancel_ports);
    io_size(io, &r->gamma_turn_q16), io_size(io, &r->last_h_meet_q16);
    for (size_t mi = 0; mi < MILL_PAIRS; mi++) io_size(io, &r->millman[mi].heat_q16), io_size(io, &r->millman[mi].heat_peak_q16), io_size(io, &r->millman[mi].dwell_steps), io_size(io, &r->millman[mi].deposits);
    if (!io->out && B) r->mu_prompt = nought(B, sizeof *r->mu_prompt);
    if (B) io_fixed(io, &r->mu_prompt, B, sizeof *r->mu_prompt);
    io_fixed(io, &r->p_sheet_first, b_np, sizeof *r->p_sheet_first), io_fixed(io, &r->p_glob_sym, np, sizeof *r->p_glob_sym), io_fixed(io, &r->p_glob_first, np, sizeof *r->p_glob_first);
    io_run(io, &r->ep_units, &r->ep_len, &r->ep_cap, sizeof *r->ep_units);
    io_size(io, &r->n_anchors), io_size(io, &r->anchor_last_idx), io_bool(io, &r->anchor_last_valid);
    if (r->n_anchors > (SPAN_PLACES >> 1)) refuse("too many resonance anchors");
    for (size_t i = 0; i < r->n_anchors; i++) io_size(io, &r->anchors[i]), io_size(io, &r->anchor_cnt[i]), io_size(io, &r->anchor_next[i]);
    size_t saved_m = r->n_macro, *saved_mu_m = NULL, *saved_mp = NULL, *saved_pm = NULL;
    io_size(io, &saved_m);
    if (io->out) {
        if (saved_m) io_fixed(io, &r->mu_macro, saved_m, sizeof *r->mu_macro), io_fixed(io, &r->mu_macro_prompt, saved_m, sizeof *r->mu_macro_prompt), io_fixed(io, &r->pin_macro, saved_m, sizeof *r->pin_macro);
        io_rel_frame(io, &r->frame); return;
    }
    if (saved_m) io_fixed(io, &saved_mu_m, saved_m, sizeof *saved_mu_m), io_fixed(io, &saved_mp, saved_m, sizeof *saved_mp), io_fixed(io, &saved_pm, saved_m, sizeof *saved_pm);
    RelFrame saved_rf = {0};
    io_rel_frame(io, &saved_rf);
    size_t sv_na = r->n_anchors, sv_ali = r->anchor_last_idx;
    bool sv_alv = r->anchor_last_valid;
    size_t sv_anc[SPAN_PLACES >> 1], sv_acnt[SPAN_PLACES >> 1], sv_anxt[SPAN_PLACES >> 1];
    if (sv_na) memcpy(sv_anc, r->anchors, sv_na * sizeof *sv_anc), memcpy(sv_acnt, r->anchor_cnt, sv_na * sizeof *sv_acnt), memcpy(sv_anxt, r->anchor_next, sv_na * sizeof *sv_anxt);
    build_macro_basins(h), build_coset_fibers(h), res_update_impedance(h);
    if (r->n_sheets && r->mu_unit && r->mu_live) memcpy(r->mu_live, r->mu_unit, r->n_sheets * sizeof *r->mu_live);
    res_anchor_rebuild_from_ep(h);
    r->n_anchors = sv_na, r->anchor_last_idx = sv_ali, r->anchor_last_valid = sv_alv;
    if (sv_na) memcpy(r->anchors, sv_anc, sv_na * sizeof *sv_anc), memcpy(r->anchor_cnt, sv_acnt, sv_na * sizeof *sv_acnt), memcpy(r->anchor_next, sv_anxt, sv_na * sizeof *sv_anxt);
    rel_frame_free(&r->frame), r->frame = saved_rf;
    if (saved_mu_m && r->n_macro == saved_m && r->mu_macro) {
        memcpy(r->mu_macro, saved_mu_m, saved_m * sizeof *r->mu_macro);
        if (r->mu_macro_prompt) memcpy(r->mu_macro_prompt, saved_mp, saved_m * sizeof *r->mu_macro_prompt);
        if (r->pin_macro && r->pin_macro_n == saved_m) memcpy(r->pin_macro, saved_pm, saved_m * sizeof *r->pin_macro);
    }
    free(saved_mu_m), free(saved_mp), free(saved_pm);
    if (r->live_ready && saved_eps) build_live(h, saved_eps);
    r->target_unit = saved_target, r->close_unit = saved_close, r->target_cert_q16 = 0, r->target_dirty = false;
    if (r->live_ready && r->ep_len && saved_target != NONE) {
        update_live_target(h);
        if (r->target_unit != saved_target) r->target_unit = saved_target, r->close_unit = saved_close, r->target_cert_q16 = 0;
    }
}
