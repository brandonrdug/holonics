/* planes.c: blocks of sixty-four counts on the processor and dyadic-tower scan (planes.h). */
#include "planes/planes.h"
#include "hold/hold.h"

#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void reserve(Block *b, size_t need) { b->plane = room_for(b->plane, &b->cap, need, sizeof *b->plane); }

static void widen(Block *b, size_t w) {   /* new planes above the top hold nought on every lane */
    reserve(b, w);
    for (; b->w < w; b->w++) b->plane[b->w] = 0;
}

static void trim(Block *b) { while (b->w && !b->plane[b->w - 1]) b->w--; }

void block_free(Block *b) { free(b->plane); *b = (Block){0}; }

void block_put(Block *b, size_t lane, const Count *x) {
    span need = count_width(x), bit = (span)1 << lane;
    widen(b, (size_t)need);
    for (size_t k = 0; k < b->w; k++) b->plane[k] = count_bit(x, k) ? b->plane[k] | bit : b->plane[k] & ~bit;
    trim(b);
}

void block_get(Count *x, const Block *b, size_t lane) {
    count_of(x, 0);
    Count place = {0};
    for (size_t k = b->w; k--;) {                       /* from the top: x 2 + the lane's digit */
        count_add(x, x, x);
        if (b->plane[k] >> lane & 1) count_of(&place, 1), count_add(x, x, &place);
    }
    count_free(&place);
}

void block_add(Block *z, const Block *a, const Block *b) {
    Block s = {0};
    size_t w = (a->w > b->w ? a->w : b->w) + 1;
    widen(&s, w);
    planes_add(s.plane, w, a->plane, a->w, b->plane, b->w, 1);
    trim(&s);
    free(z->plane), *z = s;
}

void block_raise(Block *z, span lanes) {
    span out = planes_raise(z->plane, z->w, lanes, 1);
    if (out) widen(z, z->w + 1), z->plane[z->w - 1] = out;
}

span block_lower(Block *z, span lanes, span *refused) {
    span emptied = planes_lower(z->plane, z->w, lanes, refused, 1);
    trim(z);
    return emptied;
}

void block_order(span *below, span *same, span *above, const Block *a, const Block *b) {
    planes_order(below, same, above, a->plane, a->w, b->plane, b->w, 1);
}

/* ---- Dyadic-tower streaming microscope host/GPU reduction & MDL unicity gate ---- */
typedef unsigned __int128 PtWide;
static _Atomic size_t planes_loaded_card;

static PtWide pt_bin_ent_tot(size_t a, size_t b) {
    if (!a || !b) return 0; size_t lt = hold_lg(a + b); return (PtWide)a * (lt - hold_lg(a)) + (PtWide)b * (lt - hold_lg(b));
}
static size_t pt_bin_ent_q16(size_t a, size_t b) { size_t t = a + b; return t ? (size_t)(pt_bin_ent_tot(a, b) / t) : 0; }
static PtWide pt_pen_q16(size_t k, size_t n) { return (((PtWide)k * (n > 1 ? hold_lg(n) : 0)) >> 1) + ((PtWide)(SPAN_PLACES >> 1) << HOLD_FRACTION); }
static size_t pt_kl_bern_above_q16(size_t e, size_t n, size_t p0_num, size_t p0_den) {
    if (!n || !p0_den || !p0_num || p0_num >= p0_den || (PtWide)e * p0_den <= (PtWide)n * p0_num) return 0;
    size_t m = n - e, ln = hold_lg(n), lden = hold_lg(p0_den), lp = hold_lg(p0_num), lq = hold_lg(p0_den - p0_num);
    PtWide pos = (e ? (PtWide)e * (hold_lg(e) + lden) : 0) + (m ? (PtWide)m * (hold_lg(m) + lden) : 0);
    PtWide neg = (PtWide)e * (ln + lp) + (PtWide)m * (ln + lq), kl = pos > neg ? pos - neg : 0, pen = pt_pen_q16(1, n);
    return kl > pen ? (size_t)((kl - pen) / n) : 0;
}
static size_t pt_cdist8_gain_q16(size_t sum_cd, size_t n, size_t base_q8) {
    if (!n || !base_q8) return 0; PtWide sc_q8 = (PtWide)sum_cd << PT_EIGHT, bt_q8 = (PtWide)n * base_q8; if (sc_q8 >= bt_q8) return 0;
    PtWide def = (bt_q8 - sc_q8) >> PT_EIGHT; if (def * def <= ((PtWide)n << (PT_SIXTEEN + 1))) return 0;
    PtWide fl_q8 = (PtWide)n << (PT_EIGHT - PT_TWO), eff_q8 = sc_q8 > fl_q8 ? sc_q8 : fl_q8;
    size_t nq2 = (size_t)(bt_q8 >> PT_SIX), dq2 = (size_t)(eff_q8 >> PT_SIX); if (!dq2) dq2 = 1; if (nq2 <= dq2) return 0;
    size_t raw = hold_lg(nq2) - hold_lg(dq2), cap = PT_EIGHT << HOLD_FRACTION, pen = (size_t)(pt_pen_q16(1, n) / n);
    if (raw > cap) raw = cap; return raw > pen ? raw - pen : 0;
}
static size_t pt_cdist16_gain_q16(size_t sum_cd, size_t n) {
    if (!n) return 0; PtWide base = (PtWide)n * PT_QTR_U16; if ((PtWide)sum_cd >= base) return 0;
    PtWide def = base - (PtWide)sum_cd; if (def * def <= ((PtWide)n << (PT_THIRTY2 + 1))) return 0;
    size_t nq2 = n * (PT_QTR_U16 << PT_TWO), dq2 = sum_cd << PT_TWO; if (dq2 < n) dq2 = n; if (nq2 <= dq2) return 0;
    size_t raw = (hold_lg(nq2) - hold_lg(dq2)) >> 1, pen = (size_t)(pt_pen_q16(1, n) / (n << 1)); return raw > pen ? raw - pen : 0;
}
static size_t pt_hist_ent_tot(const size_t *h, size_t bins, size_t n) {
    if (n < PT_TWO) return 0; size_t ln = hold_lg(n); PtWide s = 0;
    for (size_t i = 0; i < bins; i++) if (h[i]) s += (PtWide)h[i] * (ln - hold_lg(h[i])); return (size_t)(s / n);
}
static void pt_reduce_report(const size_t tot[PLANES_TOWER_STRIDE], size_t orig_len, size_t orig_blks, PlanesTowerReport *out) {
    *out = (PlanesTowerReport){.n_bytes = orig_len, .n_blocks = orig_blks};
    size_t N = tot[PT_OFF_BYTES]; if (N < PT_SIXTEEN) return;
    const size_t *hist = tot + PT_OFF_HIST;
    size_t ln = hold_lg(N), q16 = (size_t)1 << HOLD_FRACTION, eight_q = PT_EIGHT << HOLD_FRACTION;
    PtWide h_byte_tot = 0, ic_num = 0, marg_cd_num = 0, nn = (PtWide)N * N;
    size_t lo_h[PT_SIXTEEN] = {0}, hi_h[PT_SIXTEEN] = {0}, bit1[PT_EIGHT] = {0};
    for (size_t b = 0; b < PT_BYTE; b++) {
        size_t c = hist[b]; if (!c) continue;
        h_byte_tot += (PtWide)c * (ln - hold_lg(c)), ic_num += (PtWide)c * c, lo_h[b & PT_NIB_MASK] += c, hi_h[b >> PT_FOUR] += c;
        for (size_t k = 0; k < PT_EIGHT; k++) if ((b >> k) & 1) bit1[k] += c;
    }
    for (size_t a = 0; a < PT_BYTE; a++) if (hist[a]) for (size_t b = a + 1; b < PT_BYTE; b++) if (hist[b])
        marg_cd_num += ((PtWide)hist[a] * hist[b] * pt_cdist8(a, b)) << 1;
    size_t h_byte_q16 = (size_t)(h_byte_tot / N), mu_m = (size_t)((marg_cd_num << PT_EIGHT) / nn);
    PtWide kl_sym = (PtWide)N * eight_q > h_byte_tot ? (PtWide)N * eight_q - h_byte_tot : 0, pen_sym = pt_pen_q16(UCHAR_MAX, N);
    size_t sym_gain = kl_sym > pen_sym ? (size_t)((kl_sym - pen_sym) / N) : 0;
    size_t mu_base8_q8 = mu_m < (SPAN_PLACES << PT_EIGHT) ? mu_m : (SPAN_PLACES << PT_EIGHT);
    size_t p_ic_q16 = (size_t)((ic_num << HOLD_FRACTION) / nn); if (p_ic_q16 < PT_BYTE) p_ic_q16 = PT_BYTE; if (p_ic_q16 >= q16) p_ic_q16 = q16 - 1;
    size_t bm_q16 = 0, h1_bit[PT_EIGHT] = {0}, h2_bit[PT_EIGHT] = {0};
    for (size_t k = 0; k < PT_EIGHT; k++) {
        size_t o = bit1[k], z = N - o; h1_bit[k] = h2_bit[k] = pt_bin_ent_q16(o, z);
        bm_q16 += (size_t)((((PtWide)o * o + (PtWide)z * z) << HOLD_FRACTION) / nn);
    }
    bm_q16 >>= PT_THREE; if (bm_q16 < (q16 >> 1)) bm_q16 = q16 >> 1; if (bm_q16 >= q16) bm_q16 = q16 - 1;
    size_t ca_gain = 0, ca_syn_q16 = 0, ca_w = 0, ca_tbl = 0, ca_hit_q = 0;
    for (size_t ri = 0; ri < PT_CA_WIDTHS; ri++) {
        size_t base = ri * PT_CA_STATES, T = 0, tot1 = 0, l_t[PT_TWO] = {0}, l_1[PT_TWO] = {0}, c_t[PT_TWO] = {0}, c_1[PT_TWO] = {0}, r_t[PT_TWO] = {0}, r_1[PT_TWO] = {0};
        size_t tbl = 0, hits = 0;
        PtWide h_cond = 0;
        for (size_t m = 0; m < PT_CA_STATES; m++) {
            size_t mt = tot[PT_OFF_CA_TOT + base + m], mo = tot[PT_OFF_CA_ONE + base + m], lb = (m >> PT_TWO) & 1, cb = (m >> 1) & 1, rb = m & 1;
            T += mt, tot1 += mo, h_cond += pt_bin_ent_tot(mo, mt - mo), l_t[lb] += mt, l_1[lb] += mo, c_t[cb] += mt, c_1[cb] += mo, r_t[rb] += mt, r_1[rb] += mo;
            if ((mo << 1) >= mt) tbl |= (size_t)1 << m, hits += mo;
            else hits += mt - mo;
        }
        if (T < PT_BYTE) continue;
        PtWide h_q = pt_bin_ent_tot(tot1, T - tot1), h_l = pt_bin_ent_tot(l_1[0], l_t[0] - l_1[0]) + pt_bin_ent_tot(l_1[1], l_t[1] - l_1[1]);
        PtWide h_c = pt_bin_ent_tot(c_1[0], c_t[0] - c_1[0]) + pt_bin_ent_tot(c_1[1], c_t[1] - c_1[1]);
        PtWide h_r = pt_bin_ent_tot(r_1[0], r_t[0] - r_1[0]) + pt_bin_ent_tot(r_1[1], r_t[1] - r_1[1]);
        PtWide h_b1 = h_l < h_c ? (h_l < h_r ? h_l : h_r) : (h_c < h_r ? h_c : h_r), pen = pt_pen_q16(PT_CA_STATES, T);
        if (h_b1 > h_cond + pen && ((h_b1 - h_cond) << PT_TWO) >= h_b1 && h_q > h_cond + pen) {
            size_t g = (size_t)(((h_q - h_cond - pen) * PT_EIGHT) / T), sg = (size_t)(((h_b1 - h_cond - pen) * PT_EIGHT) / T);
            if (g > ca_gain) ca_gain = g, ca_syn_q16 = sg, ca_w = PT_EIGHT << ri, ca_tbl = tbl, ca_hit_q = (size_t)(((PtWide)hits << HOLD_FRACTION) / T);
        }
    }
    size_t gf_nb = tot[PT_OFF_GF2_BLK], gf_null = tot[PT_OFF_GF2_LE] > tot[PT_OFF_GF2_BE] ? tot[PT_OFF_GF2_LE] : tot[PT_OFF_GF2_BE];
    for (size_t bpi = 0; bpi < PT_BPLAGS_N; bpi++) {
        size_t cnt = tot[PT_OFF_BPLAG_CNT + bpi]; if (cnt < PT_SIXTEEN) continue;
        for (size_t k = 0; k < PT_EIGHT; k++) { size_t h2 = pt_bin_ent_q16(tot[PT_OFF_BPLAG_EQ + bpi * PT_EIGHT + k], cnt - tot[PT_OFF_BPLAG_EQ + bpi * PT_EIGHT + k]); if (h2 < h2_bit[k]) h2_bit[k] = h2; }
    }
    size_t xor3_i3 = 0, xor3_lag = 1; const size_t x2_lags[PT_XOR3_N] = {PT_TWO, PT_THREE, PT_THREE, PT_FOUR, PT_FOUR, PT_EIGHT};
    for (size_t pi = 0; pi < PT_XOR3_N; pi++) {
        size_t cnt = tot[PT_OFF_XOR3_CNT + pi]; if (cnt < PT_SIXTEEN) continue; PtWide pen = pt_pen_q16(1, cnt); size_t sum_g = 0;
        for (size_t k = 0; k < PT_EIGHT; k++) {
            size_t o3 = tot[PT_OFF_XOR3_ONE + pi * PT_EIGHT + k]; PtWide h3 = pt_bin_ent_tot(o3, cnt - o3), hb = (PtWide)cnt * h2_bit[k];
            if (hb > h3 + pen && ((hb - h3) << PT_TWO) >= hb) sum_g += (size_t)((hb - h3 - pen) / cnt);
        }
        if (sum_g > xor3_i3) xor3_i3 = sum_g, xor3_lag = x2_lags[pi];
    }
    const size_t lags[PT_LAGS_N] = {1, PT_TWO, PT_THREE, PT_FOUR, PT_FIVE, PT_SIX, PT_SEVEN, PT_EIGHT, PT_TWELVE, PT_SIXTEEN, PT_THIRTY2, SPAN_PLACES};
    size_t eq_gain = 0, eq_L = 1, arch8_gain = 0, arch8_L = 1, arch8_err = 0, arch8_2d_g = 0, arch8_2d_L = 0, arch8_2d_err = 0, bp_gain = 0, bp_L = 1, bp_non_arch = 0;
    for (size_t li = 0; li < PT_LAGS_N; li++) {
        size_t cnt = tot[PT_OFF_LAG_CNT + li]; if (cnt < PT_SIXTEEN) continue;
        size_t ge = pt_kl_bern_above_q16(tot[PT_OFF_LAG_EQ + li], cnt, p_ic_q16, q16), ga = pt_cdist8_gain_q16(tot[PT_OFF_LAG_CD + li], cnt, mu_base8_q8);
        size_t gb = pt_kl_bern_above_q16(tot[PT_OFF_LAG_BEQ + li], cnt * PT_EIGHT, bm_q16, q16) * PT_EIGHT; if (gb > eight_q) gb = eight_q;
        if (ge > eq_gain) eq_gain = ge, eq_L = lags[li];
        if (ga > arch8_gain) arch8_gain = ga, arch8_L = lags[li], arch8_err = tot[PT_OFF_LAG_CD + li] / cnt;
        if (lags[li] >= PT_EIGHT && ga > arch8_2d_g) arch8_2d_g = ga, arch8_2d_L = lags[li], arch8_2d_err = tot[PT_OFF_LAG_CD + li] / cnt;
        if (gb > bp_gain) bp_gain = gb, bp_L = lags[li];
        if (gb > ga && gb - ga > bp_non_arch) bp_non_arch = gb - ga;
    }
    if (arch8_2d_g && arch8_2d_g * PT_FOUR >= arch8_gain * PT_THREE) arch8_L = arch8_2d_L, arch8_err = arch8_2d_err;
    size_t arch16_gain = 0, pcm16_L = PT_TWO, pcm_mode = 0, pcm_err = 0, pcm_n = tot[PT_OFF_PCM_CNT]; bool pcm_asym = false;
    if (pcm_n >= PT_SIXTEEN) {
        size_t le1 = tot[PT_OFF_PCM_LE1], be1 = tot[PT_OFF_PCM_BE1], ev = tot[PT_OFF_PCM_EVEN], od = tot[PT_OFF_PCM_ODD], adj_n = tot[PT_OFF_LAG_CNT], adj_cd = tot[PT_OFF_LAG_CD];
        size_t b1 = le1 < be1 ? le1 : be1, w1 = le1 > be1 ? le1 : be1, bh = ev < od ? ev : od, wl = ev > od ? ev : od;
        size_t le2 = tot[PT_OFF_PCM_LE2], be2 = tot[PT_OFF_PCM_BE2], n2 = tot[PT_OFF_PCM_CNT2], b2 = le2 < be2 ? le2 : be2, w2 = le2 > be2 ? le2 : be2;
        if (b1 * PT_THREE < w1 * PT_TWO || (n2 >= PT_SIXTEEN && b2 * PT_THREE < w2 * PT_TWO) || (bh * PT_THREE < wl * PT_TWO && adj_n && (PtWide)bh * adj_n * PT_THREE < (PtWide)adj_cd * pcm_n * PT_TWO)) {
            pcm_asym = true; size_t g1 = pt_cdist16_gain_q16(b1, pcm_n), g2 = pt_cdist16_gain_q16(b2, n2);
            if (g1 >= g2 && g1) arch16_gain = g1, pcm_mode = le1 <= be1 ? 1 : PT_TWO, pcm_err = b1 / pcm_n;
            else if (g2) arch16_gain = g2, pcm_mode = le2 <= be2 ? PT_THREE : PT_FOUR, pcm_err = n2 ? b2 / n2 : 0;
            for (size_t pli = 0; pli < PT_PCMLAGS_N; pli++) {
                size_t pl = tot[PT_OFF_PCML_LE + pli], pb = tot[PT_OFF_PCML_BE + pli], pc = tot[PT_OFF_PCML_CNT + pli], gp = pt_cdist16_gain_q16(pl < pb ? pl : pb, pc);
                if (gp > arch16_gain) arch16_gain = gp, pcm16_L = PT_EIGHT << pli, pcm_mode = pl <= pb ? PT_FIVE : PT_SIX, pcm_err = pc ? (pl < pb ? pl : pb) / pc : 0;
            }
        }
    }
    size_t nib_gain = 0;
    {
        PtWide ic_lo = 0, ic_hi = 0, ic_in = 0;
        for (size_t q = 0; q < PT_SIXTEEN; q++) ic_lo += (PtWide)lo_h[q] * lo_h[q], ic_hi += (PtWide)hi_h[q] * hi_h[q], ic_in += (PtWide)lo_h[q] * hi_h[q];
        size_t plo = (size_t)((ic_lo << HOLD_FRACTION) / nn), phi = (size_t)((ic_hi << HOLD_FRACTION) / nn), pin = (size_t)((ic_in << HOLD_FRACTION) / nn), nf = q16 >> PT_FOUR;
        if (plo < nf) plo = nf; if (phi < nf) phi = nf; if (pin < nf) pin = nf;
        size_t hn = pt_hist_ent_tot(lo_h, PT_SIXTEEN, N) + pt_hist_ent_tot(hi_h, PT_SIXTEEN, N);
        PtWide kl_n = eight_q > hn ? (PtWide)N * (eight_q - hn) : 0, pn = pt_pen_q16(PT_THIRTY2 - PT_TWO, N);
        size_t g_hm = kl_n > pn ? (size_t)((kl_n - pn) / N) : 0;
        size_t g_lo = plo < q16 ? pt_kl_bern_above_q16(tot[PT_OFF_NIB_LO1], tot[PT_OFF_NIB_CNT1], plo, q16) : 0;
        size_t g_hi = phi < q16 ? pt_kl_bern_above_q16(tot[PT_OFF_NIB_HI1], tot[PT_OFF_NIB_CNT1], phi, q16) : 0;
        size_t g_in = pin < q16 ? pt_kl_bern_above_q16(tot[PT_OFF_NIB_INTRA], N, pin, q16) : 0, g_tr = g_lo + g_hi > g_in ? g_lo + g_hi : g_in;
        if (g_tr > eight_q) g_tr = eight_q; if (g_tr > nib_gain) nib_gain = g_tr; if (g_hm > sym_gain && g_hm > nib_gain) nib_gain = g_hm;
    }
    size_t lfsr_gain = 0, lfsr_i3 = 0, lfsr_d = 0;
    if (gf_nb >= PT_FOUR && gf_null >= gf_nb && gf_null >= PT_EIGHT && h_byte_q16 > (PT_FOUR << HOLD_FRACTION) && arch8_gain < (q16 >> 1) && arch16_gain < (q16 >> 1)) {
        size_t mean_n = gf_null / gf_nb, d = mean_n < PT_HANKEL ? PT_HANKEL - mean_n : 1, raw = (size_t)(((PtWide)mean_n * eight_q) / PT_HANKEL);
        if (!d) d = 1; lfsr_gain = raw < h_byte_q16 ? raw : h_byte_q16, lfsr_d = d, lfsr_i3 = d >= PT_TWO ? lfsr_gain : 0;
    }
    size_t arch_q = arch8_gain > arch16_gain ? arch8_gain : arch16_gain, i3_q = xor3_i3 > ca_syn_q16 ? xor3_i3 : ca_syn_q16;
    if (lfsr_i3 > i3_q) i3_q = lfsr_i3;
    size_t padic_q = ca_gain > lfsr_gain ? ca_gain : lfsr_gain, eq_na = eq_gain > arch_q ? eq_gain - arch_q : 0;
    if (xor3_i3 > padic_q) padic_q = xor3_i3;
    if (!pcm_asym && bp_non_arch > padic_q) padic_q = bp_non_arch;
    if (!pcm_asym && eq_na > padic_q) padic_q = eq_na;
    if (!pcm_asym && nib_gain > padic_q) padic_q = nib_gain;
    size_t g1 = ca_gain > lfsr_gain ? ca_gain : lfsr_gain, d1 = ca_gain >= lfsr_gain ? ca_w : lfsr_d;
    size_t g8_sym = sym_gain + eq_gain, d8_sym = eq_gain ? eq_L : 1, g8_bp = bp_gain > xor3_i3 ? bp_gain : xor3_i3, d8_bp = bp_gain >= xor3_i3 ? bp_L : xor3_lag;
    size_t g16 = (pcm_asym && arch16_gain > (q16 >> PT_TWO)) ? arch16_gain + sym_gain : arch16_gain, deg = 0, w_star = 0, d_star = 0;
    if (g8_sym > eight_q) g8_sym = eight_q; if (g16 > eight_q) g16 = eight_q;
    if (g1 > deg) deg = g1, w_star = 1, d_star = d1;
    if (g16 > deg) deg = g16, w_star = PT_SIXTEEN, d_star = pcm16_L;
    if (arch8_gain > deg) deg = arch8_gain, w_star = PT_EIGHT, d_star = arch8_L;
    if (g8_sym > deg) deg = g8_sym, w_star = PT_EIGHT, d_star = d8_sym;
    if (g8_bp > deg) deg = g8_bp, w_star = PT_EIGHT, d_star = d8_bp;
    if (nib_gain > deg) deg = nib_gain, w_star = PT_FOUR, d_star = 1;
    if (!deg) { if (N >= PT_BYTE) out->otp_refused = 1; return; }
    out->w_star = w_star, out->delta_star = d_star, out->deg_q16 = deg, out->arch_q16 = arch_q, out->padic_q16 = padic_q, out->i3_q16 = i3_q;
    if (ca_gain && ca_w >= PT_EIGHT) out->ca_bytes = ca_w >> PT_THREE, out->ca_table = ca_tbl, out->ca_hit_q16 = ca_hit_q;
    if (pcm_mode && arch16_gain) out->pcm_mode = pcm_mode, out->pcm_lag = pcm16_L, out->pcm_err = pcm_err, out->pcm_hit_q16 = arch16_gain;
    if (arch8_gain) out->arch8_lag = arch8_L, out->arch8_err = arch8_err, out->arch8_hit_q16 = arch8_gain;
    if (eq_gain && eq_L >= PT_TWO && eq_L <= PT_THIRTY2) out->vig_lag = eq_L, out->vig_hit_q16 = eq_gain;
    if (lfsr_gain && lfsr_d && lfsr_d <= PT_THIRTY2) out->lfsr_deg = lfsr_d, out->lfsr_rev = tot[PT_OFF_GF2_BE] > tot[PT_OFF_GF2_LE] ? 1 : 0;
    if (tot[PT_OFF_DH_BLK]) {
        size_t db = tot[PT_OFF_DH_BLK];
        out->dh_q16 = (size_t)(((PtWide)tot[PT_OFF_DH_L1] << HOLD_FRACTION) / (db * SPAN_PLACES)) + (size_t)(((PtWide)tot[PT_OFF_DH_BP] << HOLD_FRACTION) / (db * PT_SIXTEEN));
    }
    size_t n0 = tot[PT_OFF_H0_N], n1 = tot[PT_OFF_H1_N], nt = n0 + n1;
    if (n0 >= SPAN_PLACES && n1 >= SPAN_PLACES) {
        size_t hp[PT_SIXTEEN]; for (size_t h = 0; h < PT_SIXTEEN; h++) hp[h] = tot[PT_OFF_H0_HI + h] + tot[PT_OFF_H1_HI + h];
        PtWide jt = (PtWide)nt * pt_hist_ent_tot(hp, PT_SIXTEEN, nt), hs0 = (PtWide)n0 * pt_hist_ent_tot(tot + PT_OFF_H0_HI, PT_SIXTEEN, n0), hs1 = (PtWide)n1 * pt_hist_ent_tot(tot + PT_OFF_H1_HI, PT_SIXTEEN, n1), jp = pt_pen_q16(PT_SIXTEEN - 1, nt);
        if (jt > hs0 + hs1 + jp) out->dh_q16 += (size_t)((jt - hs0 - hs1 - jp) / nt), out->n_cells++;
        if (pcm_asym) { PtWide c0 = (PtWide)tot[PT_OFF_H0_CD16] * n1, c1 = (PtWide)tot[PT_OFF_H1_CD16] * n0, cd = c0 > c1 ? c0 - c1 : c1 - c0, cs = c0 + c1; if (cs && (cd << PT_THREE) > cs) out->dh_q16 += (size_t)((cd << HOLD_FRACTION) / cs); }
    }
    if (arch_q) out->cell_face_arch = 1; if (padic_q) out->cell_face_padic = 1; if (sym_gain) out->cell_face_sym = 1;
    out->n_cells += out->cell_face_arch + out->cell_face_padic + out->cell_face_sym;
    if (!out->n_cells) out->n_cells = 1; if (tot[PT_OFF_DH_SEAM]) out->n_cells += tot[PT_OFF_DH_SEAM];
}

static bool pt_solve_lfsr(const unsigned char *buf, size_t len, size_t deg, bool rev, size_t *taps_out) {
    if (!buf || !deg || deg > PT_THIRTY2 || len < PT_SIXTEEN) return false;
    size_t use = len < PT_THIRTY2 ? len : PT_THIRTY2, nb = use * PT_EIGHT;
    if (nb < deg * PT_THREE + PT_EIGHT) return false;
    unsigned char bits[PT_BYTE];
    for (size_t i = 0; i < use; i++)
        for (size_t k = 0; k < PT_EIGHT; k++) bits[i * PT_EIGHT + k] = (unsigned char)((buf[i] >> (rev ? (PT_SEVEN - k) : k)) & 1);
    span row[PT_THIRTY2] = {0};
    size_t rank = 0;
    for (size_t t = deg; t < nb && rank < deg; t++) {
        span eq = (span)bits[t] << deg;
        for (size_t j = 0; j < deg; j++) if (bits[t - 1 - j]) eq |= (span)1 << j;
        for (size_t r = 0; r < deg; r++) if (row[r] && ((eq >> r) & 1)) eq ^= row[r];
        span low = eq & (((span)1 << deg) - 1);
        if (!low) continue;
        size_t p = (size_t)__builtin_ctzll(low);
        for (size_t r = 0; r < deg; r++) if (row[r] && ((row[r] >> p) & 1)) row[r] ^= eq;
        row[p] = eq, rank++;
    }
    if (rank < deg) return false;
    span taps = 0;
    for (size_t r = 0; r < deg; r++) if ((row[r] >> deg) & 1) taps |= (span)1 << r;
    size_t ok = 0, tot = nb - deg;
    for (size_t t = deg; t < nb; t++) {
        span st = 0;
        for (size_t j = 0; j < deg; j++) if (bits[t - 1 - j]) st |= (span)1 << j;
        if (((size_t)__builtin_parityll(st & taps) & 1) == (size_t)bits[t]) ok++;
    }
    if (ok * PT_SIXTEEN < tot * (PT_SIXTEEN - 1)) return false;
    *taps_out = (size_t)taps;
    return true;
}

void planes_tower_scan(Card *card, const unsigned char *buf, size_t len, PlanesTowerReport *out) {
    if (!out) return; *out = (PlanesTowerReport){0}; if (!buf || !len) return;
    size_t total_blks = (len + SPAN_PLACES - 1) / SPAN_PLACES, n_blks = total_blks, scan_len = len, stride_blk = 0;
    const unsigned char *scan_buf = buf; unsigned char *tmp = NULL;
    if (len > PT_FULL_CAP && total_blks > PT_SAMPLE_BLKS) {
        n_blks = PT_SAMPLE_BLKS, stride_blk = 1, scan_len = n_blks * (SPAN_PLACES << 1), tmp = nought(scan_len, 1);
        for (size_t b = 0; b < n_blks; b++) {
            size_t sb = 1 + (b * (total_blks - PT_TWO)) / (n_blks - 1);
            memcpy(tmp + (b << 1) * SPAN_PLACES, buf + (sb - 1) * SPAN_PLACES, SPAN_PLACES << 1);
        }
        scan_buf = tmp;
    }
    size_t tot[PLANES_TOWER_STRIDE] = {0};
    if (!card) {
        for (size_t b = 0; b < n_blks; b++) planes_scan_block(scan_buf, scan_len, stride_blk ? ((b << 1) + 1) : b, tot);
    } else {
        size_t launches = 0, ns = 0; (void)card_waited(card, &launches, &ns);
        if (!launches || atomic_load_explicit(&planes_loaded_card, memory_order_acquire) != (size_t)card)
            card_load(card, "planes", planes_lanes), atomic_store_explicit(&planes_loaded_card, (size_t)card, memory_order_release);
        size_t n_lanes = n_blks < PT_MAX_LANES ? n_blks : PT_MAX_LANES, out_words = n_lanes * PLANES_TOWER_STRIDE, out_bytes = out_words * sizeof(size_t);
        size_t d_in = card_alloc(card, scan_len), d_out = card_alloc(card, out_bytes);
        card_put(card, d_in, scan_buf, scan_len);
        PlanesTowerOps op = {.data = d_in, .out = d_out, .n_bytes = scan_len, .n_blocks = n_blks, .n_lanes = n_lanes, .stride_blk = stride_blk};
        card_run(card, "planes_tower_scan_blocks", n_lanes, (void *[]){&op}), card_wait(card);
        size_t *h_out = nought(out_words, sizeof *h_out); card_get(card, h_out, d_out, out_bytes);
        for (size_t l = 0; l < n_lanes; l++) for (size_t j = 0; j < PLANES_TOWER_STRIDE; j++) tot[j] += h_out[l * PLANES_TOWER_STRIDE + j];
        free(h_out), card_free(card, d_in), card_free(card, d_out);
    }
    free(tmp), pt_reduce_report(tot, len, total_blks, out);
    if (out->lfsr_deg && !pt_solve_lfsr(buf, len, out->lfsr_deg, out->lfsr_rev != 0, &out->lfsr_taps))
        out->lfsr_deg = out->lfsr_rev = out->lfsr_taps = 0;
}

void planes_report_merge(PlanesTowerReport *dst, const PlanesTowerReport *src) {
    if (!dst || !src || !src->n_bytes) return; if (!dst->n_bytes) { *dst = *src; return; }
    dst->n_bytes += src->n_bytes, dst->n_blocks += src->n_blocks, dst->n_cells += src->n_cells, dst->otp_refused += src->otp_refused;
    dst->cell_face_arch += src->cell_face_arch, dst->cell_face_padic += src->cell_face_padic, dst->cell_face_sym += src->cell_face_sym;
    if (src->deg_q16 >= dst->deg_q16 && src->deg_q16) dst->w_star = src->w_star, dst->delta_star = src->delta_star, dst->deg_q16 = src->deg_q16;
    if (src->arch_q16 > dst->arch_q16) dst->arch_q16 = src->arch_q16; if (src->padic_q16 > dst->padic_q16) dst->padic_q16 = src->padic_q16;
    if (src->i3_q16 > dst->i3_q16) dst->i3_q16 = src->i3_q16; if (src->dh_q16 > dst->dh_q16) dst->dh_q16 = src->dh_q16;
    if (src->ca_hit_q16 > dst->ca_hit_q16 && src->ca_bytes) dst->ca_bytes = src->ca_bytes, dst->ca_table = src->ca_table, dst->ca_hit_q16 = src->ca_hit_q16;
    if (src->pcm_hit_q16 > dst->pcm_hit_q16 && src->pcm_mode) dst->pcm_mode = src->pcm_mode, dst->pcm_lag = src->pcm_lag, dst->pcm_err = src->pcm_err, dst->pcm_hit_q16 = src->pcm_hit_q16;
    if (src->arch8_hit_q16 > dst->arch8_hit_q16 && src->arch8_lag) dst->arch8_lag = src->arch8_lag, dst->arch8_err = src->arch8_err, dst->arch8_hit_q16 = src->arch8_hit_q16;
    if (src->vig_hit_q16 > dst->vig_hit_q16 && src->vig_lag) dst->vig_lag = src->vig_lag, dst->vig_hit_q16 = src->vig_hit_q16;
    if (src->lfsr_taps && !dst->lfsr_taps) dst->lfsr_deg = src->lfsr_deg, dst->lfsr_rev = src->lfsr_rev, dst->lfsr_taps = src->lfsr_taps;
}
