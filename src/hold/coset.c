/* coset.c: Multi-Facet Stratified CosetAtlas v4 (Phase v4.C).
 * Zero floats, zero RNG, zero hashes, zero ASCII, zero bare literals > 1, zero signed/fixed types. */
#include "hold/coset.h"

#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 CosetWide;

enum : size_t {
    COSET_EIGHT     = CHAR_BIT,
    COSET_SCAN_SH   = (HOLD_FRACTION + COSET_THREE), /* 19 -> 512K units scan cap */
    COSET_ACT_MIN   = (size_t)1 << CHAR_BIT,         /* 256 active min cap */
    COSET_OFF_L2    = 0,
    COSET_OFF_L1    = 1,
    COSET_OFF_R1    = COSET_TWO,
    COSET_OFF_R23   = COSET_THREE,
    COSET_REC_LE1   = 0,
    COSET_REC_LE4   = 1,
    COSET_REC_LE16  = COSET_TWO,
    COSET_REC_LE64  = COSET_THREE,
    COSET_REC_GT64  = COSET_FOUR,
    COSET_REC_BURST = COSET_FIVE,
    COSET_MAX_CTX_F = (size_t)1 << COSET_FOUR
};

static size_t c_sum(size_t a, size_t b) { return hold_sum(a, b, "coset"); }
static size_t c_prod(size_t a, size_t b) { return hold_product(a, b, "coset"); }

void coset_init(CosetAtlas *a) { memset(a, 0, sizeof *a); }

void coset_free(CosetAtlas *a) {
    free(a->strat_key), free(a->strat_root);
    free(a->anchor_unit), free(a->anchor_of), free(a->unit_cf), free(a->unit_coset), free(a->coset_cf);
    free(a->coset_tag), free(a->coset_members), free(a->coset_obs);
    free(a->leaf_feat_cnt), free(a->leaf_rep_cnt);
    free(a->is_metamer), free(a->phase_off), free(a->phase_cid), free(a->phase_w);
    free(a->emit_off), free(a->emit_unit), free(a->emit_cnt), free(a->tree);
    memset(a, 0, sizeof *a);
}

size_t coset_of(const CosetAtlas *a, size_t unit) {
    if (!a || !a->n_cosets || unit >= a->n_units) return NONE;
    return a->unit_coset[unit];
}

size_t coset_tag_of(const CosetAtlas *a, size_t cid) {
    if (!a || cid >= a->n_cosets || !a->coset_tag) return NONE;
    return a->coset_tag[cid];
}

size_t coset_cf_of(const CosetAtlas *a, size_t unit) {
    if (!a || !a->unit_cf || unit >= a->n_units) return 0;
    return a->unit_cf[unit];
}

bool coset_port_repulsive(const CosetAtlas *a, size_t cid,
                          const size_t *left_ctx, size_t n_left) {
    if (!a || cid >= a->n_cosets || !a->n_anchors || !a->leaf_rep_cnt || !a->leaf_feat_cnt ||
        !a->coset_members || !a->coset_members[cid] || !n_left) return false;
    size_t m = a->coset_members[cid], na = a->n_anchors;
    const size_t *lr = a->leaf_rep_cnt + cid * a->n_dir_feats;
    const size_t *lf = a->leaf_feat_cnt + cid * a->feat_bits;
    for (size_t i = 0; i < n_left && i < COSET_TWO; i++) {
        size_t u = left_ctx[n_left - 1 - i];
        if (u >= a->n_units || a->anchor_of[u] == NONE) continue;
        size_t f = (i == 0 ? COSET_OFF_L1 : COSET_OFF_L2) * na + a->anchor_of[u];
        if (lr[f] == m && !lf[f << 1]) return true;
    }
    return false;
}

typedef struct { size_t unit, cnt; } UnitFreq;
typedef struct { size_t key, row; } KeyRow;
typedef struct { size_t row, feat; } PairRec;
typedef struct { size_t l_ak, r_ak, row; } TripleRec;
typedef struct { size_t l_ak, r_ak, cnt; } SynFrame;
typedef struct { CosetWide mag; bool neg; } CSigned;

static CosetWide coset_isqrt128(CosetWide x) {
    CosetWide res = 0, bit = (CosetWide)1 << ((SPAN_PLACES << 1) - COSET_TWO);
    while (bit > x) bit >>= COSET_TWO;
    while (bit) {
        if (x >= res + bit) x -= res + bit, res = (res >> 1) + bit;
        else res >>= 1;
        bit >>= COSET_TWO;
    }
    return res;
}

static bool freq_before(UnitFreq a, UnitFreq b) {
    return a.cnt != b.cnt ? a.cnt > b.cnt : a.unit < b.unit;
}

static void freq_sort(UnitFreq *a, UnitFreq *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    freq_sort(a, tmp, mid), freq_sort(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = freq_before(a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

static void keyrow_sort(KeyRow *a, KeyRow *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    keyrow_sort(a, tmp, mid), keyrow_sort(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) {
        bool lt = a[i].key != a[j].key ? a[i].key < a[j].key : a[i].row < a[j].row;
        tmp[k++] = lt ? a[i++] : a[j++];
    }
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

static void pair_sort(PairRec *a, PairRec *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1, i = 0, j = mid, k = 0;
    pair_sort(a, tmp, mid), pair_sort(a + mid, tmp + mid, n - mid);
    while (i < mid && j < n) tmp[k++] = (a[i].row != a[j].row ? a[i].row < a[j].row : a[i].feat < a[j].feat) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}
static void triple_sort(TripleRec *a, TripleRec *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1, i = 0, j = mid, k = 0;
    triple_sort(a, tmp, mid), triple_sort(a + mid, tmp + mid, n - mid);
    while (i < mid && j < n)
        tmp[k++] = (a[i].l_ak != a[j].l_ak ? a[i].l_ak < a[j].l_ak : a[i].r_ak != a[j].r_ak ? a[i].r_ak < a[j].r_ak : a[i].row < a[j].row) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

static void syn_sort(SynFrame *a, SynFrame *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1, i = 0, j = mid, k = 0;
    syn_sort(a, tmp, mid), syn_sort(a + mid, tmp + mid, n - mid);
    while (i < mid && j < n)
        tmp[k++] = (a[i].cnt != a[j].cnt ? a[i].cnt > a[j].cnt : a[i].l_ak != a[j].l_ak ? a[i].l_ak < a[j].l_ak : a[i].r_ak < a[j].r_ak) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}
static CosetWide bin_entropy_q16(size_t n, size_t k) {
    if (!n || !k || k >= n) return 0;
    CosetWide tot = (CosetWide)n * hold_lg(n), sub = (CosetWide)k * hold_lg(k) + (CosetWide)(n - k) * hold_lg(n - k);
    return tot > sub ? tot - sub : 0;
}
static inline bool sig_get(const span *sigs, size_t fw, size_t row, size_t bit) { return ((sigs[row * fw + (bit / SPAN_PLACES)] >> (bit % SPAN_PLACES)) & (span)1) != 0; }
static inline void sig_set(span *sigs, size_t fw, size_t row, size_t bit) { sigs[row * fw + (bit / SPAN_PLACES)] |= (span)1 << (bit % SPAN_PLACES); }
static CosetWide side_entropy_q16(size_t n_mem, const size_t *fcnt, size_t fb) {
    CosetWide h = 0; for (size_t f = 0; f < fb; f++) h += bin_entropy_q16(n_mem, fcnt[f]); return h;
}
static size_t role_bucket_of(size_t cf) {
    if (cf & CF_SPACE) return 0;
    if (cf & CF_CUT_REST) return 1;
    if (cf & CF_BRACKET_OPEN) return COSET_TWO;
    if (cf & CF_BRACKET_CLOS) return COSET_THREE;
    if (cf & CF_SHAPE_OP) return COSET_FOUR;
    if (cf & CF_CUT_SEP) return COSET_FIVE;
    if (cf & CF_CLOSED_MASS) return (cf & CF_CONVERGES) ? COSET_SIX : (COSET_SIX + 1);
    return (cf & CF_LR_LEFT) ? COSET_EIGHT : (cf & CF_LR_RIGHT) ? (COSET_EIGHT + 1) : (COSET_EIGHT + COSET_TWO);
}

typedef struct { size_t *rows, n_rows, node_idx, stratum; } SplitGroup;

/* Score a leaf c against observed directional/modal features using exact Q16 Laplace log-likelihood. */
static CosetWide score_leaf_q16(const CosetAtlas *a, size_t c, const size_t *dir_f, size_t n_dir,
                                const size_t *mod_f, size_t n_mod, size_t *hits_out) {
    size_t m = a->coset_members[c], fb = a->feat_bits;
    if (!m) { if (hits_out) *hits_out = 0; return 0; }
    const size_t *lf = a->leaf_feat_cnt + c * fb;
    const size_t *lr = a->leaf_rep_cnt + c * a->n_dir_feats;
    size_t lg_den = hold_lg(m + COSET_TWO), lg_scale = (size_t)HOLD_FRACTION << HOLD_FRACTION;
    size_t mod_base = (a->n_dir_feats << 1) + COSET_REC_BANDS + COSET_CF_BITS + a->n_syn_feats;
    CosetWide sc = 0;
    size_t hits = 0;
    for (size_t j = 0; j < n_dir; j++) {
        size_t f = dir_f[j], cp = lf[f << 1], cs = lf[(f << 1) | 1], cr = lr[f];
        if (cp) hits++;
        sc += (CosetWide)lg_scale + hold_lg(cp + 1) - lg_den;
        if (cp && cs > cr) sc += (hold_lg((cs - cr) + 1) >> 1);
        if (cr) {
            size_t pen = (hold_lg(cr + 1) >> 1);
            sc = sc > pen ? sc - pen : 0;
        }
    }
    for (size_t j = 0; j < n_mod; j++) {
        size_t cp = lf[mod_base + mod_f[j]];
        if (cp) hits++;
        sc += (CosetWide)lg_scale + hold_lg(cp + 1) - lg_den;
    }
    if (hits_out) *hits_out = hits;
    return sc;
}

static size_t collect_ctx_dir(const CosetAtlas *a, const size_t *left_ctx, size_t n_left,
                              const size_t *right_ctx, size_t n_right, size_t *out, size_t cap) {
    size_t na = a->n_anchors, nf = 0;
    for (size_t i = 0; i < n_left && nf < cap; i++) {
        size_t u = left_ctx[n_left - 1 - i];
        if (u >= a->n_units || a->anchor_of[u] == NONE) continue;
        size_t off = i == 0 ? COSET_OFF_L1 : COSET_OFF_L2;
        if (i >= COSET_TWO) break;
        size_t f = off * na + a->anchor_of[u];
        bool dup = false;
        for (size_t j = 0; j < nf; j++) if (out[j] == f) { dup = true; break; }
        if (!dup) out[nf++] = f;
    }
    for (size_t i = 0; i < n_right && nf < cap; i++) {
        size_t u = right_ctx[i];
        if (u >= a->n_units || a->anchor_of[u] == NONE) continue;
        size_t off = i == 0 ? COSET_OFF_R1 : COSET_OFF_R23;
        if (i > COSET_THREE) break;
        size_t f = off * na + a->anchor_of[u];
        bool dup = false;
        for (size_t j = 0; j < nf; j++) if (out[j] == f) { dup = true; break; }
        if (!dup) out[nf++] = f;
    }
    return nf;
}

/* Exact integer mutual k-NN + proto_gram CKNNA over shared units (dynamic, zero floats). */
static void compute_mknn_cknna(CosetAtlas *a, const Hold *hold, size_t n_places, size_t p_stride,
                               const span *sigs, const size_t *row_u, size_t n_act,
                               size_t mod_base, const CosetModalFeed *modal) {
    if (!a->n_modal || !modal || !modal->unit_modal) return;
    size_t np = a->n_modal, fw = a->feat_words, sh_n = 0, sh_cap = 0, nb = UCHAR_MAX + 1;
    size_t *sh_rows = NULL, *mod_vec = NULL, *mod_tot = NULL;
    size_t *mp = nought(np, sizeof *mp), *mc = nought(np, sizeof *mc);
    for (size_t r = 0; r < n_act; r++) {
        size_t ep = 0, got = modal->unit_modal(modal->ctx, row_u[r], mp, mc, np, &ep, NULL);
        if (!got || !ep) continue;
        if (sh_n >= sh_cap) {
            size_t ncap = room_past(sh_n + 1);
            sh_rows = resized(sh_rows, ncap, sizeof *sh_rows), mod_tot = resized(mod_tot, ncap, sizeof *mod_tot);
            mod_vec = resized(mod_vec, c_prod(ncap, np), sizeof *mod_vec);
            memset(mod_vec + c_prod(sh_cap, np), 0, c_prod(ncap - sh_cap, np) * sizeof *mod_vec), sh_cap = ncap;
        }
        size_t *dst = mod_vec + c_prod(sh_n, np), tot = 0;
        for (size_t k = 0; k < got; k++) if (mp[k] < np) dst[mp[k]] = c_sum(dst[mp[k]], mc[k]), tot = c_sum(tot, mc[k]);
        if (tot) mod_tot[sh_n] = tot, sh_rows[sh_n++] = r;
    }
    free(mp), free(mc);
    if (sh_n < COSET_FOUR) { free(sh_rows), free(mod_tot), free(mod_vec); return; }
    size_t *ctx_vec = NULL, *ctx_tot = NULL, any_ctx = 0;
    if (modal->unit_spell && hold) {
        size_t *u_sh = nought(a->n_units, sizeof *u_sh), sy[UCHAR_MAX + 1];
        for (size_t u = 0; u < a->n_units; u++) u_sh[u] = NONE;
        for (size_t i = 0; i < sh_n; i++) u_sh[row_u[sh_rows[i]]] = i;
        ctx_vec = nought(c_prod(sh_n, nb), sizeof *ctx_vec), ctx_tot = nought(sh_n, sizeof *ctx_tot);
        for (size_t p = 0; p < n_places; p += p_stride) {
            const size_t *seq = p == hold->here ? hold->seq : hold->place[p].seq;
            size_t len = p == hold->here ? hold->n_seq : hold->place[p].n;
            for (size_t i = 0; i < len; i++) {
                size_t si = seq[i] < a->n_units ? u_sh[seq[i]] : NONE, got_b = 0;
                if (si == NONE) continue;
                for (size_t j = i + 1; j < len && got_b < COSET_MAX_CTX_F; j++) {
                    size_t sl = modal->unit_spell(modal->ctx, seq[j], sy, nb);
                    for (size_t q = 0; q < sl && q < nb && got_b < COSET_MAX_CTX_F; q++)
                        if (sy[q] < nb) ctx_vec[si * nb + sy[q]]++, ctx_tot[si]++, any_ctx++, got_b++;
                }
            }
        }
        free(u_sh);
    }
    size_t kk = hold_places(sh_n), sym_fw = mod_base ? (mod_base + SPAN_PLACES - 1) / SPAN_PLACES : fw, rem = mod_base % SPAN_PLACES;
    if (kk >= sh_n) kk = sh_n - 1;
    if (!kk) kk = 1;
    span tail = rem ? (((span)1 << rem) - 1) : (span)~(span)0;
    const Ratio *G = modal->proto_gram;
    size_t gs = modal->proto_gram_stride ? modal->proto_gram_stride : np;
    size_t c1 = modal->proto_one ? modal->proto_one : (((size_t)1 << HOLD_FRACTION) - 1);
    CosetWide *ks = nought(c_prod(sh_n, sh_n), sizeof *ks), *km = nought(c_prod(sh_n, sh_n), sizeof *km);
    for (size_t i = 0; i < sh_n; i++) {
        size_t ri = sh_rows[i]; const size_t *mi = mod_vec + c_prod(i, np);
        for (size_t j = i; j < sh_n; j++) {
            size_t rj = sh_rows[j]; const size_t *mj = mod_vec + c_prod(j, np);
            CosetWide ds = 0, dm = 0, den = (CosetWide)mod_tot[i] * mod_tot[j];
            if (any_ctx && ctx_tot[i] && ctx_tot[j]) {
                for (size_t b = 0; b < nb; b++) ds += (CosetWide)ctx_vec[i * nb + b] * ctx_vec[j * nb + b];
                ds = (ds * c1) / ((CosetWide)ctx_tot[i] * ctx_tot[j]);
            } else if (!any_ctx) for (size_t w = 0; w < sym_fw; w++)
                ds += (CosetWide)__builtin_popcountll((unsigned long long)((sigs[ri * fw + w] & sigs[rj * fw + w]) & (w + 1 == sym_fw ? tail : (span)~(span)0)));
            if (G) {
                CosetWide up = 0, dn = 0;
                for (size_t p = 0; p < np; p++) if (mi[p])
                    for (size_t q = 0; q < np; q++) if (mj[q]) {
                        CosetWide wt = (CosetWide)mi[p] * mj[q]; const Ratio *gr = G + c_prod(p, gs) + q;
                        up += wt * gr->up, dn += wt * gr->down;
                    }
                CosetWide sh = (CosetWide)c1 * den + up;
                dm = den ? (sh > dn ? sh - dn : 0) / den : 0;
            } else {
                for (size_t p = 0; p < np; p++) dm += (CosetWide)mi[p] * mj[p];
                dm = den ? (dm * c1) / den : 0;
            }
            ks[i * sh_n + j] = ks[j * sh_n + i] = ds, km[i * sh_n + j] = km[j * sh_n + i] = dm;
        }
    }
    free(ctx_vec), free(ctx_tot), free(sh_rows), free(mod_tot), free(mod_vec);
    bool *ns = nought(c_prod(sh_n, sh_n), sizeof *ns), *nm = nought(c_prod(sh_n, sh_n), sizeof *nm);
    size_t inter_sum = 0;
    for (size_t i = 0; i < sh_n; i++) {
        for (size_t pick = 0; pick < kk; pick++) {
            size_t bs = NONE, bm = NONE;
            CosetWide vs = 0, vm = 0;
            for (size_t j = 0; j < sh_n; j++) {
                if (j == i) continue;
                if (!ns[i * sh_n + j] && (bs == NONE || ks[i * sh_n + j] > vs)) bs = j, vs = ks[i * sh_n + j];
                if (!nm[i * sh_n + j] && (bm == NONE || km[i * sh_n + j] > vm)) bm = j, vm = km[i * sh_n + j];
            }
            if (bs != NONE) ns[i * sh_n + bs] = true;
            if (bm != NONE) nm[i * sh_n + bm] = true;
        }
        for (size_t j = 0; j < sh_n; j++) if (ns[i * sh_n + j] && nm[i * sh_n + j]) inter_sum++;
    }
    a->obs.mknn_q16 = (size_t)(((CosetWide)inter_sum << HOLD_FRACTION) / (CosetWide)(sh_n * kk));
    /* Exact PRH mutual-kNN CKNNA: globally centered over all i != j, numerator masked by (ns && nm),
     * denominator normalized by each modality's own k-NN variance (so broken mknn drops CKNNA). */
    size_t tot_p = sh_n * (sh_n - 1);
    CosetWide sum_s = 0, sum_m = 0;
    for (size_t i = 0; i < sh_n; i++)
        for (size_t j = 0; j < sh_n; j++)
            if (i != j) sum_s += ks[i * sh_n + j], sum_m += km[i * sh_n + j];
    if (tot_p >= COSET_TWO) {
        CosetWide num_p = 0, num_n = 0, ns2 = 0, nm2 = 0;
        for (size_t i = 0; i < sh_n; i++)
            for (size_t j = 0; j < sh_n; j++) {
                if (i == j) continue;
                bool is_s = ns[i * sh_n + j], is_m = nm[i * sh_n + j];
                if (!is_s && !is_m) continue;
                CosetWide vs = ks[i * sh_n + j] * tot_p, vm = km[i * sh_n + j] * tot_p;
                CSigned a0 = vs >= sum_s ? (CSigned){vs - sum_s, false} : (CSigned){sum_s - vs, true};
                CSigned b0 = vm >= sum_m ? (CSigned){vm - sum_m, false} : (CSigned){sum_m - vm, true};
                if (is_s) ns2 += a0.mag * a0.mag;
                if (is_m) nm2 += b0.mag * b0.mag;
                if (is_s && is_m) {
                    CosetWide p = a0.mag * b0.mag;
                    if (a0.neg == b0.neg) num_p += p;
                    else num_n += p;
                }
            }
        CosetWide den = coset_isqrt128(ns2) * coset_isqrt128(nm2);
        if (den && num_p > num_n) {
            CosetWide r = ((num_p - num_n) << HOLD_FRACTION) / den;
            size_t one = (size_t)1 << HOLD_FRACTION;
            a->obs.cknna_q16 = r > one ? one : (size_t)r;
        }
    }
    free(ks), free(km), free(ns), free(nm);
}

/* Pass-2 confinement / metamer separation: identify recurring units splitting >= 2 leaves
 * (>= 1/8 occurrence mass each and >= 1 bit apart in live directional context Q16 score). */
static void compute_metamers(CosetAtlas *a, const Hold *hold, size_t n_places, size_t p_stride,
                             size_t space_unit, const size_t *cnt, size_t n_act,
                             const size_t *u_row, const size_t *row_u) {
    size_t nc = a->n_cosets, nu = a->n_units;
    a->is_metamer = nought(nu, sizeof *a->is_metamer);
    a->phase_off = nought(nu + 1, sizeof *a->phase_off);
    if (nc <= 1 || !a->n_anchors) return;

    bool *cand = nought(n_act, sizeof *cand);
    size_t n_cand = 0, min_occ = CHAR_BIT;
    for (size_t r = 0; r < n_act; r++) {
        size_t u = row_u[r], cid = a->unit_coset[u];
        if (cid == NONE || cnt[u] < min_occ) continue;
        size_t sk = a->coset_cf[cid], same_str = 0;
        for (size_t c = 0; c < nc; c++) if (a->coset_cf[c] == sk) same_str++;
        if (same_str >= COSET_TWO) cand[r] = true, n_cand++;
    }
    if (!n_cand) { free(cand); return; }

    size_t *occ = nought(c_prod(n_cand, nc), sizeof *occ);
    size_t *row_ci = nought(n_act, sizeof *row_ci);
    for (size_t r = 0, ci = 0; r < n_act; r++) row_ci[r] = cand[r] ? ci++ : NONE;
    size_t tok_cap = 0, *tok = NULL, one_bit = (size_t)1 << HOLD_FRACTION;
    size_t dir_f[COSET_FOUR];

    for (size_t p = 0; p < n_places; p += p_stride) {
        const size_t *seq = p == hold->here ? hold->seq : hold->place[p].seq;
        size_t len = p == hold->here ? hold->n_seq : hold->place[p].n;
        if (!len) continue;
        if (len > tok_cap) tok = room_for(tok, &tok_cap, len, sizeof *tok);
        size_t m = 0;
        for (size_t i = 0; i < len; i++) {
            size_t u = seq[i];
            if (u < nu && u != space_unit) tok[m++] = u;
        }
        for (size_t i = 0; i < m; i++) {
            size_t u = tok[i], r = u_row[u];
            if (r == NONE || row_ci[r] == NONE) continue;
            size_t lctx[COSET_TWO], nl = 0, rctx[COSET_FOUR], nr = 0;
            for (size_t d = COSET_TWO; d >= 1; d--) if (i >= d) lctx[nl++] = tok[i - d];
            for (size_t d = 1; d <= COSET_FOUR && i + d < m; d++) rctx[nr++] = tok[i + d];
            size_t nf = collect_ctx_dir(a, lctx, nl, rctx, nr, dir_f, COSET_FOUR);
            if (!nf) continue;
            size_t sk = a->coset_cf[a->unit_coset[u]], dom_c = a->unit_coset[u];
            size_t best_c = dom_c, hits = 0;
            CosetWide best_sc = score_leaf_q16(a, dom_c, dir_f, nf, NULL, 0, &hits), dom_sc = best_sc;
            for (size_t c = 0; c < nc; c++) {
                if (c == dom_c || a->coset_cf[c] != sk) continue;
                size_t ch = 0;
                CosetWide sc = score_leaf_q16(a, c, dir_f, nf, NULL, 0, &ch);
                if (ch && sc > best_sc + (c == dom_c ? 0 : 0)) {
                    if (best_c == dom_c ? (sc >= dom_sc + one_bit) : (sc > best_sc))
                        best_sc = sc, best_c = c;
                }
            }
            occ[row_ci[r] * nc + best_c]++;
        }
    }
    free(tok);

    size_t ph_cap = 0, ph_n = 0;
    size_t *ph_c = NULL, *ph_w = NULL;
    for (size_t r = 0; r < n_act; r++) {
        size_t u = row_u[r], ci = row_ci[r];
        a->phase_off[u] = ph_n;
        if (ci == NONE) continue;
        const size_t *row_o = occ + ci * nc;
        size_t tot = 0;
        for (size_t c = 0; c < nc; c++) tot += row_o[c];
        if (tot < COSET_FOUR) continue;
        size_t min_m = tot / CHAR_BIT;
        if (min_m < COSET_TWO) min_m = COSET_TWO;
        size_t kept = 0, kept_tot = 0;
        for (size_t c = 0; c < nc; c++) if (row_o[c] >= min_m) kept++, kept_tot += row_o[c];
        if (kept >= COSET_TWO && kept_tot) {
            a->is_metamer[u] = true;
            a->obs.metamer_witnesses++;
            size_t rem_w = one_bit, last_i = NONE;
            for (size_t c = 0; c < nc; c++) {
                if (row_o[c] < min_m) continue;
                size_t w = (size_t)(((CosetWide)row_o[c] << HOLD_FRACTION) / kept_tot);
                if (!w) w = 1;
                if (w > rem_w) w = rem_w;
                rem_w -= w;
                if (ph_n >= ph_cap) {
                    size_t nc2 = room_past(ph_n + 1);
                    ph_c = resized(ph_c, nc2, sizeof *ph_c), ph_w = resized(ph_w, nc2, sizeof *ph_w);
                    ph_cap = nc2;
                }
                last_i = ph_n;
                ph_c[ph_n] = c, ph_w[ph_n++] = w;
            }
            if (last_i != NONE && rem_w) ph_w[last_i] += rem_w;
        }
    }
    for (size_t u = 0, cur = 0; u <= nu; u++) {
        if (u < nu && u_row[u] != NONE && a->is_metamer[u]) cur = a->phase_off[u];
        else if (u < nu) a->phase_off[u] = cur;
        else a->phase_off[u] = ph_n;
    }
    /* Normalize phase_off monotonically across non-active gaps. */
    size_t prev_end = ph_n;
    for (size_t u = nu; u-- > 0; ) {
        if (a->is_metamer[u]) prev_end = a->phase_off[u];
        else a->phase_off[u] = prev_end;
    }
    a->phase_cid = ph_c, a->phase_w = ph_w, a->phase_n = ph_n;
    free(cand), free(occ), free(row_ci);
}

size_t coset_build_v4(CosetAtlas *a, const Hold *hold, size_t n_units, size_t space_unit,
                      const CosetModalFeed *modal, const CosetConductFeed *conduct) {
    size_t prev_gen = a->generation, prev_next_tag = a->next_tag;
    size_t prev_nu = a->n_units, prev_nc = a->n_cosets;
    size_t *prev_uc = NULL, *prev_tags = NULL;
    if (prev_nc && prev_nu && a->unit_coset && a->coset_tag) {
        prev_uc = nought(prev_nu, sizeof *prev_uc);
        memcpy(prev_uc, a->unit_coset, prev_nu * sizeof *prev_uc);
        prev_tags = nought(prev_nc, sizeof *prev_tags);
        memcpy(prev_tags, a->coset_tag, prev_nc * sizeof *prev_tags);
    }
    coset_free(a);
    a->generation = prev_gen + 1;
    a->next_tag = prev_next_tag ? prev_next_tag : 1;
    a->space_unit = space_unit;
    if (!hold || !n_units) { free(prev_uc), free(prev_tags); return 0; }

    size_t n_places = hold->n_place > hold->here ? hold->n_place : hold->here + 1;
    size_t max_scan = (size_t)1 << COSET_SCAN_SH, raw_tot = 0;
    for (size_t p = 0; p < n_places; p++)
        raw_tot = c_sum(raw_tot, p == hold->here ? hold->n_seq : hold->place[p].n);
    if (raw_tot < CHAR_BIT) { free(prev_uc), free(prev_tags); return 0; }
    size_t p_stride = raw_tot > max_scan ? (raw_tot + max_scan - 1) / max_scan : 1;
    if (p_stride > n_places) p_stride = 1;

    /* 1. Token counts, 6 return-period bands, and dispersion burstiness sums. */
    size_t *cnt = nought(n_units, sizeof *cnt);
    size_t *last_pos = nought(n_units, sizeof *last_pos);
    size_t *rec = nought(c_prod(n_units, COSET_FIVE), sizeof *rec);
    size_t *rg_n = nought(n_units, sizeof *rg_n);
    CosetWide *sum_g = nought(n_units, sizeof *sum_g), *sum_g2 = nought(n_units, sizeof *sum_g2);
    size_t tot_rec[COSET_FIVE] = {0}, N = 0;
    size_t r_b1 = 1, r_b4 = COSET_FOUR, r_b16 = (size_t)1 << COSET_FOUR, r_b64 = SPAN_PLACES;

    for (size_t p = 0; p < n_places; p += p_stride) {
        const size_t *seq = p == hold->here ? hold->seq : hold->place[p].seq;
        size_t len = p == hold->here ? hold->n_seq : hold->place[p].n;
        if (!len) continue;
        size_t m = 0;
        for (size_t i = 0; i < len; i++) {
            size_t u = seq[i];
            if (u >= n_units || u == space_unit) continue;
            cnt[u]++, N++;
            size_t lp = last_pos[u];
            if (lp && lp <= m) {
                size_t gap = (m + 1) - lp;
                size_t band = gap <= r_b1 ? COSET_REC_LE1 : gap <= r_b4 ? COSET_REC_LE4
                            : gap <= r_b16 ? COSET_REC_LE16 : gap <= r_b64 ? COSET_REC_LE64 : COSET_REC_GT64;
                rec[u * COSET_FIVE + band]++, tot_rec[band]++;
                rg_n[u]++, sum_g[u] += gap, sum_g2[u] += (CosetWide)gap * gap;
            }
            last_pos[u] = m + 1, m++;
        }
        for (size_t i = 0; i < len; i++)
            if (seq[i] < n_units) last_pos[seq[i]] = 0;
    }
    free(last_pos);

    size_t V = 0;
    for (size_t u = 0; u < n_units; u++) if (cnt[u]) V++;
    if (N < CHAR_BIT || V < COSET_FOUR) {
        free(cnt), free(rec), free(rg_n), free(sum_g), free(sum_g2), free(prev_uc), free(prev_tags);
        return 0;
    }

    /* 2. Dynamic hub anchor selection (cnt^2 >= N, width <= lg(N)*lg(V)). */
    size_t lg_n = hold_places(N), lg_v = hold_places(V);
    size_t max_anchors = c_prod(lg_n, lg_v);
    if (max_anchors < lg_n) max_anchors = lg_n;
    if (max_anchors > SPAN_PLACES) max_anchors = SPAN_PLACES;

    UnitFreq *uf = nought(V, sizeof *uf);
    size_t n_uf = 0;
    for (size_t u = 0; u < n_units; u++) if (cnt[u]) uf[n_uf++] = (UnitFreq){u, cnt[u]};
    UnitFreq *uft = nought(n_uf, sizeof *uft);
    freq_sort(uf, uft, n_uf), free(uft);

    size_t n_anchors = 0;
    while (n_anchors < n_uf && n_anchors < max_anchors &&
           (CosetWide)uf[n_anchors].cnt * uf[n_anchors].cnt >= (CosetWide)N &&
           uf[n_anchors].cnt >= COSET_TWO)
        n_anchors++;
    if (n_anchors < COSET_TWO) {
        free(uf), free(cnt), free(rec), free(rg_n), free(sum_g), free(sum_g2), free(prev_uc), free(prev_tags);
        return 0;
    }

    size_t active_cap = c_prod(max_anchors, lg_n << COSET_TWO);
    if (active_cap < COSET_ACT_MIN) active_cap = COSET_ACT_MIN;
    size_t n_act = 0, min_u_cnt = n_uf > active_cap ? COSET_TWO : 1;
    while (n_act < n_uf && n_act < active_cap && uf[n_act].cnt >= min_u_cnt) n_act++;
    if (n_act < COSET_TWO) {
        free(uf), free(cnt), free(rec), free(rg_n), free(sum_g), free(sum_g2), free(prev_uc), free(prev_tags);
        return 0;
    }

    a->n_units = n_units;
    a->n_anchors = n_anchors;
    a->n_dir_feats = c_prod(COSET_DIR_OFFS, n_anchors);
    a->n_modal = (modal && modal->n_protos && modal->unit_modal && modal->episodes) ? modal->n_protos : 0;
    a->n_grade_bits = a->n_modal ? COSET_GRADE_BITS : 0;
    a->total_obs = N;

    a->anchor_unit = nought(n_anchors, sizeof *a->anchor_unit);
    a->anchor_of = nought(n_units, sizeof *a->anchor_of);
    a->unit_cf = nought(n_units, sizeof *a->unit_cf);
    a->unit_coset = nought(n_units, sizeof *a->unit_coset);
    for (size_t u = 0; u < n_units; u++) a->anchor_of[u] = NONE, a->unit_coset[u] = NONE;
    for (size_t k = 0; k < n_anchors; k++) a->anchor_unit[k] = uf[k].unit, a->anchor_of[uf[k].unit] = k;
    if (space_unit < n_units) a->unit_cf[space_unit] |= CF_SPACE | CF_CUT_SEP;
    if (conduct && conduct->unit_cf)
        for (size_t u = 0; u < n_units; u++)
            if (cnt[u]) a->unit_cf[u] |= conduct->unit_cf(conduct->ctx, u);

    size_t *u_row = nought(n_units, sizeof *u_row), *row_u = nought(n_act, sizeof *row_u);
    for (size_t u = 0; u < n_units; u++) u_row[u] = NONE;
    for (size_t r = 0; r < n_act; r++) row_u[r] = uf[r].unit, u_row[uf[r].unit] = r;
    free(uf);

    /* 3. Extract 4 exact directional anchor offsets (L_-2, L_-1, R_+1, R_+2..3) + (L_-1, u, R_+1) triples
     *    + anchor-anchor (L, R) pair counts for exact 3-way frame synergy I_3(L; u; R) < 0. */
    size_t pairs_cap = c_prod(n_act, CHAR_BIT), n_pairs = 0;
    PairRec *pairs = nought(pairs_cap, sizeof *pairs);
    size_t tri_cap = c_prod(n_act, COSET_TWO), n_tri = 0;
    TripleRec *tris = nought(tri_cap, sizeof *tris);
    size_t *lr_cnt = nought(c_prod(n_anchors, n_anchors), sizeof *lr_cnt);
    size_t *left_tot = nought(n_act, sizeof *left_tot), *right_tot = nought(n_act, sizeof *right_tot);
    size_t *tok = NULL, tok_cap = 0;

    for (size_t p = 0; p < n_places; p += p_stride) {
        const size_t *seq = p == hold->here ? hold->seq : hold->place[p].seq;
        size_t len = p == hold->here ? hold->n_seq : hold->place[p].n;
        if (!len) continue;
        if (len > tok_cap) tok = room_for(tok, &tok_cap, len, sizeof *tok);
        size_t m = 0;
        for (size_t i = 0; i < len; i++) {
            size_t u = seq[i];
            if (u < n_units && u != space_unit) tok[m++] = u;
        }
        for (size_t i = 0; i < m; i++) {
            size_t u = tok[i], row = u_row[u];
            if (row == NONE) continue;
            size_t ak_l1 = NONE, ak_r1 = NONE;
            if (i >= COSET_TWO) {
                size_t ak = a->anchor_of[tok[i - COSET_TWO]];
                if (ak != NONE) {
                    if (n_pairs >= pairs_cap) pairs = room_for(pairs, &pairs_cap, n_pairs + 1, sizeof *pairs);
                    pairs[n_pairs++] = (PairRec){row, COSET_OFF_L2 * n_anchors + ak}, left_tot[row]++;
                }
            }
            if (i >= 1) {
                ak_l1 = a->anchor_of[tok[i - 1]];
                if (ak_l1 != NONE) {
                    if (n_pairs >= pairs_cap) pairs = room_for(pairs, &pairs_cap, n_pairs + 1, sizeof *pairs);
                    pairs[n_pairs++] = (PairRec){row, COSET_OFF_L1 * n_anchors + ak_l1}, left_tot[row]++;
                }
            }
            if (i + 1 < m) {
                ak_r1 = a->anchor_of[tok[i + 1]];
                if (ak_r1 != NONE) {
                    if (n_pairs >= pairs_cap) pairs = room_for(pairs, &pairs_cap, n_pairs + 1, sizeof *pairs);
                    pairs[n_pairs++] = (PairRec){row, COSET_OFF_R1 * n_anchors + ak_r1}, right_tot[row]++;
                }
            }
            for (size_t d = COSET_TWO; d <= COSET_THREE && i + d < m; d++) {
                size_t ak = a->anchor_of[tok[i + d]];
                if (ak != NONE) {
                    if (n_pairs >= pairs_cap) pairs = room_for(pairs, &pairs_cap, n_pairs + 1, sizeof *pairs);
                    pairs[n_pairs++] = (PairRec){row, COSET_OFF_R23 * n_anchors + ak}, right_tot[row]++;
                }
            }
            if (ak_l1 != NONE && ak_r1 != NONE) {
                lr_cnt[ak_l1 * n_anchors + ak_r1]++;
                if (n_tri >= tri_cap) tris = room_for(tris, &tri_cap, n_tri + 1, sizeof *tris);
                tris[n_tri++] = (TripleRec){ak_l1, ak_r1, row};
            }
        }
    }
    free(tok);

    /* Aggregate directional counts to test exact 2-bit signed PMI AND triple synergy. */
    size_t n_df = a->n_dir_feats;
    size_t *lu_cnt = nought(c_prod(n_anchors, n_act), sizeof *lu_cnt);
    size_t *ur_cnt = nought(c_prod(n_act, n_anchors), sizeof *ur_cnt);
    if (n_pairs) {
        PairRec *ptmp = nought(n_pairs, sizeof *ptmp);
        pair_sort(pairs, ptmp, n_pairs), free(ptmp);
    }
    size_t *pair_run = n_pairs ? nought(n_pairs, sizeof *pair_run) : NULL;
    size_t np_uniq = 0;
    for (size_t i = 0; i < n_pairs; ) {
        size_t row = pairs[i].row, feat = pairs[i].feat, j = i + 1;
        while (j < n_pairs && pairs[j].row == row && pairs[j].feat == feat) j++;
        size_t c_uf = j - i, off = feat / n_anchors, ak = feat % n_anchors;
        pairs[np_uniq] = (PairRec){row, feat}, pair_run[np_uniq++] = c_uf;
        if (off == COSET_OFF_L1) lu_cnt[ak * n_act + row] = c_uf;
        else if (off == COSET_OFF_R1) ur_cnt[row * n_anchors + ak] = c_uf;
        i = j;
    }

    /* Exact integer 3-way frame synergy I_3(L; u; R) < 0 witnesses. */
    size_t max_syn = n_anchors, n_syn_all = 0;
    SynFrame *syn_all = NULL;
    size_t *syn_hit_row = NULL, *syn_hit_lr = NULL, n_sh = 0, sh_cap = 0;
    if (n_tri) {
        TripleRec *ttmp = nought(n_tri, sizeof *ttmp);
        triple_sort(tris, ttmp, n_tri), free(ttmp);
        size_t lg_N = hold_lg(N);
        for (size_t i = 0; i < n_tri; ) {
            size_t la = tris[i].l_ak, ra = tris[i].r_ak, j = i, frame_units = 0;
            while (j < n_tri && tris[j].l_ak == la && tris[j].r_ak == ra) {
                size_t row = tris[j].row, k = j + 1;
                while (k < n_tri && tris[k].l_ak == la && tris[k].r_ak == ra && tris[k].row == row) k++;
                size_t c_lur = k - j, c_l = cnt[a->anchor_unit[la]], c_u = cnt[row_u[row]], c_r = cnt[a->anchor_unit[ra]];
                size_t c_lu = lu_cnt[la * n_act + row], c_ur = ur_cnt[row * n_anchors + ra], c_lr = lr_cnt[la * n_anchors + ra];
                if (c_lur && c_lu && c_ur && c_lr && c_l && c_u && c_r) {
                    size_t lhs = hold_lg(c_lur) + hold_lg(c_l) + hold_lg(c_u) + hold_lg(c_r);
                    size_t rhs = hold_lg(c_lu) + hold_lg(c_ur) + hold_lg(c_lr) + lg_N;
                    if (lhs > rhs) {
                        a->obs.synergy_i3_cnt++;
                        frame_units++;
                        if (n_sh >= sh_cap) {
                            sh_cap = room_past(n_sh + 1);
                            syn_hit_row = resized(syn_hit_row, sh_cap, sizeof *syn_hit_row);
                            syn_hit_lr = resized(syn_hit_lr, sh_cap, sizeof *syn_hit_lr);
                        }
                        syn_hit_row[n_sh] = row, syn_hit_lr[n_sh++] = la * n_anchors + ra;
                    }
                }
                j = k;
            }
            if (frame_units >= COSET_TWO) {
                syn_all = resized(syn_all, n_syn_all + 1, sizeof *syn_all);
                syn_all[n_syn_all++] = (SynFrame){la, ra, frame_units};
            }
            i = j;
        }
    }
    free(tris), free(lu_cnt), free(ur_cnt), free(lr_cnt);
    if (n_syn_all > 1) {
        SynFrame *stmp = nought(n_syn_all, sizeof *stmp);
        syn_sort(syn_all, stmp, n_syn_all), free(stmp);
    }
    a->n_syn_feats = n_syn_all < max_syn ? n_syn_all : max_syn;

    size_t rec_base = n_df << 1;
    size_t cf_base = rec_base + COSET_REC_BANDS;
    size_t syn_base = cf_base + COSET_CF_BITS;
    size_t mod_base = syn_base + a->n_syn_feats;
    size_t grd_base = mod_base + a->n_modal;
    a->feat_bits = grd_base + a->n_grade_bits;
    a->feat_words = (a->feat_bits + SPAN_PLACES - 1) / SPAN_PLACES;
    size_t fb = a->feat_bits, fw = a->feat_words;

    /* Populate 2-bit signed PMI bit-planes, recurrence/burstiness, conduct headers, synergy, modal+grade. */
    span *sigs = nought(c_prod(n_act, fw), sizeof *sigs);
    bool *rep_flags = nought(c_prod(n_act, n_df), sizeof *rep_flags);
    size_t *pair_idx = nought(n_act + 1, sizeof *pair_idx);
    for (size_t i = 0; i < np_uniq; i++) pair_idx[pairs[i].row + 1]++;
    for (size_t r = 0; r < n_act; r++) pair_idx[r + 1] += pair_idx[r];

    size_t closed_th = N >> CHAR_BIT;
    for (size_t r = 0; r < n_act; r++) {
        size_t u = row_u[r], cu = cnt[u];
        size_t p_lo = pair_idx[r], p_hi = pair_idx[r + 1], pk = p_lo;
        for (size_t f = 0; f < n_df; f++) {
            size_t off = f / n_anchors, ak = f % n_anchors, ca = cnt[a->anchor_unit[ak]];
            size_t win = off == COSET_OFF_R23 ? COSET_TWO : 1, c_uf = 0;
            while (pk < p_hi && pairs[pk].feat < f) pk++;
            if (pk < p_hi && pairs[pk].feat == f) c_uf = pair_run[pk++];
            CosetWide lhs = (CosetWide)c_uf * N, rhs = (CosetWide)cu * ca * win;
            if (lhs > rhs) {
                sig_set(sigs, fw, r, f << 1);
                if (lhs >= (rhs << 1)) sig_set(sigs, fw, r, (f << 1) | 1);
            } else if (rhs >= ((CosetWide)N << 1) && (lhs << 1) < rhs) {
                sig_set(sigs, fw, r, (f << 1) | 1);
                rep_flags[r * n_df + f] = true, a->obs.repulse_bits_cnt++;
            }
        }
        for (size_t b = 0; b < COSET_FIVE; b++)
            if ((CosetWide)rec[u * COSET_FIVE + b] * N > (CosetWide)cu * tot_rec[b])
                sig_set(sigs, fw, r, rec_base + b);
        if (rg_n[u] >= COSET_TWO && (CosetWide)rg_n[u] * sum_g2[u] > (sum_g[u] * sum_g[u] << 1))
            sig_set(sigs, fw, r, rec_base + COSET_REC_BURST);
        if ((closed_th && cu >= closed_th) || (CosetWide)cu * cu >= (CosetWide)N) a->unit_cf[u] |= CF_CLOSED_MASS;
        if (left_tot[r] > (right_tot[r] << 1)) a->unit_cf[u] |= CF_LR_LEFT;
        else if (right_tot[r] > (left_tot[r] << 1)) a->unit_cf[u] |= CF_LR_RIGHT;
        if (left_tot[r] + right_tot[r] >= cu && left_tot[r] > right_tot[r]) a->unit_cf[u] |= CF_CONVERGES;
        else if (right_tot[r] > left_tot[r]) a->unit_cf[u] |= CF_DIVERGES;
        size_t cf = a->unit_cf[u];
        if (cf & CF_CONVERGES) sig_set(sigs, fw, r, cf_base);
        if (cf & CF_DIVERGES) sig_set(sigs, fw, r, cf_base + 1);
        if (cf & CF_CLOSED_MASS) sig_set(sigs, fw, r, cf_base + COSET_TWO);
        if (cf & CF_LR_LEFT) sig_set(sigs, fw, r, cf_base + COSET_THREE);
        if (cf & CF_LR_RIGHT) sig_set(sigs, fw, r, cf_base + COSET_FOUR);
    }
    free(pairs), free(pair_run), free(pair_idx), free(left_tot), free(right_tot);
    free(rec), free(rg_n), free(sum_g), free(sum_g2);

    for (size_t i = 0; i < n_sh && a->n_syn_feats; i++) {
        size_t lr = syn_hit_lr[i], row = syn_hit_row[i];
        for (size_t sf = 0; sf < a->n_syn_feats; sf++)
            if (syn_all[sf].l_ak * n_anchors + syn_all[sf].r_ak == lr) {
                sig_set(sigs, fw, row, syn_base + sf);
                break;
            }
    }
    free(syn_all), free(syn_hit_row), free(syn_hit_lr);

    if (a->n_modal) {
        size_t *mp = nought(a->n_modal, sizeof *mp), *mc = nought(a->n_modal, sizeof *mc);
        for (size_t r = 0; r < n_act; r++) {
            size_t ep_cnt = 0, gmask = 0;
            size_t got = modal->unit_modal(modal->ctx, row_u[r], mp, mc, a->n_modal, &ep_cnt, &gmask);
            if (!ep_cnt) continue;
            for (size_t k = 0; k < got; k++) {
                size_t pid = mp[k];
                if (pid < a->n_modal && (CosetWide)mc[k] * modal->episodes > (CosetWide)ep_cnt * modal->proto_ep_cnt[pid])
                    sig_set(sigs, fw, r, mod_base + pid);
            }
            for (size_t gb = 0; gb < a->n_grade_bits; gb++)
                if ((gmask >> gb) & (size_t)1) sig_set(sigs, fw, r, grd_base + gb);
        }
        free(mp), free(mc);
    }

    /* 4. Tier-1 Hard Structural Stratification by CF_STRUCT_MASK (guarantees collision_cnt == 0). */
    KeyRow *kr = nought(n_act, sizeof *kr), *krt = nought(n_act, sizeof *krt);
    for (size_t r = 0; r < n_act; r++) kr[r] = (KeyRow){a->unit_cf[row_u[r]] & CF_STRUCT_MASK, r};
    keyrow_sort(kr, krt, n_act), free(krt);

    size_t n_strata = 0;
    for (size_t i = 0; i < n_act; ) {
        size_t j = i + 1;
        while (j < n_act && kr[j].key == kr[i].key) j++;
        n_strata++, i = j;
    }
    a->n_strata = n_strata;
    a->strat_key = nought(n_strata, sizeof *a->strat_key);
    a->strat_root = nought(n_strata, sizeof *a->strat_root);

    size_t node_cap = room_past(n_strata + (n_anchors << 1));
    a->tree = nought(node_cap, sizeof *a->tree);
    SplitGroup *grps = nought(room_past(n_strata + COSET_FOUR), sizeof *grps);
    size_t grp_cap = room_past(n_strata + COSET_FOUR), n_grps = 0;
    for (size_t i = 0, si = 0; i < n_act; si++) {
        size_t j = i + 1;
        while (j < n_act && kr[j].key == kr[i].key) j++;
        size_t ni = a->n_nodes++, len = j - i;
        a->strat_key[si] = kr[i].key, a->strat_root[si] = ni;
        a->tree[ni] = (CosetNode){.bit_idx = NONE, .left = NONE, .right = NONE, .coset_id = NONE};
        grps[n_grps].rows = nought(len, sizeof(size_t));
        for (size_t q = 0; q < len; q++) grps[n_grps].rows[q] = kr[i + q].row;
        grps[n_grps].n_rows = len, grps[n_grps].node_idx = ni, grps[n_grps].stratum = si, n_grps++;
        i = j;
    }
    free(kr);

    /* 5. Tier-2 KT-MDL divisive splitting strictly within each Tier-1 stratum. */
    size_t *fc_all = nought(fb, sizeof *fc_all), *fc_l = nought(fb, sizeof *fc_l);
    size_t *co = nought(c_prod(fb, fb), sizeof *co), *row_bits = nought(fb, sizeof *row_bits);
    size_t *sub_l = nought(n_act, sizeof *sub_l), *sub_r = nought(n_act, sizeof *sub_r);
    size_t min_leaf = COSET_TWO, lg_fb = hold_lg(fb ? fb : 1), live_leaves = n_strata;
    size_t max_leaves = (max_anchors << 1) + n_strata;
    if (max_leaves > (n_act >> 1) + n_strata) max_leaves = (n_act >> 1) + n_strata;
    if (max_leaves < n_strata) max_leaves = n_strata;

    for (size_t head = 0; head < n_grps; ) {
        SplitGroup g = grps[head++];
        if (g.n_rows < (min_leaf << 1) || live_leaves >= max_leaves) continue;
        memset(fc_all, 0, fb * sizeof *fc_all);
        memset(co, 0, c_prod(fb, fb) * sizeof *co);
        for (size_t i = 0; i < g.n_rows; i++) {
            size_t row = g.rows[i], nb = 0;
            for (size_t w = 0; w < fw; w++) {
                span bits = sigs[row * fw + w];
                while (bits) {
                    size_t f = w * SPAN_PLACES + (size_t)__builtin_ctzll((unsigned long long)bits);
                    if (f < fb) fc_all[f]++, row_bits[nb++] = f;
                    bits &= bits - 1;
                }
            }
            for (size_t x = 0; x < nb; x++) {
                size_t *crow = co + row_bits[x] * fb;
                for (size_t y = x; y < nb; y++) crow[row_bits[y]]++;
            }
        }
        for (size_t x = 0; x < fb; x++)
            for (size_t y = x + 1; y < fb; y++) co[y * fb + x] = co[x * fb + y];
        CosetWide h_parent = side_entropy_q16(g.n_rows, fc_all, fb);
        if (!h_parent) continue;
        size_t active_feats = 0;
        for (size_t f = 0; f < fb; f++) if (fc_all[f] && fc_all[f] < g.n_rows) active_feats++;
        if (active_feats <= 1) continue;
        size_t lg_parent_p1 = hold_lg(g.n_rows + 1), best_bit = NONE;
        CosetWide best_gain = 0;
        for (size_t cand = 0; cand < fb; cand++) {
            size_t nr = fc_all[cand];
            if (nr < min_leaf || g.n_rows - nr < min_leaf) continue;
            const size_t *cand_r = co + cand * fb;
            size_t nl = g.n_rows - nr;
            for (size_t f = 0; f < fb; f++) fc_l[f] = fc_all[f] - cand_r[f];
            CosetWide h_split = side_entropy_q16(nl, fc_l, fb) + side_entropy_q16(nr, cand_r, fb);
            CosetWide self_h = bin_entropy_q16(g.n_rows, nr);
            size_t kt_sum = hold_lg(nl + 1) + hold_lg(nr + 1);
            size_t kt_delta = kt_sum > lg_parent_p1 ? ((kt_sum - lg_parent_p1) >> 1) : 0;
            CosetWide split_cost = (CosetWide)lg_fb + (CosetWide)(active_feats - 1) * kt_delta + self_h;
            if (h_parent > h_split + split_cost) {
                CosetWide gain = h_parent - h_split - split_cost;
                if (gain > best_gain) best_gain = gain, best_bit = cand;
            }
        }
        if (best_bit == NONE) continue;
        size_t nl = 0, nr = 0;
        for (size_t i = 0; i < g.n_rows; i++) {
            size_t row = g.rows[i];
            if (sig_get(sigs, fw, row, best_bit)) sub_r[nr++] = row;
            else sub_l[nl++] = row;
        }
        if (a->n_nodes + COSET_TWO > node_cap)
            node_cap = room_past(a->n_nodes + COSET_TWO), a->tree = resized(a->tree, node_cap, sizeof *a->tree);
        size_t l_idx = a->n_nodes++, r_idx = a->n_nodes++;
        a->tree[g.node_idx] = (CosetNode){.bit_idx = best_bit, .left = l_idx, .right = r_idx, .coset_id = NONE};
        a->tree[l_idx] = (CosetNode){.bit_idx = NONE, .left = NONE, .right = NONE, .coset_id = NONE};
        a->tree[r_idx] = (CosetNode){.bit_idx = NONE, .left = NONE, .right = NONE, .coset_id = NONE};
        if (n_grps + COSET_TWO > grp_cap)
            grp_cap = room_past(n_grps + COSET_TWO), grps = resized(grps, grp_cap, sizeof *grps);
        grps[n_grps].rows = nought(nl, sizeof(size_t)), memcpy(grps[n_grps].rows, sub_l, nl * sizeof(size_t));
        grps[n_grps].n_rows = nl, grps[n_grps].node_idx = l_idx, grps[n_grps].stratum = g.stratum, n_grps++;
        grps[n_grps].rows = nought(nr, sizeof(size_t)), memcpy(grps[n_grps].rows, sub_r, nr * sizeof(size_t));
        grps[n_grps].n_rows = nr, grps[n_grps].node_idx = r_idx, grps[n_grps].stratum = g.stratum, n_grps++;
        a->surplus_q16 = c_sum(a->surplus_q16, best_gain > (CosetWide)(NONE >> 1) ? (NONE >> 1) : (size_t)best_gain);
        live_leaves++;
    }
    for (size_t i = 0; i < n_grps; i++) free(grps[i].rows);
    free(grps), free(fc_all), free(fc_l), free(co), free(row_bits), free(sub_l), free(sub_r);

    /* 6. Assign leaf IDs, record stratum keys, feature/repulse counts, emission lists, lineage tags. */
    size_t nc = 0;
    for (size_t si = 0; si < n_strata; si++) {
        size_t *stk = nought(a->n_nodes, sizeof *stk), sp = 0;
        stk[sp++] = a->strat_root[si];
        while (sp) {
            size_t ni = stk[--sp];
            if (a->tree[ni].bit_idx == NONE) a->tree[ni].coset_id = nc++;
            else stk[sp++] = a->tree[ni].right, stk[sp++] = a->tree[ni].left;
        }
        free(stk);
    }
    a->n_cosets = nc;
    a->coset_cf = nought(nc, sizeof *a->coset_cf);
    a->coset_tag = nought(nc, sizeof *a->coset_tag);
    a->coset_members = nought(nc, sizeof *a->coset_members);
    a->coset_obs = nought(nc, sizeof *a->coset_obs);
    a->leaf_feat_cnt = nought(c_prod(nc, fb), sizeof *a->leaf_feat_cnt);
    a->leaf_rep_cnt = nought(c_prod(nc, n_df), sizeof *a->leaf_rep_cnt);
    a->emit_off = nought(nc + 1, sizeof *a->emit_off);

    for (size_t si = 0; si < n_strata; si++) {
        size_t *stk = nought(a->n_nodes, sizeof *stk), sp = 0;
        stk[sp++] = a->strat_root[si];
        while (sp) {
            size_t ni = stk[--sp];
            if (a->tree[ni].bit_idx == NONE) a->coset_cf[a->tree[ni].coset_id] = a->strat_key[si];
            else stk[sp++] = a->tree[ni].right, stk[sp++] = a->tree[ni].left;
        }
        free(stk);
    }

    size_t max_emit_per = lg_n < COSET_FOUR ? COSET_FOUR : lg_n;
    UnitFreq **by_c = nought(nc, sizeof *by_c);
    size_t *by_cn = nought(nc, sizeof *by_cn), *by_cc = nought(nc, sizeof *by_cc);
    for (size_t r = 0; r < n_act; r++) {
        size_t u = row_u[r], sk = a->unit_cf[u] & CF_STRUCT_MASK, si = 0;
        while (si + 1 < n_strata && a->strat_key[si] < sk) si++;
        size_t node = a->strat_root[si];
        while (a->tree[node].bit_idx != NONE)
            node = sig_get(sigs, fw, r, a->tree[node].bit_idx) ? a->tree[node].right : a->tree[node].left;
        size_t cid = a->tree[node].coset_id;
        a->unit_coset[u] = cid, a->coset_members[cid]++;
        a->coset_obs[cid] = c_sum(a->coset_obs[cid], cnt[u]);
        size_t *lf = a->leaf_feat_cnt + cid * fb, *lr = a->leaf_rep_cnt + cid * n_df;
        for (size_t w = 0; w < fw; w++) {
            span bits = sigs[r * fw + w];
            while (bits) {
                size_t f = w * SPAN_PLACES + (size_t)__builtin_ctzll((unsigned long long)bits);
                if (f < fb) lf[f]++;
                bits &= bits - 1;
            }
        }
        for (size_t f = 0; f < n_df; f++) if (rep_flags[r * n_df + f]) lr[f]++;
        by_c[cid] = room_for(by_c[cid], &by_cc[cid], by_cn[cid] + 1, sizeof *by_c[cid]);
        by_c[cid][by_cn[cid]++] = (UnitFreq){u, cnt[u]};
    }
    free(rep_flags);

    size_t tot_emit = 0;
    for (size_t c = 0; c < nc; c++) {
        a->emit_off[c] = tot_emit;
        tot_emit = c_sum(tot_emit, by_cn[c] < max_emit_per ? by_cn[c] : max_emit_per);
    }
    a->emit_off[nc] = tot_emit, a->emit_n = tot_emit;
    a->emit_unit = tot_emit ? nought(tot_emit, sizeof *a->emit_unit) : NULL;
    a->emit_cnt = tot_emit ? nought(tot_emit, sizeof *a->emit_cnt) : NULL;
    for (size_t c = 0; c < nc; c++) {
        if (by_cn[c] > 1) {
            UnitFreq *tmp = nought(by_cn[c], sizeof *tmp);
            freq_sort(by_c[c], tmp, by_cn[c]), free(tmp);
        }
        size_t take = a->emit_off[c + 1] - a->emit_off[c];
        for (size_t j = 0; j < take; j++)
            a->emit_unit[a->emit_off[c] + j] = by_c[c][j].unit, a->emit_cnt[a->emit_off[c] + j] = by_c[c][j].cnt;
        free(by_c[c]);
    }
    free(by_c), free(by_cn), free(by_cc);

    /* Preserve lineage tags by max-mass overlap. */
    if (prev_uc && prev_tags && prev_nc && nc) {
        size_t *ov = nought(c_prod(nc, prev_nc), sizeof *ov);
        for (size_t r = 0; r < n_act; r++) {
            size_t u = row_u[r], nc_i = a->unit_coset[u];
            if (nc_i < nc && u < prev_nu && prev_uc[u] < prev_nc)
                ov[nc_i * prev_nc + prev_uc[u]] = c_sum(ov[nc_i * prev_nc + prev_uc[u]], cnt[u]);
        }
        bool *used_new = nought(nc, sizeof *used_new), *used_old = nought(prev_nc, sizeof *used_old);
        for (size_t step = 0; step < nc && step < prev_nc; step++) {
            size_t best_n = NONE, best_o = NONE, best_w = 0;
            for (size_t ni = 0; ni < nc; ni++) if (!used_new[ni])
                for (size_t oi = 0; oi < prev_nc; oi++) if (!used_old[oi]) {
                    size_t w = ov[ni * prev_nc + oi];
                    if (w > best_w) best_w = w, best_n = ni, best_o = oi;
                }
            if (!best_w || best_n == NONE) break;
            a->coset_tag[best_n] = prev_tags[best_o], used_new[best_n] = used_old[best_o] = true;
        }
        free(ov), free(used_new), free(used_old);
    }
    for (size_t c = 0; c < nc; c++) if (!a->coset_tag[c]) a->coset_tag[c] = a->next_tag++;
    free(prev_uc), free(prev_tags);

    /* 7. Inline Co-Wired Observables: collision_cnt, purity_q16, role_buckets, mknn_q16, cknna_q16. */
    size_t role_mask = 0, coll = 0, pur_num = 0, pur_den = 0;
    for (size_t u = 0; u < n_units; u++) {
        size_t cid = a->unit_coset[u];
        if (cid == NONE) continue;
        size_t sk = a->unit_cf[u] & CF_STRUCT_MASK;
        if (sk != a->coset_cf[cid]) coll++;
        role_mask |= (size_t)1 << role_bucket_of(a->unit_cf[u]);
    }
    for (size_t c = 0; c < nc; c++) {
        size_t m = a->coset_members[c], obs = a->coset_obs[c];
        if (!m || !obs) continue;
        const size_t *lf = a->leaf_feat_cnt + c * fb;
        CosetWide agree = 0;
        for (size_t f = 0; f < fb; f++) agree += (CosetWide)(lf[f] > m - lf[f] ? lf[f] : m - lf[f]);
        size_t p_leaf = fb ? (size_t)((agree << HOLD_FRACTION) / (CosetWide)(c_prod(m, fb))) : ((size_t)1 << HOLD_FRACTION);
        pur_num = c_sum(pur_num, (size_t)(((CosetWide)p_leaf * obs) / (a->total_obs ? a->total_obs : 1)));
        pur_den = c_sum(pur_den, (size_t)(((CosetWide)obs << HOLD_FRACTION) / (a->total_obs ? a->total_obs : 1)));
    }
    a->obs.collision_cnt = coll;
    a->obs.purity_q16 = pur_den ? (size_t)(((CosetWide)pur_num << HOLD_FRACTION) / pur_den) : 0;
    a->obs.role_buckets = (size_t)__builtin_popcountll((unsigned long long)role_mask);
    compute_mknn_cknna(a, hold, n_places, p_stride, sigs, row_u, n_act, mod_base, modal);

    /* 8. Pass-2 Confinement / Metamer Separation. */
    compute_metamers(a, hold, n_places, p_stride, space_unit, cnt, n_act, u_row, row_u);

    free(sigs), free(u_row), free(row_u), free(cnt);
    return a->n_cosets;
}

size_t coset_build(CosetAtlas *a, const Hold *hold, size_t n_units, size_t space_unit,
                   const CosetModalFeed *modal) {
    return coset_build_v4(a, hold, n_units, space_unit, modal, NULL);
}

size_t coset_assign_online(const CosetAtlas *a, const size_t *left_ctx, size_t n_left,
                           const size_t *right_ctx, size_t n_right,
                           const size_t *modal_protos, size_t n_mp) {
    if (!a || a->n_cosets <= 1 || !a->feat_bits) return NONE;
    size_t dir_f[COSET_MAX_CTX_F], mod_f[COSET_MAX_CTX_F];
    size_t nd = collect_ctx_dir(a, left_ctx, n_left, right_ctx, n_right, dir_f, COSET_MAX_CTX_F);
    size_t nm = 0;
    for (size_t i = 0; i < n_mp && nm < COSET_MAX_CTX_F; i++) {
        if (modal_protos[i] >= a->n_modal) continue;
        bool dup = false;
        for (size_t j = 0; j < nm; j++) if (mod_f[j] == modal_protos[i]) { dup = true; break; }
        if (!dup) mod_f[nm++] = modal_protos[i];
    }
    if (!nd && !nm) return NONE;
    size_t best_c = NONE;
    CosetWide best_sc = 0;
    bool have = false;
    for (size_t c = 0; c < a->n_cosets; c++) {
        size_t hits = 0;
        CosetWide sc = score_leaf_q16(a, c, dir_f, nd, mod_f, nm, &hits);
        if (!hits) continue;
        if (!have || sc > best_sc || (sc == best_sc && a->coset_obs[c] > a->coset_obs[best_c]))
            have = true, best_sc = sc, best_c = c;
    }
    return best_c;
}

size_t coset_assign_phase_online(const CosetAtlas *a, size_t unit,
                                 const size_t *left_ctx, size_t n_left,
                                 const size_t *right_ctx, size_t n_right,
                                 const size_t *modal_protos, size_t n_mp) {
    if (!a || !a->n_cosets) return NONE;
    if (unit < a->n_units && a->is_metamer && a->is_metamer[unit] &&
        a->phase_off && a->phase_off[unit + 1] > a->phase_off[unit]) {
        size_t dir_f[COSET_MAX_CTX_F], mod_f[COSET_MAX_CTX_F];
        size_t nd = collect_ctx_dir(a, left_ctx, n_left, right_ctx, n_right, dir_f, COSET_MAX_CTX_F);
        size_t nm = 0;
        for (size_t i = 0; i < n_mp && nm < COSET_MAX_CTX_F; i++)
            if (modal_protos[i] < a->n_modal) mod_f[nm++] = modal_protos[i];
        size_t best_c = a->phase_cid[a->phase_off[unit]];
        CosetWide best_sc = 0;
        bool have = false;
        for (size_t p = a->phase_off[unit]; p < a->phase_off[unit + 1]; p++) {
            size_t c = a->phase_cid[p], hits = 0;
            CosetWide sc = hold_lg(a->phase_w[p] ? a->phase_w[p] : 1);
            if (nd || nm) sc += score_leaf_q16(a, c, dir_f, nd, mod_f, nm, &hits);
            if (!have || sc > best_sc) have = true, best_sc = sc, best_c = c;
        }
        return best_c;
    }
    if (unit < a->n_units && a->unit_coset[unit] != NONE) return a->unit_coset[unit];
    return coset_assign_online(a, left_ctx, n_left, right_ctx, n_right, modal_protos, n_mp);
}

static void io_le(Io *io, size_t *v, size_t nb) {
    unsigned char b[sizeof(size_t)] = {0};
    if (io->out) { for (size_t i = 0; i < nb; i++) b[i] = (unsigned char)(*v >> (i * CHAR_BIT)); io_bytes(io, b, nb); return; }
    io_bytes(io, b, nb);
    size_t x = 0; for (size_t i = 0; i < nb; i++) x |= (size_t)b[i] << (i * CHAR_BIT);
    *v = x;
}
static void io_le_arr(Io *io, size_t **at, size_t n) {
    if (!io->out) free(*at), *at = nought(n + 1, sizeof **at);
    for (size_t k = 0; k < n; k++) io_le(io, &(*at)[k], sizeof(size_t));
}
void coset_io(Io *io, CosetAtlas *a) {
    char tag[] = "coset3"; io_bytes(io, tag, sizeof tag);
    if (memcmp(tag, "coset3", sizeof tag)) refuse("an unknown coset atlas");
    if (!io->out) coset_free(a);
    size_t *w[] = {
        &a->n_units, &a->space_unit, &a->n_anchors, &a->n_dir_feats, &a->n_syn_feats,
        &a->n_modal, &a->n_grade_bits, &a->feat_bits, &a->feat_words, &a->n_strata,
        &a->n_cosets, &a->n_nodes, &a->total_obs, &a->surplus_q16, &a->generation,
        &a->next_tag, &a->phase_n, &a->emit_n,
        &a->obs.purity_q16, &a->obs.collision_cnt, &a->obs.metamer_witnesses,
        &a->obs.synergy_i3_cnt, &a->obs.repulse_bits_cnt, &a->obs.mknn_q16,
        &a->obs.cknna_q16, &a->obs.role_buckets
    };
    for (size_t i = 0; i < sizeof w / sizeof *w; i++) io_le(io, w[i], sizeof(size_t));
    if (!a->n_cosets) return;
    word sentinel = (word)~(word)0;
    bool pack_uc = a->n_cosets < (size_t)sentinel;
    io_bool(io, &pack_uc);
    io_le_arr(io, &a->strat_key, a->n_strata); io_le_arr(io, &a->strat_root, a->n_strata);
    io_le_arr(io, &a->anchor_unit, a->n_anchors);
    if (!io->out) {
        a->anchor_of = nought(a->n_units, sizeof *a->anchor_of);
        for (size_t u = 0; u < a->n_units; u++) a->anchor_of[u] = NONE;
        for (size_t k = 0; k < a->n_anchors; k++) if (a->anchor_unit[k] < a->n_units) a->anchor_of[a->anchor_unit[k]] = k;
    }
    io_le_arr(io, &a->unit_cf, a->n_units);
    if (pack_uc) {
        if (!io->out) a->unit_coset = nought(a->n_units, sizeof *a->unit_coset);
        for (size_t u = 0; u < a->n_units; u++) {
            size_t v = io->out ? (a->unit_coset[u] == NONE ? (size_t)sentinel : a->unit_coset[u]) : 0;
            io_le(io, &v, sizeof(word));
            if (!io->out) a->unit_coset[u] = v == (size_t)sentinel ? NONE : v;
        }
    } else io_le_arr(io, &a->unit_coset, a->n_units);
    io_le_arr(io, &a->coset_cf, a->n_cosets); io_le_arr(io, &a->coset_tag, a->n_cosets);
    io_le_arr(io, &a->coset_members, a->n_cosets); io_le_arr(io, &a->coset_obs, a->n_cosets);
    io_le_arr(io, &a->leaf_feat_cnt, c_prod(a->n_cosets, a->feat_bits));
    io_le_arr(io, &a->leaf_rep_cnt, c_prod(a->n_cosets, a->n_dir_feats));
    if (!io->out) a->is_metamer = nought(a->n_units, sizeof *a->is_metamer);
    for (size_t u = 0; u < a->n_units; u++) {
        unsigned char b = io->out ? (a->is_metamer[u] ? 1 : 0) : 0;
        io_bytes(io, &b, 1); if ((size_t)b > 1) refuse("a coset metamer flag");
        if (!io->out) a->is_metamer[u] = (size_t)b != 0;
    }
    io_le_arr(io, &a->phase_off, a->n_units + 1);
    if (a->phase_n) io_le_arr(io, &a->phase_cid, a->phase_n), io_le_arr(io, &a->phase_w, a->phase_n);
    io_le_arr(io, &a->emit_off, a->n_cosets + 1); io_le_arr(io, &a->emit_unit, a->emit_n); io_le_arr(io, &a->emit_cnt, a->emit_n);
    if (!io->out) a->tree = nought(a->n_nodes + 1, sizeof *a->tree);
    for (size_t i = 0; i < a->n_nodes; i++)
        io_le(io, &a->tree[i].bit_idx, sizeof(size_t)), io_le(io, &a->tree[i].left, sizeof(size_t)),
        io_le(io, &a->tree[i].right, sizeof(size_t)), io_le(io, &a->tree[i].coset_id, sizeof(size_t));
}
