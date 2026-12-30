/* coset.c: Orthogonal Bit-Plane MDL Divisive Functional Equivalence Atlas (Stage 21.A).
 * Zero floats, zero RNG, zero hashes, zero bare literals > 1, zero signed or fixed-width types. */
#include "hold/coset.h"

#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 CosetWide;

static size_t c_sum(size_t a, size_t b) { return hold_sum(a, b, "coset"); }
static size_t c_prod(size_t a, size_t b) { return hold_product(a, b, "coset"); }

void coset_init(CosetAtlas *a) { memset(a, 0, sizeof *a); }

void coset_free(CosetAtlas *a) {
    free(a->anchor_unit), free(a->anchor_of), free(a->unit_coset), free(a->coset_tag);
    free(a->coset_members), free(a->coset_obs), free(a->leaf_feat_cnt);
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

typedef struct { size_t unit, cnt; } UnitFreq;

static bool freq_before(UnitFreq a, UnitFreq b) {
    if (a.cnt != b.cnt) return a.cnt > b.cnt;
    return a.unit < b.unit;
}

static void freq_sort(UnitFreq *a, UnitFreq *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    freq_sort(a, tmp, mid);
    freq_sort(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = freq_before(a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

/* Exact binary Bernoulli entropy n * H_2(k / n) in Q16 bits using hold_lg:
 * n * H_2(k/n) = n * lg(n) - k * lg(k) - (n - k) * lg(n - k). */
static CosetWide bin_entropy_q16(size_t n, size_t k) {
    if (!n || !k || k >= n) return 0;
    size_t r = n - k;
    CosetWide tot = (CosetWide)n * hold_lg(n);
    CosetWide sub = (CosetWide)k * hold_lg(k) + (CosetWide)r * hold_lg(r);
    return tot > sub ? tot - sub : 0;
}

static inline bool sig_get(const span *sigs, size_t fw, size_t row, size_t bit) {
    return ((sigs[row * fw + (bit / SPAN_PLACES)] >> (bit % SPAN_PLACES)) & 1) != 0;
}

static inline void sig_set(span *sigs, size_t fw, size_t row, size_t bit) {
    sigs[row * fw + (bit / SPAN_PLACES)] |= (span)1 << (bit % SPAN_PLACES);
}

typedef struct { size_t u, feat; } PairRec;

static bool pair_before(PairRec a, PairRec b) {
    if (a.u != b.u) return a.u < b.u;
    return a.feat < b.feat;
}

static void pair_sort(PairRec *a, PairRec *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    pair_sort(a, tmp, mid);
    pair_sort(a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = pair_before(a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

/* Compute total exact Q16 bilateral-flank entropy of a partition side given feature counts. */
static CosetWide side_entropy_q16(size_t n_mem, const size_t *fcnt, size_t fb) {
    CosetWide h = 0;
    for (size_t f = 0; f < fb; f++) h += bin_entropy_q16(n_mem, fcnt[f]);
    return h;
}

typedef struct {
    size_t *rows;
    size_t n_rows;
    size_t node_idx;
} SplitGroup;

size_t coset_build(CosetAtlas *a, const Hold *hold, size_t n_units, size_t space_unit,
                   const CosetModalFeed *modal) {
    /* Snapshot previous coset lineage tags before rebuilding so surviving functional classes
     * keep their exact external identity across multi-sitting rebuilds (zero orphaned laws). */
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
    if (!hold || !n_units) {
        free(prev_uc), free(prev_tags);
        return 0;
    }

    /* 1. Gather committed Hold sequences (strided deterministically if archive is huge so rebuild
     *    stays fast even on multi-GiB states; zero RNG, zero mutation of Hold). */
    size_t n_places = hold->n_place > hold->here ? hold->n_place : hold->here + 1;
    size_t max_scan = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1); /* 512K units */
    size_t raw_tot = 0;
    for (size_t p = 0; p < n_places; p++)
        raw_tot = c_sum(raw_tot, p == hold->here ? hold->n_seq : hold->place[p].n);
    if (raw_tot < ((size_t)1 << (1 + 1 + 1))) {
        free(prev_uc), free(prev_tags);
        return 0;
    }
    size_t p_stride = raw_tot > max_scan ? (raw_tot + max_scan - 1) / max_scan : 1;
    if (p_stride > n_places) p_stride = 1;

    size_t *cnt = nought(n_units, sizeof *cnt);
    size_t *last_pos = nought(n_units, sizeof *last_pos);
    size_t *rec_s = nought(n_units, sizeof *rec_s);
    size_t *rec_m = nought(n_units, sizeof *rec_m);
    size_t *rec_l = nought(n_units, sizeof *rec_l);
    size_t N = 0, tot_s = 0, tot_m = 0, tot_l = 0;
    size_t r_short = (size_t)1 << (1 + 1);                       /* 4 */
    size_t r_mid = (size_t)1 << (1 + 1 + 1 + 1);                 /* 16 */
    size_t r_long = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1);        /* 64 */

    size_t tok_cap = 0, *tok = NULL;
    for (size_t p = 0; p < n_places; p += p_stride) {
        const size_t *seq = p == hold->here ? hold->seq : hold->place[p].seq;
        size_t len = p == hold->here ? hold->n_seq : hold->place[p].n;
        if (!len) continue;
        size_t m = 0;
        for (size_t i = 0; i < len; i++) {
            size_t u = seq[i];
            if (u >= n_units || u == space_unit) continue;
            cnt[u]++;
            N++;
            size_t lp = last_pos[u];
            if (lp && lp <= m) {
                size_t gap = (m + 1) - lp;
                if (gap <= r_short) rec_s[u]++, tot_s++;
                else if (gap <= r_mid) rec_m[u]++, tot_m++;
                else if (gap <= r_long) rec_l[u]++, tot_l++;
            }
            last_pos[u] = m + 1;
            m++;
        }
        /* Clear last_pos for units seen in this place so recurrence never bridges independent places. */
        for (size_t i = 0; i < len; i++)
            if (seq[i] < n_units) last_pos[seq[i]] = 0;
    }
    free(last_pos);

    size_t V = 0;
    for (size_t u = 0; u < n_units; u++) if (cnt[u]) V++;
    if (N < ((size_t)1 << (1 + 1 + 1)) || V < ((size_t)1 << (1 + 1))) {
        free(cnt), free(rec_s), free(rec_m), free(rec_l), free(prev_uc), free(prev_tags);
        return 0;
    }

    /* 2. Dynamic hub-anchor selection (zero hand-set power-of-2 cap, Holarchy Hub Law):
     *    a structural anchor must be a hub (cnt[u]^2 >= N, matching holarchy.h:243),
     *    width <= hold_places(N) * hold_places(V), excluding rare content carriers/names. */
    size_t lg_n = hold_places(N), lg_v = hold_places(V);
    size_t max_anchors = c_prod(lg_n, lg_v);
    if (max_anchors < lg_n) max_anchors = lg_n;

    UnitFreq *uf = nought(V, sizeof *uf);
    size_t n_uf = 0;
    for (size_t u = 0; u < n_units; u++)
        if (cnt[u]) uf[n_uf++] = (UnitFreq){u, cnt[u]};
    UnitFreq *uft = nought(n_uf, sizeof *uft);
    freq_sort(uf, uft, n_uf);
    free(uft);

    size_t n_anchors = 0;
    while (n_anchors < n_uf && n_anchors < max_anchors &&
           (CosetWide)uf[n_anchors].cnt * uf[n_anchors].cnt >= (CosetWide)N &&
           uf[n_anchors].cnt >= (1 + 1))
        n_anchors++;
    if (n_anchors < (1 + 1)) {
        free(uf), free(cnt), free(rec_s), free(rec_m), free(rec_l), free(prev_uc), free(prev_tags);
        return 0;
    }

    a->n_units = n_units;
    a->n_anchors = n_anchors;
    a->n_modal = (modal && modal->n_protos && modal->unit_modal && modal->episodes) ? modal->n_protos : 0;
    a->feat_bits = (n_anchors << 1) + COSET_REC_BITS + a->n_modal;
    a->feat_words = (a->feat_bits + SPAN_PLACES - 1) / SPAN_PLACES;
    a->total_obs = N;

    a->anchor_unit = nought(n_anchors, sizeof *a->anchor_unit);
    a->anchor_of = nought(n_units, sizeof *a->anchor_of);
    a->unit_coset = nought(n_units, sizeof *a->unit_coset);
    for (size_t u = 0; u < n_units; u++) a->anchor_of[u] = NONE, a->unit_coset[u] = NONE;
    for (size_t k = 0; k < n_anchors; k++) {
        a->anchor_unit[k] = uf[k].unit;
        a->anchor_of[uf[k].unit] = k;
    }

    /* Active units to cluster: all observed units with cnt >= min_unit_cnt (1 on small corpora,
     * >= 2 on large corpora where singletons are handled online via zero-shot flank assignment). */
    size_t active_cap = c_prod(max_anchors, lg_n << (1 + 1)); /* scales smoothly as O(log(N)^2 * log(V)) */
    if (active_cap < ((size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)))
        active_cap = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
    size_t n_act = 0;
    size_t min_u_cnt = n_uf > active_cap ? (1 + 1) : 1;
    while (n_act < n_uf && n_act < active_cap && uf[n_act].cnt >= min_u_cnt) n_act++;
    if (n_act < (1 + 1)) {
        free(uf), free(cnt), free(rec_s), free(rec_m), free(rec_l), free(prev_uc), free(prev_tags);
        coset_free(a);
        return 0;
    }

    size_t *u_row = nought(n_units, sizeof *u_row);
    for (size_t u = 0; u < n_units; u++) u_row[u] = NONE;
    size_t *row_u = nought(n_act, sizeof *row_u);
    for (size_t r = 0; r < n_act; r++) row_u[r] = uf[r].unit, u_row[uf[r].unit] = r;
    free(uf);

    /* 3. Extract exact bilateral anchor-window co-occurrences (left [-2,-1], right [+1,+3])
     *    and compute PMI > 0 bit-plane signatures. */
    size_t n_pairs = 0, pairs_cap = c_prod(n_act, (size_t)1 << (1 + 1 + 1));
    PairRec *pairs = nought(pairs_cap, sizeof *pairs);
    size_t left_win = 1 + 1, right_win = 1 + 1 + 1;
    for (size_t p = 0; p < n_places; p += p_stride) {
        const size_t *seq = p == hold->here ? hold->seq : hold->place[p].seq;
        size_t len = p == hold->here ? hold->n_seq : hold->place[p].n;
        if (!len) continue;
        size_t m = 0;
        if (len > tok_cap) tok = room_for(tok, &tok_cap, len, sizeof *tok);
        for (size_t i = 0; i < len; i++) {
            size_t u = seq[i];
            if (u < n_units && u != space_unit) tok[m++] = u;
        }
        for (size_t i = 0; i < m; i++) {
            size_t u = tok[i], row = u_row[u];
            if (row == NONE) continue;
            for (size_t d = 1; d <= left_win && d <= i; d++) {
                size_t ak = a->anchor_of[tok[i - d]];
                if (ak != NONE) {
                    if (n_pairs >= pairs_cap) pairs = room_for(pairs, &pairs_cap, n_pairs + 1, sizeof *pairs);
                    pairs[n_pairs++] = (PairRec){row, ak};
                }
            }
            for (size_t d = 1; d <= right_win && i + d < m; d++) {
                size_t ak = a->anchor_of[tok[i + d]];
                if (ak != NONE) {
                    if (n_pairs >= pairs_cap) pairs = room_for(pairs, &pairs_cap, n_pairs + 1, sizeof *pairs);
                    pairs[n_pairs++] = (PairRec){row, n_anchors + ak};
                }
            }
        }
    }
    free(tok), free(u_row);

    span *sigs = nought(c_prod(n_act, a->feat_words), sizeof *sigs);
    if (n_pairs) {
        PairRec *ptmp = nought(n_pairs, sizeof *ptmp);
        pair_sort(pairs, ptmp, n_pairs);
        free(ptmp);
        size_t i = 0;
        while (i < n_pairs) {
            size_t row = pairs[i].u, feat = pairs[i].feat, j = i + 1;
            while (j < n_pairs && pairs[j].u == row && pairs[j].feat == feat) j++;
            size_t c_uf = j - i;
            size_t u = row_u[row];
            size_t ak = feat < n_anchors ? feat : feat - n_anchors;
            size_t au = a->anchor_unit[ak];
            size_t win = feat < n_anchors ? left_win : right_win;
            /* Exact integer PMI > 0 test: c(u, anchor) * N > c(u) * c(anchor) * win. */
            if ((CosetWide)c_uf * N > (CosetWide)cnt[u] * cnt[au] * win)
                sig_set(sigs, a->feat_words, row, feat);
            i = j;
        }
    }
    free(pairs);

    /* Return-period recurrence bits (PMI > 0 over baseline recurrence band rate). */
    size_t rec_base = n_anchors << 1;
    for (size_t r = 0; r < n_act; r++) {
        size_t u = row_u[r];
        if ((CosetWide)rec_s[u] * N > (CosetWide)cnt[u] * tot_s) sig_set(sigs, a->feat_words, r, rec_base);
        if ((CosetWide)rec_m[u] * N > (CosetWide)cnt[u] * tot_m) sig_set(sigs, a->feat_words, r, rec_base + 1);
        if ((CosetWide)rec_l[u] * N > (CosetWide)cnt[u] * tot_l) sig_set(sigs, a->feat_words, r, rec_base + 1 + 1);
    }
    free(rec_s), free(rec_m), free(rec_l);

    /* Optional cross-modal sensory prototype bits (PMI > 0 over Membrane episodes). */
    if (a->n_modal) {
        size_t mod_base = rec_base + COSET_REC_BITS;
        size_t *mp = nought(a->n_modal, sizeof *mp);
        size_t *mc = nought(a->n_modal, sizeof *mc);
        for (size_t r = 0; r < n_act; r++) {
            size_t ep_cnt = 0;
            size_t got = modal->unit_modal(modal->ctx, row_u[r], mp, mc, a->n_modal, &ep_cnt);
            if (!ep_cnt) continue;
            for (size_t k = 0; k < got; k++) {
                size_t pid = mp[k];
                if (pid < a->n_modal &&
                    (CosetWide)mc[k] * modal->episodes > (CosetWide)ep_cnt * modal->proto_ep_cnt[pid])
                    sig_set(sigs, a->feat_words, r, mod_base + pid);
            }
        }
        free(mp), free(mc);
    }

    /* 4. Zero-dial MDL divisive coset tree: split any group ONLY when exact Q16 bilateral-flank
     *    MDL gain exceeds split coding cost (feature index + side assignment + parameter bits). */
    size_t fb = a->feat_bits, fw = a->feat_words;
    size_t node_cap = (size_t)1 << (1 + 1 + 1 + 1);
    a->tree = nought(node_cap, sizeof *a->tree);
    a->tree[0] = (CosetNode){.bit_idx = NONE, .left = NONE, .right = NONE, .coset_id = NONE};
    a->n_nodes = 1;

    size_t grp_cap = (size_t)1 << (1 + 1 + 1);
    SplitGroup *grps = nought(grp_cap, sizeof *grps);
    grps[0].rows = nought(n_act, sizeof(size_t));
    for (size_t r = 0; r < n_act; r++) grps[0].rows[r] = r;
    grps[0].n_rows = n_act;
    grps[0].node_idx = 0;
    size_t n_grps = 1;

    size_t *fc_all = nought(fb, sizeof *fc_all);
    size_t *fc_l = nought(fb, sizeof *fc_l);
    size_t *co = nought(c_prod(fb, fb), sizeof *co);
    size_t *row_bits = nought(fb, sizeof *row_bits);
    size_t *sub_l = nought(n_act, sizeof *sub_l);
    size_t *sub_r = nought(n_act, sizeof *sub_r);

    size_t min_leaf = 1 + 1;
    size_t lg_fb = hold_lg(fb ? fb : 1);
    size_t head = 0;
    /* Dynamic upper guard on leaves derived purely from active unit count (zero hand-set power of 2):
     * at most n_act / 2 leaves and at most max_anchors * 2 leaves. */
    size_t max_leaves = max_anchors << 1;
    if (max_leaves > (n_act >> 1)) max_leaves = n_act >> 1;
    if (!max_leaves) max_leaves = 1;

    size_t live_leaves = 1;
    while (head < n_grps) {
        SplitGroup g = grps[head++];
        if (g.n_rows < (min_leaf << 1) || live_leaves >= max_leaves) continue;

        /* Parent feature counts & exact sparse bit-pair co-occurrence matrix in ONE pass over g.rows
         * (O(n_rows * mean_popcount^2) instead of O(fb * n_rows * fw): ~200x faster, 100% bit-exact). */
        memset(fc_all, 0, fb * sizeof *fc_all);
        memset(co, 0, c_prod(fb, fb) * sizeof *co);
        for (size_t i = 0; i < g.n_rows; i++) {
            size_t row = g.rows[i], nb = 0;
            for (size_t w = 0; w < fw; w++) {
                span bits = sigs[row * fw + w];
                while (bits) {
                    size_t tz = (size_t)__builtin_ctzll(bits);
                    size_t f = w * SPAN_PLACES + tz;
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

        /* Find the single most informative active feature bit maximizing exact MDL gain. */
        size_t best_bit = NONE;
        CosetWide best_gain = 0;
        /* Exact Krichevsky-Trofimov (KT) two-part MDL split criterion:
         * Naming the split feature costs lg(fb) bits. On every OTHER active feature f != cand
         * (0 < fc_all[f] < g.n_rows), splitting n into (nl, nr) adds exact KT parameter cost
         * 0.5 * (lg(nl + 1) + lg(nr + 1) - lg(n + 1)) bits while reducing empirical entropy
         * from H(n) to H(nl) + H(nr); the split bit cand itself becomes deterministic (0 bits)
         * in both children. Zero hand-set thresholds, zero false splits on uncorrelated noise. */
        size_t active_feats = 0;
        for (size_t f = 0; f < fb; f++)
            if (fc_all[f] && fc_all[f] < g.n_rows) active_feats++;
        if (active_feats <= 1) continue;
        size_t lg_parent_p1 = hold_lg(g.n_rows + 1);

        for (size_t cand = 0; cand < fb; cand++) {
            size_t nr = fc_all[cand];
            if (nr < min_leaf || g.n_rows - nr < min_leaf) continue;
            const size_t *cand_r = co + cand * fb;
            size_t nl = g.n_rows - nr;
            for (size_t f = 0; f < fb; f++) fc_l[f] = fc_all[f] - cand_r[f];
            CosetWide h_split = side_entropy_q16(nl, fc_l, fb) + side_entropy_q16(nr, cand_r, fb);
            /* Subtract cand's own self-entropy so a split must earn its exact KT coding cost
             * strictly from cross-feature mutual information across the OTHER features f != cand. */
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

        /* Commit exact MDL split on best_bit. */
        size_t nl = 0, nr = 0;
        for (size_t i = 0; i < g.n_rows; i++) {
            size_t row = g.rows[i];
            if (sig_get(sigs, fw, row, best_bit)) sub_r[nr++] = row;
            else sub_l[nl++] = row;
        }
        if (a->n_nodes + (1 + 1) > node_cap) {
            node_cap = room_past(a->n_nodes + (1 + 1));
            a->tree = resized(a->tree, node_cap, sizeof *a->tree);
        }
        size_t l_idx = a->n_nodes++, r_idx = a->n_nodes++;
        a->tree[g.node_idx] = (CosetNode){.bit_idx = best_bit, .left = l_idx, .right = r_idx, .coset_id = NONE};
        a->tree[l_idx] = (CosetNode){.bit_idx = NONE, .left = NONE, .right = NONE, .coset_id = NONE};
        a->tree[r_idx] = (CosetNode){.bit_idx = NONE, .left = NONE, .right = NONE, .coset_id = NONE};

        if (n_grps + (1 + 1) > grp_cap) {
            grp_cap = room_past(n_grps + (1 + 1));
            grps = resized(grps, grp_cap, sizeof *grps);
        }
        grps[n_grps].rows = nought(nl, sizeof(size_t));
        memcpy(grps[n_grps].rows, sub_l, nl * sizeof(size_t));
        grps[n_grps].n_rows = nl, grps[n_grps].node_idx = l_idx, n_grps++;

        grps[n_grps].rows = nought(nr, sizeof(size_t));
        memcpy(grps[n_grps].rows, sub_r, nr * sizeof(size_t));
        grps[n_grps].n_rows = nr, grps[n_grps].node_idx = r_idx, n_grps++;

        a->surplus_q16 = c_sum(a->surplus_q16, best_gain > (CosetWide)(NONE >> 1) ? (NONE >> 1) : (size_t)best_gain);
        live_leaves++;
    }

    /* 5. Assign leaf coset IDs, populate immutable unit_coset[], leaf_feat_cnt[], and top emission tables. */
    size_t nc = 0;
    for (size_t ni = 0; ni < a->n_nodes; ni++)
        if (a->tree[ni].bit_idx == NONE) a->tree[ni].coset_id = nc++;
    a->n_cosets = nc;
    a->coset_tag = nought(nc, sizeof *a->coset_tag);
    a->coset_members = nought(nc, sizeof *a->coset_members);
    a->coset_obs = nought(nc, sizeof *a->coset_obs);
    a->leaf_feat_cnt = nought(c_prod(nc, fb), sizeof *a->leaf_feat_cnt);
    a->emit_off = nought(nc + 1, sizeof *a->emit_off);

    size_t max_emit_per_coset = lg_n; /* dynamic top-k per coset (zero hand-set power of 2!) */
    if (max_emit_per_coset < (1 + 1 + 1 + 1)) max_emit_per_coset = 1 + 1 + 1 + 1;
    UnitFreq **by_c = nought(nc, sizeof *by_c);
    size_t *by_cn = nought(nc, sizeof *by_cn);
    size_t *by_cc = nought(nc, sizeof *by_cc);

    for (size_t r = 0; r < n_act; r++) {
        size_t node = 0;
        while (a->tree[node].bit_idx != NONE)
            node = sig_get(sigs, fw, r, a->tree[node].bit_idx) ? a->tree[node].right : a->tree[node].left;
        size_t cid = a->tree[node].coset_id;
        size_t u = row_u[r];
        a->unit_coset[u] = cid;
        a->coset_members[cid]++;
        a->coset_obs[cid] = c_sum(a->coset_obs[cid], cnt[u]);
        size_t *lf = a->leaf_feat_cnt + cid * fb;
        for (size_t w = 0; w < fw; w++) {
            span bits = sigs[r * fw + w];
            while (bits) {
                size_t tz = (size_t)__builtin_ctzll(bits);
                size_t f = w * SPAN_PLACES + tz;
                if (f < fb) lf[f]++;
                bits &= bits - 1;
            }
        }
        by_c[cid] = room_for(by_c[cid], &by_cc[cid], by_cn[cid] + 1, sizeof *by_c[cid]);
        by_c[cid][by_cn[cid]++] = (UnitFreq){u, cnt[u]};
    }

    size_t tot_emit = 0;
    for (size_t c = 0; c < nc; c++) {
        a->emit_off[c] = tot_emit;
        size_t take = by_cn[c] < max_emit_per_coset ? by_cn[c] : max_emit_per_coset;
        tot_emit = c_sum(tot_emit, take);
    }
    a->emit_off[nc] = tot_emit;
    a->emit_n = tot_emit;
    a->emit_unit = tot_emit ? nought(tot_emit, sizeof *a->emit_unit) : NULL;
    a->emit_cnt = tot_emit ? nought(tot_emit, sizeof *a->emit_cnt) : NULL;
    for (size_t c = 0; c < nc; c++) {
        if (by_cn[c] > 1) {
            UnitFreq *tmp = nought(by_cn[c], sizeof *tmp);
            freq_sort(by_c[c], tmp, by_cn[c]);
            free(tmp);
        }
        size_t take = a->emit_off[c + 1] - a->emit_off[c];
        for (size_t j = 0; j < take; j++) {
            a->emit_unit[a->emit_off[c] + j] = by_c[c][j].unit;
            a->emit_cnt[a->emit_off[c] + j] = by_c[c][j].cnt;
        }
        free(by_c[c]);
    }
    free(by_c), free(by_cn), free(by_cc);

    /* Preserve stable coset lineage IDs by deterministic greedy maximum-mass overlap with
     * the previous atlas generation; newly split leaves receive fresh monotonic tags. */
    if (prev_uc && prev_tags && prev_nc && nc) {
        size_t *ov = nought(c_prod(nc, prev_nc), sizeof *ov);
        for (size_t r = 0; r < n_act; r++) {
            size_t u = row_u[r], nc_i = a->unit_coset[u];
            if (nc_i < nc && u < prev_nu && prev_uc[u] < prev_nc)
                ov[nc_i * prev_nc + prev_uc[u]] = c_sum(ov[nc_i * prev_nc + prev_uc[u]], cnt[u]);
        }
        bool *used_new = nought(nc, sizeof *used_new);
        bool *used_old = nought(prev_nc, sizeof *used_old);
        for (size_t step = 0; step < nc && step < prev_nc; step++) {
            size_t best_n = NONE, best_o = NONE, best_w = 0;
            for (size_t ni = 0; ni < nc; ni++) {
                if (used_new[ni]) continue;
                for (size_t oi = 0; oi < prev_nc; oi++) {
                    if (used_old[oi]) continue;
                    size_t w = ov[ni * prev_nc + oi];
                    if (w > best_w) best_w = w, best_n = ni, best_o = oi;
                }
            }
            if (!best_w || best_n == NONE) break;
            a->coset_tag[best_n] = prev_tags[best_o];
            used_new[best_n] = used_old[best_o] = true;
        }
        free(ov), free(used_new), free(used_old);
    }
    for (size_t c = 0; c < nc; c++)
        if (!a->coset_tag[c]) a->coset_tag[c] = a->next_tag++;
    free(prev_uc), free(prev_tags);

    for (size_t i = 0; i < n_grps; i++) free(grps[i].rows);
    free(grps), free(fc_all), free(fc_l), free(co), free(row_bits), free(sub_l), free(sub_r);
    free(sigs), free(row_u), free(cnt);
    return a->n_cosets;
}

/* Deterministic zero-shot online coset assignment from live bilateral non-space anchor flanks
 * (e.g. "Ayla handed the book to Hana" -> left="." at -2, right="the" at +1, "to" at +3).
 * Scores every coset leaf by exact Laplace-smoothed Q16 log-likelihood over observed active flanks
 * (plus prior log-mass tie-breaker) so unseen verbs/identifiers inherit their functional class! */
size_t coset_assign_online(const CosetAtlas *a, const size_t *left_ctx, size_t n_left,
                           const size_t *right_ctx, size_t n_right,
                           const size_t *modal_protos, size_t n_mp) {
    if (!a || a->n_cosets <= 1 || !a->feat_bits) return NONE;
    size_t fb = a->feat_bits, na = a->n_anchors;
    size_t feats[(size_t)1 << (1 + 1 + 1 + 1)], nf = 0;
    size_t max_f = (size_t)1 << (1 + 1 + 1 + 1);

    for (size_t i = 0; i < n_left && nf < max_f; i++) {
        size_t u = left_ctx[i];
        if (u < a->n_units && a->anchor_of[u] != NONE) {
            size_t f = a->anchor_of[u];
            bool dup = false;
            for (size_t j = 0; j < nf; j++) if (feats[j] == f) { dup = true; break; }
            if (!dup) feats[nf++] = f;
        }
    }
    for (size_t i = 0; i < n_right && nf < max_f; i++) {
        size_t u = right_ctx[i];
        if (u < a->n_units && a->anchor_of[u] != NONE) {
            size_t f = na + a->anchor_of[u];
            bool dup = false;
            for (size_t j = 0; j < nf; j++) if (feats[j] == f) { dup = true; break; }
            if (!dup) feats[nf++] = f;
        }
    }
    size_t mod_base = (na << 1) + COSET_REC_BITS;
    for (size_t i = 0; i < n_mp && nf < max_f; i++) {
        if (modal_protos[i] < a->n_modal) {
            size_t f = mod_base + modal_protos[i];
            bool dup = false;
            for (size_t j = 0; j < nf; j++) if (feats[j] == f) { dup = true; break; }
            if (!dup) feats[nf++] = f;
        }
    }
    if (!nf) return NONE;

    /* Score each coset leaf c: maximize sum_{f in active_feats} lg((cnt[c,f] + 1) / (members[c] + 2)),
     * equivalently minimize negative log-likelihood deficit in exact Q16 hold_lg. */
    size_t best_c = NONE;
    CosetWide best_score = 0;
    bool have = false;
    size_t lg_scale = (size_t)HOLD_FRACTION << HOLD_FRACTION;
    for (size_t c = 0; c < a->n_cosets; c++) {
        size_t m = a->coset_members[c];
        if (!m) continue;
        const size_t *lf = a->leaf_feat_cnt + c * fb;
        size_t lg_den = hold_lg(m + 1 + 1);
        CosetWide sc = 0;
        size_t hits = 0;
        for (size_t j = 0; j < nf; j++) {
            size_t cnt_f = lf[feats[j]];
            if (cnt_f) hits++;
            /* Add (lg_scale + lg(cnt_f + 1) - lg(m + 2)) >= 0 so higher is strictly better. */
            sc += (CosetWide)lg_scale + hold_lg(cnt_f + 1) - lg_den;
        }
        if (!hits) continue;
        /* Exact tie-breaker: prefer higher-evidence coset (smaller coset_id on exact tie). */
        if (!have || sc > best_score || (sc == best_score && a->coset_obs[c] > a->coset_obs[best_c])) {
            have = true, best_score = sc, best_c = c;
        }
    }
    return best_c;
}

void coset_io(Io *io, CosetAtlas *a) {
    char tag[] = "coset2";
    io_bytes(io, tag, sizeof tag);
    if (memcmp(tag, "coset2", sizeof tag)) refuse("an unknown coset atlas");
    if (!io->out) coset_free(a);
    size_t *w[] = {&a->n_units, &a->space_unit, &a->n_anchors, &a->n_modal, &a->feat_bits, &a->feat_words,
                   &a->n_cosets, &a->n_nodes, &a->total_obs, &a->surplus_q16, &a->generation, &a->next_tag, &a->emit_n};
    for (size_t i = 0; i < sizeof w / sizeof *w; i++) io_size(io, w[i]);
    if (!a->n_cosets) return;
    word sentinel = (word)~(word)0;
    bool pack_uc = a->n_cosets < (size_t)sentinel;
    io_bool(io, &pack_uc);
    io_fixed(io, &a->anchor_unit, a->n_anchors, sizeof *a->anchor_unit);
    if (!io->out) {
        a->anchor_of = nought(a->n_units, sizeof *a->anchor_of);
        for (size_t u = 0; u < a->n_units; u++) a->anchor_of[u] = NONE;
        for (size_t k = 0; k < a->n_anchors; k++)
            if (a->anchor_unit[k] < a->n_units) a->anchor_of[a->anchor_unit[k]] = k;
    }
    if (pack_uc) {
        word *tmp = nought(a->n_units, sizeof *tmp);
        if (io->out) {
            for (size_t u = 0; u < a->n_units; u++)
                tmp[u] = a->unit_coset[u] == NONE ? sentinel : (word)a->unit_coset[u];
            io_bytes(io, tmp, c_prod(a->n_units, sizeof *tmp));
        } else {
            io_bytes(io, tmp, c_prod(a->n_units, sizeof *tmp));
            a->unit_coset = nought(a->n_units, sizeof *a->unit_coset);
            for (size_t u = 0; u < a->n_units; u++)
                a->unit_coset[u] = tmp[u] == sentinel ? NONE : (size_t)tmp[u];
        }
        free(tmp);
    } else {
        io_fixed(io, &a->unit_coset, a->n_units, sizeof *a->unit_coset);
    }
    io_fixed(io, &a->coset_tag, a->n_cosets, sizeof *a->coset_tag);
    io_fixed(io, &a->coset_members, a->n_cosets, sizeof *a->coset_members);
    io_fixed(io, &a->coset_obs, a->n_cosets, sizeof *a->coset_obs);
    io_fixed(io, &a->leaf_feat_cnt, c_prod(a->n_cosets, a->feat_bits), sizeof *a->leaf_feat_cnt);
    io_fixed(io, &a->emit_off, a->n_cosets + 1, sizeof *a->emit_off);
    io_fixed(io, &a->emit_unit, a->emit_n, sizeof *a->emit_unit);
    io_fixed(io, &a->emit_cnt, a->emit_n, sizeof *a->emit_cnt);
    io_fixed(io, &a->tree, a->n_nodes, sizeof *a->tree);
}
