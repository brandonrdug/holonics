/* field.card.c: unified 4-mode multi-fiber wave kernel over an immutable Simplex snapshot, plain C23 for cores and card.
 *
 * One lane per active fiber. All per-lane 2D arrays use lane-coalesced Structure-of-Arrays (SoA) layout
 * `base[row * n_lanes + lane]` so adjacent GPU warp lanes hit contiguous 256-byte memory segments and host
 * transfers copy only the active `[0 .. max_len)` prefix without zero padding.
 * Supports:
 *   - Exact `resolved = true` durations() + phase-carried resolve() (and optional banded redistribution) via
 *     pure-size_t 128-bit arithmetic and iterative heapsort (zero NVPTX libcalls, zero recursion).
 *   - Exact O(active)-VRAM sparse higher-level execution via Fenwick ground_sums for OBSERVE/PROBE in
 *     O(act_len + log n_ports) time and streaming O(1)-register NAVIGATE/PROPOSE without L * n_ports buffers.
 * Reads strictly const snapshot tables and writes exclusively to lane-private slices. Zero shared-edge debiting,
 * zero hashing, zero signed/fixed-width types.
 */
#include "card/kernel.h"
#include "simplex/field.h"

static size_t *mut_sz(size_t a) { return (size_t *)a; }
static const size_t *rd_sz(size_t a) { return (const size_t *)a; }
static word *mut_w(size_t a) { return (word *)a; }
static const word *rd_w(size_t a) { return (const word *)a; }

static size_t f_add(size_t a, size_t b) {
    size_t z;
    if (ckd_add(&z, a, b)) CARD_STOP();
    return z;
}

static size_t f_mul(size_t a, size_t b) {
    size_t z;
    if (ckd_mul(&z, a, b)) CARD_STOP();
    return z;
}

static size_t f_places(size_t n) {
    size_t w = 0;
    while (n) n >>= 1, w++;
    return w;
}

static size_t f_on_circle(size_t wave, size_t run, size_t total, size_t shift) {
    size_t a = run >> shift, b = total >> shift;
    return a == b ? wave : f_mul(a, wave) / b;
}

static size_t f_dealt(size_t held, size_t total, size_t shift, size_t run) {
    return f_mul(held, run >> shift) / (total >> shift);
}

/* ---- pure-size_t exact 128-bit arithmetic (freestanding NVPTX-safe, zero libcalls) --------------------------------------- */

typedef struct { size_t hi, lo; } F128;

static F128 f128_add(F128 a, F128 b) {
    size_t lo = a.lo + b.lo;
    size_t cy = lo < a.lo ? 1 : 0;
    return (F128){a.hi + b.hi + cy, lo};
}

static F128 f128_mul64(size_t a, size_t b) {
    size_t half = SPAN_PLACES >> 1;
    size_t mask = ((size_t)1 << half) - 1;
    size_t a0 = a & mask, a1 = a >> half;
    size_t b0 = b & mask, b1 = b >> half;
    size_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    size_t mid = (p00 >> half) + (p01 & mask) + (p10 & mask);
    size_t lo = (p00 & mask) | (mid << half);
    size_t hi = p11 + (p01 >> half) + (p10 >> half) + (mid >> half);
    return (F128){hi, lo};
}

static F128 f128_mul_sz(F128 a, size_t b) {
    F128 lo = f128_mul64(a.lo, b);
    return (F128){lo.hi + a.hi * b, lo.lo};
}

static bool f128_ge(F128 a, F128 b) {
    return a.hi != b.hi ? a.hi > b.hi : a.lo >= b.lo;
}

static F128 f128_sub(F128 a, F128 b) {
    size_t bw = a.lo < b.lo ? 1 : 0;
    return (F128){a.hi - b.hi - bw, a.lo - b.lo};
}

static F128 f128_divmod(F128 num, F128 den, size_t *q_out) {
    F128 rem = {0, 0};
    size_t q = 0;
    size_t bits = SPAN_PLACES << 1;
    for (size_t k = bits; k > 0; k--) {
        size_t idx = k - 1;
        size_t bit = idx >= SPAN_PLACES ? ((num.hi >> (idx - SPAN_PLACES)) & 1) : ((num.lo >> idx) & 1);
        rem.hi = (rem.hi << 1) | (rem.lo >> (SPAN_PLACES - 1));
        rem.lo = (rem.lo << 1) | bit;
        q <<= 1;
        if (f128_ge(rem, den)) {
            rem = f128_sub(rem, den);
            q |= 1;
        }
    }
    *q_out = q;
    return rem;
}

/* ---- iterative heapsort for durations() (descending flow, ascending port tie-break) -------------------------------------- */

static bool f_dur_worse(size_t fa, size_t pa, size_t fb, size_t pb) {
    return fa < fb || (fa == fb && pa > pb);
}

static void f_dur_sift(size_t *ord_f, size_t *ord_p, size_t L, size_t lane, size_t root, size_t end) {
    for (;;) {
        size_t left = (root << 1) + 1;
        if (left >= end) break;
        size_t pick = root;
        size_t pf = ord_f[pick * L + lane], pp = ord_p[pick * L + lane];
        size_t lf = ord_f[left * L + lane], lp = ord_p[left * L + lane];
        if (f_dur_worse(lf, lp, pf, pp)) pick = left, pf = lf, pp = lp;
        size_t right = left + 1;
        if (right < end) {
            size_t rf = ord_f[right * L + lane], rp = ord_p[right * L + lane];
            if (f_dur_worse(rf, rp, pf, pp)) pick = right;
        }
        if (pick == root) break;
        size_t ra = root * L + lane, pa = pick * L + lane;
        size_t tf = ord_f[ra], tp = ord_p[ra];
        ord_f[ra] = ord_f[pa], ord_p[ra] = ord_p[pa];
        ord_f[pa] = tf, ord_p[pa] = tp;
        root = pick;
    }
}

static void f_durations_resolve(const FieldOps *o, const size_t *port_sym, size_t L, size_t lane,
                                const size_t *flow, size_t *drive, size_t *ord_f, size_t *ord_p) {
    size_t np = o->n_ports, live = 0, band_flow = 0;
    for (size_t p = 0; p < np; p++) {
        size_t fp = flow[p * L + lane];
        if (fp) {
            ord_f[live * L + lane] = fp;
            ord_p[live * L + lane] = p;
            live++;
            if (o->banded && port_sym[p] - o->band_first < o->banded) band_flow = f_add(band_flow, fp);
        } else {
            drive[p * L + lane] = 0;
        }
    }
    if (!live) return;
    for (size_t i = live >> 1; i > 0; i--) f_dur_sift(ord_f, ord_p, L, lane, i - 1, live);
    for (size_t end = live; end > 1; end--) {
        size_t z = lane, e = (end - 1) * L + lane;
        size_t tf = ord_f[z], tp = ord_p[z];
        ord_f[z] = ord_f[e], ord_p[z] = ord_p[e];
        ord_f[e] = tf, ord_p[e] = tp;
        f_dur_sift(ord_f, ord_p, L, lane, 0, end - 1);
    }
    size_t earlier = 0;
    for (size_t i = 0; i < live; i++) {
        size_t fp = ord_f[i * L + lane], p = ord_p[i * L + lane];
        drive[p * L + lane] = live == 1 ? 1 : f_add(earlier, f_mul(live - i - 1, fp));
        earlier = f_add(earlier, fp);
    }
    F128 total = {0, 0}, phase = {0, 0};
    for (size_t p = 0; p < np; p++) {
        size_t fp = flow[p * L + lane];
        if (fp) total = f128_add(total, f128_mul64(fp, drive[p * L + lane]));
    }
    size_t spare = o->wave - live, band = 0;
    for (size_t p = 0; p < np; p++) {
        size_t fp = flow[p * L + lane];
        F128 term = fp ? f128_mul_sz(f128_mul64(spare, fp), drive[p * L + lane]) : (F128){0, 0};
        size_t q = 0;
        phase = f128_divmod(f128_add(phase, term), total, &q);
        drive[p * L + lane] = q;
        if (o->banded && port_sym[p] - o->band_first < o->banded) band = f_add(band, q);
    }
    F128 q_phase = {0, 0}, q_den = {0, band_flow ? band_flow : 1};
    for (size_t p = 0; p < np; p++) {
        size_t fp = flow[p * L + lane];
        if (band_flow && o->banded && port_sym[p] - o->band_first < o->banded) {
            size_t q = 0;
            q_phase = f128_divmod(f128_add(q_phase, f128_mul64(band, fp)), q_den, &q);
            drive[p * L + lane] = q;
        }
        if (fp) drive[p * L + lane] = f_add(drive[p * L + lane], 1);
    }
}

/* ---- O(1) prefix-sum ground, O(log E) hub & sorted active port helpers --------------------------------------------------- */

static size_t f_ground_share(const size_t *g_pref, const size_t *e_count, size_t g_off, size_t g_len,
                             size_t g_held, size_t g_den, size_t g_disc, size_t g_total, size_t g_dshift, size_t p) {
    if (!g_held || p >= g_len) return 0;
    size_t lo = f_mul(g_pref[p], g_den) - f_mul(p, g_disc);
    size_t hi = f_add(lo, f_mul(e_count[g_off + p], g_den) - g_disc);
    return f_dealt(g_held, g_total, g_dshift, hi) - f_dealt(g_held, g_total, g_dshift, lo);
}

static size_t f_ground_below(const size_t *g_pref, size_t g_len, size_t g_held, size_t g_den, size_t g_disc,
                             size_t g_total, size_t g_dshift, size_t g_done, size_t p) {
    if (!g_held || !p) return 0;
    if (p >= g_len) return g_done;
    size_t lo = f_mul(g_pref[p], g_den) - f_mul(p, g_disc);
    return f_dealt(g_held, g_total, g_dshift, lo);
}

static size_t f_hub_find(const FieldOps *o, size_t v) {
    size_t n = o->n_hubs;
    if (!n) return NONE;
    const size_t *hv = rd_sz(o->hub_v);
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (hv[mid] < v) lo = mid + 1;
        else hi = mid;
    }
    return lo < n && hv[lo] == v ? lo : NONE;
}

static size_t f_spent_before(const size_t *se_v, const size_t *se_e, const size_t *se_d,
                             size_t L, size_t lane, size_t n_se, size_t v, size_t e_limit) {
    if (!n_se) return 0;
    size_t lo = 0, hi = n_se;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (se_v[mid * L + lane] < v) lo = mid + 1;
        else hi = mid;
    }
    size_t sum = 0;
    for (size_t k = lo; k < n_se && se_v[k * L + lane] == v && se_e[k * L + lane] < e_limit; k++)
        sum = f_add(sum, se_d[k * L + lane]);
    return sum;
}

static size_t f_sp_find(const size_t *sp_p, const size_t *sp_f, size_t n_sp, size_t p) {
    size_t lo = 0, hi = n_sp;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (sp_p[mid] < p) lo = mid + 1;
        else hi = mid;
    }
    return lo < n_sp && sp_p[lo] == p ? sp_f[lo] : 0;
}

static void f_sp_sift(size_t *sp_p, size_t *sp_f, size_t root, size_t end) {
    for (;;) {
        size_t left = (root << 1) + 1;
        if (left >= end) break;
        size_t pick = root;
        size_t pp = sp_p[pick], lp = sp_p[left];
        if (lp > pp) pick = left, pp = lp;
        size_t right = left + 1;
        if (right < end && sp_p[right] > pp) pick = right;
        if (pick == root) break;
        size_t tp = sp_p[root], tf = sp_f[root];
        sp_p[root] = sp_p[pick], sp_f[root] = sp_f[pick];
        sp_p[pick] = tp, sp_f[pick] = tf;
        root = pick;
    }
}

static void f_sp_sort(size_t *sp_p, size_t *sp_f, size_t n) {
    if (n <= 1) return;
    for (size_t i = n >> 1; i > 0; i--) f_sp_sift(sp_p, sp_f, i - 1, n);
    for (size_t end = n; end > 1; end--) {
        size_t e = end - 1;
        size_t tp = sp_p[0], tf = sp_f[0];
        sp_p[0] = sp_p[e], sp_f[0] = sp_f[e];
        sp_p[e] = tp, sp_f[e] = tf;
        f_sp_sift(sp_p, sp_f, 0, e);
    }
}

/* Exact lower bound c_min on ground e_count required for ground_share(p) >= need, and count n_heavy of
 * ground ports with e_count >= c_min (via O(log g_len) binary search on descending g_ord_cnt). */
static void f_heavy_ground(const size_t *g_ord_cnt, size_t g_len, size_t g_held, size_t g_den, size_t g_disc,
                           size_t g_total, size_t g_dshift, size_t need, size_t *c_min_out, size_t *n_heavy_out) {
    if (!g_held || !g_len) {
        *c_min_out = NONE, *n_heavy_out = 0;
        return;
    }
    if (need <= 1) {
        *c_min_out = 1, *n_heavy_out = g_len;
        return;
    }
    size_t B = g_total >> g_dshift;
    size_t q_min = 0;
    (void)f128_divmod(f128_mul64(need - 1, B), (F128){0, g_held}, &q_min);
    if (q_min > B) {
        *c_min_out = NONE, *n_heavy_out = 0;
        return;
    }
    size_t delta_min = q_min << g_dshift;
    F128 num = f128_add(f128_add((F128){0, delta_min}, (F128){0, g_disc}), (F128){0, g_den - 1});
    size_t c_min = 0;
    (void)f128_divmod(num, (F128){0, g_den}, &c_min);
    if (!c_min) c_min = 1;
    size_t lo = 0, hi = g_len;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (g_ord_cnt[mid] >= c_min) lo = mid + 1;
        else hi = mid;
    }
    *c_min_out = c_min, *n_heavy_out = lo;
}

/* ---- lane-private sparse spend overlay helpers --------------------------------------------------------------------------- */

static size_t f_find_sv(const size_t *sv_v, size_t L, size_t lane, size_t n_sv, size_t v) {
    size_t lo = 0, hi = n_sv;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (sv_v[mid * L + lane] < v) lo = mid + 1;
        else hi = mid;
    }
    return lo < n_sv && sv_v[lo * L + lane] == v ? lo : NONE;
}

static size_t f_find_se(const size_t *se_v, const size_t *se_e, size_t L, size_t lane, size_t n_se, size_t v, size_t e) {
    size_t lo = 0, hi = n_se;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        size_t mv = se_v[mid * L + lane], me = se_e[mid * L + lane];
        if (mv < v || (mv == v && me < e)) lo = mid + 1;
        else hi = mid;
    }
    return lo < n_se && se_v[lo * L + lane] == v && se_e[lo * L + lane] == e ? lo : NONE;
}

static size_t f_find_st(const size_t *st_d, size_t L, size_t lane, size_t n_st, size_t depth) {
    size_t lo = 0, hi = n_st;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (st_d[mid * L + lane] < depth) lo = mid + 1;
        else hi = mid;
    }
    return lo < n_st && st_d[lo * L + lane] == depth ? lo : NONE;
}

static size_t f_v_count(const FieldOps *o, const size_t *sv_v, const size_t *sv_tot, size_t L, size_t lane, size_t n_sv, size_t v) {
    size_t n = rd_sz(o->v_n)[v];
    if (!n_sv) return n;
    size_t k = f_find_sv(sv_v, L, lane, n_sv, v);
    return k == NONE ? n : n - sv_tot[k * L + lane];
}

static size_t f_v_top(const FieldOps *o, const size_t *sv_v, const size_t *sv_top, size_t L, size_t lane, size_t n_sv, size_t v) {
    if (!n_sv) return rd_sz(o->v_top)[v];
    size_t k = f_find_sv(sv_v, L, lane, n_sv, v);
    return k == NONE ? rd_sz(o->v_top)[v] : sv_top[k * L + lane];
}

static size_t f_e_count(const FieldOps *o, const size_t *se_v, const size_t *se_e, const size_t *se_d,
                        size_t L, size_t lane, size_t n_se, size_t v, size_t e) {
    size_t c = rd_sz(o->e_count)[e];
    if (!n_se) return c;
    size_t k = f_find_se(se_v, se_e, L, lane, n_se, v, e);
    return k == NONE ? c : c - se_d[k * L + lane];
}

static size_t f_edge_find(const FieldOps *o, size_t v, size_t port) {
    size_t off = rd_sz(o->v_edges)[v], len = rd_sz(o->v_edge_len)[v];
    const size_t *ep = rd_sz(o->e_port);
    size_t lo = 0, hi = len;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (ep[off + mid] < port) lo = mid + 1;
        else hi = mid;
    }
    return lo < len && ep[off + lo] == port ? off + lo : NONE;
}

static size_t f_hub_port_share(const FieldOps *o, const size_t *hub_off, const size_t *hub_pref,
                               const size_t *se_v, const size_t *se_e, const size_t *se_d,
                               size_t L, size_t lane, size_t n_se, size_t hidx, size_t v,
                               size_t held, size_t den, size_t disc, size_t total, size_t dshift, size_t p) {
    if (!held) return 0;
    size_t e = f_edge_find(o, v, p);
    if (e == NONE) return 0;
    size_t eoff = rd_sz(o->v_edges)[v], idx = e - eoff;
    size_t pref = hub_pref[hub_off[hidx] + idx] - f_spent_before(se_v, se_e, se_d, L, lane, n_se, v, e);
    size_t lo = f_mul(pref, den) - f_mul(idx, disc);
    size_t c = f_e_count(o, se_v, se_e, se_d, L, lane, n_se, v, e);
    size_t hi = f_add(lo, f_mul(c, den) - disc);
    return f_dealt(held, total, dshift, hi) - f_dealt(held, total, dshift, lo);
}

static size_t f_hub_port_share_from(const FieldOps *o, const size_t *hub_off, const size_t *hub_pref,
                                    const size_t *se_v, const size_t *se_e, const size_t *se_d,
                                    size_t L, size_t lane, size_t n_se, bool has_se, size_t hidx, size_t v,
                                    size_t held, size_t den, size_t disc, size_t total, size_t dshift,
                                    size_t p, size_t *cur_io) {
    if (!held) return 0;
    size_t eoff = rd_sz(o->v_edges)[v], elen = rd_sz(o->v_edge_len)[v];
    size_t lo = *cur_io;
    if (lo >= elen) return 0;
    const size_t *ep = rd_sz(o->e_port);
    if (ep[eoff + lo] < p) {
        size_t step = 1, hi = lo + 1;
        while (hi < elen && ep[eoff + hi] < p) {
            lo = hi;
            step <<= 1;
            hi = lo + step;
        }
        if (hi > elen) hi = elen;
        while (lo < hi) {
            size_t mid = lo + ((hi - lo) >> 1);
            if (ep[eoff + mid] < p) lo = mid + 1;
            else hi = mid;
        }
    }
    *cur_io = lo;
    if (lo >= elen || ep[eoff + lo] != p) return 0;
    size_t e = eoff + lo;
    size_t pref = hub_pref[hub_off[hidx] + lo];
    size_t c = rd_sz(o->e_count)[e];
    if (has_se) {
        pref -= f_spent_before(se_v, se_e, se_d, L, lane, n_se, v, e);
        c = f_e_count(o, se_v, se_e, se_d, L, lane, n_se, v, e);
    }
    size_t rlo = f_mul(pref, den) - f_mul(lo, disc);
    size_t rhi = f_add(rlo, f_mul(c, den) - disc);
    return f_dealt(held, total, dshift, rhi) - f_dealt(held, total, dshift, rlo);
}

static size_t f_hub_below(const FieldOps *o, const size_t *hub_off, const size_t *hub_pref,
                          const size_t *se_v, const size_t *se_e, const size_t *se_d,
                          size_t L, size_t lane, size_t n_se, size_t hidx, size_t v,
                          size_t held, size_t den, size_t disc, size_t total, size_t dshift, size_t cy) {
    if (!held || !cy) return 0;
    size_t eoff = rd_sz(o->v_edges)[v], elen = rd_sz(o->v_edge_len)[v];
    const size_t *ep = rd_sz(o->e_port);
    size_t lo = 0, hi = elen;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (ep[eoff + mid] < cy) lo = mid + 1;
        else hi = mid;
    }
    if (!lo) return 0;
    if (lo >= elen) return f_dealt(held, total, dshift, total);
    size_t pref = hub_pref[hub_off[hidx] + lo] - f_spent_before(se_v, se_e, se_d, L, lane, n_se, v, eoff + lo);
    size_t run = f_mul(pref, den) - f_mul(lo, disc);
    return f_dealt(held, total, dshift, run);
}

static size_t f_face_find(const FieldOps *o, size_t u0, size_t port) {
    size_t off = rd_sz(o->v_faces)[u0], len = rd_sz(o->v_face_len)[u0];
    const size_t *fp = rd_sz(o->f_port);
    size_t lo = 0, hi = len;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (fp[off + mid] < port) lo = mid + 1;
        else hi = mid;
    }
    return lo < len && fp[off + lo] == port ? rd_sz(o->f_child)[off + lo] : NONE;
}

static bool f_tally_update(size_t *st_d, size_t *st_oa, size_t *st_os, size_t *st_ta, size_t *st_ts,
                           size_t L, size_t lane, size_t *n_st, size_t st_cap, size_t depth, size_t old_c, size_t new_c) {
    size_t lo = 0, hi = *n_st;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (st_d[mid * L + lane] < depth) lo = mid + 1;
        else hi = mid;
    }
    size_t k = lo;
    if (k == *n_st || st_d[k * L + lane] != depth) {
        if (*n_st >= st_cap) return false;
        for (size_t i = *n_st; i > k; i--) {
            size_t dst = i * L + lane, src = (i - 1) * L + lane;
            st_d[dst] = st_d[src], st_oa[dst] = st_oa[src], st_os[dst] = st_os[src];
            st_ta[dst] = st_ta[src], st_ts[dst] = st_ts[src];
        }
        size_t at = k * L + lane;
        st_d[at] = depth, st_oa[at] = st_os[at] = st_ta[at] = st_ts[at] = 0;
        (*n_st)++;
    }
    size_t at = k * L + lane;
    if (old_c == 1) st_os[at]++;
    else if (old_c == 1 + 1) st_ts[at]++;
    if (new_c == 1) st_oa[at]++;
    else if (new_c == 1 + 1) st_ta[at]++;
    return true;
}

static size_t f_spend_add(const FieldOps *o, size_t L, size_t lane,
                          size_t *se_v, size_t *se_e, size_t *se_d, size_t *n_se, size_t se_cap,
                          size_t *sv_v, size_t *sv_tot, size_t *sv_top, size_t *n_sv, size_t sv_cap,
                          size_t *st_d, size_t *st_oa, size_t *st_os, size_t *st_ta, size_t *st_ts,
                          size_t *n_st, size_t st_cap, size_t v, size_t e) {
    size_t ovf_se = (size_t)1 << (1 + 1 + 1);
    size_t ovf_sv = (size_t)1 << (1 + 1 + 1 + 1);
    size_t ovf_st = (size_t)1 << (1 + 1 + 1 + 1 + 1);
    size_t lo = 0, hi = *n_se;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        size_t mv = se_v[mid * L + lane], me = se_e[mid * L + lane];
        if (mv < v || (mv == v && me < e)) lo = mid + 1;
        else hi = mid;
    }
    size_t pe = lo;
    bool has_e = pe < *n_se && se_v[pe * L + lane] == v && se_e[pe * L + lane] == e;
    size_t cur = rd_sz(o->e_count)[e] - (has_e ? se_d[pe * L + lane] : 0);
    if (cur <= 1) return 0;
    size_t depth = rd_sz(o->v_depth)[v];
    if (!f_tally_update(st_d, st_oa, st_os, st_ta, st_ts, L, lane, n_st, st_cap, depth, cur, cur - 1)) return ovf_st;
    if (has_e) {
        se_d[pe * L + lane]++;
    } else {
        if (*n_se >= se_cap) return ovf_se;
        for (size_t i = *n_se; i > pe; i--) {
            size_t dst = i * L + lane, src = (i - 1) * L + lane;
            se_v[dst] = se_v[src], se_e[dst] = se_e[src], se_d[dst] = se_d[src];
        }
        size_t at = pe * L + lane;
        se_v[at] = v, se_e[at] = e, se_d[at] = 1;
        (*n_se)++;
    }
    size_t vlo = 0, vhi = *n_sv;
    while (vlo < vhi) {
        size_t mid = vlo + ((vhi - vlo) >> 1);
        if (sv_v[mid * L + lane] < v) vlo = mid + 1;
        else vhi = mid;
    }
    size_t pv = vlo;
    bool has_v = pv < *n_sv && sv_v[pv * L + lane] == v;
    if (!has_v) {
        if (*n_sv >= sv_cap) return ovf_sv;
        for (size_t i = *n_sv; i > pv; i--) {
            size_t dst = i * L + lane, src = (i - 1) * L + lane;
            sv_v[dst] = sv_v[src], sv_tot[dst] = sv_tot[src], sv_top[dst] = sv_top[src];
        }
        size_t at = pv * L + lane;
        sv_v[at] = v, sv_tot[at] = 0, sv_top[at] = rd_sz(o->v_top)[v];
        (*n_sv)++;
    }
    size_t vat = pv * L + lane;
    sv_tot[vat]++;
    size_t off = rd_sz(o->v_edges)[v];
    if (e - off != sv_top[vat]) return 0;
    size_t len = rd_sz(o->v_edge_len)[v], hidx = f_hub_find(o, v);
    if (hidx != NONE) {
        size_t hoff = rd_sz(o->hub_off)[hidx];
        const size_t *hop = rd_sz(o->hub_ord_port) + hoff;
        const size_t *hoc = rd_sz(o->hub_ord_cnt) + hoff;
        size_t top = NONE, top_c = 0;
        for (size_t k = 0; k < len; k++) {
            if (hoc[k] < top_c) break;
            size_t ek = f_edge_find(o, v, hop[k]);
            if (ek == NONE) continue;
            size_t idx = ek - off;
            size_t ic = f_e_count(o, se_v, se_e, se_d, L, lane, *n_se, v, ek);
            if (top == NONE || ic > top_c || (ic == top_c && idx < top)) top = idx, top_c = ic;
        }
        sv_top[vat] = top == NONE ? 0 : top;
        return 0;
    }
    size_t top = 0, top_c = f_e_count(o, se_v, se_e, se_d, L, lane, *n_se, v, off);
    for (size_t i = 1; i < len; i++) {
        size_t ic = f_e_count(o, se_v, se_e, se_d, L, lane, *n_se, v, off + i);
        if (ic > top_c) top = i, top_c = ic;
    }
    sv_top[vat] = top;
    return 0;
}

static bool f_vertex_deal(const FieldOps *o, const size_t *v_depth, const size_t *v_edges, const size_t *v_edge_len,
                          const size_t *t_once, const size_t *t_twice,
                          const size_t *tb_car, const size_t *tb_mis, const size_t *tb_off, const size_t *tb_len,
                          const size_t *sv_v, const size_t *sv_tot, const size_t *sv_top, size_t n_sv,
                          const size_t *se_v, const size_t *se_e, const size_t *se_d, size_t n_se,
                          const size_t *st_d, const size_t *st_oa, const size_t *st_os,
                          const size_t *st_ta, const size_t *st_ts, size_t n_st,
                          size_t L, size_t lane, size_t v, size_t wave, size_t half, size_t K,
                          size_t *held_out, size_t *den_out, size_t *disc_out, size_t *total_out, size_t *dshift_out) {
    size_t vn = f_v_count(o, sv_v, sv_tot, L, lane, n_sv, v);
    size_t elen = v_edge_len[v];
    if (!vn || !elen || !wave) return false;
    size_t depth = v_depth[v];
    size_t once = depth < o->tally_len ? t_once[depth] : 0;
    size_t twice = depth < o->tally_len ? t_twice[depth] : 0;
    size_t sk = f_find_st(st_d, L, lane, n_st, depth);
    if (sk != NONE) {
        size_t sat = sk * L + lane;
        once = once + st_oa[sat] - st_os[sat];
        twice = twice + st_ta[sat] - st_ts[sat];
    }
    size_t den = f_add(once, twice << 1), disc = once;
    if (!disc) den = 1, disc = 1;
    size_t total = f_mul(vn, den) - f_mul(disc, elen);
    if (!total) return false;
    size_t all = f_mul(vn, den), shift = 0;
    while ((all >> shift) >> half) shift++;
    size_t first = f_mul(K, total >> shift) / (all >> shift);
    size_t eoff = v_edges[v];
    size_t top_i = f_v_top(o, sv_v, sv_top, L, lane, n_sv, v);
    size_t top_c = f_e_count(o, se_v, se_e, se_d, L, lane, n_se, v, eoff + top_i);
    size_t tw = f_places(vn) + (SPAN_PLACES + 1) * (f_places(top_c) + (SPAN_PLACES + 1) * f_places(depth));
    size_t car = 0, mis = 0;
    if (tw < o->tube_len && elen < tb_len[tw]) {
        size_t toff = tb_off[tw] + elen;
        car = tb_car[toff], mis = tb_mis[toff];
    }
    size_t hc = f_add(car, first), ht = f_add(f_add(car, mis), K), hs = 0;
    while ((ht >> hs) >> half) hs++;
    size_t held = f_mul(wave, hc >> hs) / (ht >> hs), dshift = 0;
    while ((total >> dshift) >> half) dshift++;
    *held_out = held, *den_out = den, *disc_out = disc, *total_out = total, *dshift_out = dshift;
    return true;
}

KERNEL field_fiber_step(FieldOps o) {
    size_t lane = thread_index();
    size_t L = o.n_lanes;
    if (lane >= L) return;

    size_t mode = rd_sz(o.mode)[lane];
    size_t clamped_sym = rd_sz(o.clamped_sym)[lane];
    size_t rem = rd_sz(o.rem)[lane];
    size_t root_cur = rd_sz(o.root_cursor)[lane];
    size_t spill_len = rd_sz(o.spill_len)[lane];
    word *spill = mut_w(o.spill);
    const word *root_places = rd_w(o.root_places);

    size_t *act = mut_sz(o.act);
    size_t act_len = rd_sz(o.act_len)[lane];
    size_t *prev = mut_sz(o.prev);
    size_t prev_len = rd_sz(o.prev_len)[lane];
    size_t *chain = mut_sz(o.chain);
    size_t *flow = mut_sz(o.flow);
    size_t *drive = mut_sz(o.drive);
    size_t *ord_f = mut_sz(o.ord_f);
    size_t *ord_p = mut_sz(o.ord_p);
    size_t *sp_p = mut_sz(o.sp_port) + lane * o.sp_stride;
    size_t *sp_f = mut_sz(o.sp_flow) + lane * o.sp_stride;

    size_t *se_v = mut_sz(o.se_v), *se_e = mut_sz(o.se_e), *se_d = mut_sz(o.se_d);
    size_t n_se = rd_sz(o.n_se)[lane];
    size_t *sv_v = mut_sz(o.sv_v), *sv_tot = mut_sz(o.sv_tot), *sv_top = mut_sz(o.sv_top);
    size_t n_sv = rd_sz(o.n_sv)[lane];
    size_t *st_d = mut_sz(o.st_d), *st_oa = mut_sz(o.st_oa), *st_os = mut_sz(o.st_os);
    size_t *st_ta = mut_sz(o.st_ta), *st_ts = mut_sz(o.st_ts);
    size_t n_st = rd_sz(o.n_st)[lane];

    const size_t *v_depth = rd_sz(o.v_depth);
    const size_t *v_edges = rd_sz(o.v_edges);
    const size_t *v_edge_len = rd_sz(o.v_edge_len);
    const size_t *e_port = rd_sz(o.e_port);
    const size_t *e_count = rd_sz(o.e_count);
    const size_t *port_sym = rd_sz(o.port_sym);
    const size_t *port_v = rd_sz(o.port_v);
    const size_t *port_of = rd_sz(o.port_of);
    const size_t *g_pref = rd_sz(o.g_pref);
    const size_t *g_ord_port = rd_sz(o.g_ord_port);
    const size_t *g_ord_cnt = rd_sz(o.g_ord_cnt);
    const size_t *g_blk_max1 = rd_sz(o.g_blk_max1);
    const size_t *g_blk_max2 = rd_sz(o.g_blk_max2);
    const size_t *g_blk_run = rd_sz(o.g_blk_run);
    const size_t *hub_off = rd_sz(o.hub_off);
    const size_t *hub_pref = rd_sz(o.hub_pref);
    const size_t *hub_ord_port = rd_sz(o.hub_ord_port);
    const size_t *hub_ord_cnt = rd_sz(o.hub_ord_cnt);
    const size_t *t_once = rd_sz(o.tally_once);
    const size_t *t_twice = rd_sz(o.tally_twice);
    const size_t *tb_car = rd_sz(o.tube_carried);
    const size_t *tb_mis = rd_sz(o.tube_missed);
    const size_t *tb_off = rd_sz(o.tube_row_off);
    const size_t *tb_len = rd_sz(o.tube_row_len);

    size_t half = SPAN_PLACES >> 1;
    size_t qtr = half >> 1;
    size_t K = (size_t)1 << qtr;
    size_t np = o.n_ports;
    size_t overflow = 0;

    for (size_t step = 0; step < o.steps; step++) {
        size_t out_idx = step * L + lane;
        if (overflow) {
            mut_sz(o.trace_sym)[out_idx] = NONE;
            mut_sz(o.trace_port)[out_idx] = NONE;
            mut_sz(o.trace_said)[out_idx] = NONE;
            mut_sz(o.trace_flow)[out_idx] = 0;
            mut_sz(o.trace_lo)[out_idx] = 0;
            mut_sz(o.trace_arc)[out_idx] = 0;
            mut_sz(o.trace_most)[out_idx] = 0;
            continue;
        }
        if (act_len + 1 > o.act_stride) {
            overflow = 1;
            continue;
        }
        for (size_t i = 0; i < act_len; i++) {
            size_t v = act[i * L + lane], dv = v_depth[v], j = i;
            while (j > 0) {
                size_t u = chain[(j - 1) * L + lane], du = v_depth[u];
                if (du > dv || (du == dv && u < v)) break;
                chain[j * L + lane] = u;
                j--;
            }
            chain[j * L + lane] = v;
        }
        chain[act_len * L + lane] = o.ground;
        size_t chain_len = act_len + 1;

        size_t wave = o.wave;
        size_t y = NONE, out_sym = NONE, out_said = NONE, out_flow = 0, out_lo = 0, out_arc = 0, most_flow = 0;

        if (o.sparse) {
            /* Exact O(active)-VRAM sparse path using O(1) ground prefix sums & O(log E) hub indices. */
            enum { AH_CAP = 1 << (1 + 1 + 1 + 1 + 1) };
            size_t ah_v[AH_CAP], ah_idx[AH_CAP], ah_held[AH_CAP], ah_den[AH_CAP], ah_disc[AH_CAP], ah_tot[AH_CAP], ah_dsh[AH_CAP];
            size_t n_ah = 0;
            size_t n_sp = 0;
            bool clamped_mode = (mode == FIBER_OBSERVE || mode == FIBER_PROBE);
            size_t cy = clamped_mode && clamped_sym < o.port_of_len ? port_of[clamped_sym] : NONE;
            size_t cy_sp_flow = 0, cy_sp_below = 0;
            bool sp_sorted = true;
            if (clamped_mode && np) {
                /* Direct zero-buffer accumulation for OBSERVE/PROBE: store <= chain_len unique top ports
                 * and evaluate hub vertices in O(log E) without scanning their edge rows. */
                for (size_t i = 0; i < chain_len; i++) {
                    size_t v = chain[i * L + lane];
                    if (!rd_sz(o.v_n)[v]) continue;
                    size_t tp = e_port[v_edges[v] + f_v_top(&o, sv_v, sv_top, L, lane, n_sv, v)];
                    size_t blo = 0, bhi = n_sp;
                    while (blo < bhi) {
                        size_t mid = blo + ((bhi - blo) >> 1);
                        if (sp_p[mid] < tp) blo = mid + 1;
                        else bhi = mid;
                    }
                    if (blo < n_sp && sp_p[blo] == tp) continue;
                    if (n_sp >= o.sp_stride) {
                        overflow |= (size_t)1 << (1 + 1);
                        break;
                    }
                    for (size_t k = n_sp; k > blo; k--) sp_p[k] = sp_p[k - 1], sp_f[k] = sp_f[k - 1];
                    sp_p[blo] = tp, sp_f[blo] = 0;
                    n_sp++;
                }
                if (overflow) continue;
                for (size_t i = 0; i < act_len; i++) {
                    size_t v = chain[i * L + lane];
                    size_t held = 0, den = 0, disc = 0, total = 0, dshift = 0;
                    if (!f_vertex_deal(&o, v_depth, v_edges, v_edge_len, t_once, t_twice, tb_car, tb_mis, tb_off, tb_len,
                                       sv_v, sv_tot, sv_top, n_sv, se_v, se_e, se_d, n_se,
                                       st_d, st_oa, st_os, st_ta, st_ts, n_st, L, lane, v, wave, half, K,
                                       &held, &den, &disc, &total, &dshift))
                        continue;
                    size_t hidx = f_hub_find(&o, v);
                    if (hidx != NONE && n_ah < AH_CAP) {
                        ah_v[n_ah] = v, ah_idx[n_ah] = hidx, ah_held[n_ah] = held;
                        ah_den[n_ah] = den, ah_disc[n_ah] = disc, ah_tot[n_ah] = total, ah_dsh[n_ah] = dshift;
                        n_ah++;
                        wave -= f_dealt(held, total, dshift, total);
                        continue;
                    }
                    size_t eoff = v_edges[v], elen = v_edge_len[v], run = 0, done = 0, ti = 0;
                    for (size_t e = eoff, end = eoff + elen; e < end; e++) {
                        size_t c = f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, v, e);
                        if (!c) continue;
                        size_t p = e_port[e];
                        run = f_add(run, f_mul(c, den) - disc);
                        size_t upto = f_dealt(held, total, dshift, run);
                        size_t delta = upto - done;
                        done = upto;
                        if (!delta) continue;
                        if (cy != NONE && cy < np) {
                            if (p < cy) cy_sp_below = f_add(cy_sp_below, delta);
                            else if (p == cy) cy_sp_flow = f_add(cy_sp_flow, delta);
                        }
                        while (ti < n_sp && sp_p[ti] < p) ti++;
                        if (ti < n_sp && sp_p[ti] == p) sp_f[ti] = f_add(sp_f[ti], delta);
                    }
                    wave -= done;
                }
            } else {
                /* Defer indexed hub vertices (edge_len >= 512) to O(log E) weighted-pigeonhole lookup;
                 * collect only small active vertices into sp_port/sp_flow and deduplicate once. */
                for (size_t i = 0; i < act_len && np; i++) {
                    size_t v = chain[i * L + lane];
                    size_t held = 0, den = 0, disc = 0, total = 0, dshift = 0;
                    if (!f_vertex_deal(&o, v_depth, v_edges, v_edge_len, t_once, t_twice, tb_car, tb_mis, tb_off, tb_len,
                                       sv_v, sv_tot, sv_top, n_sv, se_v, se_e, se_d, n_se,
                                       st_d, st_oa, st_os, st_ta, st_ts, n_st, L, lane, v, wave, half, K,
                                       &held, &den, &disc, &total, &dshift))
                        continue;
                    size_t hidx = f_hub_find(&o, v);
                    if (hidx != NONE && n_ah < AH_CAP) {
                        ah_v[n_ah] = v, ah_idx[n_ah] = hidx, ah_held[n_ah] = held;
                        ah_den[n_ah] = den, ah_disc[n_ah] = disc, ah_tot[n_ah] = total, ah_dsh[n_ah] = dshift;
                        n_ah++;
                        wave -= f_dealt(held, total, dshift, total);
                        continue;
                    }
                    size_t eoff = v_edges[v], elen = v_edge_len[v], run = 0, done = 0;
                    for (size_t e = eoff, end = eoff + elen; e < end; e++) {
                        size_t c = f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, v, e);
                        if (!c) continue;
                        size_t p = e_port[e];
                        run = f_add(run, f_mul(c, den) - disc);
                        size_t upto = f_dealt(held, total, dshift, run);
                        size_t delta = upto - done;
                        done = upto;
                        if (!delta) continue;
                        if (n_sp >= o.sp_stride) {
                            overflow |= (size_t)1 << (1 + 1);
                            break;
                        }
                        if (n_sp && sp_p[n_sp - 1] >= p) sp_sorted = false;
                        sp_p[n_sp] = p;
                        sp_f[n_sp] = delta;
                        n_sp++;
                    }
                    if (overflow) break;
                    wave -= done;
                }
                if (overflow) continue;
                if (!sp_sorted && n_sp > 1) {
                    f_sp_sort(sp_p, sp_f, n_sp);
                    size_t w = 0;
                    for (size_t i = 0; i < n_sp; i++) {
                        size_t p = sp_p[i], fl = sp_f[i];
                        if (w && sp_p[w - 1] == p) sp_f[w - 1] = f_add(sp_f[w - 1], fl);
                        else sp_p[w] = p, sp_f[w] = fl, w++;
                    }
                    n_sp = w;
                }
            }

            size_t g_held = 0, g_den = 1, g_disc = 1, g_total = 1, g_dshift = 0, g_done = 0;
            size_t g_off = o.ground < o.n_v ? v_edges[o.ground] : 0;
            size_t g_len = o.ground_len;
            if (np && g_len && f_vertex_deal(&o, v_depth, v_edges, v_edge_len, t_once, t_twice, tb_car, tb_mis, tb_off, tb_len,
                                             sv_v, sv_tot, sv_top, n_sv, se_v, se_e, se_d, n_se,
                                             st_d, st_oa, st_os, st_ta, st_ts, n_st, L, lane, o.ground, wave, half, K,
                                             &g_held, &g_den, &g_disc, &g_total, &g_dshift)) {
                g_done = f_dealt(g_held, g_total, g_dshift, g_total);
                wave -= g_done;
            }
            size_t base = np ? wave / np : 0, rest = np ? wave % np : 0;

            size_t best_p = NONE, best_f = 0;
            for (size_t i = 0; i < chain_len && np; i++) {
                size_t v = chain[i * L + lane];
                if (!rd_sz(o.v_n)[v]) continue;
                size_t tp = e_port[v_edges[v] + f_v_top(&o, sv_v, sv_top, L, lane, n_sv, v)];
                size_t tf = f_add(f_sp_find(sp_p, sp_f, n_sp, tp),
                                  f_add(f_ground_share(g_pref, e_count, g_off, g_len, g_held, g_den, g_disc, g_total, g_dshift, tp),
                                        base + (tp < rest ? 1 : 0)));
                for (size_t h = 0; h < n_ah; h++)
                    tf = f_add(tf, f_hub_port_share(&o, hub_off, hub_pref, se_v, se_e, se_d, L, lane, n_se,
                                                    ah_idx[h], ah_v[h], ah_held[h], ah_den[h], ah_disc[h], ah_tot[h], ah_dsh[h], tp));
                if (best_p == NONE || tf > best_f || (tf == best_f && tp < best_p)) best_p = tp, best_f = tf;
            }
            most_flow = best_p != NONE ? best_f : 0;

            if (clamped_mode) {
                out_sym = clamped_sym;
                out_said = best_p != NONE ? port_sym[best_p] : NONE;
                y = cy;
                if (y != NONE && y < np) {
                    size_t hub_flow = 0, hub_below = 0;
                    for (size_t h = 0; h < n_ah; h++) {
                        hub_flow = f_add(hub_flow, f_hub_port_share(&o, hub_off, hub_pref, se_v, se_e, se_d, L, lane, n_se,
                                                                    ah_idx[h], ah_v[h], ah_held[h], ah_den[h], ah_disc[h], ah_tot[h], ah_dsh[h], y));
                        hub_below = f_add(hub_below, f_hub_below(&o, hub_off, hub_pref, se_v, se_e, se_d, L, lane, n_se,
                                                                 ah_idx[h], ah_v[h], ah_held[h], ah_den[h], ah_disc[h], ah_tot[h], ah_dsh[h], y));
                    }
                    out_flow = f_add(f_add(cy_sp_flow, hub_flow),
                                     f_add(f_ground_share(g_pref, e_count, g_off, g_len, g_held, g_den, g_disc, g_total, g_dshift, y),
                                           base + (y < rest ? 1 : 0)));
                    size_t esc_below = f_add(f_mul(base, y), y < rest ? y : rest);
                    out_lo = f_add(f_add(cy_sp_below, hub_below),
                                   f_add(f_ground_below(g_pref, g_len, g_held, g_den, g_disc, g_total, g_dshift, g_done, y),
                                         esc_below));
                    out_arc = out_flow;
                    if (out_arc) {
                        if (rem >> half >= out_arc) {
                            if (spill_len >= o.spill_stride) {
                                overflow |= (size_t)1 << 1;
                                continue;
                            }
                            spill[(spill_len++) * L + lane] = (word)(rem & (o.wave - 1));
                            rem >>= half;
                        }
                        rem = f_add(f_mul(rem / out_arc, o.wave), f_add(out_lo, rem % out_arc));
                    }
                }
            } else if (np) {
                /* Exact sparse NAVIGATE/PROPOSE selection via weighted pigeonhole across ground + active hubs:
                 *   1. Candidate-merge fast path when esc_max < K and n_sp + total_heavy <= sp_stride;
                 *   2. Grow sp_stride once up to max_sp_cand (16384) when n_sp + total_heavy fits;
                 *   3. Zero-VRAM 2-level block-max skip scan when n_ah == 0 and total_heavy > max_sp_cand;
                 *   4. Exact streaming fallback otherwise. */
                size_t total_d = 0, most_p = 0, most_d = 0;
                bool flow_set = false;
                size_t esc_max = f_add(base, rest ? 1 : 0);
                size_t max_sp_cand = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
                bool ah_has_se[AH_CAP];
                for (size_t h = 0; h < n_ah; h++)
                    ah_has_se[h] = n_se && f_find_sv(sv_v, L, lane, n_sv, ah_v[h]) != NONE;
                bool need_stream = (esc_max >= K);
                if (!need_stream) {
                    size_t R = K - esc_max;
                    size_t n_src = n_ah + 1; /* index 0..n_ah-1 = active hubs, index n_ah = ground */
                    size_t src_cap[AH_CAP + 1], src_nheavy[AH_CAP + 1];
                    bool src_peeled[AH_CAP + 1];
                    size_t sum_cap = 0;
                    for (size_t s = 0; s < n_src; s++) {
                        src_cap[s] = 0, src_nheavy[s] = 0, src_peeled[s] = false;
                        size_t sh = s < n_ah ? ah_held[s] : g_held;
                        if (!sh) {
                            src_peeled[s] = true;
                            continue;
                        }
                        size_t sden = s < n_ah ? ah_den[s] : g_den;
                        size_t sdisc = s < n_ah ? ah_disc[s] : g_disc;
                        size_t stot = s < n_ah ? ah_tot[s] : g_total;
                        size_t sdsh = s < n_ah ? ah_dsh[s] : g_dshift;
                        size_t top_c = s < n_ah ? hub_ord_cnt[hub_off[ah_idx[s]]] : (g_len ? g_ord_cnt[0] : 0);
                        size_t B = stot >> sdsh;
                        size_t cap = sh;
                        if (top_c && B) {
                            size_t dmax = f_mul(top_c, sden) - sdisc;
                            size_t step = (dmax >> sdsh) + 1;
                            if (step < B) {
                                size_t bound = f_mul(sh, step) / B + 1;
                                if (bound < cap) cap = bound;
                            }
                        } else if (!top_c) {
                            cap = 0;
                        }
                        src_cap[s] = cap;
                        if (!cap) src_peeled[s] = true;
                        else sum_cap = f_add(sum_cap, cap);
                    }
                    size_t g_cmin = NONE, g_nheavy = 0;
                    size_t total_heavy = 0;
                    if (sum_cap >= R) {
                        /* Peel smallest-cap sources while their combined cap stays <= (R - 1) / 2. */
                        size_t negl_sum = 0, peel_lim = (R - 1) >> 1;
                        for (;;) {
                            size_t best_s = NONE;
                            for (size_t s = 0; s < n_src; s++)
                                if (!src_peeled[s] && (best_s == NONE || src_cap[s] < src_cap[best_s])) best_s = s;
                            if (best_s == NONE || f_add(negl_sum, src_cap[best_s]) > peel_lim) break;
                            negl_sum = f_add(negl_sum, src_cap[best_s]);
                            src_peeled[best_s] = true;
                        }
                        size_t R_rem = R - negl_sum;
                        size_t S_wt = 0;
                        for (size_t s = 0; s < n_src; s++) {
                            if (src_peeled[s]) continue;
                            size_t wt = src_cap[s] < R_rem ? src_cap[s] : R_rem;
                            S_wt = f_add(S_wt, wt);
                        }
                        if (S_wt) {
                            for (size_t s = 0; s < n_src; s++) {
                                if (src_peeled[s]) continue;
                                size_t wt = src_cap[s] < R_rem ? src_cap[s] : R_rem;
                                size_t thr = f_mul(R_rem - 1, wt) / S_wt + 1;
                                size_t cmin = NONE, nh = 0;
                                if (s < n_ah) {
                                    f_heavy_ground(hub_ord_cnt + hub_off[ah_idx[s]], v_edge_len[ah_v[s]],
                                                   ah_held[s], ah_den[s], ah_disc[s], ah_tot[s], ah_dsh[s],
                                                   thr, &cmin, &nh);
                                } else {
                                    f_heavy_ground(g_ord_cnt, g_len, g_held, g_den, g_disc, g_total, g_dshift,
                                                   thr, &cmin, &nh);
                                    g_cmin = cmin, g_nheavy = nh;
                                }
                                src_nheavy[s] = nh;
                                total_heavy = f_add(total_heavy, nh);
                            }
                        }
                    }
                    if (n_sp + total_heavy <= o.sp_stride) {
                        size_t n_cand = n_sp;
                        for (size_t k = 0; k < g_nheavy; k++) {
                            sp_p[n_cand] = g_ord_port[k];
                            sp_f[n_cand] = 0;
                            n_cand++;
                        }
                        for (size_t h = 0; h < n_ah; h++) {
                            const size_t *hop = hub_ord_port + hub_off[ah_idx[h]];
                            for (size_t k = 0; k < src_nheavy[h]; k++) {
                                sp_p[n_cand] = hop[k];
                                sp_f[n_cand] = 0;
                                n_cand++;
                            }
                        }
                        if (n_cand > 1) {
                            f_sp_sort(sp_p, sp_f, n_cand);
                            size_t w = 0;
                            for (size_t i = 0; i < n_cand; i++) {
                                size_t p = sp_p[i], fl = sp_f[i];
                                if (w && sp_p[w - 1] == p) sp_f[w - 1] = f_add(sp_f[w - 1], fl);
                                else sp_p[w] = p, sp_f[w] = fl, w++;
                            }
                            n_cand = w;
                        }
                        size_t ah_cur[AH_CAP];
                        for (size_t h = 0; h < n_ah; h++) ah_cur[h] = 0;
                        for (size_t i = 0; i < n_cand; i++) {
                            size_t p = sp_p[i];
                            size_t fp = f_add(base + (p < rest ? 1 : 0),
                                              f_add(sp_f[i],
                                                    f_ground_share(g_pref, e_count, g_off, g_len,
                                                                   g_held, g_den, g_disc, g_total, g_dshift, p)));
                            for (size_t h = 0; h < n_ah; h++)
                                fp = f_add(fp, f_hub_port_share_from(&o, hub_off, hub_pref, se_v, se_e, se_d, L, lane, n_se,
                                                                     ah_has_se[h], ah_idx[h], ah_v[h], ah_held[h], ah_den[h],
                                                                     ah_disc[h], ah_tot[h], ah_dsh[h], p, &ah_cur[h]));
                            sp_f[i] = fp;
                            size_t h = fp >> qtr;
                            size_t d = o.plain ? h : f_mul(h, h);
                            total_d = f_add(total_d, d);
                            if (d > most_d) most_p = p, most_d = d;
                        }
                        if (!total_d) {
                            y = 0, out_lo = 0, out_arc = 0;
                            if (n_cand && !sp_p[0]) out_flow = sp_f[0];
                            else {
                                out_flow = f_add(f_ground_share(g_pref, e_count, g_off, g_len, g_held, g_den,
                                                                g_disc, g_total, g_dshift, 0),
                                                 base + (rest ? 1 : 0));
                                for (size_t h = 0; h < n_ah; h++)
                                    out_flow = f_add(out_flow, f_hub_port_share(&o, hub_off, hub_pref, se_v, se_e, se_d, L, lane, n_se,
                                                                                ah_idx[h], ah_v[h], ah_held[h], ah_den[h], ah_disc[h], ah_tot[h], ah_dsh[h], 0));
                            }
                            flow_set = true;
                        } else {
                            size_t shift = 0, run = 0, lo = 0, hi = 0;
                            while (total_d >> shift > o.wave) shift++;
                            bool greedy = !(rem >> half) && !spill_len && !root_cur;
                            size_t r = rem & (o.wave - 1);
                            for (size_t i = 0; i < n_cand; i++) {
                                size_t p = sp_p[i], fp = sp_f[i];
                                size_t h = fp >> qtr;
                                size_t d = o.plain ? h : f_mul(h, h);
                                if (greedy) {
                                    if (p == most_p) {
                                        y = p;
                                        out_lo = f_on_circle(o.wave, run, total_d, shift);
                                        out_arc = f_on_circle(o.wave, run + d, total_d, shift) - out_lo;
                                        out_flow = fp;
                                        flow_set = true;
                                        break;
                                    }
                                    run += d;
                                } else if (d) {
                                    run += d;
                                    hi = f_on_circle(o.wave, run, total_d, shift);
                                    if (r < hi) {
                                        y = p;
                                        out_lo = lo, out_arc = hi - lo;
                                        out_flow = fp;
                                        flow_set = true;
                                        break;
                                    }
                                    lo = hi;
                                }
                            }
                            if (!greedy) {
                                rem = f_add(f_mul(out_arc, rem >> half), r - out_lo);
                                while (!(rem >> half) && (spill_len || root_cur)) {
                                    word w = spill_len ? spill[(--spill_len) * L + lane] : root_places[--root_cur];
                                    rem = (rem << half) | (size_t)w;
                                }
                            }
                        }
                    } else if (n_sp + total_heavy <= max_sp_cand) {
                        overflow |= (size_t)1 << (1 + 1);
                        continue;
                    } else if (!n_ah) {
                        /* 2-level block-max skip scan over [0 .. g_len) plus trailing sp_port >= g_len. */
                        size_t c_min = g_cmin;
                        size_t b1_sh = 1 + 1 + 1 + 1 + 1 + 1;
                        size_t b2_sh = b1_sh + b1_sh;
                        size_t si = 0;
                        for (size_t b2 = 0; b2 < o.g_blk2_len; b2++) {
                            size_t p2_hi = (b2 + 1) << b2_sh;
                            if (p2_hi > g_len) p2_hi = g_len;
                            bool has_sp2 = si < n_sp && sp_p[si] < p2_hi;
                            if (!(g_held && g_blk_max2[b2] >= c_min) && !has_sp2) continue;
                            size_t b1_lo = b2 << b1_sh;
                            size_t b1_hi = (b2 + 1) << b1_sh;
                            if (b1_hi > o.g_blk1_len) b1_hi = o.g_blk1_len;
                            for (size_t b1 = b1_lo; b1 < b1_hi; b1++) {
                                size_t p1_lo = b1 << b1_sh;
                                size_t p1_hi = (b1 + 1) << b1_sh;
                                if (p1_hi > g_len) p1_hi = g_len;
                                bool has_sp1 = si < n_sp && sp_p[si] < p1_hi;
                                if (!(g_held && g_blk_max1[b1] >= c_min) && !has_sp1) continue;
                                size_t gr = 0, gd = 0;
                                if (g_held) {
                                    gr = f_mul(g_blk_run[b1], g_den) - f_mul(p1_lo, g_disc);
                                    gd = f_dealt(g_held, g_total, g_dshift, gr);
                                }
                                for (size_t p = p1_lo; p < p1_hi; p++) {
                                    size_t fp = base + (p < rest ? 1 : 0);
                                    if (g_held) {
                                        size_t c = e_count[g_off + p];
                                        if (c) {
                                            gr = f_add(gr, f_mul(c, g_den) - g_disc);
                                            size_t upto = f_dealt(g_held, g_total, g_dshift, gr);
                                            fp = f_add(fp, upto - gd);
                                            gd = upto;
                                        }
                                    }
                                    if (si < n_sp && sp_p[si] == p) {
                                        fp = f_add(fp, sp_f[si]);
                                        si++;
                                    }
                                    size_t h = fp >> qtr;
                                    size_t d = o.plain ? h : f_mul(h, h);
                                    total_d = f_add(total_d, d);
                                    if (d > most_d) most_p = p, most_d = d;
                                }
                            }
                        }
                        for (; si < n_sp; si++) {
                            size_t p = sp_p[si];
                            size_t fp = f_add(base + (p < rest ? 1 : 0), sp_f[si]);
                            size_t h = fp >> qtr;
                            size_t d = o.plain ? h : f_mul(h, h);
                            total_d = f_add(total_d, d);
                            if (d > most_d) most_p = p, most_d = d;
                        }
                        if (!total_d) {
                            y = 0, out_lo = 0, out_arc = 0;
                        } else {
                            size_t shift = 0, run = 0, lo = 0, hi = 0;
                            while (total_d >> shift > o.wave) shift++;
                            bool greedy = !(rem >> half) && !spill_len && !root_cur;
                            size_t r = rem & (o.wave - 1);
                            bool picked = false;
                            si = 0;
                            for (size_t b2 = 0; b2 < o.g_blk2_len && !picked; b2++) {
                                size_t p2_hi = (b2 + 1) << b2_sh;
                                if (p2_hi > g_len) p2_hi = g_len;
                                bool has_sp2 = si < n_sp && sp_p[si] < p2_hi;
                                if (!(g_held && g_blk_max2[b2] >= c_min) && !has_sp2) continue;
                                size_t b1_lo = b2 << b1_sh;
                                size_t b1_hi = (b2 + 1) << b1_sh;
                                if (b1_hi > o.g_blk1_len) b1_hi = o.g_blk1_len;
                                for (size_t b1 = b1_lo; b1 < b1_hi && !picked; b1++) {
                                    size_t p1_lo = b1 << b1_sh;
                                    size_t p1_hi = (b1 + 1) << b1_sh;
                                    if (p1_hi > g_len) p1_hi = g_len;
                                    bool has_sp1 = si < n_sp && sp_p[si] < p1_hi;
                                    if (!(g_held && g_blk_max1[b1] >= c_min) && !has_sp1) continue;
                                    size_t gr = 0, gd = 0;
                                    if (g_held) {
                                        gr = f_mul(g_blk_run[b1], g_den) - f_mul(p1_lo, g_disc);
                                        gd = f_dealt(g_held, g_total, g_dshift, gr);
                                    }
                                    for (size_t p = p1_lo; p < p1_hi; p++) {
                                        size_t fp = base + (p < rest ? 1 : 0);
                                        if (g_held) {
                                            size_t c = e_count[g_off + p];
                                            if (c) {
                                                gr = f_add(gr, f_mul(c, g_den) - g_disc);
                                                size_t upto = f_dealt(g_held, g_total, g_dshift, gr);
                                                fp = f_add(fp, upto - gd);
                                                gd = upto;
                                            }
                                        }
                                        if (si < n_sp && sp_p[si] == p) {
                                            fp = f_add(fp, sp_f[si]);
                                            si++;
                                        }
                                        size_t h = fp >> qtr;
                                        size_t d = o.plain ? h : f_mul(h, h);
                                        if (greedy) {
                                            if (p == most_p) {
                                                y = p;
                                                out_lo = f_on_circle(o.wave, run, total_d, shift);
                                                out_arc = f_on_circle(o.wave, run + d, total_d, shift) - out_lo;
                                                out_flow = fp;
                                                flow_set = picked = true;
                                                break;
                                            }
                                            run += d;
                                        } else if (d) {
                                            run += d;
                                            hi = f_on_circle(o.wave, run, total_d, shift);
                                            if (r < hi) {
                                                y = p;
                                                out_lo = lo, out_arc = hi - lo;
                                                out_flow = fp;
                                                flow_set = picked = true;
                                                break;
                                            }
                                            lo = hi;
                                        }
                                    }
                                }
                            }
                            for (; si < n_sp && !picked; si++) {
                                size_t p = sp_p[si];
                                size_t fp = f_add(base + (p < rest ? 1 : 0), sp_f[si]);
                                size_t h = fp >> qtr;
                                size_t d = o.plain ? h : f_mul(h, h);
                                if (greedy) {
                                    if (p == most_p) {
                                        y = p;
                                        out_lo = f_on_circle(o.wave, run, total_d, shift);
                                        out_arc = f_on_circle(o.wave, run + d, total_d, shift) - out_lo;
                                        out_flow = fp;
                                        flow_set = picked = true;
                                        break;
                                    }
                                    run += d;
                                } else if (d) {
                                    run += d;
                                    hi = f_on_circle(o.wave, run, total_d, shift);
                                    if (r < hi) {
                                        y = p;
                                        out_lo = lo, out_arc = hi - lo;
                                        out_flow = fp;
                                        flow_set = picked = true;
                                        break;
                                    }
                                    lo = hi;
                                }
                            }
                            if (!greedy) {
                                rem = f_add(f_mul(out_arc, rem >> half), r - out_lo);
                                while (!(rem >> half) && (spill_len || root_cur)) {
                                    word w = spill_len ? spill[(--spill_len) * L + lane] : root_places[--root_cur];
                                    rem = (rem << half) | (size_t)w;
                                }
                            }
                        }
                    } else {
                        need_stream = true;
                    }
                }
                if (need_stream) {
                    /* Exact O(np) linear-cursor streaming fallback (zero binary searches per port). */
                    size_t ah_cur[AH_CAP], ah_run[AH_CAP], ah_done[AH_CAP], ah_eoff[AH_CAP], ah_elen[AH_CAP];
                    for (size_t h = 0; h < n_ah; h++) {
                        ah_cur[h] = 0, ah_run[h] = 0, ah_done[h] = 0;
                        ah_eoff[h] = v_edges[ah_v[h]], ah_elen[h] = v_edge_len[ah_v[h]];
                    }
                    size_t gr = 0, gd = 0, si = 0;
                    for (size_t p = 0; p < np; p++) {
                        size_t fp = base + (p < rest ? 1 : 0);
                        if (g_held && p < g_len) {
                            size_t c = e_count[g_off + p];
                            if (c) {
                                gr = f_add(gr, f_mul(c, g_den) - g_disc);
                                size_t upto = f_dealt(g_held, g_total, g_dshift, gr);
                                fp = f_add(fp, upto - gd);
                                gd = upto;
                            }
                        }
                        if (si < n_sp && sp_p[si] == p) {
                            fp = f_add(fp, sp_f[si]);
                            si++;
                        }
                        for (size_t h = 0; h < n_ah; h++) {
                            if (ah_cur[h] < ah_elen[h] && e_port[ah_eoff[h] + ah_cur[h]] == p) {
                                size_t e = ah_eoff[h] + ah_cur[h];
                                size_t c = ah_has_se[h] ? f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, ah_v[h], e) : e_count[e];
                                if (c) {
                                    ah_run[h] = f_add(ah_run[h], f_mul(c, ah_den[h]) - ah_disc[h]);
                                    size_t upto = f_dealt(ah_held[h], ah_tot[h], ah_dsh[h], ah_run[h]);
                                    fp = f_add(fp, upto - ah_done[h]);
                                    ah_done[h] = upto;
                                }
                                ah_cur[h]++;
                            }
                        }
                        size_t h = fp >> qtr;
                        size_t d = o.plain ? h : f_mul(h, h);
                        total_d = f_add(total_d, d);
                        if (!p || d > most_d) most_p = p, most_d = d;
                    }
                    if (!total_d) {
                        y = 0, out_lo = 0, out_arc = 0;
                    } else {
                        size_t shift = 0, run = 0, lo = 0, hi = 0;
                        while (total_d >> shift > o.wave) shift++;
                        bool greedy = !(rem >> half) && !spill_len && !root_cur;
                        size_t r = rem & (o.wave - 1);
                        for (size_t h = 0; h < n_ah; h++) ah_cur[h] = 0, ah_run[h] = 0, ah_done[h] = 0;
                        gr = 0, gd = 0, si = 0;
                        for (size_t p = 0; p < np; p++) {
                            size_t fp = base + (p < rest ? 1 : 0);
                            if (g_held && p < g_len) {
                                size_t c = e_count[g_off + p];
                                if (c) {
                                    gr = f_add(gr, f_mul(c, g_den) - g_disc);
                                    size_t upto = f_dealt(g_held, g_total, g_dshift, gr);
                                    fp = f_add(fp, upto - gd);
                                    gd = upto;
                                }
                            }
                            if (si < n_sp && sp_p[si] == p) {
                                fp = f_add(fp, sp_f[si]);
                                si++;
                            }
                            for (size_t h = 0; h < n_ah; h++) {
                                if (ah_cur[h] < ah_elen[h] && e_port[ah_eoff[h] + ah_cur[h]] == p) {
                                    size_t e = ah_eoff[h] + ah_cur[h];
                                    size_t c = ah_has_se[h] ? f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, ah_v[h], e) : e_count[e];
                                    if (c) {
                                        ah_run[h] = f_add(ah_run[h], f_mul(c, ah_den[h]) - ah_disc[h]);
                                        size_t upto = f_dealt(ah_held[h], ah_tot[h], ah_dsh[h], ah_run[h]);
                                        fp = f_add(fp, upto - ah_done[h]);
                                        ah_done[h] = upto;
                                    }
                                    ah_cur[h]++;
                                }
                            }
                            size_t h = fp >> qtr;
                            size_t d = o.plain ? h : f_mul(h, h);
                            if (greedy) {
                                if (p == most_p) {
                                    y = p;
                                    out_lo = f_on_circle(o.wave, run, total_d, shift);
                                    out_arc = f_on_circle(o.wave, run + d, total_d, shift) - out_lo;
                                    out_flow = fp;
                                    flow_set = true;
                                    break;
                                }
                                run += d;
                            } else {
                                run += d;
                                hi = f_on_circle(o.wave, run, total_d, shift);
                                if (r < hi || p + 1 == np) {
                                    y = p;
                                    out_lo = lo, out_arc = hi - lo;
                                    out_flow = fp;
                                    flow_set = true;
                                    break;
                                }
                                lo = hi;
                            }
                        }
                        if (!greedy) {
                            rem = f_add(f_mul(out_arc, rem >> half), r - out_lo);
                            while (!(rem >> half) && (spill_len || root_cur)) {
                                word w = spill_len ? spill[(--spill_len) * L + lane] : root_places[--root_cur];
                                rem = (rem << half) | (size_t)w;
                            }
                        }
                    }
                }
                out_sym = port_sym[y];
                out_said = out_sym;
                if (!flow_set) {
                    out_flow = f_add(f_sp_find(sp_p, sp_f, n_sp, y),
                                     f_add(f_ground_share(g_pref, e_count, g_off, g_len, g_held, g_den, g_disc, g_total, g_dshift, y),
                                           base + (y < rest ? 1 : 0)));
                    for (size_t h = 0; h < n_ah; h++)
                        out_flow = f_add(out_flow, f_hub_port_share(&o, hub_off, hub_pref, se_v, se_e, se_d, L, lane, n_se,
                                                                    ah_idx[h], ah_v[h], ah_held[h], ah_den[h], ah_disc[h], ah_tot[h], ah_dsh[h], y));
                }
                for (size_t i = 0; i < chain_len; i++) {
                    size_t v = chain[i * L + lane];
                    if (v == o.ground) continue;
                    size_t e = f_edge_find(&o, v, y);
                    if (e == NONE || f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, v, e) <= 1) continue;
                    size_t sp_ovf = f_spend_add(&o, L, lane, se_v, se_e, se_d, &n_se, o.se_stride,
                                                sv_v, sv_tot, sv_top, &n_sv, o.sv_stride,
                                                st_d, st_oa, st_os, st_ta, st_ts, &n_st, o.st_stride, v, e);
                    if (sp_ovf) {
                        overflow |= sp_ovf;
                        break;
                    }
                }
                if (overflow) continue;
            }
        } else {
            /* Dense path (Level-0 byte Simplex, including exact resolved = true durations() + resolve()). */
            size_t ext_len = o.ext_drive_len ? rd_sz(o.ext_drive_len)[lane] : 0;
            bool use_ext = (mode != FIBER_OBSERVE && mode != FIBER_PROBE && np && ext_len == np && o.ext_drive);
            size_t best_p = NONE, best_f = 0;
            if (!use_ext) {
                for (size_t p = 0; p < np; p++) flow[p * L + lane] = 0;
                for (size_t i = 0; i < chain_len && np; i++) {
                    size_t v = chain[i * L + lane];
                    size_t held = 0, den = 0, disc = 0, total = 0, dshift = 0;
                    if (!f_vertex_deal(&o, v_depth, v_edges, v_edge_len, t_once, t_twice, tb_car, tb_mis, tb_off, tb_len,
                                       sv_v, sv_tot, sv_top, n_sv, se_v, se_e, se_d, n_se,
                                       st_d, st_oa, st_os, st_ta, st_ts, n_st, L, lane, v, wave, half, K,
                                       &held, &den, &disc, &total, &dshift))
                        continue;
                    size_t eoff = v_edges[v], elen = v_edge_len[v], run = 0, done = 0;
                    for (size_t e = eoff, end = eoff + elen; e < end; e++) {
                        size_t c = f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, v, e);
                        if (!c) continue;
                        size_t p = e_port[e];
                        run = f_add(run, f_mul(c, den) - disc);
                        size_t upto = f_dealt(held, total, dshift, run);
                        flow[p * L + lane] = f_add(flow[p * L + lane], upto - done);
                        done = upto;
                    }
                    wave -= done;
                }
                if (np) {
                    size_t base = wave / np, rest = wave % np;
                    for (size_t p = 0; p < np; p++) flow[p * L + lane] = f_add(flow[p * L + lane], base + (p < rest ? 1 : 0));
                }

                for (size_t i = 0; i < chain_len && np; i++) {
                    size_t v = chain[i * L + lane];
                    if (!rd_sz(o.v_n)[v]) continue;
                    size_t tp = e_port[v_edges[v] + f_v_top(&o, sv_v, sv_top, L, lane, n_sv, v)];
                    size_t tf = flow[tp * L + lane];
                    if (best_p == NONE || tf > best_f || (tf == best_f && tp < best_p)) best_p = tp, best_f = tf;
                }
                most_flow = best_p != NONE ? best_f : 0;
            }

            if (mode == FIBER_OBSERVE || mode == FIBER_PROBE) {
                out_sym = clamped_sym;
                out_said = best_p != NONE ? port_sym[best_p] : NONE;
                y = clamped_sym < o.port_of_len ? port_of[clamped_sym] : NONE;
                if (y != NONE && y < np) {
                    out_flow = flow[y * L + lane];
                    size_t below = 0;
                    for (size_t p = 0; p < y; p++) below = f_add(below, flow[p * L + lane]);
                    out_lo = below;
                    out_arc = out_flow;
                    if (out_arc) {
                        if (rem >> half >= out_arc) {
                            if (spill_len >= o.spill_stride) {
                                overflow |= (size_t)1 << 1;
                                continue;
                            }
                            spill[(spill_len++) * L + lane] = (word)(rem & (o.wave - 1));
                            rem >>= half;
                        }
                        rem = f_add(f_mul(rem / out_arc, o.wave), f_add(out_lo, rem % out_arc));
                    }
                }
            } else if (np) {
                size_t total_d = 0, most_p = 0, most_d = 0;
                if (use_ext) {
                    const size_t *ed = rd_sz(o.ext_drive);
                    for (size_t p = 0; p < np; p++) {
                        size_t d = ed[p * L + lane];
                        drive[p * L + lane] = d;
                        total_d = f_add(total_d, d);
                        if (!p || d > most_d) most_p = p, most_d = d;
                    }
                    most_flow = most_d;
                } else if (o.resolved) {
                    f_durations_resolve(&o, port_sym, L, lane, flow, drive, ord_f, ord_p);
                    for (size_t p = 0; p < np; p++) {
                        size_t d = drive[p * L + lane];
                        total_d = f_add(total_d, d);
                        if (!p || d > most_d) most_p = p, most_d = d;
                    }
                } else {
                    for (size_t p = 0; p < np; p++) {
                        size_t h = flow[p * L + lane] >> qtr;
                        size_t d = o.plain ? h : f_mul(h, h);
                        drive[p * L + lane] = d;
                        total_d = f_add(total_d, d);
                        if (!p || d > most_d) most_p = p, most_d = d;
                    }
                }
                if (!total_d) {
                    y = 0, out_lo = 0, out_arc = 0;
                } else if (!(rem >> half) && !spill_len && !root_cur) {
                    y = most_p;
                    size_t shift = 0, run = 0;
                    while (total_d >> shift > o.wave) shift++;
                    for (size_t p = 0; p < y; p++) run += drive[p * L + lane];
                    out_lo = f_on_circle(o.wave, run, total_d, shift);
                    out_arc = f_on_circle(o.wave, run + drive[y * L + lane], total_d, shift) - out_lo;
                } else {
                    size_t shift = 0, run = 0, lo = 0, hi = 0;
                    while (total_d >> shift > o.wave) shift++;
                    size_t r = rem & (o.wave - 1);
                    for (y = 0; y < np; y++) {
                        run += drive[y * L + lane];
                        hi = f_on_circle(o.wave, run, total_d, shift);
                        if (r < hi) break;
                        lo = hi;
                    }
                    if (y >= np) y = np - 1;
                    out_lo = lo, out_arc = hi - lo;
                    rem = f_add(f_mul(out_arc, rem >> half), r - lo);
                    while (!(rem >> half) && (spill_len || root_cur)) {
                        word w = spill_len ? spill[(--spill_len) * L + lane] : root_places[--root_cur];
                        rem = (rem << half) | (size_t)w;
                    }
                }
                out_sym = port_sym[y];
                out_said = out_sym;
                out_flow = use_ext ? drive[y * L + lane] : flow[y * L + lane];
                for (size_t i = 0; i < chain_len; i++) {
                    size_t v = chain[i * L + lane];
                    if (v == o.ground) continue;
                    size_t e = f_edge_find(&o, v, y);
                    if (e == NONE || f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, v, e) <= 1) continue;
                    size_t sp_ovf = f_spend_add(&o, L, lane, se_v, se_e, se_d, &n_se, o.se_stride,
                                                sv_v, sv_tot, sv_top, &n_sv, o.sv_stride,
                                                st_d, st_oa, st_os, st_ta, st_ts, &n_st, o.st_stride, v, e);
                    if (sp_ovf) {
                        overflow |= sp_ovf;
                        break;
                    }
                }
                if (overflow) continue;
            }
        }

        prev_len = act_len;
        for (size_t i = 0; i < act_len; i++) prev[i * L + lane] = act[i * L + lane];
        act_len = 0;
        if (y != NONE && y < np) {
            if (act_len >= o.act_stride) {
                overflow = 1;
                continue;
            }
            size_t pv = port_v[y];
            act[(act_len++) * L + lane] = pv;
            for (size_t i = 0; i < prev_len; i++) {
                size_t ch = f_face_find(&o, prev[i * L + lane], y);
                if (ch == NONE || (o.deep_most && v_depth[ch] > o.deep_most)) continue;
                bool dup = false;
                for (size_t k = 0; k < act_len; k++)
                    if (act[k * L + lane] == ch) {
                        dup = true;
                        break;
                    }
                if (dup) continue;
                if (act_len >= o.act_stride) {
                    overflow = 1;
                    break;
                }
                act[(act_len++) * L + lane] = ch;
            }
            if (overflow) continue;
        }

        mut_sz(o.trace_sym)[out_idx] = out_sym;
        mut_sz(o.trace_port)[out_idx] = y;
        mut_sz(o.trace_said)[out_idx] = out_said;
        mut_sz(o.trace_flow)[out_idx] = out_flow;
        mut_sz(o.trace_lo)[out_idx] = out_lo;
        mut_sz(o.trace_arc)[out_idx] = out_arc;
        mut_sz(o.trace_most)[out_idx] = most_flow;
    }

    mut_sz(o.rem)[lane] = rem;
    mut_sz(o.root_cursor)[lane] = root_cur;
    mut_sz(o.spill_len)[lane] = spill_len;
    mut_sz(o.act_len)[lane] = act_len;
    mut_sz(o.prev_len)[lane] = prev_len;
    mut_sz(o.n_se)[lane] = n_se;
    mut_sz(o.n_sv)[lane] = n_sv;
    mut_sz(o.n_st)[lane] = n_st;
    mut_sz(o.overflow)[lane] = overflow;
}

#ifndef __NVPTX__
CARD_RUN(field_fiber_step, FieldOps)
const CardLane field_lanes[] = {
    {"field_fiber_step", field_fiber_step_lane},
    {NULL, NULL},
};
#endif
