/* field.card.c: unified 4-mode multi-fiber wave kernel over an immutable Simplex snapshot, plain C23 for cores and card.
 *
 * One lane per active fiber. All per-lane 2D arrays use lane-coalesced Structure-of-Arrays (SoA) layout
 * `base[row * n_lanes + lane]` so adjacent GPU warp lanes hit contiguous 256-byte memory segments and host
 * transfers copy only the active `[0 .. max_len)` prefix without zero padding.
 * Reads strictly const snapshot tables (vx, ex, fx, tally, tube, shared immutable remainder stack root) and writes
 * exclusively to lane-private slices. Zero shared-edge debiting, zero hashing, zero floats.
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

static bool f_spend_add(const FieldOps *o, size_t L, size_t lane,
                        size_t *se_v, size_t *se_e, size_t *se_d, size_t *n_se, size_t se_cap,
                        size_t *sv_v, size_t *sv_tot, size_t *sv_top, size_t *n_sv, size_t sv_cap,
                        size_t *st_d, size_t *st_oa, size_t *st_os, size_t *st_ta, size_t *st_ts,
                        size_t *n_st, size_t st_cap, size_t v, size_t e) {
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
    if (cur <= 1) return true;
    size_t depth = rd_sz(o->v_depth)[v];
    if (!f_tally_update(st_d, st_oa, st_os, st_ta, st_ts, L, lane, n_st, st_cap, depth, cur, cur - 1)) return false;
    if (has_e) {
        se_d[pe * L + lane]++;
    } else {
        if (*n_se >= se_cap) return false;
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
        if (*n_sv >= sv_cap) return false;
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
    if (e - off != sv_top[vat]) return true;
    size_t len = rd_sz(o->v_edge_len)[v], top = 0, top_c = f_e_count(o, se_v, se_e, se_d, L, lane, *n_se, v, off);
    for (size_t i = 1; i < len; i++) {
        size_t ic = f_e_count(o, se_v, se_e, se_d, L, lane, *n_se, v, off + i);
        if (ic > top_c) top = i, top_c = ic;
    }
    sv_top[vat] = top;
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
    const size_t *port_sym = rd_sz(o.port_sym);
    const size_t *port_v = rd_sz(o.port_v);
    const size_t *port_of = rd_sz(o.port_of);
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

        for (size_t p = 0; p < np; p++) flow[p * L + lane] = 0;
        size_t wave = o.wave;
        for (size_t i = 0; i < chain_len && np; i++) {
            size_t v = chain[i * L + lane];
            size_t vn = f_v_count(&o, sv_v, sv_tot, L, lane, n_sv, v);
            size_t elen = v_edge_len[v];
            if (!vn || !elen || !wave) continue;
            size_t depth = v_depth[v];
            size_t once = depth < o.tally_len ? t_once[depth] : 0;
            size_t twice = depth < o.tally_len ? t_twice[depth] : 0;
            size_t sk = f_find_st(st_d, L, lane, n_st, depth);
            if (sk != NONE) {
                size_t sat = sk * L + lane;
                once = once + st_oa[sat] - st_os[sat];
                twice = twice + st_ta[sat] - st_ts[sat];
            }
            size_t den = f_add(once, twice << 1), disc = once;
            if (!disc) den = 1, disc = 1;
            size_t total = f_mul(vn, den) - f_mul(disc, elen);
            if (!total) continue;
            size_t all = f_mul(vn, den), shift = 0;
            while ((all >> shift) >> half) shift++;
            size_t first = f_mul(K, total >> shift) / (all >> shift);
            size_t eoff = v_edges[v];
            size_t top_i = f_v_top(&o, sv_v, sv_top, L, lane, n_sv, v);
            size_t top_c = f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, v, eoff + top_i);
            size_t tw = f_places(vn) + (SPAN_PLACES + 1) * (f_places(top_c) + (SPAN_PLACES + 1) * f_places(depth));
            size_t car = 0, mis = 0;
            if (tw < o.tube_len && elen < tb_len[tw]) {
                size_t toff = tb_off[tw] + elen;
                car = tb_car[toff], mis = tb_mis[toff];
            }
            size_t hc = f_add(car, first), ht = f_add(f_add(car, mis), K), hs = 0;
            while ((ht >> hs) >> half) hs++;
            size_t held = f_mul(wave, hc >> hs) / (ht >> hs), dshift = 0;
            while ((total >> dshift) >> half) dshift++;
            size_t run = 0, done = 0;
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

        size_t best_p = NONE, best_f = 0;
        for (size_t i = 0; i < chain_len && np; i++) {
            size_t v = chain[i * L + lane];
            if (!rd_sz(o.v_n)[v]) continue;
            size_t tp = e_port[v_edges[v] + f_v_top(&o, sv_v, sv_top, L, lane, n_sv, v)];
            size_t tf = flow[tp * L + lane];
            if (best_p == NONE || tf > best_f || (tf == best_f && tp < best_p)) best_p = tp, best_f = tf;
        }
        size_t most_flow = best_p != NONE ? best_f : 0;

        size_t y = NONE, out_sym = NONE, out_said = NONE, out_flow = 0, out_lo = 0, out_arc = 0;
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
                            overflow = 1;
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
            for (size_t p = 0; p < np; p++) {
                size_t h = flow[p * L + lane] >> qtr;
                size_t d = o.plain ? h : f_mul(h, h);
                drive[p * L + lane] = d;
                total_d = f_add(total_d, d);
                if (!p || d > most_d) most_p = p, most_d = d;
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
            out_flow = flow[y * L + lane];
            for (size_t i = 0; i < chain_len; i++) {
                size_t v = chain[i * L + lane];
                if (v == o.ground) continue;
                size_t e = f_edge_find(&o, v, y);
                if (e == NONE || f_e_count(&o, se_v, se_e, se_d, L, lane, n_se, v, e) <= 1) continue;
                if (!f_spend_add(&o, L, lane, se_v, se_e, se_d, &n_se, o.se_stride,
                                 sv_v, sv_tot, sv_top, &n_sv, o.sv_stride,
                                 st_d, st_oa, st_os, st_ta, st_ts, &n_st, o.st_stride, v, e)) {
                    overflow = 1;
                    break;
                }
            }
            if (overflow) continue;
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
