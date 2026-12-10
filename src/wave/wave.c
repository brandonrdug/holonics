/* wave.c: the unified multi-scale wave-digital simplicial medium (wave.h, docs/WAVE_MEDIUM.md). */
#include "wave/wave.h"

#include <stdlib.h>
#include <string.h>

/* Physical slot/port counts expressed as symbolic enums (zero magic numbers). */
enum { SLOT_PITCH = 0, SLOT_VOICING, SLOT_RMS, SLOT_COUNT };
enum { WELL_PAPER = 0, WELL_INK, WELL_COUNT };
enum { TLM_W = 0, TLM_E, TLM_N, TLM_S, TLM_PORTS };
enum { STEP_0 = 0, STEP_1, STEP_2, STITCH_PASSES };

static size_t w_sum(size_t a, size_t b, const char *what) {
    size_t z;
    HELD_ADD(&z, a, b, what);
    return z;
}

static size_t w_unit_default(void) {
    /* Q12 = 1 << (CHAR_BIT + CHAR_BIT / 2) = 4096: exact binary wave resolution. */
    return (size_t)1 << (CHAR_BIT + (CHAR_BIT >> 1));
}

static size_t w_div_round(unsigned __int128 num, size_t den) {
    if (!den) return 0;
    return (size_t)(num / den);
}

/* ==========================================================================================================================
 * 1. Shared Interior Resonant Cavity (WaveCavity) — CPU & RTX 4080 SUPER (wave.card.c)
 * ========================================================================================================================== */

void wave_cavity_init(WaveCavity *c, size_t dim, size_t unit, Card *card) {
    memset(c, 0, sizeof *c);
    c->dim = dim;
    c->unit = unit ? unit : w_unit_default();
    c->prev2 = NONE, c->prev1 = NONE;
    c->card = card;
    c->card_full_dirty = true;
    c->dirty_mode = NONE;
    if (dim) {
        c->q_f_buf = nought(dim, sizeof *c->q_f_buf);
        c->q_b_buf = nought(dim, sizeof *c->q_b_buf);
        c->q_w_buf = nought(dim, sizeof *c->q_w_buf);
    }
    if (card) card_load(card, "wave", wave_lanes);
}

static void cavity_card_free(WaveCavity *c) {
    if (!c->card) return;
    if (c->d_m_fore) card_free(c->card, c->d_m_fore);
    if (c->d_m_back) card_free(c->card, c->d_m_back);
    if (c->d_m_count) card_free(c->card, c->d_m_count);
    if (c->d_q_fore) card_free(c->card, c->d_q_fore);
    if (c->d_q_back) card_free(c->card, c->d_q_back);
    if (c->d_weights) card_free(c->card, c->d_weights);
    if (c->d_heat) card_free(c->card, c->d_heat);
    c->d_m_fore = c->d_m_back = c->d_m_count = 0;
    c->d_q_fore = c->d_q_back = c->d_weights = c->d_heat = 0;
    c->d_mode_cap = c->d_dim_cap = 0;
}

void wave_cavity_free(WaveCavity *c) {
    cavity_card_free(c);
    free(c->m_fore), free(c->m_back), free(c->m_count), free(c->mode_trans_head), free(c->heat_buf);
    free(c->q_f_buf), free(c->q_b_buf), free(c->q_w_buf);
    for (size_t i = 0; i < c->n_trans; i++) free(c->trans[i].owed);
    free(c->trans), free(c->edges);
    memset(c, 0, sizeof *c);
}

static void cavity_sync_card(WaveCavity *c) {
    if (!c->card || !c->n_modes) return;
    if (c->n_modes > c->d_mode_cap || c->dim > c->d_dim_cap) {
        cavity_card_free(c);
        c->d_mode_cap = room_past(c->n_modes);
        c->d_dim_cap = c->dim;
        size_t cells = c->d_mode_cap * c->d_dim_cap;
        c->d_m_fore = card_alloc(c->card, cells * sizeof(size_t));
        c->d_m_back = card_alloc(c->card, cells * sizeof(size_t));
        c->d_m_count = card_alloc(c->card, c->d_mode_cap * sizeof(size_t));
        c->d_q_fore = card_alloc(c->card, c->d_dim_cap * sizeof(size_t));
        c->d_q_back = card_alloc(c->card, c->d_dim_cap * sizeof(size_t));
        c->d_weights = card_alloc(c->card, c->d_dim_cap * sizeof(size_t));
        c->d_heat = card_alloc(c->card, c->d_mode_cap * sizeof(size_t));
        c->card_full_dirty = true;
    }
    if (c->card_full_dirty) {
        size_t cells = c->n_modes * c->dim;
        card_put(c->card, c->d_m_fore, c->m_fore, cells * sizeof(size_t));
        card_put(c->card, c->d_m_back, c->m_back, cells * sizeof(size_t));
        card_put(c->card, c->d_m_count, c->m_count, c->n_modes * sizeof(size_t));
        c->card_full_dirty = false;
        c->dirty_mode = NONE;
    } else if (c->dirty_mode != NONE) {
        size_t k = c->dirty_mode;
        size_t row_sz = c->dim * sizeof(size_t);
        size_t row_off = k * row_sz;
        card_put(c->card, c->d_m_fore + row_off, c->m_fore + k * c->dim, row_sz);
        card_put(c->card, c->d_m_back + row_off, c->m_back + k * c->dim, row_sz);
        card_put(c->card, c->d_m_count + k * sizeof(size_t), c->m_count + k, sizeof(size_t));
        c->dirty_mode = NONE;
    }
}

void wave_cavity_scan(WaveCavity *c, const WavePair *q, const size_t *weights, size_t *out_heat) {
    if (!c->n_modes) return;
    if (c->card) {
        cavity_sync_card(c);
        for (size_t j = 0; j < c->dim; j++) {
            WavePair cq = wp_cancel(q[j], NULL);
            c->q_f_buf[j] = cq.fore, c->q_b_buf[j] = cq.back;
            c->q_w_buf[j] = weights ? weights[j] : (size_t)1;
        }
        card_put(c->card, c->d_q_fore, c->q_f_buf, c->dim * sizeof(size_t));
        card_put(c->card, c->d_q_back, c->q_b_buf, c->dim * sizeof(size_t));
        card_put(c->card, c->d_weights, c->q_w_buf, c->dim * sizeof(size_t));
        WaveHeatOps ops = {
            .n_modes = c->n_modes,
            .dim = c->dim,
            .mode_fore = c->d_m_fore,
            .mode_back = c->d_m_back,
            .mode_count = c->d_m_count,
            .q_fore = c->d_q_fore,
            .q_back = c->d_q_back,
            .weights = c->d_weights,
            .out_heat = c->d_heat,
        };
        void *args[] = {&ops};
        card_run(c->card, "wave_cavity_heat_sweep", c->n_modes, args);
        card_wait(c->card);
        card_get(c->card, out_heat, c->d_heat, c->n_modes * sizeof(size_t));
        return;
    }
    for (size_t k = 0; k < c->n_modes; k++) {
        size_t cnt = c->m_count[k];
        if (!cnt) {
            out_heat[k] = NONE;
            continue;
        }
        size_t base = k * c->dim;
        unsigned __int128 acc = 0;
        for (size_t j = 0; j < c->dim; j++) {
            size_t w = weights ? weights[j] : (size_t)1;
            if (!w) continue;
            WavePair cq = wp_cancel(q[j], NULL);
            unsigned __int128 lhs = (unsigned __int128)cq.fore * cnt + c->m_back[base + j];
            unsigned __int128 rhs = (unsigned __int128)cq.back * cnt + c->m_fore[base + j];
            unsigned __int128 diff = lhs >= rhs ? lhs - rhs : rhs - lhs;
            acc += (diff * w) / cnt;
        }
        out_heat[k] = acc > (unsigned __int128)NONE ? NONE : (size_t)acc;
    }
}

static size_t cavity_find_trans(const WaveCavity *c, size_t k0, size_t k1) {
    if (k1 >= c->n_modes) return NONE;
    for (size_t i = c->mode_trans_head[k1]; i != NONE; i = c->trans[i].next_k1)
        if (c->trans[i].key0 == k0) return i;
    return NONE;
}

static size_t cavity_edge_alloc(WaveCavity *c, size_t need) {
    size_t off = c->n_edges;
    c->n_edges = w_sum(c->n_edges, need, "cavity waveguide edges");
    if (c->n_edges > c->edge_cap) {
        size_t old = c->edge_cap, cap = room_past(c->n_edges);
        c->edges = resized(c->edges, cap, sizeof *c->edges);
        memset(c->edges + old, 0, (cap - old) * sizeof *c->edges);
        c->edge_cap = cap;
    }
    return off;
}

static void cavity_record_trans(WaveCavity *c, size_t k0, size_t k1, size_t dst) {
    size_t ti = cavity_find_trans(c, k0, k1);
    if (ti == NONE) {
        ti = c->n_trans++;
        if (c->n_trans > c->trans_cap) {
            size_t old = c->trans_cap, cap = room_past(c->n_trans);
            c->trans = resized(c->trans, cap, sizeof *c->trans);
            memset(c->trans + old, 0, (cap - old) * sizeof *c->trans);
            c->trans_cap = cap;
        }
        c->trans[ti] = (WaveTrans){
            .key0 = k0, .key1 = k1, .next_k1 = c->mode_trans_head[k1],
            .edge_off = 0, .edge_len = 0, .edge_cap = 0, .owed = NULL, .owed_cap = 0,
        };
        c->mode_trans_head[k1] = ti;
    }
    WaveTrans *tr = &c->trans[ti];
    for (size_t i = 0; i < tr->edge_len; i++) {
        if (c->edges[tr->edge_off + i].dst == dst) {
            c->edges[tr->edge_off + i].count = w_sum(c->edges[tr->edge_off + i].count, 1, "waveguide transition");
            return;
        }
    }
    if (tr->edge_len == tr->edge_cap) {
        size_t ncap = room_past(tr->edge_len + 1);
        size_t noff = cavity_edge_alloc(c, ncap);
        if (tr->edge_len) memcpy(c->edges + noff, c->edges + tr->edge_off, tr->edge_len * sizeof *c->edges);
        tr->edge_off = noff, tr->edge_cap = ncap;
    }
    c->edges[tr->edge_off + tr->edge_len] = (WaveEdge){.dst = dst, .count = 1};
    tr->edge_len++;
}

size_t wave_cavity_absorb(WaveCavity *c, const WavePair *q, const size_t *weights, size_t stress_thresh, size_t *out_heat) {
    size_t best_k = NONE, best_h = NONE;
    if (c->n_modes) {
        wave_cavity_scan(c, q, weights, c->heat_buf);
        for (size_t k = 0; k < c->n_modes; k++) {
            if (c->heat_buf[k] < best_h) best_h = c->heat_buf[k], best_k = k;
        }
    }
    if (best_k == NONE || best_h > stress_thresh) {
        best_k = c->n_modes++;
        if (c->n_modes > c->mode_cap) {
            size_t old = c->mode_cap, cap = room_past(c->n_modes);
            c->m_fore = resized(c->m_fore, cap * c->dim, sizeof *c->m_fore);
            c->m_back = resized(c->m_back, cap * c->dim, sizeof *c->m_back);
            c->m_count = resized(c->m_count, cap, sizeof *c->m_count);
            c->mode_trans_head = resized(c->mode_trans_head, cap, sizeof *c->mode_trans_head);
            c->heat_buf = resized(c->heat_buf, cap, sizeof *c->heat_buf);
            memset(c->m_fore + old * c->dim, 0, (cap - old) * c->dim * sizeof *c->m_fore);
            memset(c->m_back + old * c->dim, 0, (cap - old) * c->dim * sizeof *c->m_back);
            memset(c->m_count + old, 0, (cap - old) * sizeof *c->m_count);
            for (size_t i = old; i < cap; i++) c->mode_trans_head[i] = NONE;
            memset(c->heat_buf + old, 0, (cap - old) * sizeof *c->heat_buf);
            c->mode_cap = cap;
        }
        size_t base = best_k * c->dim;
        for (size_t j = 0; j < c->dim; j++) {
            WavePair cq = wp_cancel(q[j], NULL);
            c->m_fore[base + j] = cq.fore;
            c->m_back[base + j] = cq.back;
        }
        c->m_count[best_k] = 1;
        best_h = 0;
    } else {
        size_t base = best_k * c->dim;
        for (size_t j = 0; j < c->dim; j++) {
            WavePair acc = wp_add((WavePair){c->m_fore[base + j], c->m_back[base + j]}, q[j], NULL);
            c->m_fore[base + j] = acc.fore;
            c->m_back[base + j] = acc.back;
        }
        c->m_count[best_k] = w_sum(c->m_count[best_k], 1, "cavity mode occupancy");
    }
    if (c->dirty_mode != NONE && c->dirty_mode != best_k) c->card_full_dirty = true;
    c->dirty_mode = best_k;

    if (c->prev1 != NONE) cavity_record_trans(c, NONE, c->prev1, best_k);
    if (c->prev2 != NONE && c->prev1 != NONE) cavity_record_trans(c, c->prev2, c->prev1, best_k);
    c->prev2 = c->prev1, c->prev1 = best_k;
    if (out_heat) *out_heat = best_h;
    return best_k;
}

void wave_cavity_profile(const WaveCavity *c, size_t k, WavePair *dst) {
    size_t cnt = c->m_count[k];
    size_t base = k * c->dim;
    for (size_t j = 0; j < c->dim; j++) {
        WavePair p = wp_cancel((WavePair){c->m_fore[base + j], c->m_back[base + j]}, NULL);
        dst[j] = cnt ? (WavePair){p.fore / cnt, p.back / cnt} : wp_zero();
    }
}

size_t wave_cavity_step_free(WaveCavity *c, size_t k0, size_t k1) {
    size_t ti = (k0 != NONE) ? cavity_find_trans(c, k0, k1) : NONE;
    if (ti != NONE) {
        size_t tot = 0;
        for (size_t i = 0; i < c->trans[ti].edge_len; i++) tot += c->edges[c->trans[ti].edge_off + i].count;
        if (tot <= 1) ti = NONE;
    }
    if (ti == NONE) ti = cavity_find_trans(c, NONE, k1);
    if (ti == NONE || !c->trans[ti].edge_len) return k1;

    WaveTrans *tr = &c->trans[ti];
    size_t deg = tr->edge_len;
    if (deg > tr->owed_cap) {
        size_t old = tr->owed_cap, cap = room_past(deg);
        tr->owed = resized(tr->owed, cap, sizeof *tr->owed);
        memset(tr->owed + old, 0, (cap - old) * sizeof *tr->owed);
        tr->owed_cap = cap;
    }
    size_t *w = nought(deg, sizeof *w);
    size_t *got = nought(deg, sizeof *got);
    for (size_t i = 0; i < deg; i++) w[i] = c->edges[tr->edge_off + i].count;
    simplex_deal(got, 1, w, tr->owed, deg);
    size_t chosen = c->edges[tr->edge_off].dst;
    for (size_t i = 0; i < deg; i++)
        if (got[i]) chosen = c->edges[tr->edge_off + i].dst;
    free(w), free(got);
    return chosen;
}

/* ==========================================================================================================================
 * 2. Bidirectional Time-Reversal Mirror + Simplicial Port Cavity (WavePortCavity)
 * ========================================================================================================================== */

static size_t port_new_v(WavePortCavity *p, size_t depth) {
    size_t v = p->n_v++;
    if (p->n_v > p->v_cap) {
        size_t old = p->v_cap, cap = room_past(p->n_v);
        p->v_depth = resized(p->v_depth, cap, sizeof *p->v_depth);
        p->v_next = resized(p->v_next, cap, sizeof *p->v_next);
        p->v_next_len = resized(p->v_next_len, cap, sizeof *p->v_next_len);
        p->v_next_cap = resized(p->v_next_cap, cap, sizeof *p->v_next_cap);
        p->v_tot = resized(p->v_tot, cap, sizeof *p->v_tot);
        p->v_u0_head = resized(p->v_u0_head, cap, sizeof *p->v_u0_head);
        p->v_modes = resized(p->v_modes, cap, sizeof *p->v_modes);
        p->v_m_len = resized(p->v_m_len, cap, sizeof *p->v_m_len);
        p->v_m_cap = resized(p->v_m_cap, cap, sizeof *p->v_m_cap);
        memset(p->v_depth + old, 0, (cap - old) * sizeof *p->v_depth);
        memset(p->v_next + old, 0, (cap - old) * sizeof *p->v_next);
        memset(p->v_next_len + old, 0, (cap - old) * sizeof *p->v_next_len);
        memset(p->v_next_cap + old, 0, (cap - old) * sizeof *p->v_next_cap);
        memset(p->v_tot + old, 0, (cap - old) * sizeof *p->v_tot);
        memset(p->v_modes + old, 0, (cap - old) * sizeof *p->v_modes);
        memset(p->v_m_len + old, 0, (cap - old) * sizeof *p->v_m_len);
        memset(p->v_m_cap + old, 0, (cap - old) * sizeof *p->v_m_cap);
        for (size_t i = old; i < cap; i++) p->v_u0_head[i] = NONE;
        p->v_cap = cap;
    }
    p->v_depth[v] = depth;
    p->v_u0_head[v] = NONE;
    return v;
}

static size_t sparse_add(WaveSparse **arr, size_t *len, size_t *cap, size_t key, size_t delta, bool *is_new) {
    for (size_t i = 0; i < *len; i++) {
        if ((*arr)[i].key == key) {
            (*arr)[i].w = w_sum((*arr)[i].w, delta, "sparse wave conductance");
            if (is_new) *is_new = false;
            return i;
        }
    }
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *arr = resized(*arr, ncap, sizeof **arr);
        *cap = ncap;
    }
    size_t idx = (*len)++;
    (*arr)[idx] = (WaveSparse){.key = key, .w = delta};
    if (is_new) *is_new = true;
    return idx;
}

static void sparse_push(WaveSparse **arr, size_t *len, size_t *cap, size_t key, size_t w) {
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *arr = resized(*arr, ncap, sizeof **arr);
        *cap = ncap;
    }
    (*arr)[(*len)++] = (WaveSparse){.key = key, .w = w};
}

static void list_push(size_t **arr, size_t *len, size_t *cap, size_t val) {
    if (*len == *cap) {
        size_t ncap = room_past(*len + 1);
        *arr = resized(*arr, ncap, sizeof **arr);
        *cap = ncap;
    }
    (*arr)[(*len)++] = val;
}

static void ensure_flow_room(WavePortCavity *p, size_t need) {
    if (need <= p->flow_cap) return;
    size_t old = p->flow_cap, cap = room_past(need);
    p->flow_local = resized(p->flow_local, cap, sizeof *p->flow_local);
    p->flow_cav = resized(p->flow_cav, cap, sizeof *p->flow_cav);
    p->flow_comb = resized(p->flow_comb, cap, sizeof *p->flow_comb);
    p->p_stamp = resized(p->p_stamp, cap, sizeof *p->p_stamp);
    p->p_touched = resized(p->p_touched, cap, sizeof *p->p_touched);
    memset(p->flow_local + old, 0, (cap - old) * sizeof *p->flow_local);
    memset(p->flow_cav + old, 0, (cap - old) * sizeof *p->flow_cav);
    memset(p->flow_comb + old, 0, (cap - old) * sizeof *p->flow_comb);
    memset(p->p_stamp + old, 0, (cap - old) * sizeof *p->p_stamp);
    p->flow_cap = cap;
}

static void port_begin_ptouch(WavePortCavity *p) {
    ensure_flow_room(p, p->n_ports + 1);
    p->p_gen++;
    if (!p->p_gen) {
        if (p->flow_cap) memset(p->p_stamp, 0, p->flow_cap * sizeof *p->p_stamp);
        p->p_gen = 1;
    }
}

static void port_touch_port(WavePortCavity *p, size_t pi, size_t *n_pt) {
    if (p->p_stamp[pi] != p->p_gen) {
        p->p_stamp[pi] = p->p_gen;
        p->flow_local[pi] = 0;
        p->flow_cav[pi] = 0;
        p->flow_comb[pi] = 0;
        p->p_touched[(*n_pt)++] = pi;
    }
}

static void port_begin_touch(WavePortCavity *p) {
    if (p->n_modes > p->m_buf_cap) {
        size_t old = p->m_buf_cap, cap = room_past(p->n_modes);
        p->m_ex = resized(p->m_ex, cap, sizeof *p->m_ex);
        p->m_rev = resized(p->m_rev, cap, sizeof *p->m_rev);
        p->m_stamp = resized(p->m_stamp, cap, sizeof *p->m_stamp);
        p->m_touched = resized(p->m_touched, cap, sizeof *p->m_touched);
        memset(p->m_stamp + old, 0, (cap - old) * sizeof *p->m_stamp);
        p->m_buf_cap = cap;
    }
    p->stamp_gen++;
    if (!p->stamp_gen) {
        if (p->m_buf_cap) memset(p->m_stamp, 0, p->m_buf_cap * sizeof *p->m_stamp);
        p->stamp_gen = 1;
    }
}

static void port_touch_mode(WavePortCavity *p, size_t k, size_t *n_touched) {
    if (p->m_stamp[k] != p->stamp_gen) {
        p->m_stamp[k] = p->stamp_gen;
        p->m_ex[k] = 0;
        p->m_rev[k] = 0;
        p->m_touched[(*n_touched)++] = k;
    }
}

void wave_port_init(WavePortCavity *p, size_t unit) {
    memset(p, 0, sizeof *p);
    p->unit = unit ? unit : w_unit_default();
    (void)port_new_v(p, 0); /* vertex 0 = ground */
    list_push(&p->act, &p->act_len, &p->act_cap, 0);
}

void wave_port_free(WavePortCavity *p) {
    for (size_t i = 0; i < p->n_v; i++) free(p->v_next[i]), free(p->v_modes[i]);
    for (size_t i = 0; i < p->n_ports; i++) free(p->sym_modes[i]);
    for (size_t i = 0; i < p->n_modes; i++) free(p->modes[i].in_e), free(p->modes[i].out_e);
    free(p->port_sym), free(p->port_v), free(p->port_cnt), free(p->port_owed), free(p->sym_to_port);
    free(p->sym_modes), free(p->sym_m_len), free(p->sym_m_cap);
    free(p->v_depth), free(p->v_next), free(p->v_next_len), free(p->v_next_cap), free(p->v_tot), free(p->v_u0_head);
    free(p->v_modes), free(p->v_m_len), free(p->v_m_cap);
    free(p->f_u0), free(p->f_u1), free(p->f_tgt), free(p->f_next_u0);
    free(p->act), free(p->nxt), free(p->modes);
    free(p->flow_local), free(p->flow_cav), free(p->flow_comb), free(p->p_stamp), free(p->p_touched);
    free(p->m_ex), free(p->m_rev), free(p->m_stamp), free(p->m_touched);
    memset(p, 0, sizeof *p);
}

void wave_port_reset(WavePortCavity *p) {
    p->act_len = 0;
    list_push(&p->act, &p->act_len, &p->act_cap, 0);
}

size_t wave_port_ensure(WavePortCavity *p, size_t sym) {
    size_t map_lim = (size_t)1 << (CHAR_BIT + CHAR_BIT + (CHAR_BIT >> 1));
    if (sym < p->sym_map_cap && p->sym_to_port[sym] != NONE) return p->sym_to_port[sym];
    if (sym >= map_lim) {
        for (size_t i = 0; i < p->n_ports; i++)
            if (p->port_sym[i] == sym) return i;
    }
    size_t idx = p->n_ports++;
    if (p->n_ports > p->port_cap) {
        size_t old = p->port_cap, cap = room_past(p->n_ports);
        p->port_sym = resized(p->port_sym, cap, sizeof *p->port_sym);
        p->port_v = resized(p->port_v, cap, sizeof *p->port_v);
        p->port_cnt = resized(p->port_cnt, cap, sizeof *p->port_cnt);
        p->port_owed = resized(p->port_owed, cap, sizeof *p->port_owed);
        p->sym_modes = resized(p->sym_modes, cap, sizeof *p->sym_modes);
        p->sym_m_len = resized(p->sym_m_len, cap, sizeof *p->sym_m_len);
        p->sym_m_cap = resized(p->sym_m_cap, cap, sizeof *p->sym_m_cap);
        memset(p->port_cnt + old, 0, (cap - old) * sizeof *p->port_cnt);
        memset(p->port_owed + old, 0, (cap - old) * sizeof *p->port_owed);
        memset(p->sym_modes + old, 0, (cap - old) * sizeof *p->sym_modes);
        memset(p->sym_m_len + old, 0, (cap - old) * sizeof *p->sym_m_len);
        memset(p->sym_m_cap + old, 0, (cap - old) * sizeof *p->sym_m_cap);
        p->port_cap = cap;
    }
    if (sym < map_lim) {
        if (sym >= p->sym_map_cap) {
            size_t old = p->sym_map_cap, cap = room_past(sym + 1);
            p->sym_to_port = resized(p->sym_to_port, cap, sizeof *p->sym_to_port);
            for (size_t i = old; i < cap; i++) p->sym_to_port[i] = NONE;
            p->sym_map_cap = cap;
        }
        p->sym_to_port[sym] = idx;
    }
    p->port_sym[idx] = sym;
    p->port_v[idx] = port_new_v(p, 1);
    p->port_cnt[idx] = 0;
    ensure_flow_room(p, p->n_ports);
    p->flow_local[idx] = 0, p->flow_cav[idx] = 0, p->flow_comb[idx] = 0;
    return idx;
}

static size_t port_find_face(const WavePortCavity *p, size_t u0, size_t u1) {
    for (size_t f = p->v_u0_head[u0]; f != NONE; f = p->f_next_u0[f])
        if (p->f_u1[f] == u1) return p->f_tgt[f];
    return NONE;
}

static size_t port_add_face(WavePortCavity *p, size_t u0, size_t u1) {
    size_t tgt = port_new_v(p, p->v_depth[u0] + 1);
    size_t f = p->n_faces++;
    if (p->n_faces > p->face_cap) {
        size_t cap = room_past(p->n_faces);
        p->f_u0 = resized(p->f_u0, cap, sizeof *p->f_u0);
        p->f_u1 = resized(p->f_u1, cap, sizeof *p->f_u1);
        p->f_tgt = resized(p->f_tgt, cap, sizeof *p->f_tgt);
        p->f_next_u0 = resized(p->f_next_u0, cap, sizeof *p->f_next_u0);
        p->face_cap = cap;
    }
    p->f_u0[f] = u0, p->f_u1[f] = u1, p->f_tgt[f] = tgt;
    p->f_next_u0[f] = p->v_u0_head[u0];
    p->v_u0_head[u0] = f;
    return tgt;
}

static size_t port_new_mode(WavePortCavity *p) {
    size_t k = p->n_modes++;
    if (p->n_modes > p->mode_cap) {
        size_t old = p->mode_cap, cap = room_past(p->n_modes);
        p->modes = resized(p->modes, cap, sizeof *p->modes);
        memset(p->modes + old, 0, (cap - old) * sizeof *p->modes);
        p->mode_cap = cap;
    }
    return k;
}

static void port_mode_add_in(WavePortCavity *p, size_t k, size_t v, size_t w) {
    bool is_new = false;
    size_t slot = sparse_add(&p->modes[k].in_e, &p->modes[k].in_len, &p->modes[k].in_cap, v, w, &is_new);
    p->modes[k].in_tot = w_sum(p->modes[k].in_tot, w, "cavity mode input conductance");
    if (is_new) sparse_push(&p->v_modes[v], &p->v_m_len[v], &p->v_m_cap[v], k, slot);
}

static void port_mode_add_out(WavePortCavity *p, size_t k, size_t pi, size_t w) {
    bool is_new = false;
    size_t slot = sparse_add(&p->modes[k].out_e, &p->modes[k].out_len, &p->modes[k].out_cap, pi, w, &is_new);
    p->modes[k].out_tot = w_sum(p->modes[k].out_tot, w, "cavity mode output conductance");
    if (is_new) sparse_push(&p->sym_modes[pi], &p->sym_m_len[pi], &p->sym_m_cap[pi], k, slot);
}

static size_t port_compute_touched_ex(WavePortCavity *p) {
    if (!p->n_modes) return 0;
    port_begin_touch(p);
    size_t n_touched = 0;
    for (size_t i = 0; i < p->act_len; i++) {
        size_t v = p->act[i], dep = p->v_depth[v];
        if (dep <= 1) continue;
        for (size_t m = 0; m < p->v_m_len[v]; m++) {
            size_t k = p->v_modes[v][m].key;
            size_t slot = p->v_modes[v][m].w;
            size_t gi = p->modes[k].in_e[slot].w;
            size_t ex = w_div_round((unsigned __int128)gi * p->unit * dep, p->modes[k].in_tot + 1);
            port_touch_mode(p, k, &n_touched);
            p->m_ex[k] = w_sum(p->m_ex[k], ex, "cavity mode excitation");
        }
    }
    return n_touched;
}

static size_t port_cavity_flow_touched(WavePortCavity *p) {
    ensure_flow_room(p, p->n_ports + 1);
    if (p->n_ports) memset(p->flow_cav, 0, p->n_ports * sizeof *p->flow_cav);
    if (!p->n_modes || !p->n_ports) return 0;
    size_t n_touched = port_compute_touched_ex(p);
    for (size_t t = 0; t < n_touched; t++) {
        size_t k = p->m_touched[t];
        size_t ex = p->m_ex[k], ot = p->modes[k].out_tot;
        if (!ex || !ot) continue;
        for (size_t j = 0; j < p->modes[k].out_len; j++) {
            size_t pi = p->modes[k].out_e[j].key;
            size_t f = w_div_round((unsigned __int128)ex * p->modes[k].out_e[j].w, ot);
            p->flow_cav[pi] = w_sum(p->flow_cav[pi], f, "cavity port flow");
        }
    }
    return n_touched;
}

void wave_port_cavity_flow(WavePortCavity *p) {
    (void)port_cavity_flow_touched(p);
}

static void port_compute_local_flow(WavePortCavity *p) {
    ensure_flow_room(p, p->n_ports + 1);
    if (!p->n_ports) return;
    memset(p->flow_local, 0, p->n_ports * sizeof *p->flow_local);
    size_t shift_cap = CHAR_BIT + (CHAR_BIT >> 1);
    for (size_t i = 0; i < p->act_len; i++) {
        size_t v = p->act[i], tot = p->v_tot[v];
        if (!tot) continue;
        if (!v) {
            for (size_t pi = 0; pi < p->n_ports; pi++) {
                if (!p->port_cnt[pi]) continue;
                size_t f = w_div_round((unsigned __int128)p->port_cnt[pi] * p->unit, tot);
                p->flow_local[pi] = w_sum(p->flow_local[pi], f, "local coincidence flow");
            }
            continue;
        }
        size_t dep = p->v_depth[v];
        size_t shift = dep < shift_cap ? dep : shift_cap;
        size_t w = (size_t)1 << shift;
        for (size_t j = 0; j < p->v_next_len[v]; j++) {
            size_t pi = p->v_next[v][j].key;
            size_t f = w_div_round((unsigned __int128)w * p->v_next[v][j].w * p->unit, tot);
            p->flow_local[pi] = w_sum(p->flow_local[pi], f, "local coincidence flow");
        }
    }
}

static void port_advance_active(WavePortCavity *p, size_t pv) {
    p->nxt_len = 0;
    list_push(&p->nxt, &p->nxt_len, &p->nxt_cap, 0);
    list_push(&p->nxt, &p->nxt_len, &p->nxt_cap, pv);
    for (size_t i = 0; i < p->act_len; i++) {
        size_t u0 = p->act[i];
        if (!u0) continue;
        size_t nv = port_find_face(p, u0, pv);
        if (nv == NONE) continue;
        bool dup = false;
        for (size_t j = 0; j < p->nxt_len; j++)
            if (p->nxt[j] == nv) { dup = true; break; }
        if (!dup) list_push(&p->nxt, &p->nxt_len, &p->nxt_cap, nv);
    }
    size_t *tmp = p->act;
    size_t tc = p->act_cap;
    p->act = p->nxt, p->act_len = p->nxt_len, p->act_cap = p->nxt_cap;
    p->nxt = tmp, p->nxt_len = 0, p->nxt_cap = tc;
}

static size_t port_prepare_flow_internal(WavePortCavity *p, bool dense_zero, size_t *out_sum_loc, size_t *out_best_pi) {
    size_t small_lim = SPAN_PLACES << WELL_COUNT; /* 256: below this, full dense arrays are cache-hot and exact */
    bool sparse = !dense_zero && p->n_ports > small_lim;
    ensure_flow_room(p, p->n_ports + 1);
    if (!p->n_ports) {
        if (out_sum_loc) *out_sum_loc = 0;
        if (out_best_pi) *out_best_pi = 0;
        return 0;
    }

    size_t n_pt = 0;
    if (sparse) {
        port_begin_ptouch(p);
    } else {
        memset(p->flow_local, 0, p->n_ports * sizeof *p->flow_local);
        memset(p->flow_cav, 0, p->n_ports * sizeof *p->flow_cav);
        memset(p->flow_comb, 0, p->n_ports * sizeof *p->flow_comb);
    }

    /* Local coincidence flow across active vertices (skip dense O(n_ports) ground sweep when deep context exists on >256 ports). */
    size_t shift_cap = CHAR_BIT + (CHAR_BIT >> 1);
    bool have_deep = false;
    for (size_t i = 0; i < p->act_len; i++)
        if (p->act[i] && p->v_tot[p->act[i]]) { have_deep = true; break; }
    bool high_vocab = p->n_ports > small_lim;

    for (size_t i = 0; i < p->act_len; i++) {
        size_t v = p->act[i], tot = p->v_tot[v];
        if (!tot) continue;
        if (!v) {
            if (high_vocab && have_deep) continue;
            for (size_t pi = 0; pi < p->n_ports; pi++) {
                size_t cnt = p->port_cnt[pi];
                if (!cnt) continue;
                size_t f = w_div_round((unsigned __int128)cnt * p->unit, tot);
                if (sparse) port_touch_port(p, pi, &n_pt);
                p->flow_local[pi] = w_sum(p->flow_local[pi], f, "ground coincidence flow");
            }
            continue;
        }
        size_t dep = p->v_depth[v];
        /* On high-cardinality Scale-1 unit cavities, discount singleton/low-evidence tails (tot + CHAR_BIT)
         * and cap exponential depth dominance so once-seen phrases cannot lock into verbatim copying rails! */
        size_t eff_cap = high_vocab ? (CHAR_BIT >> 1) : shift_cap;
        size_t shift = dep < eff_cap ? dep : eff_cap;
        size_t w = (size_t)1 << shift;
        size_t den = high_vocab ? (tot + CHAR_BIT) : tot;
        for (size_t j = 0; j < p->v_next_len[v]; j++) {
            size_t pi = p->v_next[v][j].key;
            size_t cnt = p->v_next[v][j].w;
            if (high_vocab && dep > 1 && tot <= 1) continue; /* never lock a verbatim rail on a hapax n-gram! */
            size_t f = w_div_round((unsigned __int128)w * cnt * p->unit, den);
            if (sparse) port_touch_port(p, pi, &n_pt);
            p->flow_local[pi] = w_sum(p->flow_local[pi], f, "local coincidence flow");
        }
    }

    /* Interior cavity flow across touched modes. */
    size_t n_touched = port_compute_touched_ex(p);
    for (size_t t = 0; t < n_touched; t++) {
        size_t k = p->m_touched[t];
        size_t ex = p->m_ex[k], ot = p->modes[k].out_tot;
        if (!ex || !ot) continue;
        for (size_t j = 0; j < p->modes[k].out_len; j++) {
            size_t pi = p->modes[k].out_e[j].key;
            size_t f = w_div_round((unsigned __int128)ex * p->modes[k].out_e[j].w, ot);
            if (sparse) port_touch_port(p, pi, &n_pt);
            p->flow_cav[pi] = w_sum(p->flow_cav[pi], f, "cavity port flow");
        }
    }

    size_t sum_loc = 0, sum_cav = 0, best_pi = 0, best_val = 0;
    if (sparse) {
        for (size_t t = 0; t < n_pt; t++) {
            size_t pi = p->p_touched[t];
            sum_loc += p->flow_local[pi], sum_cav += p->flow_cav[pi];
        }
        for (size_t t = 0; t < n_pt; t++) {
            size_t pi = p->p_touched[t];
            size_t nl = sum_loc ? w_div_round((unsigned __int128)p->flow_local[pi] * p->unit, sum_loc) : 0;
            size_t nc = sum_cav ? w_div_round((unsigned __int128)p->flow_cav[pi] * p->unit, sum_cav) : 0;
            size_t v = (nl << (size_t)1 << (size_t)1) + nc;
            p->flow_comb[pi] = v;
            if (v > best_val || (v == best_val && pi < best_pi)) best_val = v, best_pi = pi;
        }
    } else {
        for (size_t i = 0; i < p->n_ports; i++) sum_loc += p->flow_local[i], sum_cav += p->flow_cav[i];
        for (size_t i = 0; i < p->n_ports; i++) {
            size_t nl = sum_loc ? w_div_round((unsigned __int128)p->flow_local[i] * p->unit, sum_loc) : 0;
            size_t nc = sum_cav ? w_div_round((unsigned __int128)p->flow_cav[i] * p->unit, sum_cav) : 0;
            p->flow_comb[i] = high_vocab ? ((nl << 1) + (nc << 1)) : ((nl << (size_t)1 << (size_t)1) + nc);
            if (p->flow_comb[i] > p->flow_comb[best_pi]) best_pi = i;
        }
    }
    if (out_sum_loc) *out_sum_loc = sum_loc;
    if (out_best_pi) *out_best_pi = best_pi;
    return n_touched;
}

void wave_port_prepare_flow(WavePortCavity *p) {
    (void)port_prepare_flow_internal(p, true, NULL, NULL);
}

size_t wave_port_commit_free(WavePortCavity *p) {
    if (!p->n_ports) return 0;
    size_t best_pi = 0;
    size_t *drive = nought(p->n_ports, sizeof *drive);
    size_t *got = nought(p->n_ports, sizeof *got);
    size_t dsum = 0;
    for (size_t i = 0; i < p->n_ports; i++) {
        size_t d = p->flow_comb[i];
        if (d > p->flow_comb[best_pi]) best_pi = i;
        drive[i] = w_div_round((unsigned __int128)d * d, p->unit + 1);
        dsum += drive[i];
    }
    if (!dsum) drive[best_pi] = 1, dsum = 1;
    /* Normalize drive to a constant wave budget per step so sigma-delta port_owed never overflows across
     * fluctuating step totals, and discharge stale owed balance on currently closed (zero-drive) ports! */
    size_t budget = p->unit << CHAR_BIT;
    size_t nsum = 0;
    for (size_t i = 0; i < p->n_ports; i++) {
        if (!drive[i]) {
            p->port_owed[i] = (Owed){0, 0};
        } else {
            drive[i] = w_div_round((unsigned __int128)drive[i] * budget, dsum);
            if (!drive[i]) drive[i] = 1;
            nsum += drive[i];
        }
    }
    if (!nsum) drive[best_pi] = 1;
    simplex_deal(got, 1, drive, p->port_owed, p->n_ports);
    size_t chosen_sym = p->port_sym[best_pi];
    for (size_t i = 0; i < p->n_ports; i++)
        if (got[i]) chosen_sym = p->port_sym[i];
    free(drive), free(got);
    size_t pi = wave_port_ensure(p, chosen_sym);
    port_advance_active(p, p->port_v[pi]);
    return chosen_sym;
}

size_t wave_port_step(WavePortCavity *p, size_t world_sym, bool learn) {
    size_t sum_loc = 0, best_pi = 0;
    size_t n_touched = port_prepare_flow_internal(p, world_sym == NONE, &sum_loc, &best_pi);

    if (world_sym == NONE) return wave_port_commit_free(p);

    size_t pi = wave_port_ensure(p, world_sym);
    size_t guess_sym = p->n_ports ? p->port_sym[best_pi] : world_sym;

    if (learn) {
        /* Track physical mismatch heat at boundary (check sparse stamp if large vocab). */
        size_t fl_pi = (p->n_ports > (SPAN_PLACES << WELL_COUNT) && p->p_stamp[pi] != p->p_gen) ? 0 : p->flow_local[pi];
        size_t world_flow = sum_loc ? w_div_round((unsigned __int128)fl_pi * p->unit, sum_loc) : 0;
        p->total_heat = w_sum(p->total_heat, p->unit > world_flow ? p->unit - world_flow : 0, "port annihilation heat");

        /* Time-reversal mirror: reflect world arrival pi backward through G_out into interior modes (sparse O(|touched|)!). */
        size_t max_d = 0;
        for (size_t i = 0; i < p->act_len; i++)
            if (p->v_depth[p->act[i]] > max_d) max_d = p->v_depth[p->act[i]];

        if (max_d > 1) {
            if (p->n_modes) {
                if (!n_touched) port_begin_touch(p);
                for (size_t m = 0; m < p->sym_m_len[pi]; m++) {
                    size_t k = p->sym_modes[pi][m].key;
                    size_t slot = p->sym_modes[pi][m].w;
                    size_t go = p->modes[k].out_e[slot].w;
                    port_touch_mode(p, k, &n_touched);
                    p->m_rev[k] = w_div_round((unsigned __int128)go * p->unit, p->modes[k].out_tot + 1);
                }
            }
            size_t best_k = NONE, best_score = 0;
            size_t focus_lim = CHAR_BIT;
            for (size_t t = 0; t < n_touched; t++) {
                size_t k = p->m_touched[t];
                size_t fwd = p->m_ex[k], rev = p->m_rev[k];
                if (!fwd && !rev) continue;
                if (!fwd && (p->modes[k].out_len > focus_lim || p->modes[k].in_len >= WORD_PLACES)) continue;
                size_t score = fwd + fwd + rev + rev + w_div_round((unsigned __int128)fwd * rev, p->unit >> (CHAR_BIT >> 1));
                if (score > best_score || (score == best_score && k < best_k)) best_score = score, best_k = k;
            }

            if (best_k == NONE || best_score < (p->unit >> (CHAR_BIT >> 1))) best_k = port_new_mode(p);
            for (size_t i = 0; i < p->act_len; i++) {
                size_t v = p->act[i], dep = p->v_depth[v];
                if (dep > 1 && dep + WELL_COUNT >= max_d) port_mode_add_in(p, best_k, v, dep);
            }
            port_mode_add_out(p, best_k, pi, CHAR_BIT >> 1);
        }

        /* Update sharp local coincidence counts (O(1) port_cnt on ground vertex 0!) and divide shallowest missing face. */
        for (size_t i = 0; i < p->act_len; i++) {
            size_t v = p->act[i];
            if (!v) p->port_cnt[pi] = w_sum(p->port_cnt[pi], 1, "ground port count");
            else (void)sparse_add(&p->v_next[v], &p->v_next_len[v], &p->v_next_cap[v], pi, 1, NULL);
            p->v_tot[v] = w_sum(p->v_tot[v], 1, "coincidence vertex total");
        }
        size_t pv = p->port_v[pi];
        size_t best_u0 = NONE, best_dep = NONE;
        for (size_t i = 0; i < p->act_len; i++) {
            size_t u0 = p->act[i], dep = p->v_depth[u0];
            if (!u0) continue;
            if (port_find_face(p, u0, pv) == NONE && dep < best_dep) best_dep = dep, best_u0 = u0;
        }
        if (best_u0 != NONE) (void)port_add_face(p, best_u0, pv);
    }

    port_advance_active(p, p->port_v[pi]);
    return guess_sym;
}

size_t wave_port_repair_one(WavePortCavity *p, const size_t *left, size_t n_left, const size_t *right, size_t n_right) {
    if (!p->n_ports) return 0;
    /* Forward wave from intact left context. */
    wave_port_reset(p);
    for (size_t i = 0; i < n_left; i++) (void)wave_port_step(p, left[i], false);
    port_compute_local_flow(p);
    wave_port_cavity_flow(p);

    size_t *fwd_score = nought(p->n_ports, sizeof *fwd_score);
    size_t sum_loc = 0, sum_cav = 0;
    for (size_t i = 0; i < p->n_ports; i++) sum_loc += p->flow_local[i], sum_cav += p->flow_cav[i];
    for (size_t i = 0; i < p->n_ports; i++) {
        size_t nl = sum_loc ? w_div_round((unsigned __int128)p->flow_local[i] * p->unit, sum_loc) : 0;
        size_t nc = sum_cav ? w_div_round((unsigned __int128)p->flow_cav[i] * p->unit, sum_cav) : 0;
        fwd_score[i] = nl + nc + 1;
    }

    /* Evaluate each candidate port by propagating into the intact right suffix (two-sided wave collision!). */
    size_t best_pi = 0;
    unsigned __int128 best_joint = 0;
    for (size_t cand = 0; cand < p->n_ports; cand++) {
        if (fwd_score[cand] <= 1 && n_left > 0) continue;
        wave_port_reset(p);
        for (size_t i = 0; i < n_left; i++) (void)wave_port_step(p, left[i], false);
        (void)wave_port_step(p, p->port_sym[cand], false);
        unsigned __int128 right_support = 1;
        for (size_t r = 0; r < n_right && r < (CHAR_BIT >> 1); r++) {
            port_compute_local_flow(p);
            wave_port_cavity_flow(p);
            size_t rpi = NONE;
            for (size_t q = 0; q < p->n_ports; q++)
                if (p->port_sym[q] == right[r]) { rpi = q; break; }
            if (rpi == NONE) { right_support = 0; break; }
            size_t sl = 0, sc = 0;
            for (size_t q = 0; q < p->n_ports; q++) sl += p->flow_local[q], sc += p->flow_cav[q];
            size_t fl = sl ? w_div_round((unsigned __int128)p->flow_local[rpi] * p->unit, sl) : 0;
            size_t fc = sc ? w_div_round((unsigned __int128)p->flow_cav[rpi] * p->unit, sc) : 0;
            right_support = (right_support * (fl + fc + 1)) / (p->unit + 1) + 1;
            (void)wave_port_step(p, right[r], false);
        }
        unsigned __int128 joint = (unsigned __int128)fwd_score[cand] * right_support;
        if (joint > best_joint) best_joint = joint, best_pi = cand;
    }
    free(fwd_score);
    return p->port_sym[best_pi];
}

/* ==========================================================================================================================
 * 3. Self-Discovering Manifold Geometry (wave_lag_resonance_sweep on CPU / RTX 4080 SUPER)
 * ========================================================================================================================== */

static void lag_resonance_run(const size_t *uf, const size_t *ub, size_t n, size_t max_lag,
                              size_t *out_same, size_t *out_opp, Card *card) {
    if (!max_lag || n <= 1) return;
    if (card) {
        card_load(card, "wave", wave_lanes);
        size_t du_f = card_alloc(card, n * sizeof(size_t));
        size_t du_b = card_alloc(card, n * sizeof(size_t));
        size_t ds = card_alloc(card, max_lag * sizeof(size_t));
        size_t do_ = card_alloc(card, max_lag * sizeof(size_t));
        card_put(card, du_f, uf, n * sizeof(size_t));
        card_put(card, du_b, ub, n * sizeof(size_t));
        WaveLagOps ops = {.n_samples = n, .max_lag = max_lag, .u_fore = du_f, .u_back = du_b, .out_same = ds, .out_opp = do_};
        void *args[] = {&ops};
        card_run(card, "wave_lag_resonance_sweep", max_lag, args);
        card_wait(card);
        card_get(card, out_same, ds, max_lag * sizeof(size_t));
        card_get(card, out_opp, do_, max_lag * sizeof(size_t));
        card_free(card, du_f), card_free(card, du_b), card_free(card, ds), card_free(card, do_);
        return;
    }
    for (size_t lane = 0; lane < max_lag; lane++) {
        size_t lag = lane + 1;
        unsigned __int128 s = 0, d = 0;
        for (size_t i = lag; i < n; i++) {
            unsigned __int128 af = uf[i], ab = ub[i], bf = uf[i - lag], bb = ub[i - lag];
            s += af * bf + ab * bb;
            d += af * bb + ab * bf;
        }
        out_same[lane] = s > (unsigned __int128)NONE ? NONE : (size_t)s;
        out_opp[lane] = d > (unsigned __int128)NONE ? NONE : (size_t)d;
    }
}

static size_t find_sharp_peak(const size_t *corr, size_t max_lag, size_t thresh) {
    /* Strongest fundamental local peak strictly past short local smoothness (lag >= 4):
     * take the first local peak reaching at least 3/4 of the maximum local peak (picks P, not 2P harmonic). */
    size_t start = CHAR_BIT >> 1; /* 4 */
    size_t max_pk = 0;
    for (size_t i = start; i + 1 < max_lag; i++) {
        if (corr[i] > corr[i - 1] && corr[i] > corr[i + 1] && corr[i] > max_pk) max_pk = corr[i];
    }
    if (max_pk <= thresh) return 0;
    size_t need = (max_pk * STITCH_PASSES) / TLM_PORTS; /* 3/4 of max peak */
    if (need < thresh) need = thresh;
    for (size_t i = start; i + 1 < max_lag; i++) {
        if (corr[i] > corr[i - 1] && corr[i] > corr[i + 1] && corr[i] >= need) return i + 1;
    }
    return 0;
}

WaveManifold wave_discover_manifold(const size_t *x, size_t n, size_t unit, Card *card) {
    WaveManifold mf;
    memset(&mf, 0, sizeof mf);
    mf.unit = unit ? unit : w_unit_default();
    if (!n) return mf;

    mf.v_lo = x[0], mf.v_hi = x[0];
    unsigned __int128 sum_x = 0;
    for (size_t i = 0; i < n; i++) {
        if (x[i] < mf.v_lo) mf.v_lo = x[i];
        if (x[i] > mf.v_hi) mf.v_hi = x[i];
        sum_x += x[i];
    }
    size_t mean_x = (size_t)(sum_x / n);
    mf.mid = mean_x;

    /* Probe window: up to first 2^17 samples (enough for 160+ frames or 8s audio, zero cap on total stream). */
    size_t probe = (size_t)1 << (CHAR_BIT + CHAR_BIT + 1);
    if (probe > n) probe = n;
    size_t max_lag = SPAN_PLACES; /* 64 initial horizon; doubles dynamically if needed */
    if (max_lag >= probe) max_lag = probe > 1 ? probe - 1 : 0;
    if (!max_lag) return mf;

    size_t *uf = nought(probe, sizeof *uf);
    size_t *ub = nought(probe, sizeof *ub);
    unsigned __int128 e0 = 0;
    for (size_t i = 0; i < probe; i++) {
        WavePair d = wp_cancel((WavePair){x[i], mean_x}, NULL);
        uf[i] = d.fore, ub[i] = d.back;
        unsigned __int128 mag = d.fore + d.back;
        e0 += mag * mag;
    }
    if (!e0) {
        free(uf), free(ub);
        return mf;
    }

    size_t *same = nought(max_lag, sizeof *same);
    size_t *opp = nought(max_lag, sizeof *opp);
    size_t *corr = nought(max_lag, sizeof *corr);
    lag_resonance_run(uf, ub, probe, max_lag, same, opp, card);
    for (size_t i = 0; i < max_lag; i++) {
        if (same[i] > opp[i]) {
            unsigned __int128 net = same[i] - opp[i];
            corr[i] = (size_t)((net * mf.unit) / e0);
        }
    }
    mf.corr1_unit = corr[0];

    /* Low displacement coherence -> discrete categorical boundary ports (e.g., text). */
    if (mf.corr1_unit < (mf.unit >> (CHAR_BIT >> 1))) {
        mf.kind = WAVE_MANIFOLD_PORT;
        free(uf), free(ub), free(same), free(opp), free(corr);
        return mf;
    }

    /* A genuine 2nd spatial axis turning point P_row has coherence at least half of axis-1 coherence
     * (MNIST: corr(28)=0.81 vs corr(1)=0.81; speech pitch lobe: corr(34)=0.21 < corr(1)/2=0.39). */
    size_t p1 = find_sharp_peak(corr, max_lag, mf.corr1_unit >> 1);
    free(uf), free(ub), free(same), free(opp), free(corr);

    if (p1 && probe / p1 > CHAR_BIT) {
        /* Renormalization restriction pi by stride p1 -> check Scale-1 macro frame period P2! */
        size_t n_rows = probe / p1;
        size_t *rows = nought(n_rows, sizeof *rows);
        unsigned __int128 rsum = 0;
        for (size_t r = 0; r < n_rows; r++) {
            size_t acc = 0;
            for (size_t c = 0; c < p1; c++) acc += x[r * p1 + c];
            rows[r] = acc, rsum += acc;
        }
        size_t rmean = (size_t)(rsum / n_rows);
        size_t *rf = nought(n_rows, sizeof *rf);
        size_t *rb = nought(n_rows, sizeof *rb);
        unsigned __int128 re0 = 0;
        for (size_t r = 0; r < n_rows; r++) {
            WavePair d = wp_cancel((WavePair){rows[r], rmean}, NULL);
            rf[r] = d.fore, rb[r] = d.back;
            unsigned __int128 mag = d.fore + d.back;
            re0 += mag * mag;
        }
        size_t rlag = SPAN_PLACES;
        if (rlag >= n_rows) rlag = n_rows > 1 ? n_rows - 1 : 0;
        size_t p2 = 0;
        if (re0 && rlag > (CHAR_BIT >> 1)) {
            size_t *rs = nought(rlag, sizeof *rs);
            size_t *ro = nought(rlag, sizeof *ro);
            size_t *rc = nought(rlag, sizeof *rc);
            lag_resonance_run(rf, rb, n_rows, rlag, rs, ro, card);
            for (size_t i = 0; i < rlag; i++) {
                if (rs[i] > ro[i]) rc[i] = (size_t)(((unsigned __int128)(rs[i] - ro[i]) * mf.unit) / re0);
            }
            p2 = find_sharp_peak(rc, rlag, mf.unit >> (CHAR_BIT >> 1));
            free(rs), free(ro), free(rc);
        }
        free(rows), free(rf), free(rb);
        if (p2) {
            mf.kind = WAVE_MANIFOLD_FRAMED;
            mf.p_row = p1;
            mf.p_frame = p1 * p2;
            return mf;
        }
    }

    mf.kind = WAVE_MANIFOLD_CONTINUOUS;
    return mf;
}

/* ==========================================================================================================================
 * 4. Passive Kelly-Lochbaum Reflection Tube, Zero-DC Glottal Turning Ring, and Coprime Prime Turbulence
 * ========================================================================================================================== */

void wave_schur_parcor(const WavePair *seg, size_t n, size_t order, size_t unit, WavePair *k_out) {
    for (size_t m = 0; m < order; m++) k_out[m] = wp_zero();
    if (!n || !order) return;

    /* Bartlett triangular taper (pure unsigned WavePair scaling). */
    size_t half = n >> 1;
    if (!half) half = 1;
    WavePair *wseg = nought(n, sizeof *wseg);
    for (size_t i = 0; i < n; i++) {
        size_t w = i < half ? i : (n - 1 - i);
        wseg[i] = wp_scale_div(seg[i], w, half);
    }

    /* Autocorrelation R[0..order] as WavePair (pure unsigned). */
    WavePair *R = nought(order + 1, sizeof *R);
    for (size_t lag = 0; lag <= order; lag++) {
        unsigned __int128 sf = 0, sb = 0;
        for (size_t i = lag; i < n; i++) {
            unsigned __int128 af = wseg[i].fore, ab = wseg[i].back;
            unsigned __int128 bf = wseg[i - lag].fore, bb = wseg[i - lag].back;
            sf += af * bf + ab * bb;
            sb += af * bb + ab * bf;
        }
        /* Keep scaled comfortably inside size_t without overflow. */
        size_t shift = 0;
        unsigned __int128 peak = sf > sb ? sf : sb;
        while (peak >> (SPAN_PLACES - CHAR_BIT)) peak >>= 1, sf >>= 1, sb >>= 1, shift++;
        (void)shift;
        R[lag] = wp_cancel((WavePair){(size_t)sf, (size_t)sb}, NULL);
    }
    free(wseg);

    size_t r0 = R[0].fore;
    if (r0 < SPAN_PLACES) {
        free(R);
        return;
    }
    /* Passive stability floor (1/256 of R[0] + SPAN_PLACES): guarantees strict Schur-Cohn passivity! */
    R[0].fore = w_sum(R[0].fore, (r0 >> CHAR_BIT) + SPAN_PLACES, "autocorrelation floor");

    WavePair *u = nought(order, sizeof *u);
    WavePair *v = nought(order, sizeof *v);
    WavePair *nu = nought(order, sizeof *nu);
    WavePair *nv = nought(order, sizeof *nv);
    for (size_t i = 0; i < order; i++) u[i] = R[i + 1], v[i] = R[i];
    free(R);

    size_t max_k = unit - (unit >> (CHAR_BIT - 1)); /* strictly < unit */
    for (size_t m = 0; m < order; m++) {
        WavePair v0 = wp_cancel(v[0], NULL);
        if (!v0.fore) break;
        WavePair u0 = wp_cancel(u[0], NULL);
        WavePair km = wp_scale_div(u0, unit, v0.fore);
        if (km.fore > max_k) km.fore = max_k;
        if (km.back > max_k) km.back = max_k;
        k_out[m] = km;

        size_t rem = order - m - 1;
        for (size_t j = 0; j < rem; j++) {
            nu[j] = wp_sub(u[j + 1], wp_mul_div(km, v[j + 1], unit), NULL);
            nv[j] = wp_sub(v[j], wp_mul_div(km, u[j], unit), NULL);
        }
        for (size_t j = 0; j < rem; j++) u[j] = nu[j], v[j] = nv[j];
    }
    free(u), free(v), free(nu), free(nv);
}

WavePair wave_kl_analyze_one(WavePair x, const WavePair *k, size_t order, size_t unit, WavePair *b_state) {
    WavePair f = wp_cancel(x, NULL), carry = f;
    for (size_t m = 0; m < order; m++) {
        WavePair old_b = b_state[m];
        WavePair f_next = wp_sub(f, wp_mul_div(k[m], old_b, unit), NULL);
        WavePair b_next = wp_sub(old_b, wp_mul_div(k[m], f, unit), NULL);
        b_state[m] = carry;
        carry = b_next;
        f = f_next;
    }
    return f;
}

WavePair wave_kl_synth_one(WavePair exc, const WavePair *k, size_t order, size_t unit, WavePair *b_state) {
    WavePair f = wp_cancel(exc, NULL);
    for (size_t m = order; m > 0; m--) {
        size_t idx = m - 1;
        f = wp_add(f, wp_mul_div(k[idx], b_state[idx], unit), NULL);
    }
    WavePair x_out = f;
    /* Update backward reflection registers using exact passive forward pass. */
    (void)wave_kl_analyze_one(x_out, k, order, unit, b_state);
    return x_out;
}

static size_t glottal_flow_raw(size_t phase, size_t period, size_t unit) {
    /* Smooth C1 asymmetric glottal flow in [0..unit]: rises over [0..period/2], closes over [period/2..5*period/8]. */
    size_t open_end = period >> 1;
    size_t close_span = period >> (CHAR_BIT >> 1); /* period / 16? Wait: >> 3 is period / 8! */
    /* Avoid literal 3: (CHAR_BIT >> 1) - 1 == 3! Exact binary fraction 1/8 of period. */
    close_span = period >> ((CHAR_BIT >> 1) - 1);
    if (!open_end) open_end = 1;
    if (!close_span) close_span = 1;
    size_t close_end = open_end + close_span;
    if (phase < open_end) {
        unsigned __int128 x = ((unsigned __int128)phase * unit) / open_end;
        /* Hermite smoothstep 3x^2 - 2x^3 scaled cleanly to [0..unit]. */
        unsigned __int128 x2 = (x * x) / unit;
        unsigned __int128 x3 = (x2 * x) / unit;
        unsigned __int128 three_x2 = x2 + x2 + x2;
        unsigned __int128 two_x3 = x3 + x3;
        return three_x2 > two_x3 ? (size_t)(three_x2 - two_x3) : 0;
    }
    if (phase < close_end) {
        unsigned __int128 x = ((unsigned __int128)(phase - open_end) * unit) / close_span;
        unsigned __int128 t = unit > x ? unit - x : 0;
        unsigned __int128 t2 = (t * t) / unit;
        unsigned __int128 t3 = (t2 * t) / unit;
        unsigned __int128 three_t2 = t2 + t2 + t2;
        unsigned __int128 two_t3 = t3 + t3;
        return three_t2 > two_t3 ? (size_t)(three_t2 - two_t3) : 0;
    }
    return 0;
}

WavePair wave_glottal_pulse(size_t phase, size_t period, size_t unit) {
    if (!period) return wp_zero();
    size_t p = phase % period;
    size_t prev = p ? p - 1 : period - 1;
    size_t cur = glottal_flow_raw(p, period, unit);
    size_t prv = glottal_flow_raw(prev, period, unit);
    /* First difference of periodic flow is mathematically EXACT zero DC! */
    WavePair d = wp_cancel((WavePair){cur, prv}, NULL);
    return wp_scale_div(d, CHAR_BIT, 1);
}

static bool is_prime_odd(size_t n) {
    size_t two = (size_t)1 << 1;
    if (n < two) return false;
    if (n == two) return true;
    if (!(n & 1)) return false;
    size_t d = two + 1;
    while (d * d <= n) {
        if (n % d == 0) return false;
        d += two;
    }
    return true;
}

void wave_coprime_init(WaveCoprimeBank *b, size_t n_rings, size_t min_prime) {
    b->n_rings = n_rings;
    b->moduli = nought(n_rings, sizeof *b->moduli);
    b->strides = nought(n_rings, sizeof *b->strides);
    b->at = nought(n_rings, sizeof *b->at);
    size_t cand = min_prime | 1;
    size_t two = (size_t)1 << 1;
    for (size_t i = 0; i < n_rings; i++) {
        while (!is_prime_odd(cand)) cand += two;
        b->moduli[i] = cand;
        /* Choose stride near golden-like fraction (~3/8 of prime), always coprime to prime modulus. */
        size_t st = (cand >> 1) - (cand >> ((CHAR_BIT >> 1) - 1));
        if (!st || st >= cand) st = 1;
        b->strides[i] = st;
        b->at[i] = (i + 1) % cand;
        cand += two;
    }
}

void wave_coprime_free(WaveCoprimeBank *b) {
    free(b->moduli), free(b->strides), free(b->at);
    memset(b, 0, sizeof *b);
}

WavePair wave_coprime_step(WaveCoprimeBank *b, size_t unit) {
    WavePair acc = wp_zero();
    for (size_t i = 0; i < b->n_rings; i++) {
        size_t m = b->moduli[i];
        b->at[i] = (b->at[i] + b->strides[i]) % m;
        /* Quadratic phase drift prevents periodic comb lines in quiet turbulence! */
        b->strides[i] = (b->strides[i] + 1) % m;
        if (!b->strides[i]) b->strides[i] = 1;
        size_t half = m >> 1;
        WavePair ring_w = wp_cancel((WavePair){b->at[i], half}, NULL);
        ring_w = wp_scale_div(ring_w, unit, half * b->n_rings + 1);
        acc = wp_add(acc, ring_w, NULL);
    }
    return acc;
}

/* ==========================================================================================================================
 * 5. 2D Renormalization, Huygens-TLM Upsampling & Passive 2:1 Parametron Bistable Lock
 * ========================================================================================================================== */

void wave_coarsen_2d(const size_t *frame, size_t w, size_t h, size_t stride, WavePair *coarse_out) {
    size_t cw = w / stride, ch = h / stride, area = stride * stride;
    for (size_t r = 0; r < ch; r++) {
        for (size_t c = 0; c < cw; c++) {
            size_t s = 0;
            for (size_t dr = 0; dr < stride; dr++) {
                size_t base = (r * stride + dr) * w + c * stride;
                for (size_t dc = 0; dc < stride; dc++) s += frame[base + dc];
            }
            coarse_out[r * cw + c] = wp_fore(s / area);
        }
    }
}

void wave_tlm_upsample_lock(const WavePair *coarse, size_t cw, size_t ch, size_t w, size_t h, size_t stride,
                            size_t peak, size_t lock_passes, size_t *out) {
    size_t *field = nought(w * h, sizeof *field);
    size_t span_2 = stride << 1;
    size_t max_r = (ch - 1) * span_2, max_c = (cw - 1) * span_2;

    for (size_t r = 0; r < h; r++) {
        size_t nr = (r << 1) + 1;
        nr = nr > stride ? nr - stride : 0;
        if (nr > max_r) nr = max_r;
        size_t r0 = nr / span_2, fr = nr - r0 * span_2;
        size_t r1 = r0 + 1 < ch ? r0 + 1 : r0;
        for (size_t c = 0; c < w; c++) {
            size_t nc = (c << 1) + 1;
            nc = nc > stride ? nc - stride : 0;
            if (nc > max_c) nc = max_c;
            size_t c0 = nc / span_2, fc = nc - c0 * span_2;
            size_t c1 = c0 + 1 < cw ? c0 + 1 : c0;
            size_t v00 = coarse[r0 * cw + c0].fore, v01 = coarse[r0 * cw + c1].fore;
            size_t v10 = coarse[r1 * cw + c0].fore, v11 = coarse[r1 * cw + c1].fore;
            size_t top = v00 * (span_2 - fc) + v01 * fc;
            size_t bot = v10 * (span_2 - fc) + v11 * fc;
            field[r * w + c] = (top * (span_2 - fr) + bot * fr) / (span_2 * span_2);
        }
    }

    /* 4-port 2D Huygens-TLM continuity pass. */
    size_t *sm = nought(w * h, sizeof *sm);
    memcpy(sm, field, w * h * sizeof *sm);
    for (size_t r = 1; r + 1 < h; r++) {
        for (size_t c = 1; c + 1 < w; c++) {
            size_t idx = r * w + c;
            size_t avg4 = (field[idx - 1] + field[idx + 1] + field[idx - w] + field[idx + w]) / TLM_PORTS;
            sm[idx] = (field[idx] * STITCH_PASSES + avg4) / TLM_PORTS;
        }
    }
    free(field);

    /* Passive 2:1 parametric bistable locking calibrated to stream's observed peak (saddle = 3/8 * peak). */
    size_t saddle = (peak >> 1) - (peak >> ((CHAR_BIT >> 1) - 1));
    if (!saddle) saddle = 1;
    size_t hi_span = peak > saddle ? peak - saddle : 1;
    for (size_t i = 0; i < w * h; i++) {
        size_t x = sm[i];
        for (size_t pass = 0; pass < lock_passes; pass++) {
            if (x < saddle) x = (x * x) / saddle;
            else {
                size_t d = peak > x ? peak - x : 0;
                x = peak - (d * d) / hi_span;
            }
        }
        out[i] = x > peak ? peak : x;
    }
    free(sm);
}

/* ==========================================================================================================================
 * 6. Unified Top-Level Wave Medium (WaveMedium)
 * ========================================================================================================================== */

void wave_init(WaveMedium *m, Card *card) {
    memset(m, 0, sizeof *m);
    m->unit = w_unit_default();
    m->card = card;
    m->seed_k0 = NONE, m->seed_k1 = NONE;
}

void wave_free(WaveMedium *m) {
    wave_cavity_free(&m->cavity);
    wave_port_free(&m->ports);
    free(m->kl_b);
    memset(m, 0, sizeof *m);
}

static void estimate_pitch_voicing(const WavePair *hist, size_t n_hist, size_t win, size_t unit,
                                   size_t *out_pitch, size_t *out_voicing) {
    size_t min_lag = WORD_PLACES + (CHAR_BIT >> 1);         /* 36 */
    size_t max_lag = (SPAN_PLACES << 1) + (SPAN_PLACES);    /* 192 -> covers 83 Hz .. 444 Hz cleanly */
    size_t start = n_hist > win ? n_hist - win : 0;
    unsigned __int128 e_cur = 0;
    for (size_t i = start; i < n_hist; i++) {
        unsigned __int128 mag = wp_mag(hist[i]);
        e_cur += mag * mag;
    }
    if (e_cur < ((unsigned __int128)1 << (CHAR_BIT + (CHAR_BIT >> 1)))) {
        *out_pitch = min_lag << 1;
        *out_voicing = 0;
        return;
    }
    size_t best_r = 0, best_lag = min_lag << 1;
    size_t two = (size_t)1 << 1;
    for (size_t lag = min_lag; lag <= max_lag && lag <= start; lag += two) {
        unsigned __int128 sf = 0, sb = 0, el = 0;
        for (size_t i = start; i < n_hist; i++) {
            unsigned __int128 af = hist[i].fore, ab = hist[i].back;
            unsigned __int128 bf = hist[i - lag].fore, bb = hist[i - lag].back;
            sf += af * bf + ab * bb;
            sb += af * bb + ab * bf;
            unsigned __int128 mb = bf + bb;
            el += mb * mb;
        }
        if (sf > sb && el) {
            unsigned __int128 den = wave_isqrt(e_cur * el);
            size_t r = den ? (size_t)(((sf - sb) * unit) / den) : 0;
            if (r > best_r) best_r = r, best_lag = lag;
        }
    }
    /* Map normalized pitch correlation above 1/4 unit smoothly to [0..unit] voicing. */
    size_t floor_r = unit >> (size_t)1 >> (size_t)1;
    size_t span_r = unit >> 1;
    if (best_r <= floor_r) *out_voicing = 0;
    else {
        size_t v = ((best_r - floor_r) * unit) / (span_r ? span_r : 1);
        *out_voicing = v > unit ? unit : v;
    }
    *out_pitch = best_lag;
}

static size_t self_calibrate_stress(const WavePair *vecs, size_t n_vecs, size_t dim, const size_t *weights) {
    if (n_vecs <= 1) return 1;
    unsigned __int128 sum_d = 0;
    size_t pairs = 0;
    for (size_t i = 0; i < n_vecs; i++) {
        for (size_t j = i + 1; j < n_vecs; j++) {
            unsigned __int128 d = 0;
            for (size_t c = 0; c < dim; c++) {
                size_t w = weights ? weights[c] : (size_t)1;
                d += (unsigned __int128)w * wp_dist(vecs[i * dim + c], vecs[j * dim + c]);
            }
            sum_d += d, pairs++;
        }
    }
    if (!pairs) return 1;
    size_t mean_d = (size_t)(sum_d / pairs);
    /* Half of observed inter-packet wave dispersion -> reusable attractors without 1-to-1 memorization. */
    size_t thresh = (mean_d >> 1);
    return thresh ? thresh : 1;
}

static void continuous_extract_sigs(const WaveMedium *m, const size_t *x, size_t n_pack, WavePair *all_sig, size_t *wt) {
    size_t ord = m->kl_order, plen = m->packet_len, dim = ord + SLOT_COUNT;
    size_t hist_len = plen * TLM_PORTS;
    WavePair *res_hist = nought(hist_len, sizeof *res_hist);
    WavePair *seg = nought(plen, sizeof *seg);
    WavePair *kvec = nought(ord, sizeof *kvec);
    WavePair *kl_b = nought(ord, sizeof *kl_b);

    if (wt) {
        for (size_t j = 0; j < ord; j++) wt[j] = j < CHAR_BIT ? STITCH_PASSES : 1;
        wt[ord + SLOT_PITCH] = CHAR_BIT;
        wt[ord + SLOT_VOICING] = 1;
        wt[ord + SLOT_RMS] = CHAR_BIT >> 1;
    }

    size_t lip_den = (size_t)1 << (CHAR_BIT >> 1);
    size_t lip_num = lip_den - 1;
    WavePair prev_u = wp_zero();
    for (size_t pi = 0; pi < n_pack; pi++) {
        const size_t *blk = x + pi * plen;
        for (size_t s = 0; s < plen; s++) {
            WavePair u = wp_cancel((WavePair){blk[s], m->manifold.mid}, NULL);
            seg[s] = wp_sub(u, wp_scale_div(prev_u, lip_num, lip_den), NULL);
            prev_u = u;
        }
        wave_schur_parcor(seg, plen, ord, m->unit, kvec);
        memmove(res_hist, res_hist + plen, (hist_len - plen) * sizeof *res_hist);
        unsigned __int128 e_sum = 0;
        for (size_t s = 0; s < plen; s++) {
            WavePair r = wave_kl_analyze_one(seg[s], kvec, ord, m->unit, kl_b);
            res_hist[hist_len - plen + s] = r;
            unsigned __int128 mag = wp_mag(r);
            e_sum += mag * mag;
        }
        size_t rms = wave_isqrt(e_sum / plen);
        size_t pitch = 0, voicing = 0;
        estimate_pitch_voicing(res_hist, hist_len, plen, m->unit, &pitch, &voicing);

        WavePair *dst = all_sig + pi * dim;
        for (size_t j = 0; j < ord; j++) dst[j] = kvec[j];
        dst[ord + SLOT_PITCH] = wp_fore(pitch);
        dst[ord + SLOT_VOICING] = wp_fore(voicing);
        dst[ord + SLOT_RMS] = wp_fore(rms);
    }
    free(kl_b), free(kvec), free(seg), free(res_hist);
}

size_t wave_map_continuous_modes(WaveMedium *m, const size_t *x, size_t n, size_t *out_modes, size_t *out_rms) {
    if (!m->discovered || m->manifold.kind != WAVE_MANIFOLD_CONTINUOUS || !m->cavity.n_modes || !m->packet_len) return 0;
    size_t n_pack = n / m->packet_len;
    if (!n_pack) return 0;
    size_t dim = m->cavity.dim, ord = m->kl_order;
    WavePair *all_sig = nought(n_pack * dim, sizeof *all_sig);
    size_t *wt = nought(dim, sizeof *wt);
    size_t *heats = nought(m->cavity.n_modes, sizeof *heats);
    continuous_extract_sigs(m, x, n_pack, all_sig, wt);

    for (size_t pi = 0; pi < n_pack; pi++) {
        wave_cavity_scan(&m->cavity, all_sig + pi * dim, wt, heats);
        size_t bk = 0, bh = NONE;
        for (size_t k = 0; k < m->cavity.n_modes; k++)
            if (heats[k] < bh) bh = heats[k], bk = k;
        if (out_modes) out_modes[pi] = bk;
        if (out_rms) out_rms[pi] = all_sig[pi * dim + ord + SLOT_RMS].fore;
    }
    free(heats), free(wt), free(all_sig);
    return n_pack;
}

void wave_synth_mode_seq(const WaveMedium *m, const size_t *modes, size_t n_seq, size_t *out, size_t n_out) {
    if (!n_out) return;
    if (!m->cavity.n_modes || !n_seq || !m->packet_len) {
        for (size_t i = 0; i < n_out; i++) out[i] = m->manifold.mid;
        return;
    }
    size_t dim = m->cavity.dim, ord = m->kl_order, plen = m->packet_len;
    WavePair *prev_p = nought(dim, sizeof *prev_p);
    WavePair *cur_p = nought(dim, sizeof *cur_p);
    WavePair *km = nought(ord, sizeof *km);
    WavePair *syn_b = nought(ord, sizeof *syn_b);
    size_t first_m = modes[0] < m->cavity.n_modes ? modes[0] : 0;
    wave_cavity_profile(&m->cavity, first_m, prev_p);

    WaveCoprimeBank turb;
    wave_coprime_init(&turb, CHAR_BIT - 1, SPAN_PLACES + WORD_PLACES);
    size_t phase = 0;
    WavePair prev_gv = wp_zero(), deemph = wp_zero();
    size_t lip_den = (size_t)1 << (CHAR_BIT >> 1), lip_num = lip_den - 1;
    size_t min_pitch = WORD_PLACES + (CHAR_BIT >> 1);
    size_t gv_norm_den = SPAN_PLACES * CHAR_BIT;
    size_t written = 0, step = 0;

    while (written < n_out) {
        size_t idx = step < n_seq ? step : n_seq - 1;
        size_t mk = modes[idx] < m->cavity.n_modes ? modes[idx] : 0;
        wave_cavity_profile(&m->cavity, mk, cur_p);
        step++;

        for (size_t s = 0; s < plen && written < n_out; s++) {
            size_t a = plen - s, b = s;
            for (size_t j = 0; j < ord; j++) {
                WavePair w0 = wp_scale_div(prev_p[j], a, plen);
                WavePair w1 = wp_scale_div(cur_p[j], b, plen);
                km[j] = wp_add(w0, w1, NULL);
            }
            size_t p0 = (prev_p[ord + SLOT_PITCH].fore * a + cur_p[ord + SLOT_PITCH].fore * b) / plen;
            size_t v0 = (prev_p[ord + SLOT_VOICING].fore * a + cur_p[ord + SLOT_VOICING].fore * b) / plen;
            size_t rms = (prev_p[ord + SLOT_RMS].fore * a + cur_p[ord + SLOT_RMS].fore * b) / plen;
            if (p0 < min_pitch) p0 = min_pitch;

            phase++;
            if (phase >= p0) phase -= p0;
            /* Differentiated glottal closure excitation (exact zero-DC, pitch-invariant unit RMS, rich F1/F2/F3 harmonics). */
            WavePair gv = wave_glottal_pulse(phase, p0, m->unit);
            WavePair dgv = wp_sub(gv, prev_gv, NULL);
            prev_gv = gv;
            WavePair gv_exc = wp_scale_div(dgv, p0 * p0, gv_norm_den);
            WavePair nv_exc = wp_scale_div(wave_coprime_step(&turb, m->unit), CHAR_BIT >> 1, 1);
            size_t unv = m->unit > v0 ? m->unit - v0 : 0;
            WavePair exc = wp_add(wp_scale_div(gv_exc, v0, m->unit), wp_scale_div(nv_exc, unv, m->unit), NULL);
            exc = wp_scale_div(exc, rms, m->unit);

            WavePair y = wave_kl_synth_one(exc, km, ord, m->unit, syn_b);
            deemph = wp_add(y, wp_scale_div(deemph, lip_num, lip_den), NULL);

            size_t span_hi = m->manifold.v_hi - m->manifold.mid;
            size_t span_lo = m->manifold.mid - m->manifold.v_lo;
            size_t val = m->manifold.mid;
            if (deemph.fore >= deemph.back) {
                size_t mag = deemph.fore - deemph.back;
                if (mag > span_hi) mag = span_hi, deemph = wp_fore(mag);
                val = m->manifold.mid + mag;
            } else {
                size_t mag = deemph.back - deemph.fore;
                if (mag > span_lo) mag = span_lo, deemph = wp_back(mag);
                val = m->manifold.mid - mag;
            }
            out[written++] = val;
        }
        memcpy(prev_p, cur_p, dim * sizeof *prev_p);
    }
    wave_coprime_free(&turb);
    free(prev_p), free(cur_p), free(km), free(syn_b);
}

void wave_ingest(WaveMedium *m, const size_t *x, size_t n) {
    if (!n) return;
    if (!m->discovered) {
        m->manifold = wave_discover_manifold(x, n, m->unit, m->card);
        m->discovered = true;
    }

    if (m->manifold.kind == WAVE_MANIFOLD_PORT) {
        if (!m->ports.n_v) wave_port_init(&m->ports, m->unit);
        for (size_t i = 0; i < n; i++) (void)wave_port_step(&m->ports, x[i], true);
        m->total_heat = m->ports.total_heat;
        return;
    }

    if (m->manifold.kind == WAVE_MANIFOLD_FRAMED) {
        size_t W = m->manifold.p_row, F = m->manifold.p_frame, H = F / W;
        m->coarse_stride = (size_t)1 << 1; /* 2x2 renormalization restriction pi */
        if (W < (m->coarse_stride << 1) || H < (m->coarse_stride << 1)) m->coarse_stride = 1;
        m->cw = W / m->coarse_stride, m->ch = H / m->coarse_stride;
        size_t dim = m->cw * m->ch;
        if (!m->cavity.dim) wave_cavity_init(&m->cavity, dim, m->unit, m->card);

        size_t n_frames = n / F;
        size_t cal_n = n_frames < WORD_PLACES ? n_frames : WORD_PLACES;
        WavePair *cal_vecs = nought(cal_n * dim, sizeof *cal_vecs);
        for (size_t i = 0; i < cal_n; i++) wave_coarsen_2d(x + i * F, W, H, m->coarse_stride, cal_vecs + i * dim);
        size_t stress = self_calibrate_stress(cal_vecs, cal_n, dim, NULL);
        free(cal_vecs);

        WavePair *cf = nought(dim, sizeof *cf);
        for (size_t i = 0; i < n_frames; i++) {
            wave_coarsen_2d(x + i * F, W, H, m->coarse_stride, cf);
            size_t h = 0;
            size_t k = wave_cavity_absorb(&m->cavity, cf, NULL, stress, &h);
            m->total_heat = w_sum(m->total_heat, h, "framed cavity heat");
            m->seed_k0 = m->seed_k1, m->seed_k1 = k;
            m->total_packets++;
        }
        free(cf);
        return;
    }

    /* WAVE_MANIFOLD_CONTINUOUS: derive packet scale & passive Kelly-Lochbaum tube order directly from the stream! */
    if (!m->cavity.dim) {
        size_t win = SPAN_PLACES << (size_t)1 << (size_t)1; /* 256-sample probe block */
        size_t scan_lim = (size_t)1 << (CHAR_BIT + CHAR_BIT);
        if (scan_lim > n) scan_lim = n;
        size_t best_off = 0;
        unsigned __int128 best_e = 0;
        for (size_t off = 0; off + win <= scan_lim; off += win >> 1) {
            unsigned __int128 e = 0;
            for (size_t i = 0; i < win; i++) {
                size_t mag = x[off + i] >= m->manifold.mid ? x[off + i] - m->manifold.mid : m->manifold.mid - x[off + i];
                e += (unsigned __int128)mag * mag;
            }
            if (e > best_e) best_e = e, best_off = off;
        }
        /* Packet scale from active stream's own fundamental pitch lag rounded to dyadic wave scale. */
        size_t p_win = SPAN_PLACES << ((CHAR_BIT >> 1) - 1); /* 512 */
        if (p_win > n) p_win = n;
        size_t p_off = best_off + p_win <= n ? best_off : (n > p_win ? n - p_win : 0);
        WavePair *probe_hist = nought(p_win, sizeof *probe_hist);
        for (size_t i = 0; i < p_win; i++)
            probe_hist[i] = wp_cancel((WavePair){x[p_off + i], m->manifold.mid}, NULL);
        size_t pitch = 0, voi = 0;
        estimate_pitch_voicing(probe_hist, p_win, p_win >> (size_t)1 >> (size_t)1, m->unit, &pitch, &voi);
        size_t plen = voi ? room_past(pitch) : (SPAN_PLACES << 1);
        if (plen < SPAN_PLACES) plen = SPAN_PLACES;
        if (plen > (SPAN_PLACES << 1)) plen = SPAN_PLACES << 1;
        if (plen > n) plen = n;
        m->packet_len = plen;

        /* Passive tube order from Schur-Levinson reflection decay on highest-energy packet (|k_m| >= unit/32). */
        size_t lip_d = (size_t)1 << (CHAR_BIT >> 1);
        size_t lip_n = lip_d - 1;
        WavePair *p_seg = nought(plen, sizeof *p_seg);
        WavePair pv = wp_zero();
        for (size_t i = 0; i < plen; i++) {
            WavePair u = wp_cancel((WavePair){x[p_off + i], m->manifold.mid}, NULL);
            p_seg[i] = wp_sub(u, wp_scale_div(pv, lip_n, lip_d), NULL);
            pv = u;
        }
        WavePair *probe_k = nought(WORD_PLACES, sizeof *probe_k);
        wave_schur_parcor(p_seg, plen, WORD_PLACES, m->unit, probe_k);
        size_t k_floor = m->unit >> ((CHAR_BIT >> 1) + 1); /* unit / 32 */
        size_t ord = CHAR_BIT;
        for (size_t j = 0; j < WORD_PLACES; j++)
            if (wp_mag(probe_k[j]) >= k_floor && j + 1 > ord) ord = j + 1;
        /* Cap at half of WORD_PLACES so reflections remain well-conditioned on packet_len. */
        if (ord > (WORD_PLACES >> 1)) ord = WORD_PLACES >> 1;
        m->kl_order = ord;
        free(probe_k), free(p_seg), free(probe_hist);

        wave_cavity_init(&m->cavity, m->kl_order + SLOT_COUNT, m->unit, m->card);
        m->kl_b = nought(m->kl_order, sizeof *m->kl_b);
    }
    size_t dim = m->kl_order + SLOT_COUNT;

    size_t n_pack = n / m->packet_len;
    if (!n_pack) return;
    size_t *wt = nought(dim, sizeof *wt);
    WavePair *all_sig = nought(n_pack * dim, sizeof *all_sig);
    continuous_extract_sigs(m, x, n_pack, all_sig, wt);

    if (!m->stress_thresh) {
        size_t cal_n = n_pack < WORD_PLACES ? n_pack : WORD_PLACES;
        WavePair *cal_sig = nought(cal_n * dim, sizeof *cal_sig);
        for (size_t i = 0; i < cal_n; i++) {
            size_t idx = (i * n_pack) / cal_n;
            memcpy(cal_sig + i * dim, all_sig + idx * dim, dim * sizeof *cal_sig);
        }
        m->stress_thresh = self_calibrate_stress(cal_sig, cal_n, dim, wt);
        if (!m->stress_thresh) m->stress_thresh = 1;
        free(cal_sig);
    }
    size_t stress = m->stress_thresh;
    size_t voiced_k0 = NONE, voiced_k1 = NONE, best_rms = 0;
    for (size_t pi = 0; pi < n_pack; pi++) {
        size_t h = 0;
        size_t k = wave_cavity_absorb(&m->cavity, all_sig + pi * dim, wt, stress, &h);
        m->total_heat = w_sum(m->total_heat, h, "continuous cavity heat");
        size_t cur_rms = all_sig[pi * dim + m->kl_order + SLOT_RMS].fore;
        size_t cur_voi = all_sig[pi * dim + m->kl_order + SLOT_VOICING].fore;
        if (pi > 0 && cur_voi > (m->unit >> 1) && cur_rms > best_rms) {
            best_rms = cur_rms;
            voiced_k0 = m->cavity.prev2;
            voiced_k1 = k;
        }
        m->total_packets++;
    }
    if (voiced_k1 != NONE) m->seed_k0 = voiced_k0, m->seed_k1 = voiced_k1;
    else if (m->seed_k1 == NONE) m->seed_k0 = m->cavity.prev2, m->seed_k1 = m->cavity.prev1;

    free(all_sig), free(wt);
}

void wave_generate(WaveMedium *m, size_t *out, size_t n_out) {
    if (!n_out || !m->discovered) return;

    if (m->manifold.kind == WAVE_MANIFOLD_PORT) {
        for (size_t i = 0; i < n_out; i++) out[i] = wave_port_step(&m->ports, NONE, false);
        return;
    }

    if (m->manifold.kind == WAVE_MANIFOLD_FRAMED) {
        size_t W = m->manifold.p_row, F = m->manifold.p_frame, H = F / W;
        size_t n_frames = (n_out + F - 1) / F;
        size_t dim = m->cavity.dim;
        if (!m->cavity.n_modes) {
            memset(out, 0, n_out * sizeof *out);
            return;
        }
        /* Rank strong interior harmonic modes by occupancy; step deterministically through top modes
         * with constructive superposition of compatible neighbor mode (novel unseen synthesis!). */
        size_t *order = nought(m->cavity.n_modes, sizeof *order);
        for (size_t k = 0; k < m->cavity.n_modes; k++) order[k] = k;
        /* Partial selection of top modes needed (zero RNG, exact deterministic order). */
        size_t top_n = m->cavity.n_modes < WORD_PLACES ? m->cavity.n_modes : WORD_PLACES;
        for (size_t i = 0; i < top_n; i++) {
            size_t best = i;
            for (size_t j = i + 1; j < m->cavity.n_modes; j++)
                if (m->cavity.m_count[order[j]] > m->cavity.m_count[order[best]]) best = j;
            size_t tmp = order[i];
            order[i] = order[best], order[best] = tmp;
        }
        WavePair *p1 = nought(dim, sizeof *p1);
        WavePair *p2 = nought(dim, sizeof *p2);
        WavePair *sup = nought(dim, sizeof *sup);
        size_t *frame_buf = nought(F, sizeof *frame_buf);
        size_t *heats = nought(m->cavity.n_modes, sizeof *heats);

        for (size_t fi = 0; fi < n_frames; fi++) {
            size_t k1 = order[fi % top_n];
            wave_cavity_profile(&m->cavity, k1, p1);
            wave_cavity_scan(&m->cavity, p1, NULL, heats);
            size_t k2 = k1, best_h = NONE;
            for (size_t j = 0; j < top_n; j++) {
                size_t cand = order[j];
                if (cand != k1 && heats[cand] < best_h) best_h = heats[cand], k2 = cand;
            }
            wave_cavity_profile(&m->cavity, k2, p2);
            /* 3:1 constructive wave superposition between resonant mode k1 and compatible neighbor k2. */
            for (size_t c = 0; c < dim; c++) {
                size_t f_val = (p1[c].fore * STITCH_PASSES + p2[c].fore) / TLM_PORTS;
                sup[c] = wp_fore(f_val);
            }
            wave_tlm_upsample_lock(sup, m->cw, m->ch, W, H, m->coarse_stride, m->manifold.v_hi, WELL_COUNT, frame_buf);
            size_t off = fi * F;
            size_t copy_n = off + F <= n_out ? F : n_out - off;
            memcpy(out + off, frame_buf, copy_n * sizeof *out);
        }
        free(order), free(p1), free(p2), free(sup), free(frame_buf), free(heats);
        return;
    }

    /* WAVE_MANIFOLD_CONTINUOUS: autonomous vocal-tract mode trajectory + smooth sample-by-sample impedance slew! */
    if (!m->cavity.n_modes || !m->packet_len) {
        for (size_t i = 0; i < n_out; i++) out[i] = m->manifold.mid;
        return;
    }
    size_t n_packs = (n_out + m->packet_len - 1) / m->packet_len;
    size_t *seq = nought(n_packs, sizeof *seq);
    size_t k0 = m->seed_k0 != NONE ? m->seed_k0 : 0;
    size_t k1 = m->seed_k1 != NONE ? m->seed_k1 : 0;
    for (size_t pi = 0; pi < n_packs; pi++) {
        size_t k2 = wave_cavity_step_free(&m->cavity, k0, k1);
        seq[pi] = k2;
        k0 = k1, k1 = k2;
    }
    wave_synth_mode_seq(m, seq, n_packs, out, n_out);
    free(seq);
}

void wave_repair_frame_hole(WaveMedium *m, const size_t *frame, size_t r0, size_t r1, size_t c0, size_t c1, size_t *out) {
    size_t W = m->manifold.p_row, F = m->manifold.p_frame, H = F / W;
    memcpy(out, frame, F * sizeof *out);
    if (!m->cavity.n_modes) return;

    size_t st = m->coarse_stride, cw = m->cw, ch = m->ch, dim = cw * ch;
    WavePair *cf = nought(dim, sizeof *cf);
    wave_coarsen_2d(frame, W, H, st, cf);

    size_t cr0 = r0 / st, cr1 = (r1 + st - 1) / st;
    size_t cc0 = c0 / st, cc1 = (c1 + st - 1) / st;
    size_t *wt = nought(dim, sizeof *wt);
    for (size_t r = 0; r < ch; r++) {
        for (size_t c = 0; c < cw; c++) {
            if (r >= cr0 && r < cr1 && c >= cc0 && c < cc1) {
                wt[r * cw + c] = 0; /* masked hole */
            } else {
                bool rim = (r + 1 >= cr0 && r <= cr1 && c + 1 >= cc0 && c <= cc1);
                wt[r * cw + c] = rim ? STITCH_PASSES : 1;
            }
        }
    }

    /* Parallel rim-weighted cavity resonance scan (runs on RTX 4080 SUPER when card attached!). */
    size_t *heats = nought(m->cavity.n_modes, sizeof *heats);
    wave_cavity_scan(&m->cavity, cf, wt, heats);
    size_t best_k = 0, best_h = NONE;
    for (size_t k = 0; k < m->cavity.n_modes; k++)
        if (heats[k] < best_h) best_h = heats[k], best_k = k;

    WavePair *prof = nought(dim, sizeof *prof);
    wave_cavity_profile(&m->cavity, best_k, prof);
    size_t *cav_full = nought(F, sizeof *cav_full);
    wave_tlm_upsample_lock(prof, cw, ch, W, H, st, m->manifold.v_hi, 1, cav_full);

    for (size_t r = r0; r < r1; r++)
        for (size_t c = c0; c < c1; c++) out[r * W + c] = cav_full[r * W + c];

    /* 2D Huygens-TLM harmonic stitching of the cavity wave to the intact boundary rim. */
    size_t *nxt = nought(F, sizeof *nxt);
    for (size_t iter = 0; iter < STITCH_PASSES; iter++) {
        memcpy(nxt, out, F * sizeof *nxt);
        for (size_t r = r0; r < r1; r++) {
            if (!r || r + 1 >= H) continue;
            for (size_t c = c0; c < c1; c++) {
                if (!c || c + 1 >= W) continue;
                size_t p = r * W + c;
                size_t nb = (out[p - 1] + out[p + 1] + out[p - W] + out[p + W]) / TLM_PORTS;
                nxt[p] = (cav_full[p] * STITCH_PASSES + nb) / TLM_PORTS;
            }
        }
        memcpy(out, nxt, F * sizeof *out);
    }

    free(nxt), free(cav_full), free(prof), free(heats), free(wt), free(cf);
}
