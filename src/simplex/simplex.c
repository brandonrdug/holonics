/* simplex.c: Dynamic Bit-Sliced Simplicial Wave-Digital Complex (simplex.h). */
#include "simplex/simplex.h"

#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------- */
/* Dynamic Topological Bit-Field Operations (SPAN_PLACES simplices per word)  */
/* -------------------------------------------------------------------------- */

static void bf_grow(BitField *b, size_t n_bits) {
    size_t need = (n_bits + SPAN_PLACES - 1) / SPAN_PLACES;
    if (!need) need = 1;
    if (need > b->cap) {
        size_t old_cap = b->cap, new_cap = room_past(need);
        b->w = resized(b->w, new_cap, sizeof *b->w);
        memset(b->w + old_cap, 0, (new_cap - old_cap) * sizeof *b->w);
        b->cap = new_cap;
    }
    if (need > b->words) {
        memset(b->w + b->words, 0, (need - b->words) * sizeof *b->w);
        b->words = need;
    }
}

static void bf_clear(BitField *b) {
    if (b->words) memset(b->w, 0, b->words * sizeof *b->w);
}

static void bf_set(BitField *b, size_t idx) {
    bf_grow(b, idx + 1);
    b->w[idx / SPAN_PLACES] |= ((span)1 << (idx % SPAN_PLACES));
}

static void bf_free(BitField *b) {
    free(b->w);
    b->w = NULL, b->words = 0, b->cap = 0;
}

/* -------------------------------------------------------------------------- */
/* Exact L1-Unitary Wave-Digital Scattering at One Vertex                     */
/* -------------------------------------------------------------------------- */

void simplex_scatter_vertex(const RegPair *arriving, const size_t *G, size_t k,
                            Owed *rem_ref, Owed *rem_tx, RegPair *out, size_t *heat) {
    for (size_t i = 0; i < k; i++) out[i] = rpair_zero();
    size_t total_g = 0;
    for (size_t i = 0; i < k; i++) HELD_ADD(&total_g, total_g, G[i], "vertex total conductance");
    if (!total_g || !k) return;

    size_t *other_w = nought(k, sizeof *other_w);
    size_t *shares = nought(k, sizeof *shares);

    for (size_t i = 0; i < k; i++) {
        size_t af = arriving[i].fore, ab = arriving[i].back;
        size_t h0 = 0;
        medium_meet(&af, &ab, &h0);
        if (heat) HELD_ADD(heat, *heat, h0, "scattering heat");
        size_t mag = af + ab;
        if (!mag) continue;
        bool is_fore = af > 0;
        size_t gi = G[i], g_rest = total_g - gi;

        size_t r_mag = 0, t_mag = 0;
        bool invert = false;
        if (!g_rest) {
            r_mag = mag;
        } else {
            size_t diff = gi >= g_rest ? gi - g_rest : g_rest - gi;
            invert = gi < g_rest;
            size_t split_w[] = {diff, total_g - diff};
            size_t split_got[] = {0, 0};
            medium_deal(split_got, mag, split_w, rem_ref + (i + i), sizeof split_w / sizeof *split_w);
            r_mag = split_got[0], t_mag = split_got[1];
        }

        if (r_mag) {
            RegPair pkt = (is_fore == invert) ? (RegPair){0, r_mag} : (RegPair){r_mag, 0};
            size_t h1 = 0;
            out[i] = rpair_add(out[i], pkt, &h1);
            if (heat) HELD_ADD(heat, *heat, h1, "scattering reflection heat");
        }

        if (t_mag && g_rest) {
            for (size_t j = 0; j < k; j++) other_w[j] = (j == i) ? 0 : G[j], shares[j] = 0;
            medium_deal(shares, t_mag, other_w, rem_tx + i * k, k);
            for (size_t j = 0; j < k; j++) {
                if (!shares[j]) continue;
                RegPair pkt = is_fore ? (RegPair){shares[j], 0} : (RegPair){0, shares[j]};
                size_t h2 = 0;
                out[j] = rpair_add(out[j], pkt, &h2);
                if (heat) HELD_ADD(heat, *heat, h2, "scattering transmit heat");
            }
        }
    }

    free(other_w);
    free(shares);
}

/* -------------------------------------------------------------------------- */
/* Dynamic Pool & Edge Helpers (Zero Fixed Caps)                              */
/* -------------------------------------------------------------------------- */

static size_t new_vertex(Simplex *s, size_t kind, size_t depth) {
    size_t idx = s->n_v++;
    if (s->n_v > s->v_cap) {
        size_t old_cap = s->v_cap, new_cap = room_past(s->n_v);
        s->v = resized(s->v, new_cap, sizeof *s->v);
        s->v_depth = resized(s->v_depth, new_cap, sizeof *s->v_depth);
        s->v_wave = resized(s->v_wave, new_cap, sizeof *s->v_wave);
        s->prev_wave = resized(s->prev_wave, new_cap, sizeof *s->prev_wave);
        s->v_eoff = resized(s->v_eoff, new_cap, sizeof *s->v_eoff);
        s->v_elen = resized(s->v_elen, new_cap, sizeof *s->v_elen);
        memset(s->v + old_cap, 0, (new_cap - old_cap) * sizeof *s->v);
        memset(s->v_depth + old_cap, 0, (new_cap - old_cap) * sizeof *s->v_depth);
        memset(s->v_wave + old_cap, 0, (new_cap - old_cap) * sizeof *s->v_wave);
        memset(s->prev_wave + old_cap, 0, (new_cap - old_cap) * sizeof *s->prev_wave);
        memset(s->v_eoff + old_cap, 0, (new_cap - old_cap) * sizeof *s->v_eoff);
        memset(s->v_elen + old_cap, 0, (new_cap - old_cap) * sizeof *s->v_elen);
        s->v_cap = new_cap;
    }
    s->v[idx] = (Vertex){.kind = kind, .depth = depth, .merged = idx, .u0_head = NONE};
    s->v_depth[idx] = depth;
    bf_grow(&s->act_v, s->n_v);
    bf_grow(&s->prev_act_v, s->n_v);
    bf_grow(&s->switched_v, s->n_v);
    s->card_dirty = true;
    return idx;
}

static size_t edge_pool_alloc(Simplex *s, size_t need) {
    size_t off = s->n_edges;
    HELD_ADD(&s->n_edges, s->n_edges, need, "simplex edge pool");
    if (s->n_edges > s->edge_cap) {
        size_t old_cap = s->edge_cap, new_cap = room_past(s->n_edges);
        s->e_dst = resized(s->e_dst, new_cap, sizeof *s->e_dst);
        s->e_g = resized(s->e_g, new_cap, sizeof *s->e_g);
        s->e_rf = resized(s->e_rf, new_cap, sizeof *s->e_rf);
        s->e_rb = resized(s->e_rb, new_cap, sizeof *s->e_rb);
        memset(s->e_dst + old_cap, 0, (new_cap - old_cap) * sizeof *s->e_dst);
        memset(s->e_g + old_cap, 0, (new_cap - old_cap) * sizeof *s->e_g);
        memset(s->e_rf + old_cap, 0, (new_cap - old_cap) * sizeof *s->e_rf);
        memset(s->e_rb + old_cap, 0, (new_cap - old_cap) * sizeof *s->e_rb);
        s->edge_cap = new_cap;
    }
    s->card_dirty = true;
    return off;
}

static size_t vertex_ensure_edge(Simplex *s, size_t v, size_t dst, size_t init_g) {
    Vertex *vv = &s->v[v];
    for (size_t i = 0; i < vv->edge_len; i++) {
        size_t e = vv->edge_off + i;
        if (s->e_dst[e] == dst) return e;
    }
    if (vv->edge_len == vv->edge_cap) {
        size_t ncap = room_past(vv->edge_len + 1);
        size_t noff = edge_pool_alloc(s, ncap);
        vv = &s->v[v];
        for (size_t i = 0; i < vv->edge_len; i++) {
            size_t oe = vv->edge_off + i, ne = noff + i;
            s->e_dst[ne] = s->e_dst[oe];
            s->e_g[ne] = s->e_g[oe];
            s->e_rf[ne] = s->e_rf[oe];
            s->e_rb[ne] = s->e_rb[oe];
        }
        vv->edge_off = noff;
        vv->edge_cap = ncap;
        s->v_eoff[v] = noff;
    }
    size_t e = vv->edge_off + vv->edge_len++;
    s->v_elen[v] = vv->edge_len;
    s->e_dst[e] = dst;
    s->e_g[e] = init_g;
    s->e_rf[e] = 0;
    s->e_rb[e] = 0;
    s->card_dirty = true;
    return e;
}

static size_t vertex_find_edge(const Simplex *s, size_t v, size_t dst) {
    const Vertex *vv = &s->v[v];
    for (size_t i = 0; i < vv->edge_len; i++) {
        size_t e = vv->edge_off + i;
        if (s->e_dst[e] == dst) return e;
    }
    return NONE;
}

static void active_push_unique(Simplex *s, size_t cv, size_t wave) {
    if (!wave) return;
    if (!bf_has(&s->act_v, cv)) {
        bf_set(&s->act_v, cv);
        size_t idx = s->act_len++;
        if (s->act_len > s->act_cap) {
            size_t ncap = room_past(s->act_len);
            s->act_list = resized(s->act_list, ncap, sizeof *s->act_list);
            s->act_share = resized(s->act_share, ncap, sizeof *s->act_share);
            s->act_cap = ncap;
        }
        s->act_list[idx] = cv;
        s->v_wave[cv] = wave;
    }
}

/* -------------------------------------------------------------------------- */
/* Card Buffer Sync (Resident Device Pools)                                   */
/* -------------------------------------------------------------------------- */

static void card_release_bufs(Simplex *s) {
    if (!s->card || !s->d_v_cap) return;
    card_free(s->card, s->d_prev_bf);
    card_free(s->card, s->d_act_bf);
    card_free(s->card, s->d_prev_wave);
    card_free(s->card, s->d_v_wave);
    card_free(s->card, s->d_f_u0);
    card_free(s->card, s->d_f_u1);
    card_free(s->card, s->d_f_tgt);
    card_free(s->card, s->d_f_out);
    card_free(s->card, s->d_act_list);
    card_free(s->card, s->d_act_share);
    card_free(s->card, s->d_v_eoff);
    card_free(s->card, s->d_v_elen);
    card_free(s->card, s->d_e_dst);
    card_free(s->card, s->d_e_g);
    card_free(s->card, s->d_drives);
    s->d_v_cap = s->d_f_cap = s->d_e_cap = s->d_p_cap = s->d_bf_cap = 0;
}

static void card_sync(Simplex *s) {
    if (!s->card) return;
    size_t v_need = s->n_v ? s->n_v : 1;
    size_t f_need = s->n_faces ? s->n_faces : 1;
    size_t e_need = s->n_edges ? s->n_edges : 1;
    size_t p_need = s->n_ports ? s->n_ports : 1;
    size_t bf_need = s->act_v.words ? s->act_v.words : 1;

    if (v_need > s->d_v_cap || f_need > s->d_f_cap || e_need > s->d_e_cap || p_need > s->d_p_cap || bf_need > s->d_bf_cap) {
        card_release_bufs(s);
        s->d_v_cap = room_past(v_need);
        s->d_f_cap = room_past(f_need);
        s->d_e_cap = room_past(e_need);
        s->d_p_cap = room_past(p_need);
        s->d_bf_cap = room_past(bf_need);
        s->d_prev_bf = card_alloc(s->card, s->d_bf_cap * sizeof(span));
        s->d_act_bf = card_alloc(s->card, s->d_bf_cap * sizeof(span));
        s->d_prev_wave = card_alloc(s->card, s->d_v_cap * sizeof(size_t));
        s->d_v_wave = card_alloc(s->card, s->d_v_cap * sizeof(size_t));
        s->d_f_u0 = card_alloc(s->card, s->d_f_cap * sizeof(size_t));
        s->d_f_u1 = card_alloc(s->card, s->d_f_cap * sizeof(size_t));
        s->d_f_tgt = card_alloc(s->card, s->d_f_cap * sizeof(size_t));
        s->d_f_out = card_alloc(s->card, s->d_f_cap * sizeof(size_t));
        s->d_act_list = card_alloc(s->card, s->d_v_cap * sizeof(size_t));
        s->d_act_share = card_alloc(s->card, s->d_v_cap * sizeof(size_t));
        s->d_v_eoff = card_alloc(s->card, s->d_v_cap * sizeof(size_t));
        s->d_v_elen = card_alloc(s->card, s->d_v_cap * sizeof(size_t));
        s->d_e_dst = card_alloc(s->card, s->d_e_cap * sizeof(size_t));
        s->d_e_g = card_alloc(s->card, s->d_e_cap * sizeof(size_t));
        s->d_drives = card_alloc(s->card, s->d_p_cap * sizeof(size_t));
        s->card_dirty = true;
    }
    if (s->card_dirty) {
        if (s->n_v) {
            card_put(s->card, s->d_v_eoff, s->v_eoff, s->n_v * sizeof(size_t));
            card_put(s->card, s->d_v_elen, s->v_elen, s->n_v * sizeof(size_t));
        }
        if (s->n_edges) {
            card_put(s->card, s->d_e_dst, s->e_dst, s->n_edges * sizeof(size_t));
            card_put(s->card, s->d_e_g, s->e_g, s->n_edges * sizeof(size_t));
        }
        if (s->n_faces) {
            for (size_t f = 0; f < s->n_faces; f++) {
                s->f_u0[f] = simplex_canon(s, s->face[f].u0);
                s->f_u1[f] = simplex_canon(s, s->face[f].u1);
                s->f_tgt[f] = simplex_canon(s, s->face[f].target);
            }
            card_put(s->card, s->d_f_u0, s->f_u0, s->n_faces * sizeof(size_t));
            card_put(s->card, s->d_f_u1, s->f_u1, s->n_faces * sizeof(size_t));
            card_put(s->card, s->d_f_tgt, s->f_tgt, s->n_faces * sizeof(size_t));
        }
        s->card_dirty = false;
    }
}

static SimplexOps make_ops(const Simplex *s) {
    return (SimplexOps){
        .n_faces = s->n_faces, .n_ports = s->n_ports, .n_act = s->act_len, .bf_words = s->act_v.words,
        .prev_bf = s->d_prev_bf, .act_bf = s->d_act_bf,
        .prev_wave = s->d_prev_wave, .v_wave = s->d_v_wave,
        .f_u0 = s->d_f_u0, .f_u1 = s->d_f_u1,
        .f_tgt = s->d_f_tgt, .f_out = s->d_f_out,
        .act_list = s->d_act_list, .act_share = s->d_act_share, .v_eoff = s->d_v_eoff,
        .v_elen = s->d_v_elen, .e_dst = s->d_e_dst,
        .e_g = s->d_e_g, .drives = s->d_drives,
    };
}

/* -------------------------------------------------------------------------- */
/* Lifecycle & Topology Construction                                          */
/* -------------------------------------------------------------------------- */

void simplex_init(Simplex *s, Crew *crew, Card *card) {
    memset(s, 0, sizeof *s);
    s->unit_pulse = SPAN_PLACES;
    s->crew = crew;
    s->card = card;
    if (card) card_load(card, "simplex", simplex_lanes);
    s->card_dirty = true;
}

void simplex_free(Simplex *s) {
    card_release_bufs(s);
    free(s->port_sym);
    free(s->port_v);
    free(s->port_owed);
    free(s->v);
    free(s->v_depth);
    free(s->v_wave);
    free(s->prev_wave);
    free(s->e_dst);
    free(s->e_g);
    free(s->e_rf);
    free(s->e_rb);
    free(s->v_eoff);
    free(s->v_elen);
    free(s->face);
    free(s->f_u0);
    free(s->f_u1);
    free(s->f_tgt);
    free(s->cycle);
    bf_free(&s->act_v);
    bf_free(&s->prev_act_v);
    bf_free(&s->switched_v);
    free(s->act_list);
    free(s->act_share);
    free(s->prev_list);
    free(s->drives);
    free(s->flow);
    memset(s, 0, sizeof *s);
}

void simplex_reset_wave(Simplex *s) {
    bf_clear(&s->act_v);
    bf_clear(&s->prev_act_v);
    bf_clear(&s->switched_v);
    if (s->n_v) {
        memset(s->v_wave, 0, s->n_v * sizeof *s->v_wave);
        memset(s->prev_wave, 0, s->n_v * sizeof *s->prev_wave);
    }
    if (s->n_ports) memset(s->port_owed, 0, s->n_ports * sizeof *s->port_owed);
    s->act_len = 0;
    s->prev_len = 0;
}

size_t simplex_canon(const Simplex *s, size_t v) {
    while (s->v[v].merged != v) v = s->v[v].merged;
    return v;
}

size_t simplex_ensure_port(Simplex *s, size_t sym) {
    for (size_t p = 0; p < s->n_ports; p++)
        if (s->port_sym[p] == sym) return p;
    size_t p = s->n_ports++;
    if (s->n_ports > s->port_cap) {
        size_t old_cap = s->port_cap, new_cap = room_past(s->n_ports);
        s->port_sym = resized(s->port_sym, new_cap, sizeof *s->port_sym);
        s->port_v = resized(s->port_v, new_cap, sizeof *s->port_v);
        s->port_owed = resized(s->port_owed, new_cap, sizeof *s->port_owed);
        memset(s->port_owed + old_cap, 0, (new_cap - old_cap) * sizeof *s->port_owed);
        s->port_cap = new_cap;
    }
    size_t vp = new_vertex(s, V_PORT, 0);
    s->port_sym[p] = sym;
    s->port_v[p] = vp;
    s->port_owed[p] = (Owed){0, 0};
    if (s->n_ports > s->scratch_ports) {
        size_t ncap = room_past(s->n_ports);
        s->drives = resized(s->drives, ncap, sizeof *s->drives);
        s->flow = resized(s->flow, ncap, sizeof *s->flow);
        s->scratch_ports = ncap;
    }
    s->card_dirty = true;
    return p;
}

size_t simplex_add_cycle_vertex(Simplex *s) {
    size_t vc = new_vertex(s, V_CYCLE, 0);
    size_t idx = s->n_cycles++;
    s->cycle = room_for(s->cycle, &s->cycle_cap, s->n_cycles, sizeof *s->cycle);
    s->cycle[idx] = vc;
    return vc;
}

static size_t face_find(const Simplex *s, size_t cu0, size_t cu1) {
    for (size_t f = s->v[cu0].u0_head; f != NONE; f = s->face[f].next_u0)
        if (simplex_canon(s, s->face[f].u1) == cu1) return f;
    return NONE;
}

static size_t face_append(Simplex *s, size_t cu0, size_t cu1, size_t target) {
    size_t f = s->n_faces++;
    if (s->n_faces > s->face_cap) {
        size_t new_cap = room_past(s->n_faces);
        s->face = resized(s->face, new_cap, sizeof *s->face);
        s->f_u0 = resized(s->f_u0, new_cap, sizeof *s->f_u0);
        s->f_u1 = resized(s->f_u1, new_cap, sizeof *s->f_u1);
        s->f_tgt = resized(s->f_tgt, new_cap, sizeof *s->f_tgt);
        s->face_cap = new_cap;
    }
    s->face[f] = (Face){.u0 = cu0, .u1 = cu1, .target = target, .next_u0 = s->v[cu0].u0_head};
    s->v[cu0].u0_head = f;
    s->births++;
    s->card_dirty = true;
    return f;
}

size_t simplex_add_face_to(Simplex *s, size_t u0, size_t u1, size_t target) {
    size_t cu0 = simplex_canon(s, u0), cu1 = simplex_canon(s, u1), ct = simplex_canon(s, target);
    size_t f = face_find(s, cu0, cu1);
    if (f != NONE) return simplex_canon(s, s->face[f].target);
    (void)face_append(s, cu0, cu1, ct);
    return ct;
}

static size_t ensure_face_dual(Simplex *s, size_t u0, size_t u1) {
    size_t cu0 = simplex_canon(s, u0), cu1 = simplex_canon(s, u1);
    size_t f = face_find(s, cu0, cu1);
    if (f != NONE) return simplex_canon(s, s->face[f].target);
    size_t d0 = s->v[cu0].depth, d1 = s->v[cu1].depth;
    size_t vd = new_vertex(s, V_FACE, (d0 > d1 ? d0 : d1) + 1);
    (void)face_append(s, cu0, cu1, vd);
    return vd;
}

void simplex_excite_vertex(Simplex *s, size_t v) {
    size_t cv = simplex_canon(s, v);
    active_push_unique(s, cv, s->unit_pulse);
}

/* -------------------------------------------------------------------------- */
/* Multi-Hop Propagation Across Closed Cycles & K_2 Dynamic Bit-Fields        */
/* -------------------------------------------------------------------------- */

static void propagate_hop(Simplex *s) {
    /* 1. Closed 1-cycles (Hodge curl modes): persist unless switched into another cycle vertex by a 2-simplex. */
    if (s->n_cycles) {
        bf_clear(&s->switched_v);
        for (size_t i = 0; i < s->prev_len; i++) {
            size_t cu0 = simplex_canon(s, s->prev_list[i]);
            if (s->v[cu0].kind != V_CYCLE) continue;
            for (size_t f = s->v[cu0].u0_head; f != NONE; f = s->face[f].next_u0) {
                size_t cu1 = simplex_canon(s, s->face[f].u1);
                size_t ct = simplex_canon(s, s->face[f].target);
                if (s->v[ct].kind == V_CYCLE && bf_has(&s->act_v, cu1))
                    bf_set(&s->switched_v, cu0);
            }
        }
        for (size_t i = 0; i < s->n_cycles; i++) {
            size_t cu = simplex_canon(s, s->cycle[i]);
            if (bf_has(&s->prev_act_v, cu) && !bf_has(&s->switched_v, cu))
                active_push_unique(s, cu, s->prev_wave[cu]);
        }
    }

    /* 2. 2-simplex bit-field coincidences: GPU parallel lane-per-face or O(prev_active_degree) CPU sweep. */
    if (s->card && s->n_faces) {
        card_sync(s);
        card_put(s->card, s->d_prev_bf, s->prev_act_v.w, s->prev_act_v.words * sizeof(span));
        card_put(s->card, s->d_prev_wave, s->prev_wave, s->n_v * sizeof(size_t));
        size_t *fout = nought(s->n_faces, sizeof *fout);
        bool changed = true;
        while (changed) {
            changed = false;
            card_put(s->card, s->d_act_bf, s->act_v.w, s->act_v.words * sizeof(span));
            card_put(s->card, s->d_v_wave, s->v_wave, s->n_v * sizeof(size_t));
            SimplexOps ops = make_ops(s);
            void *args[] = {&ops};
            card_run(s->card, "simplex_propagate_faces", s->n_faces, args);
            card_get(s->card, fout, s->d_f_out, s->n_faces * sizeof(size_t));
            for (size_t f = 0; f < s->n_faces; f++) {
                if (!fout[f]) continue;
                size_t cd = simplex_canon(s, s->face[f].target);
                if (!bf_has(&s->act_v, cd)) {
                    active_push_unique(s, cd, fout[f]);
                    changed = true;
                }
            }
        }
        free(fout);
        return;
    }

    /* CPU O(prev_active_degree) propagation: each precursor u0 in prev_list has bounded fanout <= n_ports! */
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t i = 0; i < s->prev_len; i++) {
            size_t cu0 = simplex_canon(s, s->prev_list[i]);
            size_t w0 = s->prev_wave[cu0];
            if (!w0) continue;
            for (size_t f = s->v[cu0].u0_head; f != NONE; f = s->face[f].next_u0) {
                size_t cu1 = simplex_canon(s, s->face[f].u1);
                if (!bf_has(&s->act_v, cu1)) continue;
                size_t cd = simplex_canon(s, s->face[f].target);
                if (bf_has(&s->act_v, cd)) continue;
                size_t w1 = s->v_wave[cu1];
                size_t c = w0 < w1 ? w0 : w1;
                if (c) {
                    active_push_unique(s, cd, c);
                    changed = true;
                }
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Conserved Boundary Scattering (CPU / Multi-Core / GPU Bit-Identical)       */
/* -------------------------------------------------------------------------- */

static void sort_ports_desc(size_t *ord, size_t *tmp, const size_t *v, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    sort_ports_desc(ord, tmp, v, mid);
    sort_ports_desc(ord + mid, tmp + mid, v, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) {
        bool left = v[ord[i]] > v[ord[j]] || (v[ord[i]] == v[ord[j]] && ord[i] < ord[j]);
        tmp[k++] = left ? ord[i++] : ord[j++];
    }
    while (i < mid) tmp[k++] = ord[i++];
    while (j < n) tmp[k++] = ord[j++];
    memcpy(ord, tmp, n * sizeof *ord);
}

static bool act_desc_less(const Simplex *s, size_t a, size_t b) {
    if (s->v_depth[a] != s->v_depth[b]) return s->v_depth[a] > s->v_depth[b];
    return a < b;
}

static void sort_act_desc(const Simplex *s, size_t *a, size_t *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    sort_act_desc(s, a, tmp, mid);
    sort_act_desc(s, a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = act_desc_less(s, a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

void simplex_scatter_to_ports(Simplex *s) {
    size_t np = s->n_ports;
    if (!np) return;
    memset(s->drives, 0, np * sizeof *s->drives);
    size_t U = s->unit_pulse;

    /* Compute conserved multi-scale impedance shares from deepest active compound simplex down to 0-simplices. */
    if (s->act_len) {
        size_t *ord = nought(s->act_len, sizeof *ord), *tmp = nought(s->act_len, sizeof *tmp);
        memcpy(ord, s->act_list, s->act_len * sizeof *ord);
        sort_act_desc(s, ord, tmp, s->act_len);
        memcpy(s->act_list, ord, s->act_len * sizeof *ord);
        free(ord), free(tmp);

        size_t rem_wave = U * U;
        for (size_t i = 0; i < s->act_len; i++) {
            size_t cv = s->act_list[i], wv = s->v_wave[cv];
            size_t off = s->v_eoff[cv], len = s->v_elen[cv];
            s->act_share[i] = 0;
            if (!rem_wave || !wv || !len) continue;
            size_t tot_g = 0;
            for (size_t e = off; e < off + len; e++) HELD_ADD(&tot_g, tot_g, s->e_g[e], "vertex sum G");
            if (!tot_g) continue;
            size_t take = (rem_wave * tot_g) / (tot_g + len);
            rem_wave -= take;
            s->act_share[i] = take;
        }
    }

    if (s->card && s->act_len) {
        card_sync(s);
        card_put(s->card, s->d_act_list, s->act_list, s->act_len * sizeof(size_t));
        card_put(s->card, s->d_act_share, s->act_share, s->act_len * sizeof(size_t));
        SimplexOps ops = make_ops(s);
        void *args[] = {&ops};
        card_run(s->card, "simplex_scatter_ports", np, args);
        card_get(s->card, s->drives, s->d_drives, np * sizeof(size_t));
    } else {
        for (size_t i = 0; i < s->act_len; i++) {
            size_t take = s->act_share[i];
            if (!take) continue;
            size_t cv = s->act_list[i], off = s->v_eoff[cv], len = s->v_elen[cv];
            size_t tot_g = 0;
            for (size_t e = off; e < off + len; e++) HELD_ADD(&tot_g, tot_g, s->e_g[e], "vertex sum G");
            if (!tot_g) continue;
            for (size_t e = off; e < off + len; e++) {
                size_t p = s->e_dst[e];
                if (p >= np) continue;
                size_t share = (take * s->e_g[e]) / tot_g;
                HELD_ADD(&s->drives[p], s->drives[p], share, "port drive sum");
            }
        }
    }

    size_t tot_d = 0;
    for (size_t p = 0; p < np; p++) HELD_ADD(&tot_d, tot_d, s->drives[p], "total port drives");
    if (!tot_d) {
        size_t base = U / np, rem = U % np;
        for (size_t p = 0; p < np; p++) s->flow[p] = base + (p < rem ? 1 : 0);
        return;
    }
    size_t given = 0;
    for (size_t p = 0; p < np; p++) {
        size_t prod;
        if (ckd_mul(&prod, s->drives[p], U)) {
            Count a = {0}, b = {0}, pr = {0}, td = {0}, quo = {0}, rm = {0};
            count_of(&a, s->drives[p]), count_of(&b, U), count_of(&td, tot_d);
            count_multiply(&pr, &a, &b), count_divide(&quo, &rm, &pr, &td);
            s->flow[p] = quo.n ? (size_t)quo.limb[0] : 0;
            count_free(&a), count_free(&b), count_free(&pr), count_free(&td), count_free(&quo), count_free(&rm);
        } else {
            s->flow[p] = prod / tot_d;
        }
        HELD_ADD(&given, given, s->flow[p], "conserved flow sum");
    }
    size_t rem = U - given;
    if (rem) {
        size_t *ord = nought(np, sizeof *ord), *tmp = nought(np, sizeof *tmp);
        for (size_t p = 0; p < np; p++) ord[p] = p;
        sort_ports_desc(ord, tmp, s->drives, np);
        for (size_t r = 0; r < rem; r++) s->flow[ord[r % np]]++;
        free(ord), free(tmp);
    }
}

/* -------------------------------------------------------------------------- */
/* Multi-Core Adjoint Return & Anisotropic Morphogenesis                      */
/* -------------------------------------------------------------------------- */

typedef struct {
    Simplex *s;
    size_t y, py;
} ReturnCtx;

static void return_part(void *ctx, size_t core, size_t from, size_t to) {
    (void)core;
    ReturnCtx *rc = ctx;
    Simplex *s = rc->s;
    size_t U = s->unit_pulse, y = rc->y, py = rc->py;
    for (size_t i = from; i < to; i++) {
        size_t cv = s->act_list[i];
        s->v[cv].visits++;
        size_t off = s->v_eoff[cv], len = s->v_elen[cv];
        RegPair adj_sum = rpair_zero();
        for (size_t e = off; e < off + len; e++) {
            size_t p = s->e_dst[e];
            RegPair d = (p == y) ? (RegPair){U - py, 0} : (RegPair){0, s->flow[p]};
            if (!d.fore && !d.back) continue;
            size_t h_adj = 0;
            adj_sum = rpair_add(adj_sum, d, &h_adj);
            HELD_ADD(&s->v[cv].heat, s->v[cv].heat, h_adj, "vertex adjoint heat");
            size_t tf = s->e_rf[e] + d.fore, tb = s->e_rb[e] + d.back, h_rem = 0;
            medium_meet(&tf, &tb, &h_rem);
            HELD_ADD(&s->v[cv].heat, s->v[cv].heat, h_rem, "vertex remainder heat");
            if (tf >= U) {
                HELD_ADD(&s->e_g[e], s->e_g[e], tf / U, "edge conductance growth");
                tf %= U;
            } else if (tb >= U) {
                size_t drop = tb / U;
                s->e_g[e] = s->e_g[e] > drop + 1 ? s->e_g[e] - drop : 1;
                tb %= U;
            }
            s->e_rf[e] = tf;
            s->e_rb[e] = tb;
        }
    }
}

static bool prec_less(const Simplex *s, size_t a, size_t b) {
    if (s->v[a].depth != s->v[b].depth) return s->v[a].depth < s->v[b].depth;
    if (s->v[a].heat != s->v[b].heat) return s->v[a].heat > s->v[b].heat;
    return a < b;
}

static void sort_prec(const Simplex *s, size_t *a, size_t *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    sort_prec(s, a, tmp, mid);
    sort_prec(s, a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = prec_less(s, a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

/* -------------------------------------------------------------------------- */
/* The ONE Unified Dynamical Step (`simplex_step`)                            */
/* -------------------------------------------------------------------------- */

size_t simplex_step(Simplex *s, size_t world_sym) {
    bool listening = (world_sym != NONE);
    size_t U = s->unit_pulse;

    simplex_scatter_to_ports(s);
    size_t best_p = NONE;
    for (size_t p = 0; p < s->n_ports; p++)
        if (best_p == NONE || s->flow[p] > s->flow[best_p]) best_p = p;

    size_t y = NONE, emitted = NONE;
    if (listening) {
        size_t old_ports = s->n_ports;
        y = simplex_ensure_port(s, world_sym);
        if (s->n_ports > old_ports) s->flow[y] = 0, s->drives[y] = 0;
        size_t py = s->flow[y];
        emitted = best_p != NONE ? s->port_sym[best_p] : NONE;

        if (s->steps) {
            s->heard++;
            if (best_p == y) s->hits++;
            HELD_ADD(&s->captured_flow, s->captured_flow, py, "captured flow");
        }

        /* 1. Physarum flux thickening (+1 on traversed contact cv -> y) before parallel adjoint return sweep. */
        for (size_t i = 0; i < s->act_len; i++) {
            size_t cv = s->act_list[i];
            size_t e = vertex_find_edge(s, cv, y);
            if (e == NONE) (void)vertex_ensure_edge(s, cv, y, 1);
            else HELD_ADD(&s->e_g[e], s->e_g[e], 1, "physarum flux thickening");
        }
        /* 2. Parallel adjoint return wave remodeling & annihilation heat accumulation across active vertices. */
        if (s->act_len) {
            ReturnCtx rc = {s, y, py};
            if (s->crew && s->act_len > 1) crew_run(s->crew, s->act_len, return_part, &rc);
            else return_part(&rc, 0, 0, s->act_len);
            s->card_dirty = true;
        }

        /* 3. Anisotropic 2-simplex birth: 1 face per unresolved miss along active precursor + current arrival port. */
        if (best_p != y && s->prev_len && s->act_len) {
            size_t u1 = NONE;
            for (size_t i = 0; i < s->act_len; i++) {
                size_t cv = s->act_list[i];
                if (s->v[cv].kind == V_PORT) {
                    u1 = cv;
                    break;
                }
            }
            if (u1 != NONE) {
                size_t *prec = nought(s->prev_len, sizeof *prec), *tmp = nought(s->prev_len, sizeof *tmp);
                size_t np = 0;
                for (size_t i = 0; i < s->prev_len; i++) {
                    size_t cu = simplex_canon(s, s->prev_list[i]);
                    bool dup = false;
                    for (size_t j = 0; j < np; j++)
                        if (prec[j] == cu) {
                            dup = true;
                            break;
                        }
                    if (!dup) prec[np++] = cu;
                }
                sort_prec(s, prec, tmp, np);
                for (size_t i = 0; i < np; i++) {
                    size_t cu0 = prec[i];
                    if (face_find(s, cu0, u1) == NONE) {
                        size_t vd = ensure_face_dual(s, cu0, u1);
                        (void)vertex_ensure_edge(s, vd, y, 1);
                        s->v[vd].visits = 1;
                        break;
                    }
                }
                free(prec), free(tmp);
            }
        }
    } else {
        /* Boundary-free (P_ext == 0): exact carried-remainder herding via medium_deal (zero arbitrary leak!). */
        if (!s->n_ports) return NONE;
        size_t *got = nought(s->n_ports, sizeof *got);
        medium_deal(got, 1, s->flow, s->port_owed, s->n_ports);
        for (size_t p = 0; p < s->n_ports; p++)
            if (got[p]) {
                y = p;
                break;
            }
        free(got);
        if (y == NONE) y = 0;
        emitted = s->port_sym[y];
    }

    /* Advance 1 hop: current active topological bit-field becomes prev_act_v; arrival excites port_v[y] & propagates! */
    bf_grow(&s->prev_act_v, s->n_v);
    bf_grow(&s->act_v, s->n_v);
    memcpy(s->prev_act_v.w, s->act_v.w, s->act_v.words * sizeof(span));
    if (s->n_v) memcpy(s->prev_wave, s->v_wave, s->n_v * sizeof *s->v_wave);
    s->prev_len = s->act_len;
    if (s->prev_len) {
        s->prev_list = room_for(s->prev_list, &s->prev_cap, s->prev_len, sizeof *s->prev_list);
        memcpy(s->prev_list, s->act_list, s->prev_len * sizeof *s->act_list);
    }

    bf_clear(&s->act_v);
    for (size_t i = 0; i < s->act_len; i++) s->v_wave[s->act_list[i]] = 0;
    s->act_len = 0;

    size_t cv = simplex_canon(s, s->port_v[y]);
    active_push_unique(s, cv, U);
    propagate_hop(s);
    s->steps++;
    return emitted;
}

/* -------------------------------------------------------------------------- */
/* Dimensionless Renormalization Quotienting (Zero Magic Constants, No Cap)   */
/* -------------------------------------------------------------------------- */

static bool cand_less(const size_t *sum_g, size_t a, size_t b) {
    if (sum_g[a] != sum_g[b]) return sum_g[a] > sum_g[b];
    return a < b;
}

static void sort_cands(const size_t *sum_g, size_t *a, size_t *tmp, size_t n) {
    if (n <= 1) return;
    size_t mid = n >> 1;
    sort_cands(sum_g, a, tmp, mid);
    sort_cands(sum_g, a + mid, tmp + mid, n - mid);
    size_t i = 0, j = mid, k = 0;
    while (i < mid && j < n) tmp[k++] = cand_less(sum_g, a[i], a[j]) ? a[i++] : a[j++];
    while (i < mid) tmp[k++] = a[i++];
    while (j < n) tmp[k++] = a[j++];
    memcpy(a, tmp, n * sizeof *a);
}

/* Exact Count-backed Cauchy-Schwarz spread test: R^2 <= d * su * sv * (su + sv). */
static bool vertices_quotientable(const Simplex *s, size_t u, size_t v, size_t su, size_t sv) {
    size_t ou = s->v_eoff[u], lu = s->v_elen[u];
    size_t ov = s->v_eoff[v], lv = s->v_elen[v];
    Count res = {0};
    size_t d = 0;

    /* Ports present in u */
    for (size_t i = 0; i < lu; i++) {
        size_t p = s->e_dst[ou + i], gu = s->e_g[ou + i];
        size_t ev = vertex_find_edge(s, v, p);
        size_t gv = ev != NONE ? s->e_g[ev] : 0;
        Count a = {0}, b = {0}, c1 = {0}, c2 = {0}, diff = {0};
        Way w;
        count_of(&a, gu), count_of(&b, sv), count_multiply(&c1, &a, &b);
        count_of(&a, gv), count_of(&b, su), count_multiply(&c2, &a, &b);
        count_difference(&diff, &w, &c1, &c2);
        count_add(&res, &res, &diff);
        count_free(&a), count_free(&b), count_free(&c1), count_free(&c2), count_free(&diff);
        d++;
    }
    /* Ports present only in v */
    for (size_t j = 0; j < lv; j++) {
        size_t p = s->e_dst[ov + j];
        if (vertex_find_edge(s, u, p) != NONE) continue;
        size_t gv = s->e_g[ov + j];
        Count a = {0}, b = {0}, prod = {0};
        count_of(&a, gv), count_of(&b, su), count_multiply(&prod, &a, &b);
        count_add(&res, &res, &prod);
        count_free(&a), count_free(&b), count_free(&prod);
        d++;
    }

    Count lhs = {0}, cd = {0}, csu = {0}, csv = {0}, csum = {0}, rhs = {0}, tmp = {0};
    count_multiply(&lhs, &res, &res);
    count_of(&cd, d), count_of(&csu, su), count_of(&csv, sv);
    count_add(&csum, &csu, &csv);
    count_multiply(&tmp, &cd, &csu);
    count_multiply(&rhs, &tmp, &csv);
    count_multiply(&tmp, &rhs, &csum);
    Way cmp = count_order(&lhs, &tmp);
    count_free(&res), count_free(&lhs), count_free(&cd), count_free(&csu);
    count_free(&csv), count_free(&csum), count_free(&rhs), count_free(&tmp);
    return cmp != ABOVE;
}

size_t simplex_quotient(Simplex *s) {
    if (!s->n_v) return 0;
    size_t *sum_g = nought(s->n_v, sizeof *sum_g);
    size_t *cands = nought(s->n_v, sizeof *cands);
    size_t *tmp = nought(s->n_v, sizeof *tmp);
    size_t nc = 0;

    for (size_t v = 0; v < s->n_v; v++) {
        if (s->v[v].kind != V_FACE || s->v[v].merged != v) continue;
        size_t off = s->v_eoff[v], len = s->v_elen[v], sg = 0;
        for (size_t e = off; e < off + len; e++) HELD_ADD(&sg, sg, s->e_g[e], "quotient sum G");
        sum_g[v] = sg;
        if (sg > len) cands[nc++] = v;
    }

    sort_cands(sum_g, cands, tmp, nc);
    size_t merged_now = 0;

    for (size_t i = 0; i < nc; i++) {
        size_t u = cands[i];
        if (s->v[u].merged != u) continue;
        size_t su = sum_g[u];
        if (!su) continue;
        for (size_t j = i + 1; j < nc; j++) {
            size_t v = cands[j];
            if (s->v[v].merged != v) continue;
            size_t sv = sum_g[v];
            if (!sv) continue;
            if (vertices_quotientable(s, u, v, su, sv)) {
                size_t ov = s->v_eoff[v], lv = s->v_elen[v];
                for (size_t k = 0; k < lv; k++) {
                    size_t p = s->e_dst[ov + k], gv = s->e_g[ov + k];
                    size_t eu = vertex_find_edge(s, u, p);
                    if (eu == NONE) (void)vertex_ensure_edge(s, u, p, gv);
                    else HELD_ADD(&s->e_g[eu], s->e_g[eu], gv, "quotient merge G");
                }
                HELD_ADD(&sum_g[u], sum_g[u], sv, "quotient sum merge");
                su = sum_g[u];
                HELD_ADD(&s->v[u].visits, s->v[u].visits, s->v[v].visits, "quotient visits merge");
                s->v[v].merged = u;
                /* Splice any faces anchored on v.u0_head onto u.u0_head so incidence stays O(prev_active_degree)! */
                while (s->v[v].u0_head != NONE) {
                    size_t f = s->v[v].u0_head;
                    s->v[v].u0_head = s->face[f].next_u0;
                    s->face[f].u0 = u;
                    s->face[f].next_u0 = s->v[u].u0_head;
                    s->v[u].u0_head = f;
                }
                merged_now++;
                s->quotients++;
                s->card_dirty = true;
            }
        }
    }

    free(sum_g), free(cands), free(tmp);
    return merged_now;
}
