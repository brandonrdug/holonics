/* complex.c: Adaptive Port-Coupled Transport Complex (complex.h, docs/COMPLETE_ARCHITECTURE.md).
 *
 * One unified physical step for listening, writing and learning:
 *   1. Assemble active frontier (lag waveguide taps, dual-clock coprime rings, matching conjunctive cones, active Scale-1
 *      coarse context traces, and Krohn-Rhodes reset latches) with local cellular refractory supply.
 *   2. Forward bipolar wave scatter across bilateral contacts (W + M), on host/cores or GPU (`complex_scatter`).
 *   3. Exact integer Kirchhoff water-filling equilibrium at boundary ports (`group_kirchhoff`), conserving flow U.
 *   4. Boundary event:
 *        - Listening (`world_sym != NONE`): world drives port y; conserved reflected defect e = (U - p_y, p_{s!=y}).
 *        - Writing (`world_sym == NONE`): carried-remainder port race fires next port y, spends U; zero external defect.
 *   5. Reciprocal return wave & fast Physarum conductance update (`complex_return`), updating slow W via carried work_rem,
 *      updating fast M via conserved leak + co-activation dilation (in BOTH listening & writing), returning net defect
 *      and annihilated opposing mass (`frustration`) to every active cell.
 *   6. Defect-driven births (zero randomness), frustration-driven fission, conserved upward leak, and dual-clock advance.
 *   7. Bit-packed checkpointing via src/store.
 */
#include "complex/complex.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------- */
/* Helpers: dynamic pools in Fibonacci rooms (`room_past`) & incidence lookup */
/* -------------------------------------------------------------------------- */

static size_t twice(size_t x) {
    size_t z;
    HELD_ADD(&z, x, x, "doubled quantity");
    return z;
}

static size_t half_of(size_t x) { return x >> 1; }

/* Pack channel kind and slot into one unsigned incidence key without bit-width assumptions. */
static size_t chan_key(size_t kind, size_t slot) { return slot * CHAN_KINDS + kind; }

static size_t cone_node_new(Complex *c, size_t key_a, size_t key_b) {
    size_t id = c->n_cone_node++;
    c->cone_node = room_for(c->cone_node, &c->cone_node_cap, c->n_cone_node, sizeof *c->cone_node);
    c->cone_node[id] = (ConeNode){key_a, key_b, NONE, NONE, NONE};
    return id;
}

static size_t cone_find_child(const Complex *c, size_t node, size_t key_a, size_t key_b) {
    for (size_t ch = c->cone_node[node].child; ch != NONE; ch = c->cone_node[ch].sibling)
        if (c->cone_node[ch].key_a == key_a && c->cone_node[ch].key_b == key_b) return ch;
    return NONE;
}

static size_t cone_step_grow(Complex *c, size_t node, size_t key_a, size_t key_b) {
    size_t ch = cone_find_child(c, node, key_a, key_b);
    if (ch != NONE) return ch;
    ch = cone_node_new(c, key_a, key_b);
    c->cone_node[ch].sibling = c->cone_node[node].child;
    c->cone_node[node].child = ch;
    return ch;
}

/* Reserve `need` more contiguous slots in the bilateral SoA edge pool (Fibonacci growth). */
static size_t edge_pool_room(Complex *c, size_t need) {
    size_t at = c->n_edges;
    HELD_ADD(&c->n_edges, c->n_edges, need, "complex edge pool");
    if (c->n_edges > c->edge_cap) {
        size_t old_cap = c->edge_cap;
        size_t new_cap = room_past(c->n_edges);
        c->edge_dst = resized(c->edge_dst, new_cap, sizeof *c->edge_dst);
        c->edge_w_fore = resized(c->edge_w_fore, new_cap, sizeof *c->edge_w_fore);
        c->edge_w_back = resized(c->edge_w_back, new_cap, sizeof *c->edge_w_back);
        c->edge_r_fore = resized(c->edge_r_fore, new_cap, sizeof *c->edge_r_fore);
        c->edge_r_back = resized(c->edge_r_back, new_cap, sizeof *c->edge_r_back);
        c->edge_m_fore = resized(c->edge_m_fore, new_cap, sizeof *c->edge_m_fore);
        c->edge_m_back = resized(c->edge_m_back, new_cap, sizeof *c->edge_m_back);
        c->edge_lr_fore = resized(c->edge_lr_fore, new_cap, sizeof *c->edge_lr_fore);
        c->edge_lr_back = resized(c->edge_lr_back, new_cap, sizeof *c->edge_lr_back);
        size_t add = new_cap - old_cap;
        memset(c->edge_dst + old_cap, 0, add * sizeof *c->edge_dst);
        memset(c->edge_w_fore + old_cap, 0, add * sizeof *c->edge_w_fore);
        memset(c->edge_w_back + old_cap, 0, add * sizeof *c->edge_w_back);
        memset(c->edge_r_fore + old_cap, 0, add * sizeof *c->edge_r_fore);
        memset(c->edge_r_back + old_cap, 0, add * sizeof *c->edge_r_back);
        memset(c->edge_m_fore + old_cap, 0, add * sizeof *c->edge_m_fore);
        memset(c->edge_m_back + old_cap, 0, add * sizeof *c->edge_m_back);
        memset(c->edge_lr_fore + old_cap, 0, add * sizeof *c->edge_lr_fore);
        memset(c->edge_lr_back + old_cap, 0, add * sizeof *c->edge_lr_back);
        c->edge_cap = new_cap;
    }
    c->card_dirty = true;
    return at;
}

static size_t cell_new(Complex *c, size_t scale, size_t parent, size_t theta, bool fast_plastic) {
    size_t u = c->n_cells++;
    if (c->n_cells > c->cell_cap) {
        size_t new_cap = room_past(c->n_cells);
        c->cell = resized(c->cell, new_cap, sizeof *c->cell);
        c->out_off = resized(c->out_off, new_cap, sizeof *c->out_off);
        c->out_len = resized(c->out_len, new_cap, sizeof *c->out_len);
        c->cell_cap = new_cap;
    }
    c->cell[u] = (Cell){
        .scale = scale,
        .parent = parent,
        .coarse_cell = NONE,
        .sub_root = NONE,
        .in_off = 0,
        .in_len = 0,
        .out_off = 0,
        .out_len = 0,
        .out_cap = 0,
        .theta = theta,
        .resource = c->cfg.port_flow,
        .resource_rem = 0,
        .active_hits = 0,
        .frustration = 0,
        .last_step = NONE,
        .gain = c->cfg.port_flow,
        .gain_rem = bipole_zero(),
        .fast_plastic = fast_plastic,
        .wave = bipole_zero(),
        .prev = bipole_zero(),
        .trace = bipole_zero(),
        .trace_rem = bipole_zero(),
        .latch = bipole_zero(),
    };
    c->out_off[u] = 0;
    c->out_len[u] = 0;
    c->card_dirty = true;
    return u;
}

static size_t cell_find_edge(const Complex *c, size_t u, size_t dst) {
    size_t off = c->out_off[u], len = c->out_len[u];
    for (size_t e = off; e < off + len; e++)
        if (c->edge_dst[e] == dst) return e;
    return NONE;
}

/* Ensure bilateral edge (u <-> dst) exists, growing u's contiguous edge slice in Fibonacci rooms if needed. */
static size_t cell_ensure_edge(Complex *c, size_t u, size_t dst) {
    size_t e = cell_find_edge(c, u, dst);
    if (e != NONE) return e;
    Cell *cu = &c->cell[u];
    if (cu->out_len == cu->out_cap) {
        size_t need = cu->out_cap ? cu->out_cap + 1 : 1;
        size_t ncap = room_past(need);
        size_t to = edge_pool_room(c, ncap);
        if (cu->out_len) {
            size_t fm = cu->out_off, ln = cu->out_len;
            memcpy(c->edge_dst + to, c->edge_dst + fm, ln * sizeof *c->edge_dst);
            memcpy(c->edge_w_fore + to, c->edge_w_fore + fm, ln * sizeof *c->edge_w_fore);
            memcpy(c->edge_w_back + to, c->edge_w_back + fm, ln * sizeof *c->edge_w_back);
            memcpy(c->edge_r_fore + to, c->edge_r_fore + fm, ln * sizeof *c->edge_r_fore);
            memcpy(c->edge_r_back + to, c->edge_r_back + fm, ln * sizeof *c->edge_r_back);
            memcpy(c->edge_m_fore + to, c->edge_m_fore + fm, ln * sizeof *c->edge_m_fore);
            memcpy(c->edge_m_back + to, c->edge_m_back + fm, ln * sizeof *c->edge_m_back);
            memcpy(c->edge_lr_fore + to, c->edge_lr_fore + fm, ln * sizeof *c->edge_lr_fore);
            memcpy(c->edge_lr_back + to, c->edge_lr_back + fm, ln * sizeof *c->edge_lr_back);
        }
        cu->out_off = to, cu->out_cap = ncap;
        c->out_off[u] = to;
    }
    size_t idx = cu->out_off + cu->out_len++;
    c->out_len[u] = cu->out_len;
    c->edge_dst[idx] = dst;
    c->edge_w_fore[idx] = 0, c->edge_w_back[idx] = 0;
    c->edge_r_fore[idx] = 0, c->edge_r_back[idx] = 0;
    c->edge_m_fore[idx] = 0, c->edge_m_back[idx] = 0;
    c->edge_lr_fore[idx] = 0, c->edge_lr_back[idx] = 0;
    c->card_dirty = true;
    return idx;
}

/* Conserved upward leak: when a fine cell transfers/dissolves, pass its remaining slow conductance W to its coarser parent. */
static void cell_leak_to_parent(Complex *c, size_t u) {
    size_t par = c->cell[u].parent;
    if (par == NONE) return;
    size_t off = c->out_off[u], len = c->out_len[u];
    for (size_t e = off; e < off + len; e++) {
        Bipole w = {c->edge_w_fore[e], c->edge_w_back[e]};
        if (!w.fore && !w.back) continue;
        size_t pe = cell_ensure_edge(c, par, c->edge_dst[e]);
        Bipole pw = {c->edge_w_fore[pe], c->edge_w_back[pe]};
        pw = bipole_clamp(bipole_add(pw, w, NULL), c->cfg.w_cap);
        c->edge_w_fore[pe] = pw.fore, c->edge_w_back[pe] = pw.back;
        c->edge_w_fore[e] = 0, c->edge_w_back[e] = 0;
    }
    c->card_dirty = true;
}

/* Dynamic boundary port lookup/birth (ordered list, never hashed). */
static size_t port_find(const Complex *c, size_t sym) {
    for (size_t p = 0; p < c->n_ports; p++)
        if (c->port_sym[p] == sym) return p;
    return NONE;
}

static size_t port_ensure(Complex *c, size_t sym) {
    size_t p = port_find(c, sym);
    if (p != NONE) return p;
    p = c->n_ports++;
    if (c->n_ports > c->port_cap) {
        size_t old_cap = c->port_cap, new_cap = room_past(c->n_ports);
        c->port_sym = resized(c->port_sym, new_cap, sizeof *c->port_sym);
        c->port_race = resized(c->port_race, new_cap, sizeof *c->port_race);
        c->port_count = resized(c->port_count, new_cap, sizeof *c->port_count);
        c->port_root = resized(c->port_root, new_cap, sizeof *c->port_root);
        memset(c->port_race + old_cap, 0, (new_cap - old_cap) * sizeof *c->port_race);
        memset(c->port_count + old_cap, 0, (new_cap - old_cap) * sizeof *c->port_count);
        for (size_t k = old_cap; k < new_cap; k++) c->port_root[k] = NONE;
        c->port_cap = new_cap;
    }
    c->port_sym[p] = sym;
    c->port_race[p] = 0;
    c->port_count[p] = 0;
    c->port_root[p] = cone_node_new(c, chan_key(CHAN_PORT, 0), p);
    if (c->n_ports > c->scratch_ports) {
        size_t ncap = room_past(c->n_ports);
        c->drive = resized(c->drive, ncap, sizeof *c->drive);
        c->flow = resized(c->flow, ncap, sizeof *c->flow);
        c->defect = resized(c->defect, ncap, sizeof *c->defect);
        c->scratch_ports = ncap;
    }
    /* No per-port Scale-1 flood: Scale-1 coarse units are born emergently at defect peaks from active motifs! */
    return p;
}

/* -------------------------------------------------------------------------- */
/* Active frontier registration & conjunctive cone lookup / deterministic birth*/
/* -------------------------------------------------------------------------- */

static void active_push(Complex *c, size_t u, size_t wave) {
    if (!wave) return;
    for (size_t i = 0; i < c->n_active; i++)
        if (c->active_cell[i] == u) {
            if (wave > c->active_wave[i]) c->active_wave[i] = wave;
            return;
        }
    size_t i = c->n_active++;
    if (c->n_active > c->active_cap) {
        size_t ncap = room_past(c->n_active);
        c->active_cell = resized(c->active_cell, ncap, sizeof *c->active_cell);
        c->active_wave = resized(c->active_wave, ncap, sizeof *c->active_wave);
        c->active_fast = resized(c->active_fast, ncap, sizeof *c->active_fast);
        c->ret_fore = resized(c->ret_fore, ncap, sizeof *c->ret_fore);
        c->ret_back = resized(c->ret_back, ncap, sizeof *c->ret_back);
        c->ret_frust = resized(c->ret_frust, ncap, sizeof *c->ret_frust);
        c->active_cap = ncap;
    }
    c->active_cell[i] = u;
    c->active_wave[i] = wave;
    c->active_fast[i] = c->cell[u].fast_plastic ? 1 : 0;
    c->cell[u].active_hits++;
    c->cell[u].last_step = c->stats.steps;
}

/* Evaluate a cell's active firing amplitude with O(1) timestamped refractory recovery & resonant excitability gain. */
static size_t cell_fire_amp(Complex *c, size_t u) {
    Cell *cu = &c->cell[u];
    size_t U = c->cfg.port_flow;
    if (c->cfg.fatigue_div && cu->resource < U && c->stats.steps > cu->last_step) {
        size_t halves = (c->stats.steps - cu->last_step) / c->cfg.fatigue_div;
        size_t gap = U - cu->resource;
        while (halves && gap) gap >>= 1, halves--;
        cu->resource = U - gap;
    }
    size_t amp = cu->gain < U ? cu->gain : U;
    size_t cap = cu->resource < U ? cu->resource : U;
    return amp < cap ? amp : cap;
}

/* O(1) place-addressed root for the first element of any cone (never linear-scans a global root list!). */
static size_t cone_anchor(Complex *c, size_t kind, size_t slot, size_t val, bool grow) {
    if (kind == CHAN_PORT && slot == 0 && val < c->n_ports) return c->port_root[val];
    if (kind == CHAN_RING && slot < c->arrival_torus.k && val < c->arrival_dims[slot]) {
        size_t u = c->ring_cell_base[slot] + val;
        if (c->cell[u].sub_root == NONE && grow) c->cell[u].sub_root = cone_node_new(c, chan_key(kind, slot), val);
        return c->cell[u].sub_root;
    }
    if (kind == CHAN_CELL && slot < c->n_cells) {
        size_t u = slot;
        if (c->cell[u].sub_root == NONE && grow) c->cell[u].sub_root = cone_node_new(c, chan_key(kind, slot), 0);
        size_t r = c->cell[u].sub_root;
        if (r == NONE) return NONE;
        return grow ? cone_step_grow(c, r, chan_key(kind, slot), val) : cone_find_child(c, r, chan_key(kind, slot), val);
    }
    return grow ? cone_step_grow(c, c->cone_root, chan_key(kind, slot), val)
                : cone_find_child(c, c->cone_root, chan_key(kind, slot), val);
}

/* Birth a new conjunctive cell anchored at a specific incidence sequence of `(kind, slot, val)` inputs. */
static size_t birth_cone_cell(Complex *c, const size_t *kinds, const size_t *slots, const size_t *vals, size_t len,
                              size_t parent, bool fast_plastic) {
    if (!len) return NONE;
    size_t nd = cone_anchor(c, kinds[0], slots[0], vals[0], true);
    if (nd == NONE) return NONE;
    for (size_t i = 1; i < len; i++) nd = cone_step_grow(c, nd, chan_key(kinds[i], slots[i]), vals[i]);
    if (c->cone_node[nd].cell != NONE) return c->cone_node[nd].cell;
    if (c->cfg.max_cells && c->n_cells >= c->cfg.max_cells) return NONE;

    /* Threshold theta = (len - 1) * U so ALL `len` incoming contacts must coincide to fire cleanly. */
    size_t U = c->cfg.port_flow;
    size_t theta = len > 1 ? (len - 1) * U : 0;
    size_t u = cell_new(c, len == 1 && kinds[0] == CHAN_PORT ? SCALE_LAG : SCALE_CONJ, parent, theta, fast_plastic);
    size_t in_off = c->n_cone_in;
    HELD_ADD(&c->n_cone_in, c->n_cone_in, len, "cone_in pool");
    c->cone_in = room_for(c->cone_in, &c->cone_in_cap, c->n_cone_in, sizeof *c->cone_in);
    for (size_t i = 0; i < len; i++)
        c->cone_in[in_off + i] = (ConeIn){kinds[i], slots[i], vals[i], bipole_fore(U), bipole_zero()};
    c->cell[u].in_off = in_off;
    c->cell[u].in_len = len;
    c->cone_node[nd].cell = u;
    c->stats.births++;
    return u;
}

/* -------------------------------------------------------------------------- */
/* GPU Two-Surface Sync & Kernel Dispatch (`src/card` + `complex.card.c`)     */
/* -------------------------------------------------------------------------- */

static void card_release_bufs(Complex *c) {
    if (!c->card) return;
    if (c->d_cell_cap) card_free(c->card, c->d_out_off), card_free(c->card, c->d_out_len);
    if (c->d_edge_cap) {
        card_free(c->card, c->d_edge_dst);
        card_free(c->card, c->d_w_fore), card_free(c->card, c->d_w_back);
        card_free(c->card, c->d_r_fore), card_free(c->card, c->d_r_back);
        card_free(c->card, c->d_m_fore), card_free(c->card, c->d_m_back);
        card_free(c->card, c->d_lr_fore), card_free(c->card, c->d_lr_back);
    }
    if (c->d_active_cap) {
        card_free(c->card, c->d_active_cell), card_free(c->card, c->d_active_wave), card_free(c->card, c->d_active_fast);
        card_free(c->card, c->d_ret_fore), card_free(c->card, c->d_ret_back), card_free(c->card, c->d_ret_frust);
    }
    if (c->d_port_cap) {
        card_free(c->card, c->d_drive_fore), card_free(c->card, c->d_drive_back);
        card_free(c->card, c->d_defect_fore), card_free(c->card, c->d_defect_back);
    }
    c->d_cell_cap = c->d_edge_cap = c->d_active_cap = c->d_port_cap = 0;
}

static void card_sync_to(Complex *c) {
    if (!c->card) return;
    if (c->n_cells > c->d_cell_cap) {
        if (c->d_cell_cap) card_free(c->card, c->d_out_off), card_free(c->card, c->d_out_len);
        c->d_cell_cap = room_past(c->n_cells);
        c->d_out_off = card_alloc(c->card, c->d_cell_cap * sizeof(size_t));
        c->d_out_len = card_alloc(c->card, c->d_cell_cap * sizeof(size_t));
        c->card_dirty = true;
    }
    if (c->n_edges > c->d_edge_cap) {
        if (c->d_edge_cap) {
            card_free(c->card, c->d_edge_dst);
            card_free(c->card, c->d_w_fore), card_free(c->card, c->d_w_back);
            card_free(c->card, c->d_r_fore), card_free(c->card, c->d_r_back);
            card_free(c->card, c->d_m_fore), card_free(c->card, c->d_m_back);
            card_free(c->card, c->d_lr_fore), card_free(c->card, c->d_lr_back);
        }
        c->d_edge_cap = room_past(c->n_edges ? c->n_edges : 1);
        size_t bytes = c->d_edge_cap * sizeof(size_t);
        c->d_edge_dst = card_alloc(c->card, bytes);
        c->d_w_fore = card_alloc(c->card, bytes);
        c->d_w_back = card_alloc(c->card, bytes);
        c->d_r_fore = card_alloc(c->card, bytes);
        c->d_r_back = card_alloc(c->card, bytes);
        c->d_m_fore = card_alloc(c->card, bytes);
        c->d_m_back = card_alloc(c->card, bytes);
        c->d_lr_fore = card_alloc(c->card, bytes);
        c->d_lr_back = card_alloc(c->card, bytes);
        c->card_dirty = true;
    }
    if (c->n_active > c->d_active_cap) {
        if (c->d_active_cap) {
            card_free(c->card, c->d_active_cell), card_free(c->card, c->d_active_wave), card_free(c->card, c->d_active_fast);
            card_free(c->card, c->d_ret_fore), card_free(c->card, c->d_ret_back), card_free(c->card, c->d_ret_frust);
        }
        c->d_active_cap = room_past(c->n_active ? c->n_active : 1);
        size_t bytes = c->d_active_cap * sizeof(size_t);
        c->d_active_cell = card_alloc(c->card, bytes);
        c->d_active_wave = card_alloc(c->card, bytes);
        c->d_active_fast = card_alloc(c->card, bytes);
        c->d_ret_fore = card_alloc(c->card, bytes);
        c->d_ret_back = card_alloc(c->card, bytes);
        c->d_ret_frust = card_alloc(c->card, bytes);
    }
    if (c->n_ports > c->d_port_cap) {
        if (c->d_port_cap) {
            card_free(c->card, c->d_drive_fore), card_free(c->card, c->d_drive_back);
            card_free(c->card, c->d_defect_fore), card_free(c->card, c->d_defect_back);
        }
        c->d_port_cap = room_past(c->n_ports ? c->n_ports : 1);
        size_t bytes = c->d_port_cap * sizeof(size_t);
        c->d_drive_fore = card_alloc(c->card, bytes);
        c->d_drive_back = card_alloc(c->card, bytes);
        c->d_defect_fore = card_alloc(c->card, bytes);
        c->d_defect_back = card_alloc(c->card, bytes);
    }
    if (c->card_dirty) {
        if (c->n_cells) {
            card_put(c->card, c->d_out_off, c->out_off, c->n_cells * sizeof(size_t));
            card_put(c->card, c->d_out_len, c->out_len, c->n_cells * sizeof(size_t));
        }
        if (c->n_edges) {
            size_t bytes = c->n_edges * sizeof(size_t);
            card_put(c->card, c->d_edge_dst, c->edge_dst, bytes);
            card_put(c->card, c->d_w_fore, c->edge_w_fore, bytes);
            card_put(c->card, c->d_w_back, c->edge_w_back, bytes);
            card_put(c->card, c->d_r_fore, c->edge_r_fore, bytes);
            card_put(c->card, c->d_r_back, c->edge_r_back, bytes);
            card_put(c->card, c->d_m_fore, c->edge_m_fore, bytes);
            card_put(c->card, c->d_m_back, c->edge_m_back, bytes);
            card_put(c->card, c->d_lr_fore, c->edge_lr_fore, bytes);
            card_put(c->card, c->d_lr_back, c->edge_lr_back, bytes);
        }
        c->card_dirty = false;
    }
}

static void card_sync_from_edges(Complex *c) {
    if (!c->card || !c->n_edges) return;
    size_t bytes = c->n_edges * sizeof(size_t);
    card_get(c->card, c->edge_w_fore, c->d_w_fore, bytes);
    card_get(c->card, c->edge_w_back, c->d_w_back, bytes);
    card_get(c->card, c->edge_r_fore, c->d_r_fore, bytes);
    card_get(c->card, c->edge_r_back, c->d_r_back, bytes);
    card_get(c->card, c->edge_m_fore, c->d_m_fore, bytes);
    card_get(c->card, c->edge_m_back, c->d_m_back, bytes);
    card_get(c->card, c->edge_lr_fore, c->d_lr_fore, bytes);
    card_get(c->card, c->edge_lr_back, c->d_lr_back, bytes);
}

static ComplexOps card_ops(const Complex *c, size_t work_div, size_t target_port, bool learn_slow, bool learn_fast) {
    return (ComplexOps){
        .out_off = c->d_out_off, .out_len = c->d_out_len, .edge_dst = c->d_edge_dst,
        .edge_w_fore = c->d_w_fore, .edge_w_back = c->d_w_back,
        .edge_r_fore = c->d_r_fore, .edge_r_back = c->d_r_back,
        .edge_m_fore = c->d_m_fore, .edge_m_back = c->d_m_back,
        .edge_lr_fore = c->d_lr_fore, .edge_lr_back = c->d_lr_back,
        .active_cell = c->d_active_cell, .active_wave = c->d_active_wave, .active_fast = c->d_active_fast,
        .drive_fore = c->d_drive_fore, .drive_back = c->d_drive_back,
        .defect_fore = c->d_defect_fore, .defect_back = c->d_defect_back,
        .cell_ret_fore = c->d_ret_fore, .cell_ret_back = c->d_ret_back, .cell_frust = c->d_ret_frust,
        .n_active = c->n_active, .n_ports = c->n_ports,
        .port_flow = c->cfg.port_flow, .work_div = work_div,
        .w_cap = c->cfg.w_cap, .m_cap = c->cfg.m_cap,
        .fast_gain = c->cfg.fast_gain, .fast_leak_den = c->cfg.fast_leak_den,
        .target_port = target_port,
        .learn_slow = learn_slow ? 1 : 0, .learn_fast = learn_fast ? 1 : 0,
    };
}

/* -------------------------------------------------------------------------- */
/* CPU Multi-Core Phases (identical arithmetic to complex.card.c!)            */
/* -------------------------------------------------------------------------- */

typedef struct {
    Complex *c;
    size_t work_div, target_port;
    bool learn_slow, learn_fast;
} PhaseCtx;

/* O(sum_active out_len) direct edge scatter on CPU (zero O(P * degree) linear scan!). */
static void cpu_scatter_direct(Complex *c) {
    size_t U = c->cfg.port_flow;
    for (size_t p = 0; p < c->n_ports; p++) c->drive[p] = bipole_zero();
    for (size_t i = 0; i < c->n_active; i++) {
        size_t u = c->active_cell[i], wv = c->active_wave[i];
        if (!wv) continue;
        size_t off = c->out_off[u], len = c->out_len[u];
        for (size_t e = off; e < off + len; e++) {
            size_t p = c->edge_dst[e];
            if (p >= c->n_ports) continue;
            Bipole w = {c->edge_w_fore[e], c->edge_w_back[e]};
            Bipole m = {c->edge_m_fore[e], c->edge_m_back[e]};
            Bipole g = bipole_add(w, m, NULL);
            if (!g.fore && !g.back) continue;
            Bipole scaled = (wv == U) ? g : bipole_div_rem(bipole_mul(g, bipole_fore(wv)), U, NULL);
            c->drive[p] = bipole_add(c->drive[p], scaled, NULL);
        }
    }
}

static void cpu_return_part(void *ctx, size_t core, size_t from, size_t to) {
    (void)core;
    PhaseCtx *px = ctx;
    Complex *c = px->c;
    size_t U = c->cfg.port_flow;
    for (size_t i = from; i < to; i++) {
        size_t u = c->active_cell[i], wv = c->active_wave[i];
        size_t off = c->out_off[u], len = c->out_len[u];
        Bipole ret_sum = bipole_zero();
        size_t frust = 0;
        bool fast_ok = px->learn_fast && c->cell[u].fast_plastic && c->cfg.fast_leak_den;

        for (size_t e = off; e < off + len; e++) {
            size_t p = c->edge_dst[e];
            if (p >= c->n_ports) continue;

            if (px->learn_slow) {
                Bipole d = c->defect[p];
                if (d.fore || d.back) {
                    Bipole w = {c->edge_w_fore[e], c->edge_w_back[e]};
                    Bipole back_wave = bipole_div_rem(bipole_mul(w, d), U, NULL);
                    size_t cancelled = 0;
                    ret_sum = bipole_add(ret_sum, back_wave, &cancelled);
                    HELD_ADD(&frust, frust, cancelled, "cell frustration");

                    Bipole rem = {c->edge_r_fore[e], c->edge_r_back[e]};
                    Bipole prod = bipole_mul(bipole_fore(wv), d);
                    Bipole dw = bipole_div_rem(prod, px->work_div, &rem);
                    w = bipole_clamp(bipole_add(w, dw, NULL), c->cfg.w_cap);
                    c->edge_w_fore[e] = w.fore, c->edge_w_back[e] = w.back;
                    c->edge_r_fore[e] = rem.fore, c->edge_r_back[e] = rem.back;
                }
            }

            if (fast_ok) {
                Bipole m = {c->edge_m_fore[e], c->edge_m_back[e]};
                Bipole lrem = {c->edge_lr_fore[e], c->edge_lr_back[e]};
                if (m.fore || m.back) (void)bipole_leak(&m, 1, c->cfg.fast_leak_den, &lrem);
                if (px->target_port != NONE && p == px->target_port && c->cfg.fast_gain) {
                    Bipole dil = bipole_div_rem(bipole_mul(bipole_fore(wv), bipole_fore(c->cfg.fast_gain)), U, NULL);
                    m = bipole_clamp(bipole_add(m, dil, NULL), c->cfg.m_cap);
                }
                c->edge_m_fore[e] = m.fore, c->edge_m_back[e] = m.back;
                c->edge_lr_fore[e] = lrem.fore, c->edge_lr_back[e] = lrem.back;
            }
        }
        c->ret_fore[i] = ret_sum.fore;
        c->ret_back[i] = ret_sum.back;
        c->ret_frust[i] = frust;
    }
}

/* -------------------------------------------------------------------------- */
/* Lifecycle                                                                  */
/* -------------------------------------------------------------------------- */

void complex_init(Complex *c, const ComplexCfg *cfg, Crew *crew, Card *card) {
    memset(c, 0, sizeof *c);
    c->cfg = *cfg;
    c->crew = crew;
    c->card = card;
    if (card) card_load(card, "complex", complex_lanes);
    if (!c->cfg.port_flow) refuse("zero port flow");
    if (!c->cfg.work_div) refuse("zero work divisor");

    c->cone_root = cone_node_new(c, NONE, NONE);
    c->lag_port = c->cfg.lag_depth ? nought(c->cfg.lag_depth, sizeof *c->lag_port) : NULL;
    for (size_t k = 0; k < c->cfg.lag_depth; k++) c->lag_port[k] = NONE;

    /* Always-active resting baseline cell (learns boundary resting potential via the exact same return wave). */
    c->root_cell = cell_new(c, SCALE_LAG, NONE, 0, false);

    /* Initialize dual-clock coprime ring banks (src/group). */
    if (c->cfg.n_arrival_rings) {
        c->arrival_dims = nought(c->cfg.n_arrival_rings, sizeof *c->arrival_dims);
        memcpy(c->arrival_dims, c->cfg.arrival_dims, c->cfg.n_arrival_rings * sizeof *c->arrival_dims);
        c->cfg.arrival_dims = c->arrival_dims;
        torus_init(&c->arrival_torus, c->arrival_dims, c->cfg.n_arrival_rings);
        c->ring_cell_base = nought(c->cfg.n_arrival_rings, sizeof *c->ring_cell_base);
        for (size_t r = 0; r < c->cfg.n_arrival_rings; r++) {
            c->ring_cell_base[r] = c->n_cells;
            for (size_t ph = 0; ph < c->arrival_dims[r]; ph++)
                (void)cell_new(c, SCALE_RING, NONE, 0, true);
        }
    }
    if (c->cfg.n_coarse_rings) {
        c->coarse_dims = nought(c->cfg.n_coarse_rings, sizeof *c->coarse_dims);
        memcpy(c->coarse_dims, c->cfg.coarse_dims, c->cfg.n_coarse_rings * sizeof *c->coarse_dims);
        c->cfg.coarse_dims = c->coarse_dims;
        torus_init(&c->coarse_torus, c->coarse_dims, c->cfg.n_coarse_rings);
        c->coarse_cell_base = nought(c->cfg.n_coarse_rings, sizeof *c->coarse_cell_base);
        for (size_t r = 0; r < c->cfg.n_coarse_rings; r++) {
            c->coarse_cell_base[r] = c->n_cells;
            for (size_t ph = 0; ph < c->coarse_dims[r]; ph++)
                (void)cell_new(c, SCALE_COARSE, NONE, 0, true);
        }
    }

    /* Initialize Krohn-Rhodes internal reset latches. */
    c->latch_cell_base = c->n_cells;
    for (size_t k = 0; k < c->cfg.latch_count; k++)
        (void)cell_new(c, SCALE_LATCH, NONE, 0, true);

    c->defect_ema = half_of(c->cfg.port_flow);
    c->last_predicted_port = NONE;
    c->last_emitted_sym = NONE;
    c->card_dirty = true;
}

void complex_free(Complex *c) {
    card_release_bufs(c);
    torus_free(&c->arrival_torus);
    torus_free(&c->coarse_torus);
    free(c->arrival_dims);
    free(c->coarse_dims);
    free(c->ring_cell_base);
    free(c->coarse_cell_base);
    free(c->port_sym);
    free(c->port_race);
    free(c->port_count);
    free(c->port_root);
    free(c->lag_port);
    free(c->active_coarse);
    free(c->cell);
    free(c->cone_in);
    free(c->cone_node);
    free(c->out_off);
    free(c->out_len);
    free(c->edge_dst);
    free(c->edge_w_fore);
    free(c->edge_w_back);
    free(c->edge_r_fore);
    free(c->edge_r_back);
    free(c->edge_m_fore);
    free(c->edge_m_back);
    free(c->edge_lr_fore);
    free(c->edge_lr_back);
    free(c->active_cell);
    free(c->active_wave);
    free(c->active_fast);
    free(c->drive);
    free(c->flow);
    free(c->defect);
    free(c->ret_fore);
    free(c->ret_back);
    free(c->ret_frust);
    memset(c, 0, sizeof *c);
}

void complex_reset_medium(Complex *c) {
    for (size_t k = 0; k < c->cfg.lag_depth; k++) c->lag_port[k] = NONE;
    c->lag_filled = 0;
    c->n_active_coarse = 0;
    for (size_t p = 0; p < c->n_ports; p++) c->port_race[p] = 0;
    for (size_t r = 0; r < c->arrival_torus.k; r++) c->arrival_torus.ring[r].at = 0, c->arrival_torus.ring[r].reversed = false;
    for (size_t r = 0; r < c->coarse_torus.k; r++) c->coarse_torus.ring[r].at = 0, c->coarse_torus.ring[r].reversed = false;
    for (size_t u = 0; u < c->n_cells; u++) {
        c->cell[u].wave = bipole_zero();
        c->cell[u].prev = bipole_zero();
        c->cell[u].trace = bipole_zero();
        c->cell[u].trace_rem = bipole_zero();
        c->cell[u].latch = bipole_zero();
        c->cell[u].resource = c->cfg.port_flow;
        c->cell[u].resource_rem = 0;
        c->cell[u].last_step = 0;
    }
    for (size_t e = 0; e < c->n_edges; e++) {
        c->edge_m_fore[e] = 0, c->edge_m_back[e] = 0;
        c->edge_lr_fore[e] = 0, c->edge_lr_back[e] = 0;
    }
    c->card_dirty = true;
}

void complex_reflect_rings(Complex *c) {
    for (size_t r = 0; r < c->arrival_torus.k; r++) cycle_reflect(&c->arrival_torus.ring[r]);
}

/* -------------------------------------------------------------------------- */
/* Assemble Active Frontier from Current Wavefront (Zero Hashes!)             */
/* -------------------------------------------------------------------------- */

/* Keep at most a small lateral-inhibition winner pool of active Scale-1 episodic motif cells (zero 80-port trace flood!). */
static void coarse_excite(Complex *c, size_t cu) {
    size_t U = c->cfg.port_flow;
    c->cell[cu].trace = bipole_clamp(bipole_add(c->cell[cu].trace, bipole_fore(U), NULL), U);
    for (size_t i = 0; i < c->n_active_coarse; i++)
        if (c->active_coarse[i] == cu) return;
    size_t limit = 1 + 1 + 1 + 1; /* 4 active episodic coarse motifs by lateral inhibition */
    if (c->n_active_coarse < limit) {
        size_t idx = c->n_active_coarse++;
        c->active_coarse = room_for(c->active_coarse, &c->active_coarse_cap, c->n_active_coarse, sizeof *c->active_coarse);
        c->active_coarse[idx] = cu;
        return;
    }
    /* Replace the weakest decaying trace in the winner pool. */
    size_t weak = 0;
    for (size_t i = 1; i < c->n_active_coarse; i++)
        if (bipole_mag(c->cell[c->active_coarse[i]].trace) < bipole_mag(c->cell[c->active_coarse[weak]].trace)) weak = i;
    c->cell[c->active_coarse[weak]].trace = bipole_zero();
    c->active_coarse[weak] = cu;
}

static void collect_active_frontier(Complex *c, size_t *top_coarse_out, size_t *motif_out) {
    c->n_active = 0;
    size_t U = c->cfg.port_flow;

    /* 0. Always-active resting baseline cell (prevents rare unseen ports from tying with common ports at 0). */
    active_push(c, c->root_cell, cell_fire_amp(c, c->root_cell));

    /* 1. Active arrival-clocked coprime ring phase places (+ CRT pair intersections!), O(1) place-addressed! */
    for (size_t r = 0; r < c->arrival_torus.k; r++) {
        size_t ph = c->arrival_torus.ring[r].at;
        size_t u = c->ring_cell_base[r] + ph;
        active_push(c, u, cell_fire_amp(c, u));
    }
    for (size_t r1 = 0; r1 < c->arrival_torus.k; r1++) {
        size_t n1 = cone_anchor(c, CHAN_RING, r1, c->arrival_torus.ring[r1].at, false);
        if (n1 == NONE) continue;
        for (size_t r2 = r1 + 1; r2 < c->arrival_torus.k; r2++) {
            size_t n2 = cone_find_child(c, n1, chan_key(CHAN_RING, r2), c->arrival_torus.ring[r2].at);
            if (n2 != NONE && c->cone_node[n2].cell != NONE) {
                size_t u = c->cone_node[n2].cell;
                active_push(c, u, cell_fire_amp(c, u));
            }
        }
    }

    /* 2. Active defect-clocked coarse ring phase places. */
    for (size_t r = 0; r < c->coarse_torus.k; r++) {
        size_t ph = c->coarse_torus.ring[r].at;
        size_t u = c->coarse_cell_base[r] + ph;
        active_push(c, u, cell_fire_amp(c, u));
    }

    /* 3. Active Scale-1 emergent motif traces (winner-take-most lateral inhibition pool, <= 4 cells!). */
    size_t top_coarse = NONE, top_trace = 0;
    if (c->cfg.trace_leak_den) {
        for (size_t i = 0; i < c->n_active_coarse; i++) {
            size_t cu = c->active_coarse[i];
            size_t mag = bipole_mag(c->cell[cu].trace);
            if (mag) {
                size_t amp = cell_fire_amp(c, cu);
                size_t wv = mag < amp ? mag : amp;
                active_push(c, cu, wv);
                if (mag > top_trace) top_trace = mag, top_coarse = cu;
            }
        }
    }
    if (top_coarse_out) *top_coarse_out = top_coarse;

    /* 4. Active Krohn-Rhodes internal reset latches (+ latch-gated conjunctions with lag 0, O(1) anchored!). */
    for (size_t k = 0; k < c->cfg.latch_count; k++) {
        size_t lu = c->latch_cell_base + k;
        size_t lval = c->cell[lu].latch.fore;
        if (lval) {
            active_push(c, lu, cell_fire_amp(c, lu));
            if (c->lag_filled) {
                size_t n1 = cone_anchor(c, CHAN_CELL, lu, lval, false);
                if (n1 != NONE) {
                    size_t n2 = cone_find_child(c, n1, chan_key(CHAN_PORT, 0), c->lag_port[0]);
                    if (n2 != NONE && c->cone_node[n2].cell != NONE) {
                        size_t u = c->cone_node[n2].cell;
                        active_push(c, u, cell_fire_amp(c, u));
                    }
                }
            }
        }
    }

    /* 5. Waveguide lag taps: O(1) anchored at port_root[lag_port[0]], contiguous lags + skip-lags + cross-scale! */
    size_t motif_cell = NONE;
    if (c->lag_filled) {
        size_t n0 = c->port_root[c->lag_port[0]];
        size_t nd = n0;
        for (size_t k = 0; k < c->lag_filled && nd != NONE; k++) {
            if (k) nd = cone_find_child(c, nd, chan_key(CHAN_PORT, k), c->lag_port[k]);
            if (nd == NONE) break;
            if (c->cone_node[nd].cell != NONE) {
                size_t u = c->cone_node[nd].cell;
                active_push(c, u, cell_fire_amp(c, u));
                /* Anchor Scale-1 emergent motifs at compact 2- or 3-lag morpheme scale so coarse units recur! */
                if (k <= (1 + 1)) motif_cell = u;
            }
        }
        if (n0 != NONE) {
            for (size_t k = 1 + 1; k < c->lag_filled; k++) {
                size_t ns = cone_find_child(c, n0, chan_key(CHAN_PORT, k), c->lag_port[k]);
                if (ns != NONE && c->cone_node[ns].cell != NONE) {
                    size_t u = c->cone_node[ns].cell;
                    active_push(c, u, cell_fire_amp(c, u));
                }
            }
            if (top_coarse != NONE) {
                size_t nc = cone_find_child(c, n0, chan_key(CHAN_CELL, 0), top_coarse);
                if (nc != NONE && c->cone_node[nc].cell != NONE) {
                    size_t u = c->cone_node[nc].cell;
                    active_push(c, u, cell_fire_amp(c, u));
                }
            }
        }
    }
    if (motif_out) *motif_out = motif_cell;
    (void)U;
}

/* -------------------------------------------------------------------------- */
/* Defect-Driven Births & Frustration-Driven Fission (Zero Randomness!)       */
/* -------------------------------------------------------------------------- */

static void morph_on_defect(Complex *c, size_t y, size_t defect_mag, size_t top_coarse) {
    if (defect_mag < c->cfg.birth_defect) return;
    enum : size_t { CONE_MAX = (size_t)1 << (1 + 1 + 1 + 1) };
    size_t kinds[CONE_MAX], slots[CONE_MAX], vals[CONE_MAX];
    size_t max_k = c->lag_filled < CONE_MAX ? c->lag_filled : CONE_MAX;

    /* 1. Grow one deepest missing contiguous lag conjunction along the current wavefront (with coarser parent link). */
    if (max_k) {
        size_t nd = c->port_root[c->lag_port[0]], parent = NONE;
        for (size_t k = 0; k < max_k; k++) {
            kinds[k] = CHAN_PORT, slots[k] = k, vals[k] = c->lag_port[k];
            size_t nxt = k ? (nd != NONE ? cone_find_child(c, nd, chan_key(CHAN_PORT, k), c->lag_port[k]) : NONE) : nd;
            if (nxt == NONE || c->cone_node[nxt].cell == NONE) {
                size_t u = birth_cone_cell(c, kinds, slots, vals, k + 1, parent, false);
                if (u != NONE) {
                    (void)cell_ensure_edge(c, u, y);
                    active_push(c, u, c->cfg.port_flow);
                }
                break;
            }
            parent = c->cone_node[nxt].cell;
            nd = nxt;
        }
    }

    /* 2. Grow one skip-lag conjunction (lag 0 + lag 2) when lag depth >= 3 and missing. */
    if (c->lag_filled > 1 + 1) {
        size_t n0 = c->port_root[c->lag_port[0]];
        size_t par = n0 != NONE ? c->cone_node[n0].cell : NONE;
        size_t k_skip = 1 + 1;
        size_t ns = n0 != NONE ? cone_find_child(c, n0, chan_key(CHAN_PORT, k_skip), c->lag_port[k_skip]) : NONE;
        if (ns == NONE || c->cone_node[ns].cell == NONE) {
            kinds[0] = CHAN_PORT, slots[0] = 0, vals[0] = c->lag_port[0];
            kinds[1] = CHAN_PORT, slots[1] = k_skip, vals[1] = c->lag_port[k_skip];
            size_t u = birth_cone_cell(c, kinds, slots, vals, 1 + 1, par, false);
            if (u != NONE) (void)cell_ensure_edge(c, u, y);
        }
    }

    /* 3. Grow one CRT coprime ring intersection cell on the first missing ring pair (r1, r2) (e.g. Z/4 x Z/7 = Z/28).
     *    Skip if base ring r1 has already damped far below U/2 (non-periodic stream!). */
    for (size_t r1 = 0; r1 < c->arrival_torus.k; r1++) {
        size_t b1 = c->ring_cell_base[r1] + c->arrival_torus.ring[r1].at;
        if (c->cell[b1].gain < half_of(c->cfg.port_flow)) continue;
        size_t n1 = cone_anchor(c, CHAN_RING, r1, c->arrival_torus.ring[r1].at, false);
        bool born_ring = false;
        for (size_t r2 = r1 + 1; r2 < c->arrival_torus.k; r2++) {
            size_t n2 = n1 != NONE ? cone_find_child(c, n1, chan_key(CHAN_RING, r2), c->arrival_torus.ring[r2].at) : NONE;
            if (n2 == NONE || c->cone_node[n2].cell == NONE) {
                kinds[0] = CHAN_RING, slots[0] = r1, vals[0] = c->arrival_torus.ring[r1].at;
                kinds[1] = CHAN_RING, slots[1] = r2, vals[1] = c->arrival_torus.ring[r2].at;
                size_t u = birth_cone_cell(c, kinds, slots, vals, 1 + 1, b1, true);
                if (u != NONE) (void)cell_ensure_edge(c, u, y);
                born_ring = true;
                break;
            }
        }
        if (born_ring) break;
    }

    /* 4. Grow cross-scale binding (lag 0 + confirmed Scale-1 coarse cell) for long-range context disambiguation. */
    if (c->lag_filled && top_coarse != NONE && c->cell[top_coarse].active_hits >= (1 + 1 + 1 + 1)) {
        size_t n0 = c->port_root[c->lag_port[0]];
        size_t par = n0 != NONE ? c->cone_node[n0].cell : NONE;
        size_t nc = n0 != NONE ? cone_find_child(c, n0, chan_key(CHAN_CELL, 0), top_coarse) : NONE;
        if (nc == NONE || c->cone_node[nc].cell == NONE) {
            kinds[0] = CHAN_PORT, slots[0] = 0, vals[0] = c->lag_port[0];
            kinds[1] = CHAN_CELL, slots[1] = 0, vals[1] = top_coarse;
            size_t u = birth_cone_cell(c, kinds, slots, vals, 1 + 1, par, true);
            if (u != NONE) (void)cell_ensure_edge(c, u, y);
        }
    }

    /* 5. Grow latch-gated conjunctions (Krohn-Rhodes latch[k] + lag 0) for every active latch in the shift cascade. */
    if (c->lag_filled && c->cfg.latch_count) {
        for (size_t k = 0; k < c->cfg.latch_count; k++) {
            size_t lu = c->latch_cell_base + k;
            size_t lval = c->cell[lu].latch.fore;
            if (!lval || c->cell[lu].gain < half_of(c->cfg.port_flow)) continue;
            size_t n1 = cone_anchor(c, CHAN_CELL, lu, lval, false);
            size_t n2 = n1 != NONE ? cone_find_child(c, n1, chan_key(CHAN_PORT, 0), c->lag_port[0]) : NONE;
            if (n2 == NONE || c->cone_node[n2].cell == NONE) {
                kinds[0] = CHAN_CELL, slots[0] = lu, vals[0] = lval;
                kinds[1] = CHAN_PORT, slots[1] = 0, vals[1] = c->lag_port[0];
                size_t u = birth_cone_cell(c, kinds, slots, vals, 1 + 1, lu, false);
                if (u != NONE) (void)cell_ensure_edge(c, u, y);
            }
        }
    }
}

/* Apply returning defect wave to active cells' incoming cone weights, cellular frustration, and frustration fission! */
static void apply_cell_returns(Complex *c, size_t y, size_t top_coarse) {
    size_t U = c->cfg.port_flow;
    for (size_t i = 0; i < c->n_active; i++) {
        size_t u = c->active_cell[i];
        Bipole ret = {c->ret_fore[i], c->ret_back[i]};
        size_t frust = c->ret_frust[i];
        Cell *cu = &c->cell[u];
        HELD_ADD(&cu->frustration, cu->frustration, frust, "cell cumulative frustration");

        /* Multi-hop equilibrium propagation: adapt cellular resonant excitability (`gain`) from returning defect wave!
         * Non-resonant rings or conflicting cells automatically attenuate toward floor (U/16), while resonant rings and
         * accurate conjunctive cells remain at full excitability U — zero task switches! */
        if (cu->active_hits > (1 + 1) && (ret.fore || ret.back)) {
            size_t div = twice(twice(c->cfg.work_div));
            size_t floor_g = U >> (1 + 1 + 1 + 1);
            if (!floor_g) floor_g = 1;
            Bipole dg = bipole_div_rem(ret, div, &cu->gain_rem);
            Bipole ng = bipole_add(bipole_fore(cu->gain), dg, NULL);
            if (ng.back || ng.fore < floor_g) cu->gain = floor_g;
            else if (ng.fore > U) cu->gain = U;
            else cu->gain = ng.fore;
        }

        /* Frustration-driven fission: when opposing return work cancels heavily on cell u, specialize along active context! */
        if (c->cfg.fission_thresh && cu->frustration >= c->cfg.fission_thresh && cu->scale == SCALE_CONJ && cu->in_len) {
            cu->frustration = 0;
            enum : size_t { CONE_MAX = (size_t)1 << (1 + 1 + 1 + 1) };
            size_t kinds[CONE_MAX], slots[CONE_MAX], vals[CONE_MAX];
            if (cu->in_len + 1 < CONE_MAX) {
                for (size_t k = 0; k < cu->in_len; k++) {
                    kinds[k] = c->cone_in[cu->in_off + k].kind;
                    slots[k] = c->cone_in[cu->in_off + k].slot;
                    vals[k] = c->cone_in[cu->in_off + k].val;
                }
                /* Specialize by next deeper lag if available, else top Scale-1 context. */
                bool specialized = false;
                if (kinds[cu->in_len - 1] == CHAN_PORT) {
                    size_t next_lag = slots[cu->in_len - 1] + 1;
                    if (next_lag < c->lag_filled) {
                        kinds[cu->in_len] = CHAN_PORT, slots[cu->in_len] = next_lag, vals[cu->in_len] = c->lag_port[next_lag];
                        size_t child = birth_cone_cell(c, kinds, slots, vals, cu->in_len + 1, u, false);
                        if (child != NONE) (void)cell_ensure_edge(c, child, y), c->stats.fissions++, specialized = true;
                    }
                }
                if (!specialized && top_coarse != NONE) {
                    kinds[cu->in_len] = CHAN_CELL, slots[cu->in_len] = 0, vals[cu->in_len] = top_coarse;
                    size_t child = birth_cone_cell(c, kinds, slots, vals, cu->in_len + 1, u, true);
                    if (child != NONE) (void)cell_ensure_edge(c, child, y), c->stats.fissions++;
                }
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The ONE Unified Step (`complex_step`: Listening == Writing == Learning)    */
/* -------------------------------------------------------------------------- */

size_t complex_step(Complex *c, size_t world_sym) {
    bool listening = (world_sym != NONE);
    size_t U = c->cfg.port_flow;
    size_t top_coarse = NONE, deepest_lag = NONE;

    /* 1. Assemble active frontier from current wavefront (lags, dual-clock rings, Scale-1 traces, latches, cones). */
    collect_active_frontier(c, &top_coarse, &deepest_lag);

    /* 2. Forward bipolar wave scatter across active cells onto boundary ports (CPU O(edges) or GPU). */
    if (c->n_ports) {
        if (c->card && c->n_active) {
            card_sync_to(c);
            card_put(c->card, c->d_active_cell, c->active_cell, c->n_active * sizeof(size_t));
            card_put(c->card, c->d_active_wave, c->active_wave, c->n_active * sizeof(size_t));
            ComplexOps ops = card_ops(c, 1, NONE, false, false);
            void *args[] = {&ops};
            card_run(c->card, "complex_scatter", c->n_ports, args);
            size_t *df = nought(c->n_ports, sizeof *df), *db = nought(c->n_ports, sizeof *db);
            card_get(c->card, df, c->d_drive_fore, c->n_ports * sizeof(size_t));
            card_get(c->card, db, c->d_drive_back, c->n_ports * sizeof(size_t));
            for (size_t p = 0; p < c->n_ports; p++) c->drive[p] = bipole_cancel((Bipole){df[p], db[p]}, NULL);
            free(df), free(db);
        } else {
            cpu_scatter_direct(c);
        }

        /* 3. Rectified Kirchhoff water-filling equilibrium at the boundary (zero spontaneous leak onto unexcited ports). */
        group_kirchhoff_rectified(c->drive, c->n_ports, U, c->flow);
    }

    /* Identify strongest predicted port (deterministic tie-break by lowest port index). */
    size_t best_port = NONE;
    if (c->n_ports) {
        best_port = 0;
        for (size_t p = 1; p < c->n_ports; p++)
            if (c->flow[p] > c->flow[best_port]) best_port = p;
    }
    c->last_predicted_port = best_port;

    /* 4. Boundary event: Listening (world drives y) vs Writing (carried-remainder race fires y). */
    size_t y = NONE;
    size_t defect_mag = 0;
    if (listening) {
        size_t old_ports = c->n_ports;
        y = port_ensure(c, world_sym);
        if (c->n_ports > old_ports) c->flow[y] = 0, c->drive[y] = bipole_zero();
        size_t py = c->flow[y];
        defect_mag = U - py;
        c->last_defect = defect_mag;
        c->last_emitted_sym = best_port != NONE ? c->port_sym[best_port] : NONE;

        /* Conserved reflected boundary defect wave: sum(fore) == U - p_y == sum(back)! */
        for (size_t p = 0; p < c->n_ports; p++) {
            if (p == y) c->defect[p] = bipole_fore(defect_mag);
            else c->defect[p] = bipole_back(c->flow[p]);
        }

        /* Account metrics (only after first symbol). */
        if (c->stats.steps) {
            c->stats.heard++;
            if (best_port == y) c->stats.hits++;
            HELD_ADD(&c->stats.captured_flow, c->stats.captured_flow, py, "captured flow");
        }
    } else {
        /* Writing: boundary is free — leaky integrate-and-fire port membrane (uniform 1/2 RC leak on every port
         * prevents low-flow tail capacitor avalanches while preserving tie-breaking across competing high-flow ports). */
        if (!c->n_ports) return NONE;
        for (size_t p = 0; p < c->n_ports; p++) c->port_race[p] >>= 1;
        for (;;) {
            size_t fired = NONE;
            for (size_t p = 0; p < c->n_ports; p++) {
                if (!c->flow[p]) continue;
                HELD_ADD(&c->port_race[p], c->port_race[p], c->flow[p], "port race accumulator");
                if (c->port_race[p] >= U && (fired == NONE || c->port_race[p] > c->port_race[fired])) fired = p;
            }
            if (fired != NONE) {
                c->port_race[fired] -= U;
                y = fired;
                break;
            }
        }
        c->last_defect = 0;
        c->last_emitted_sym = c->port_sym[y];
        c->stats.written++;
    }

    c->port_count[y]++;

    /* 5. Ensure bilateral edges from active cells to event port y before reciprocal return / Physarum dilation (listening only). */
    if (listening)
        for (size_t i = 0; i < c->n_active; i++) (void)cell_ensure_edge(c, c->active_cell[i], y);

    /* 6. Reciprocal return wave (listening) & fast Physarum conductance M (BOTH listening and writing).
     * Exact Kaczmarz/impedance step denominator: work_div * sum_i (wave_i^2 / U) so active damped rings do not
     * dilute the learning rate of resonant conjunctive cells! */
    if (c->n_active) {
        size_t norm_sq = U;
        for (size_t i = 0; i < c->n_active; i++) {
            size_t wv = c->active_wave[i];
            size_t term = (wv * wv) / U;
            HELD_ADD(&norm_sq, norm_sq, term ? term : 1, "active norm squared");
        }
        size_t step_div;
        if (ckd_mul(&step_div, c->cfg.work_div, norm_sq)) step_div = SIZE_MAX;
        if (!step_div) step_div = 1;
        if (c->card) {
            card_sync_to(c);
            card_put(c->card, c->d_active_cell, c->active_cell, c->n_active * sizeof(size_t));
            card_put(c->card, c->d_active_wave, c->active_wave, c->n_active * sizeof(size_t));
            card_put(c->card, c->d_active_fast, c->active_fast, c->n_active * sizeof(size_t));
            if (listening) {
                size_t *ef = nought(c->n_ports, sizeof *ef), *eb = nought(c->n_ports, sizeof *eb);
                for (size_t p = 0; p < c->n_ports; p++) ef[p] = c->defect[p].fore, eb[p] = c->defect[p].back;
                card_put(c->card, c->d_defect_fore, ef, c->n_ports * sizeof(size_t));
                card_put(c->card, c->d_defect_back, eb, c->n_ports * sizeof(size_t));
                free(ef), free(eb);
            }
            ComplexOps ops = card_ops(c, step_div, listening ? y : NONE, listening, true);
            void *args[] = {&ops};
            card_run(c->card, "complex_return", c->n_active, args);
            card_get(c->card, c->ret_fore, c->d_ret_fore, c->n_active * sizeof(size_t));
            card_get(c->card, c->ret_back, c->d_ret_back, c->n_active * sizeof(size_t));
            card_get(c->card, c->ret_frust, c->d_ret_frust, c->n_active * sizeof(size_t));
            card_sync_from_edges(c);
        } else {
            /* During writing (`!listening`), pass target_port = NONE so fast M relaxes by conserved leak without
             * self-confirming her own emitted output (von Holst reafference cancellation!). */
            PhaseCtx px = {c, step_div, listening ? y : NONE, listening, true};
            if (c->crew && c->n_active > 1) crew_run(c->crew, c->n_active, cpu_return_part, &px);
            else cpu_return_part(&px, 0, 0, c->n_active);
        }
        if (listening) apply_cell_returns(c, y, top_coarse);
    }

    /* 7. Defect-driven morphogenesis (listening only: births where reflection persists). */
    if (listening && c->stats.steps) morph_on_defect(c, y, defect_mag, top_coarse);

    /* 8. Tsodyks-Markram cellular refractory depression on long phrase motifs (in_len >= 5) & Scale-1 coarse cells.
     * Preserves word-level grammar & spelling (in_len <= 4) at full strength while gently habituating repeated clauses! */
    if (c->cfg.fatigue_div && c->n_active) {
        size_t floor_r = half_of(U);
        if (!floor_r) floor_r = 1;
        size_t phrase_order = 1 + 1 + 1 + 1 + 1;
        for (size_t i = 0; i < c->n_active; i++) {
            Cell *cu = &c->cell[c->active_cell[i]];
            if (cu->scale == SCALE_COARSE || (cu->scale == SCALE_CONJ && cu->in_len >= phrase_order)) {
                size_t spent = cu->resource >> (1 + 1);
                size_t next_r = cu->resource > spent ? cu->resource - spent : floor_r;
                cu->resource = next_r > floor_r ? next_r : floor_r;
            }
        }
    }

    /* 9. Decay active Scale-1 coarse traces by conserved leak (winner pool <= 4). */
    if (c->cfg.trace_leak_den && c->n_active_coarse) {
        size_t keep = 0;
        for (size_t i = 0; i < c->n_active_coarse; i++) {
            size_t cu = c->active_coarse[i];
            if (c->cell[cu].trace.fore || c->cell[cu].trace.back)
                (void)bipole_leak(&c->cell[cu].trace, 1, c->cfg.trace_leak_den, &c->cell[cu].trace_rem);
            if (bipole_mag(c->cell[cu].trace)) c->active_coarse[keep++] = cu;
        }
        c->n_active_coarse = keep;
    }

    /* 10. Advance waveguide delay taps (1 hop per tick). */
    if (c->cfg.lag_depth) {
        for (size_t k = c->cfg.lag_depth - 1; k > 0; k--) c->lag_port[k] = c->lag_port[k - 1];
        c->lag_port[0] = y;
        if (c->lag_filled < c->cfg.lag_depth) c->lag_filled++;
    }

    /* 11. Advance dual-clock coprime rings, excite emergent Scale-1 motif on defect peaks, & update Krohn-Rhodes latches! */
    torus_step(&c->arrival_torus, 1);

    /* Emergent unit boundary detection: boundary defect > running local mean defect (zero delimiter hardcoding!). */
    bool defect_peak = false;
    if (listening && c->stats.steps) {
        defect_peak = (defect_mag > c->defect_ema);
        size_t den = c->cfg.trace_leak_den ? c->cfg.trace_leak_den : 1;
        Bipole diff = bipole_sub(bipole_fore(defect_mag), bipole_fore(c->defect_ema));
        Bipole ema_rem = bipole_fore(c->defect_ema_rem);
        Bipole step_ema = bipole_div_rem(diff, den, &ema_rem);
        Bipole next_ema = bipole_add(bipole_fore(c->defect_ema), step_ema, NULL);
        c->defect_ema = next_ema.fore;
        c->defect_ema_rem = ema_rem.fore;
    } else if (!listening && c->n_ports) {
        defect_peak = (c->flow[y] < half_of(U));
    }
    if (defect_peak) {
        c->stats.defect_peaks++;
        torus_step(&c->coarse_torus, 1);
        /* Excite the emergent Scale-1 coarse motif via O(1) cell->coarse_cell pointer (zero linked list scan!). */
        if (c->cfg.trace_leak_den && deepest_lag != NONE) {
            size_t cu = c->cell[deepest_lag].coarse_cell;
            if (cu == NONE && listening && (!c->cfg.max_cells || c->n_cells < c->cfg.max_cells)) {
                cu = cell_new(c, SCALE_COARSE, deepest_lag, 0, true);
                c->cell[deepest_lag].coarse_cell = cu;
                c->n_coarse_units++;
            }
            if (cu != NONE) coarse_excite(c, cu);
        }
    }

    /* Krohn-Rhodes internal reset latches (set / pass / reset monoid):
     * Neutral predictable fillers PASS untouched; high-surprise defect peaks SET the latch cascade (shift register of
     * surprise-onset ports / subgroup residues), holding onset identity across arbitrary intervening neutral fillers! */
    if (c->cfg.latch_count && (defect_peak || !c->stats.steps)) {
        for (size_t k = c->cfg.latch_count - 1; k > 0; k--)
            c->cell[c->latch_cell_base + k].latch = c->cell[c->latch_cell_base + k - 1].latch;
        c->cell[c->latch_cell_base].latch = bipole_fore(y + 1);
    }

    /* Keep conserved leak symbol reachable and used when pruning bounded bodies (future hook). */
    (void)cell_leak_to_parent;

    c->stats.steps++;
    return c->last_emitted_sym;
}

/* -------------------------------------------------------------------------- */
/* Bit-Packed Lossless Checkpointing via src/store                            */
/* -------------------------------------------------------------------------- */

size_t complex_store(Complex *c, const char *path) {
    const char *why = "";
    Store *s = store_new(path, c->crew, &why);
    if (!s) fprintf(stderr, "complex: cannot open store %s: %s\n", path, why), exit(1);

    size_t meta[] = {
        c->cfg.port_flow, c->cfg.lag_depth, c->cfg.work_div, c->cfg.w_cap, c->cfg.m_cap,
        c->cfg.fast_gain, c->cfg.fast_leak_den, c->cfg.trace_leak_den, c->cfg.birth_defect,
        c->cfg.fission_thresh, c->cfg.max_cells, c->cfg.fatigue_div, c->cfg.latch_count,
        c->cfg.n_arrival_rings, c->cfg.n_coarse_rings,
        c->n_ports, c->lag_filled, c->n_cells, c->n_cone_in, c->n_cone_node, c->n_edges,
        c->defect_ema, c->defect_ema_rem, c->stats.steps, c->stats.heard, c->stats.written,
        c->stats.hits, c->stats.captured_flow, c->stats.defect_peaks, c->stats.births, c->stats.fissions,
    };
    store_put(s, "meta", sizeof meta / sizeof *meta, meta, sizeof *meta, sizeof *meta);
    size_t *at = NULL, *rev = NULL, *cat = NULL, *cfast = NULL;
    if (c->cfg.n_arrival_rings) {
        at = nought(c->cfg.n_arrival_rings, sizeof *at);
        rev = nought(c->cfg.n_arrival_rings, sizeof *rev);
        for (size_t r = 0; r < c->cfg.n_arrival_rings; r++)
            at[r] = c->arrival_torus.ring[r].at, rev[r] = c->arrival_torus.ring[r].reversed ? 1 : 0;
        store_put(s, "arrival_dims", c->cfg.n_arrival_rings, c->arrival_dims, sizeof(size_t), sizeof(size_t));
        store_put(s, "arrival_at", c->cfg.n_arrival_rings, at, sizeof(size_t), sizeof(size_t));
        store_put(s, "arrival_rev", c->cfg.n_arrival_rings, rev, sizeof(size_t), sizeof(size_t));
    }
    if (c->cfg.n_coarse_rings) {
        cat = nought(c->cfg.n_coarse_rings, sizeof *cat);
        for (size_t r = 0; r < c->cfg.n_coarse_rings; r++) cat[r] = c->coarse_torus.ring[r].at;
        store_put(s, "coarse_dims", c->cfg.n_coarse_rings, c->coarse_dims, sizeof(size_t), sizeof(size_t));
        store_put(s, "coarse_at", c->cfg.n_coarse_rings, cat, sizeof(size_t), sizeof(size_t));
    }
    if (c->n_ports) {
        store_put(s, "port_sym", c->n_ports, c->port_sym, sizeof(size_t), sizeof(size_t));
        store_put(s, "port_race", c->n_ports, c->port_race, sizeof(size_t), sizeof(size_t));
        store_put(s, "port_count", c->n_ports, c->port_count, sizeof(size_t), sizeof(size_t));
        store_put(s, "port_root", c->n_ports, c->port_root, sizeof(size_t), sizeof(size_t));
    }
    if (c->cfg.lag_depth)
        store_put(s, "lag_port", c->cfg.lag_depth, c->lag_port, sizeof(size_t), sizeof(size_t));
    if (c->n_cells) {
        cfast = nought(c->n_cells, sizeof *cfast);
        for (size_t u = 0; u < c->n_cells; u++) cfast[u] = c->cell[u].fast_plastic ? 1 : 0;
        store_put(s, "cell_scale", c->n_cells, &c->cell[0].scale, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_parent", c->n_cells, &c->cell[0].parent, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_coarse", c->n_cells, &c->cell[0].coarse_cell, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_subroot", c->n_cells, &c->cell[0].sub_root, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_in_off", c->n_cells, &c->cell[0].in_off, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_in_len", c->n_cells, &c->cell[0].in_len, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_out_off", c->n_cells, c->out_off, sizeof(size_t), sizeof(size_t));
        store_put(s, "cell_out_len", c->n_cells, c->out_len, sizeof(size_t), sizeof(size_t));
        store_put(s, "cell_theta", c->n_cells, &c->cell[0].theta, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_res", c->n_cells, &c->cell[0].resource, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_rrem", c->n_cells, &c->cell[0].resource_rem, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_last", c->n_cells, &c->cell[0].last_step, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_gain", c->n_cells, &c->cell[0].gain, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_grf", c->n_cells, &c->cell[0].gain_rem.fore, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_grb", c->n_cells, &c->cell[0].gain_rem.back, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_hits", c->n_cells, &c->cell[0].active_hits, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_frust", c->n_cells, &c->cell[0].frustration, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_fast", c->n_cells, cfast, sizeof(size_t), sizeof(size_t));
        store_put(s, "cell_tf", c->n_cells, &c->cell[0].trace.fore, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_tb", c->n_cells, &c->cell[0].trace.back, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_trf", c->n_cells, &c->cell[0].trace_rem.fore, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_trb", c->n_cells, &c->cell[0].trace_rem.back, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_lf", c->n_cells, &c->cell[0].latch.fore, sizeof(Cell), sizeof(size_t));
        store_put(s, "cell_lb", c->n_cells, &c->cell[0].latch.back, sizeof(Cell), sizeof(size_t));
    }
    if (c->n_cone_in) {
        store_put(s, "ci_kind", c->n_cone_in, &c->cone_in[0].kind, sizeof(ConeIn), sizeof(size_t));
        store_put(s, "ci_slot", c->n_cone_in, &c->cone_in[0].slot, sizeof(ConeIn), sizeof(size_t));
        store_put(s, "ci_val", c->n_cone_in, &c->cone_in[0].val, sizeof(ConeIn), sizeof(size_t));
        store_put(s, "ci_wf", c->n_cone_in, &c->cone_in[0].weight.fore, sizeof(ConeIn), sizeof(size_t));
        store_put(s, "ci_wb", c->n_cone_in, &c->cone_in[0].weight.back, sizeof(ConeIn), sizeof(size_t));
        store_put(s, "ci_rf", c->n_cone_in, &c->cone_in[0].rem.fore, sizeof(ConeIn), sizeof(size_t));
        store_put(s, "ci_rb", c->n_cone_in, &c->cone_in[0].rem.back, sizeof(ConeIn), sizeof(size_t));
    }
    if (c->n_cone_node) {
        store_put(s, "cn_ka", c->n_cone_node, &c->cone_node[0].key_a, sizeof(ConeNode), sizeof(size_t));
        store_put(s, "cn_kb", c->n_cone_node, &c->cone_node[0].key_b, sizeof(ConeNode), sizeof(size_t));
        store_put(s, "cn_ch", c->n_cone_node, &c->cone_node[0].child, sizeof(ConeNode), sizeof(size_t));
        store_put(s, "cn_sb", c->n_cone_node, &c->cone_node[0].sibling, sizeof(ConeNode), sizeof(size_t));
        store_put(s, "cn_cl", c->n_cone_node, &c->cone_node[0].cell, sizeof(ConeNode), sizeof(size_t));
    }
    if (c->n_edges) {
        store_put(s, "e_dst", c->n_edges, c->edge_dst, sizeof(size_t), sizeof(size_t));
        store_put(s, "e_wf", c->n_edges, c->edge_w_fore, sizeof(size_t), sizeof(size_t));
        store_put(s, "e_wb", c->n_edges, c->edge_w_back, sizeof(size_t), sizeof(size_t));
        store_put(s, "e_rf", c->n_edges, c->edge_r_fore, sizeof(size_t), sizeof(size_t));
        store_put(s, "e_rb", c->n_edges, c->edge_r_back, sizeof(size_t), sizeof(size_t));
        store_put(s, "e_mf", c->n_edges, c->edge_m_fore, sizeof(size_t), sizeof(size_t));
        store_put(s, "e_mb", c->n_edges, c->edge_m_back, sizeof(size_t), sizeof(size_t));
        store_put(s, "e_lrf", c->n_edges, c->edge_lr_fore, sizeof(size_t), sizeof(size_t));
        store_put(s, "e_lrb", c->n_edges, c->edge_lr_back, sizeof(size_t), sizeof(size_t));
    }
    size_t octets = store_close(s);
    free(at), free(rev), free(cat), free(cfast);
    return octets;
}

size_t complex_load(Complex *c, const char *path, Crew *crew, Card *card) {
    const char *why = "";
    Store *s = store_open(path, crew, &why);
    if (!s) fprintf(stderr, "complex: cannot open store %s: %s\n", path, why), exit(1);

    size_t n_meta = store_count(s, "meta");
    size_t *meta = nought(n_meta, sizeof *meta);
    store_get(s, "meta", n_meta, meta, sizeof *meta, sizeof *meta);

    size_t i = 0;
    ComplexCfg cfg = {0};
    cfg.port_flow = meta[i++]; cfg.lag_depth = meta[i++]; cfg.work_div = meta[i++];
    cfg.w_cap = meta[i++]; cfg.m_cap = meta[i++]; cfg.fast_gain = meta[i++];
    cfg.fast_leak_den = meta[i++]; cfg.trace_leak_den = meta[i++]; cfg.birth_defect = meta[i++];
    cfg.fission_thresh = meta[i++]; cfg.max_cells = meta[i++]; cfg.fatigue_div = meta[i++];
    cfg.latch_count = meta[i++]; cfg.n_arrival_rings = meta[i++]; cfg.n_coarse_rings = meta[i++];
    size_t n_ports = meta[i++], lag_filled = meta[i++], n_cells = meta[i++];
    size_t n_cone_in = meta[i++], n_cone_node = meta[i++], n_edges = meta[i++];

    size_t *adims = cfg.n_arrival_rings ? nought(cfg.n_arrival_rings, sizeof *adims) : NULL;
    size_t *cdims = cfg.n_coarse_rings ? nought(cfg.n_coarse_rings, sizeof *cdims) : NULL;
    if (adims) store_get(s, "arrival_dims", cfg.n_arrival_rings, adims, sizeof(size_t), sizeof(size_t));
    if (cdims) store_get(s, "coarse_dims", cfg.n_coarse_rings, cdims, sizeof(size_t), sizeof(size_t));
    cfg.arrival_dims = adims, cfg.coarse_dims = cdims;
    complex_init(c, &cfg, crew, card);
    free(adims), free(cdims);

    c->defect_ema = meta[i++]; c->defect_ema_rem = meta[i++];
    c->stats.steps = meta[i++]; c->stats.heard = meta[i++]; c->stats.written = meta[i++];
    c->stats.hits = meta[i++]; c->stats.captured_flow = meta[i++]; c->stats.defect_peaks = meta[i++];
    c->stats.births = meta[i++]; c->stats.fissions = meta[i++];
    free(meta);

    if (cfg.n_arrival_rings) {
        size_t *at = nought(cfg.n_arrival_rings, sizeof *at);
        size_t *rev = nought(cfg.n_arrival_rings, sizeof *rev);
        store_get(s, "arrival_at", cfg.n_arrival_rings, at, sizeof(size_t), sizeof(size_t));
        store_get(s, "arrival_rev", cfg.n_arrival_rings, rev, sizeof(size_t), sizeof(size_t));
        for (size_t r = 0; r < cfg.n_arrival_rings; r++)
            c->arrival_torus.ring[r].at = at[r], c->arrival_torus.ring[r].reversed = rev[r] != 0;
        free(at), free(rev);
    }
    if (cfg.n_coarse_rings) {
        size_t *cat = nought(cfg.n_coarse_rings, sizeof *cat);
        store_get(s, "coarse_at", cfg.n_coarse_rings, cat, sizeof(size_t), sizeof(size_t));
        for (size_t r = 0; r < cfg.n_coarse_rings; r++) c->coarse_torus.ring[r].at = cat[r];
        free(cat);
    }
    if (n_ports) {
        c->port_cap = room_past(n_ports);
        c->port_sym = resized(c->port_sym, c->port_cap, sizeof(size_t));
        c->port_race = resized(c->port_race, c->port_cap, sizeof(size_t));
        c->port_count = resized(c->port_count, c->port_cap, sizeof(size_t));
        c->port_root = resized(c->port_root, c->port_cap, sizeof(size_t));
        store_get(s, "port_sym", n_ports, c->port_sym, sizeof(size_t), sizeof(size_t));
        store_get(s, "port_race", n_ports, c->port_race, sizeof(size_t), sizeof(size_t));
        store_get(s, "port_count", n_ports, c->port_count, sizeof(size_t), sizeof(size_t));
        store_get(s, "port_root", n_ports, c->port_root, sizeof(size_t), sizeof(size_t));
        c->n_ports = n_ports;
        c->scratch_ports = room_past(n_ports);
        c->drive = resized(c->drive, c->scratch_ports, sizeof *c->drive);
        c->flow = resized(c->flow, c->scratch_ports, sizeof *c->flow);
        c->defect = resized(c->defect, c->scratch_ports, sizeof *c->defect);
    }
    if (cfg.lag_depth) store_get(s, "lag_port", cfg.lag_depth, c->lag_port, sizeof(size_t), sizeof(size_t));
    c->lag_filled = lag_filled;

    if (n_cells) {
        c->cell_cap = room_past(n_cells);
        c->cell = resized(c->cell, c->cell_cap, sizeof *c->cell);
        c->out_off = resized(c->out_off, c->cell_cap, sizeof(size_t));
        c->out_len = resized(c->out_len, c->cell_cap, sizeof(size_t));
        memset(c->cell, 0, c->cell_cap * sizeof *c->cell);
        store_get(s, "cell_scale", n_cells, &c->cell[0].scale, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_parent", n_cells, &c->cell[0].parent, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_coarse", n_cells, &c->cell[0].coarse_cell, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_subroot", n_cells, &c->cell[0].sub_root, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_in_off", n_cells, &c->cell[0].in_off, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_in_len", n_cells, &c->cell[0].in_len, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_out_off", n_cells, c->out_off, sizeof(size_t), sizeof(size_t));
        store_get(s, "cell_out_len", n_cells, c->out_len, sizeof(size_t), sizeof(size_t));
        store_get(s, "cell_theta", n_cells, &c->cell[0].theta, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_res", n_cells, &c->cell[0].resource, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_rrem", n_cells, &c->cell[0].resource_rem, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_last", n_cells, &c->cell[0].last_step, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_gain", n_cells, &c->cell[0].gain, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_grf", n_cells, &c->cell[0].gain_rem.fore, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_grb", n_cells, &c->cell[0].gain_rem.back, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_hits", n_cells, &c->cell[0].active_hits, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_frust", n_cells, &c->cell[0].frustration, sizeof(Cell), sizeof(size_t));
        size_t *cfast = nought(n_cells, sizeof *cfast);
        store_get(s, "cell_fast", n_cells, cfast, sizeof(size_t), sizeof(size_t));
        store_get(s, "cell_tf", n_cells, &c->cell[0].trace.fore, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_tb", n_cells, &c->cell[0].trace.back, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_trf", n_cells, &c->cell[0].trace_rem.fore, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_trb", n_cells, &c->cell[0].trace_rem.back, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_lf", n_cells, &c->cell[0].latch.fore, sizeof(Cell), sizeof(size_t));
        store_get(s, "cell_lb", n_cells, &c->cell[0].latch.back, sizeof(Cell), sizeof(size_t));
        c->n_active_coarse = 0;
        for (size_t u = 0; u < n_cells; u++) {
            c->cell[u].out_off = c->out_off[u];
            c->cell[u].out_len = c->out_len[u];
            c->cell[u].out_cap = c->out_len[u];
            c->cell[u].fast_plastic = cfast[u] != 0;
            if (c->cell[u].scale == SCALE_COARSE && bipole_mag(c->cell[u].trace)) {
                size_t idx = c->n_active_coarse++;
                c->active_coarse = room_for(c->active_coarse, &c->active_coarse_cap, c->n_active_coarse, sizeof *c->active_coarse);
                c->active_coarse[idx] = u;
            }
        }
        free(cfast);
        c->n_cells = n_cells;
    }
    if (n_cone_in) {
        c->cone_in_cap = room_past(n_cone_in);
        c->cone_in = resized(c->cone_in, c->cone_in_cap, sizeof *c->cone_in);
        memset(c->cone_in, 0, c->cone_in_cap * sizeof *c->cone_in);
        store_get(s, "ci_kind", n_cone_in, &c->cone_in[0].kind, sizeof(ConeIn), sizeof(size_t));
        store_get(s, "ci_slot", n_cone_in, &c->cone_in[0].slot, sizeof(ConeIn), sizeof(size_t));
        store_get(s, "ci_val", n_cone_in, &c->cone_in[0].val, sizeof(ConeIn), sizeof(size_t));
        store_get(s, "ci_wf", n_cone_in, &c->cone_in[0].weight.fore, sizeof(ConeIn), sizeof(size_t));
        store_get(s, "ci_wb", n_cone_in, &c->cone_in[0].weight.back, sizeof(ConeIn), sizeof(size_t));
        store_get(s, "ci_rf", n_cone_in, &c->cone_in[0].rem.fore, sizeof(ConeIn), sizeof(size_t));
        store_get(s, "ci_rb", n_cone_in, &c->cone_in[0].rem.back, sizeof(ConeIn), sizeof(size_t));
        c->n_cone_in = n_cone_in;
    }
    if (n_cone_node) {
        c->cone_node_cap = room_past(n_cone_node);
        c->cone_node = resized(c->cone_node, c->cone_node_cap, sizeof *c->cone_node);
        store_get(s, "cn_ka", n_cone_node, &c->cone_node[0].key_a, sizeof(ConeNode), sizeof(size_t));
        store_get(s, "cn_kb", n_cone_node, &c->cone_node[0].key_b, sizeof(ConeNode), sizeof(size_t));
        store_get(s, "cn_ch", n_cone_node, &c->cone_node[0].child, sizeof(ConeNode), sizeof(size_t));
        store_get(s, "cn_sb", n_cone_node, &c->cone_node[0].sibling, sizeof(ConeNode), sizeof(size_t));
        store_get(s, "cn_cl", n_cone_node, &c->cone_node[0].cell, sizeof(ConeNode), sizeof(size_t));
        c->n_cone_node = n_cone_node;
    }
    if (n_edges) {
        c->n_edges = 0;
        (void)edge_pool_room(c, n_edges);
        store_get(s, "e_dst", n_edges, c->edge_dst, sizeof(size_t), sizeof(size_t));
        store_get(s, "e_wf", n_edges, c->edge_w_fore, sizeof(size_t), sizeof(size_t));
        store_get(s, "e_wb", n_edges, c->edge_w_back, sizeof(size_t), sizeof(size_t));
        store_get(s, "e_rf", n_edges, c->edge_r_fore, sizeof(size_t), sizeof(size_t));
        store_get(s, "e_rb", n_edges, c->edge_r_back, sizeof(size_t), sizeof(size_t));
        store_get(s, "e_mf", n_edges, c->edge_m_fore, sizeof(size_t), sizeof(size_t));
        store_get(s, "e_mb", n_edges, c->edge_m_back, sizeof(size_t), sizeof(size_t));
        store_get(s, "e_lrf", n_edges, c->edge_lr_fore, sizeof(size_t), sizeof(size_t));
        store_get(s, "e_lrb", n_edges, c->edge_lr_back, sizeof(size_t), sizeof(size_t));
    }
    c->card_dirty = true;
    return store_end(s);
}
