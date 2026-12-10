/* simplex.h: Dynamic Bit-Sliced Simplicial Wave-Digital Complex (K_0, K_1, K_2).
 *
 * Built directly on src/number (Count, Pair, SPAN_PLACES, HELD_ADD, room_for), src/medium (medium_deal, medium_meet),
 * src/cores (Crew), and src/card (Card). Zero floats, zero randomness, zero scattering hashes, zero fixed caps,
 * zero privileged sign in interior physics.
 *
 * State:
 *  - K_0 (0-simplices / vertices): boundary ports (V_PORT), closed 1-cycle nodes (V_CYCLE), and 2-simplex dual
 *    vertices (V_FACE). Each vertex holds outgoing 1-simplex conductances G >= 1 (zero cap), carried adjoint
 *    remainders (fore, back), cumulative annihilation heat, topological simplex order `depth`, and a canonical
 *    quotient parent `merged` for renormalization.
 *  - K_1 (1-simplices / bilateral contacts): carry sign-symmetric oriented count pairs (RegPair {fore, back})
 *    and obey exact L1-unitary wave-digital scattering (simplex_scatter_vertex):
 *      |r_i| + sum_{j != i} |t_{i->j}| + heat == |a_i|
 *    with phase-inverting reflection when G_i < G_rest and exact transparency when G_i == G_rest.
 *  - K_2 (2-simplices / triadic coincidence faces): sigma = (u0, u1 -> v_target) evaluated across dynamic
 *    topological bit-fields (`BitField` on `span` words, SPAN_PLACES vertices per word). Dual vertices v_sigma
 *    are first-class 0-simplices that compound hierarchically into higher-order 2-simplices.
 *  - One unified step (`simplex_step`): world-clamped (P_ext != 0, world_sym != NONE) injects reflected adjoint
 *    work and anisotropically births 1 face on peak heat/miss; boundary-free (P_ext == 0, world_sym == NONE)
 *    runs carried-remainder port race without self-confirmation.
 *  - Renormalization (`simplex_quotient`): merges interior vertices whose cross-scaled pair_meet annihilation
 *    residual falls within exact Cauchy-Schwarz spread R^2 <= d * su * sv * (su + sv) (exact Count arithmetic,
 *    zero magic thresholds, zero max_cells cap).
 */
#ifndef SIMPLEX_H
#define SIMPLEX_H

#include "card/card.h"
#include "cores/cores.h"
#include "medium/medium.h"
#include "number/number.h"

#include <stdbool.h>
#include <stddef.h>

/* Sign-symmetric oriented count pair in registers (host C23 and NVPTX). */
typedef struct { size_t fore, back; } RegPair;

static inline RegPair rpair_zero(void) { return (RegPair){0, 0}; }

static inline RegPair rpair_add(RegPair a, RegPair b, size_t *heat) {
    size_t f = a.fore + b.fore, bk = a.back + b.back;
    size_t met = f < bk ? f : bk;
    f -= met, bk -= met;
    if (heat) *heat += met + met;
    return (RegPair){f, bk};
}

static inline size_t rpair_mag(RegPair a) {
    size_t met = a.fore < a.back ? a.fore : a.back;
    return (a.fore - met) + (a.back - met);
}

/* Dynamic topological bit-field: grows by Fibonacci need, SPAN_PLACES simplices per word. */
typedef struct {
    span *w;
    size_t words, cap;
} BitField;

static inline bool bf_has(const BitField *b, size_t idx) {
    size_t wi = idx / SPAN_PLACES;
    if (wi >= b->words) return false;
    return ((b->w[wi] >> (idx % SPAN_PLACES)) & (span)1) != 0;
}

typedef enum { V_PORT = 0, V_CYCLE = 1, V_FACE } VertexKind;

typedef struct {
    size_t dst;
    size_t g;
    size_t rem_fore, rem_back;
} PortEdge;

typedef struct {
    size_t u0, u1, target;
    size_t next_u0;    /* intrusive incidence chain per u0 for O(prev_active_degree) CPU propagation */
} Face;

typedef struct {
    size_t kind, depth, merged;
    size_t heat, visits;
    size_t edge_off, edge_len, edge_cap;
    size_t u0_head;    /* head of Face incidence list where face.u0 == this vertex */
} Vertex;

typedef struct {
    size_t unit_pulse;   /* quantum from the medium (SPAN_PLACES by default) */
    size_t n_ports, port_cap;
    size_t *port_sym;
    size_t *port_v;
    Owed *port_owed;

    size_t n_v, v_cap;
    Vertex *v;
    size_t *v_depth;
    size_t *v_wave;
    size_t *prev_wave;

    size_t n_edges, edge_cap;
    size_t *e_dst, *e_g, *e_rf, *e_rb;
    size_t *v_eoff, *v_elen;

    size_t n_faces, face_cap;
    Face *face;
    size_t *f_u0, *f_u1, *f_tgt;

    size_t n_cycles, cycle_cap;
    size_t *cycle;

    BitField act_v, prev_act_v, switched_v;
    size_t *act_list, *act_share, act_len, act_cap;
    size_t *prev_list, prev_len, prev_cap;

    size_t *drives, *flow, scratch_ports;

    /* Counters & stats */
    size_t steps, heard, hits, captured_flow, births, quotients;

    /* Hardware surfaces */
    Crew *crew;
    Card *card;
    bool card_dirty;
    size_t d_v_cap, d_f_cap, d_e_cap, d_p_cap, d_bf_cap;
    size_t d_prev_bf, d_act_bf, d_prev_wave, d_v_wave;
    size_t d_f_u0, d_f_u1, d_f_tgt, d_f_out;
    size_t d_act_list, d_act_share, d_v_eoff, d_v_elen, d_e_dst, d_e_g, d_drives;
} Simplex;

/* Card kernel operand bundle (shared between simplex.c and simplex.card.c). */
typedef struct {
    size_t n_faces, n_ports, n_act, bf_words;
    size_t prev_bf, act_bf, prev_wave, v_wave;
    size_t f_u0, f_u1, f_tgt, f_out;
    size_t act_list, act_share, v_eoff, v_elen, e_dst, e_g, drives;
} SimplexOps;

extern const CardLane simplex_lanes[];

/* Exact L1-unitary wave-digital scattering at one vertex with arbitrary G[0..k-1] > 0.
 * Conserves sum_j |out[j]| + heat == sum_i |arriving[i]| identically, with phase-inverting reflection when G_i < G_rest. */
void simplex_scatter_vertex(const RegPair *arriving, const size_t *G, size_t k,
                            Owed *rem_ref, Owed *rem_tx, RegPair *out, size_t *heat);

/* Lifecycle & topology operations. */
void simplex_init(Simplex *s, Crew *crew, Card *card);
void simplex_free(Simplex *s);
void simplex_reset_wave(Simplex *s);

size_t simplex_canon(const Simplex *s, size_t v);
size_t simplex_ensure_port(Simplex *s, size_t sym);
size_t simplex_add_cycle_vertex(Simplex *s);
size_t simplex_add_face_to(Simplex *s, size_t u0, size_t u1, size_t target);
void simplex_excite_vertex(Simplex *s, size_t v);

/* The ONE unified dynamical step: world_sym != NONE (clamped, P_ext != 0) vs NONE (free, P_ext == 0). */
size_t simplex_step(Simplex *s, size_t world_sym);

/* Dimensionless renormalization quotienting (R^2 <= d * su * sv * (su + sv) in exact Count arithmetic). */
size_t simplex_quotient(Simplex *s);

/* Read current conserved port flow distribution (sum == unit_pulse). */
void simplex_scatter_to_ports(Simplex *s);

#endif
