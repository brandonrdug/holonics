/* simplex.h: the medium, one step for listening, writing and learning (docs/THE_LAW.md states it with its plain twins).
 *
 * Complex. Vertices are contexts: the ground (the empty context), one port a symbol (the context of one symbol), and the dual
 * vertex of each face. A face sigma = (u0, u1) -> v fires at a moment when u0 was active the moment before and u1 is active now,
 * so v holds the context u0's then u1's: the active vertices at a moment are every held context that ends there, each once. A
 * vertex's depth is its context's length. Faces are born where she misses (division) and vertices whose futures agree within their
 * own sampling noise are glued into one class (fusion, `simplex_quotient`), after which the complex is a graph, not a tree.
 *
 * Counts of counts. Each vertex holds, for each port it has been followed by, a count c(w): at the deepest active vertex the times
 * w followed it; at every shallower one the number of distinct deeper vertices through which w first arrived there (a new edge
 * below sends one count up, an old one stops the return). Each vertex keeps its total n and its distinct successors T; each depth
 * keeps how many of its edges hold one count and how many two, N1 and N2: frequencies of frequencies.
 *
 * Wave. A pulse of W = 2^(SPAN_PLACES/2) enters the deepest active vertex. Each vertex is a junction: its successor w takes
 * (c(w) - D) / n of what arrives, and the rest, D T / n, goes on to the next shallower active vertex, then the ground, then evenly to
 * every port. D = N1 / (N1 + 2 N2) at the vertex's depth (the leave-one-out estimate from frequencies of frequencies). Every split is
 * a floor whose remainder goes on with the escape, so the ports always hold exactly W. Plain twin: interpolated Kneser-Ney with one
 * discount per order (Chen and Goodman, 1998) over an unbounded, data-grown context set, deterministic as the sequence memoizer's
 * minimal-path approximation (Wood and others, 2009).
 *
 * Boundary. Listening: the world's symbol is compared with the ports' flow (a hit when it holds the most), returns along the
 * active vertices (the counts above), and divides one context: the shallowest of two moments ago not yet followed by the last
 * symbol is extended by it, one face a symbol heard. Writing: nothing is clamped, and nothing learns. A mouth fires on a coincidence,
 * as a face does: its drive is the flow met by itself, f^2, and the drives are dealt one symbol a moment by carried remainders
 * (sigma-delta, simplex_deal), with no draw and no pick of the most. Plain twin: sampling at temperature 1/2, without a draw.
 */
#ifndef SIMPLEX_H
#define SIMPLEX_H

#include "card/card.h"
#include "number/number.h"

#include <stdbool.h>
#include <stddef.h>

typedef struct { size_t owed, paid; } Owed; /* the dealer's position at one exit: what it is owed and was paid, met as a pair */

/* The dealer hands n counts to k exits one at a time, each to the exit most owed: every exit is owed its width for each count dealt,
 * and the exit chosen is paid the whole. Nothing is split and nothing drawn: over the counts dealt each exit's share stays within a
 * bounded number of counts of its width's share. Widths may change between counts; the position carries over. */
void simplex_deal(size_t *got, size_t n, const size_t *width, Owed *at, size_t k);

typedef struct {
    span *w;
    size_t words, cap;
} BitField; /* one bit a vertex, SPAN_PLACES vertices a span, grown by need */

static inline bool bf_has(const BitField *b, size_t idx) {
    size_t wi = idx / SPAN_PLACES;
    if (wi >= b->words) return false;
    return ((b->w[wi] >> (idx % SPAN_PLACES)) & (span)1) != 0;
}

typedef enum { V_GROUND = 0, V_PORT = 1, V_FACE } VertexKind;

typedef struct {
    size_t u0, u1, target;
    size_t next_u0; /* the next face whose u0 is this one's: each vertex lists the faces it starts */
} Face;

typedef struct {
    size_t kind, depth, merged;
    size_t n;                /* its counts' total */
    size_t last;             /* the port of its context's last symbol */
    size_t edge_off, edge_len, edge_cap;
    size_t u0_head;
} Vertex;

typedef struct { size_t once, twice; } Tally; /* one depth's frequencies of frequencies: edges holding one count, two */

typedef struct {
    size_t wave; /* W */
    size_t ground;
    size_t n_ports, port_cap;
    size_t *port_sym, *port_v;
    Owed *port_owed;

    size_t n_v, v_cap;
    Vertex *v;
    size_t *v_wave, *prev_wave;

    size_t n_edges, edge_cap;
    size_t *e_dst, *e_c;

    size_t n_faces, face_cap;
    Face *face;
    size_t *f_u0, *f_u1, *f_tgt;

    Tally *tally;
    size_t tally_len, tally_cap;

    BitField act_v, prev_act_v, seen;
    size_t *act_list, act_len, act_cap;
    size_t *prev_list, prev_len, prev_cap;
    size_t *chain, chain_len, chain_cap; /* the active vertices deepest first, then the ground: the wave's path */

    size_t *flow, scratch_ports;

    size_t steps, heard, hits, births, quotients;
    size_t captured_hi, captured_lo; /* the world's symbol's flow summed over what she heard, as hi W + lo */

    Card *card;
    bool card_dirty;
    size_t d_v_cap, d_f_cap, d_bf_cap;
    size_t d_prev_bf, d_act_bf, d_prev_wave, d_v_wave;
    size_t d_f_u0, d_f_u1, d_f_out;
} Simplex;

/* The card's operands for the face sweep (simplex.c and simplex.card.c). */
typedef struct {
    size_t n_faces, bf_words;
    size_t prev_bf, act_bf, prev_wave, v_wave;
    size_t f_u0, f_u1, f_out;
} SimplexOps;

extern const CardLane simplex_lanes[];

void simplex_init(Simplex *s, Card *card);
void simplex_free(Simplex *s);
void simplex_reset_wave(Simplex *s);

size_t simplex_canon(const Simplex *s, size_t v);
size_t simplex_ensure_port(Simplex *s, size_t sym);

/* The one step: world_sym clamps the boundary (listening); NONE leaves it free (writing). Returns what she said: her best guess
 * when listening, the symbol dealt when writing. */
size_t simplex_step(Simplex *s, size_t world_sym);

/* Fusion: glue face vertices whose futures agree within sampling noise, R^2 <= d su sv (su + sv) where R is the L1 residual of
 * their cross-scaled counts. Returns how many were glued. */
size_t simplex_quotient(Simplex *s);

/* The ports' flow (sums to W) for the active vertices as they stand. */
void simplex_flow(Simplex *s);

#endif
