/* simplex.h: the medium, one step for listening, writing and learning (docs/CONCEPTS.md states it with its plain twins).
 *
 * Complex. Vertices are contexts: the ground (the empty context), one port a symbol (the context of one symbol), and the dual
 * vertex of each face. A face sigma = (u0, u1) -> v fires at a moment when u0 was active the moment before and u1 is active now,
 * so v holds the context u0's then u1's: the active vertices at a moment are every held context that ends there, each once. A
 * vertex's depth is its context's length. Faces are born where she misses (division); the complex is a tree. (Fusion, gluing
 * vertices whose futures agree, never ran on the stream and left on December 14; its last tree is b747cbd2f.)
 *
 * Counts of counts. Each vertex holds, for each port it has been followed by, a count c(w): at the deepest active vertex the times
 * w followed it; at every shallower one the number of distinct deeper vertices through which w first arrived there (a new edge
 * below sends one count up, an old one stops the return). Each vertex keeps its total n and its distinct successors T; each depth
 * keeps how many of its edges hold one count and how many two, N1 and N2: frequencies of frequencies.
 *
 * Wave. A pulse of W = 2^(SPAN_PLACES/2) enters the deepest active vertex. Each vertex is a junction: it holds part of what arrives,
 * deals what it holds among its successors as c(w) - D, D = N1 / (N1 + 2 N2) at its depth, and passes the rest to the next shallower
 * active vertex, then the ground, then evenly to every port. A junction deals by the floors of its running sum, so its shares tile
 * exactly what it holds, and what it does not hold goes on: the ports hold all of W. Hearing then costs what is active: one
 * context's shares are read off its edges, the ground's off a tree of its running sums, and the even rest in closed form. How much a junction holds is its tube's: junctions are classed by (the places of n, T), and when the world's symbol comes its
 * flow returns along the junctions it came through, crediting each class with the part its junction gave and debiting it with the
 * part that reached it and was given further on. A class holds (carried + h) / (carried + missed + K), with h / K = (n - D T) / n
 * as Kneser-Ney would hold. Plain twin: interpolated Kneser-Ney (Chen and Goodman, 1998) over an unbounded, data-grown context set,
 * deterministic as the sequence memoizer's minimal-path approximation (Wood and others, 2009), with its interpolation weights
 * learned online by expectation-maximization over classes of contexts, as PPMZ's secondary escape estimation classes its escapes.
 *
 * Boundary. Listening: the world's symbol is compared with what she would have said (a hit when it is the same): of the ports each
 * active context and the ground holds most counts for, the one with the most flow. It returns along the
 * active vertices (the counts above), and divides one context: the shallowest of two moments ago not yet followed by the last
 * symbol is extended by it, one face a symbol heard. Writing: nothing is clamped, and nothing learns. A mouth fires on a coincidence,
 * as a face does: its drive is the flow met by itself, f^2, and one mouth fires a moment (simplex_pick), with no draw and no pick of
 * the most. Which mouth is a division of her one carried remainder, the whole number the world pushed in as she heard: hearing and
 * writing are one map crossed two ways. Plain twin: sampling at temperature 1/2, with an asymmetric numeral system's decoder (Duda)
 * run on what its coder took in where a sampler draws.
 */
#ifndef SIMPLEX_H
#define SIMPLEX_H

#include "card/card.h"
#include "cores/cores.h"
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

void bf_set(BitField *b, size_t idx);
void bf_clear(BitField *b);
void bf_free(BitField *b);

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

/* A vertex is a record of the medium's pool `vx`, each field as wide as the most it has held: its depth, its counts' total n, where
 * its edges and its faces lie in their pools and how many, which edge holds the most counts (the least port where several do), and
 * the port of its context's last symbol (none for the ground). A port vertex is the one its port names; every other is a face's. */
enum { V_DEPTH, V_N, V_EDGES, V_EDGE_LEN, V_FACES, V_FACE_LEN, V_TOP, V_LAST, V_FIELDS };
enum : size_t { EPOCH_PLACES = SPAN_PLACES >> 1 >> 1 >> 1 }; /* an epoch: a byte's places of moments */
enum { E_PORT, E_COUNT, E_EPOCH, E_FIELDS };  /* an edge: the port it goes to, its count, the epoch it was made in */
enum { F_CHILD, F_PORT, F_FIELDS };  /* a face at its start: the vertex it leads to, the port of its other vertex */

typedef struct { size_t *at, n, cap; } Spare;                            /* where runs of one room lie given back */
typedef struct { Records r; size_t used; Spare *spare; size_t n_spare, spare_cap; } Blocks; /* records handed out in runs of
                                                  * room_past(n), each run given back kept for the next of its room */

typedef struct { size_t once, twice; } Tally; /* one depth's frequencies of frequencies: edges holding one count, two */
typedef struct { size_t carried, missed; } Tube; /* how often a class of junctions held the symbol that came, and did not */
typedef struct { Tube *at; size_t len, cap; } TubeRow;

/* A junction the level above lends for one moment: masses on a few ports, dealt as a vertex deals its counts, met before the
 * contexts, its tube (the medium's, by the places of the mass lent) learning how much of the wave to hold. */
typedef struct {
    size_t *port, *mass, *before, len, cap, total; /* the ports in ascending order, each one's mass and the masses before it; the sum */
    size_t held, shift, y;       /* how it dealt this moment, and what it gave the world's symbol */
    size_t *flowed, flowed_cap;  /* told (simplex_tell): the flow each of its ports was told */
    size_t *then, then_cap;      /* and what each junction told before it this moment held then */
    bool whole;                  /* told whole (simplex_tell_whole): it holds what its tilt moves, not what its tube learned */
    bool claims;                 /* a share (simplex_lend_share): its masses are parts of the wave, to 2^-16 */
    bool priced;                 /* this particular share was already priced by its receiver */
    bool escape;                 /* met at the escape (simplex_lend_escape): after the contexts, beside the stretches */
    size_t least;                /* and the least tilt it was told, to 2^-16 */
} Lent;

/* A port a stretch holds, in a tree of them in port order kept balanced by height (Adelson-Velsky and Landis), each node with its
 * subtree's counts and ports: what comes before a port is read down one path. */
typedef struct {
    size_t port, count, left, right, height, counts, ports;
} Held;

/* A stretch: the last `span` symbols the medium heard, held as a junction of its own on the wave's path, met after the contexts and
 * before the ground. It deals as a vertex does, its counts the ports among those symbols, and its tube learns how much of the wave
 * to hold, as every junction's does. A place's stretch holds only what that place heard, so its room is what it holds. */
typedef struct {
    size_t span;                 /* how many of the medium's last symbols it holds */
    size_t *ring, at, n, ring_cap; /* their ports, the oldest at `at` once it is full, n of them */
    Held *node;                  /* the ports it holds, from root; nodes given back are kept from spare on */
    size_t root, n_node, node_cap, spare;
    size_t types, once, twice;   /* the ports it holds, those held once, twice */
    size_t in, y;                /* the wave that reached it this moment, and what it gave the world's symbol */
    size_t held, den, disc, total, shift; /* how it dealt this moment (held nought: it dealt nothing) */
} Stretch;

/* The card's part in her writing (simplex_write_on): the flow over every port, the drive and the pick's running sums, a lane a
 * port. What stays while she writes without learning, the ground's and each stretch's discounted counts before each port, is laid
 * there once and again whenever hearing has changed it (`key`, what it was laid from); the junctions of the wave's path and what is
 * lent are dealt by the processor, their few shares sent each moment. */
typedef struct {
    Card *card;
    size_t *key, n_key, key_cap;          /* what the runs on the card were laid from */
    size_t ports, stretches, sparse, gathers; /* the room laid on the card for each */
    size_t flow, drive, tilt, ground_run, blocks, red; /* a port each (the blocks' three each, fewer), and one */
    size_t stretch_run, stretch_len, stretch_deal; /* a stretch each, its runs a port each */
    size_t sp_port, sp_flow, gather, gathered;
    size_t *sp_port_h, *sp_flow_h, n_sp, sp_cap; /* the moment's few shares, gathered on the processor */
    size_t *run_h, run_cap;                       /* a junction's runs, laid out on the processor before they cross */
    size_t g_run;                                 /* the ground's whole run */
    bool tilted;
    size_t weigh_key, keyed, weight, weight_cap;  /* each port's key and how many are there; the keys' weights and their room */
} Writes;

typedef struct { size_t held, den, disc, total, shift; } Deal; /* what a junction holds, and its successors' discounted counts */

/* A place of the world she hears at once with others: its own wave through the one medium, while another place's is the medium's.
 * What is active and what was, what is lent to it and its stretches' rings are its own; every tube is the medium's. */
typedef struct {
    size_t *act, act_len, act_cap, *prev, prev_len, prev_cap;
    size_t *act_wave, act_wave_cap; /* with the card's waves: the wave each active vertex holds */
    Lent *lent;
    size_t n_lent, lent_cap;
    Stretch *stretch;
    size_t n_stretch, stretch_cap;
    size_t *told, n_told, told_cap;
} Place;

/* What a place heard: what it would have said, the world's symbol's flow and the flow of what it would have said. */
typedef struct { size_t said, flow, most; } Heard;
/* Keep the diagonal of the individual deposits when pooling their
 * mass. Only the cross terms involve two distinct witnesses. */
typedef struct { size_t mass, diagonal; } Agreement;

/* Every opportunity has a known successor. The diagonal groups
 * departures by their whole place before taking the square. */
typedef struct { size_t trials, exits; unsigned __int128 diagonal; } Departures;
size_t simplex_exit_radius(const Departures *a, size_t exits, size_t total);

/* The medium laid on the card (simplex_lay), where moments are heard a lane a place: a vertex as M_FIELDS words, its edges' and its
 * faces' pools as runs (a run's room the least Fibonacci number at or above its length, as on the cores), each edge its port, its count and its node of its vertex's running sums, its edges in the order of their ports but for a tail
 * of new ones no longer than the square root of its run (merged in when it grows past it), and each face one word (its vertex, whose last is its port),
 * a depth's tallies two, the tubes a table whose rows are the places of a junction's counts, of its top successor's and of its
 * depth, each row as long as the most successors a junction of the row has had, and the ground's running sums. Each place keeps its active and previous vertices there; what a place hears and what it
 * changes are kept a lane a place until its changes meet. What the level above lends a place for the moment is sent with it, a
 * junction a record and its ports and running masses after, and the lent junctions' tubes lie in a table of their own. Each
 * place's stretches lie there too, a stretch's ports in order with their counts, met before the ground and moved on as the moment
 * ends. */
enum { M_DEPTH, M_LAST, M_N, M_TOP, M_EDGES, M_EDGE_LEN, M_SORTED, M_FACES, M_FACE_LEN, M_ASKED, M_FACES_ASKED, M_FIELDS }; /* a
       * vertex on the card: its run of edges is in its ports' order up to M_SORTED, a tail after it in the order made */
enum { X_PORT, X_COUNT, X_SUM, X_EPOCH, X_FIELDS };        /* an edge on the card: its port, its count, its node of its vertex's
                                                            * running sums in the order of its ports (Fenwick), its epoch made */
typedef struct { size_t words, at[M_FIELDS], shift[M_FIELDS], mask[M_FIELDS]; } Pack; /* a record's fields packed in its words, each
       * field as many binary places as it may need and whole within a word (one that would pass the word's end starts the next);
       * a field that may hold none holds it as every place set */
enum { H_FLOW_LO, H_MOST_BEST, H_WORDS };                   /* what a place heard, packed bit-exact into 2 words */
enum { C_TUBE, C_CARRIED, C_MISSED, C_WORDS };              /* a tube's credit */
enum { S_VX, S_EX, S_FX, S_TALLY, S_GSUMS, S_PORT_V, S_PORT_HELD, S_LENT, S_TELL, S_TOLD, S_EPOCH, S_SPANS }; /* the arrays that grow where they lie */
enum { TELL_K, TELL_ROW, TELL_LEAST, TELL_WORDS }; /* a telling sent to the card: whose, its tilts' row (a tilt a port), the least */
enum { J_PLACE, J_TUBE, J_LEN, J_TOTAL, J_OFF, J_HELD, J_SHIFT, J_Y, J_LO, J_CREDIT, J_CARRIED, J_MISSED, J_CLAIMS, J_ESCAPE, J_WORDS }; /* a lent
       * junction: its place, tube, ports and mass, where its ports lie; what it holds of the wave, gives the world's symbol, gives
       * the ports below it, its tube's credit, and whether it is a share */
enum { JIN_PL_TUBE, JIN_LEN_FL, JIN_TOTAL, JIN_OFF_IN, JIN_OFF_OUT, JIN_WORDS }; /* compact 5-word upload unpacked on-card */
enum { R_N, R_AT, R_TYPES, R_ONCE, R_TWICE, R_HEAD }; /* a place's stretch on the card: how many it holds, where its oldest is,
       * the ports it holds, those held once, twice; then its ring of `span`, its ports in order, their counts, and the counts before
       * each port (span + 1) */
enum { T_HELD, T_SHIFT, T_TOTAL, T_DEN, T_DISC, T_Y, T_LO, T_CREDIT, T_CARRIED, T_MISSED, T_WORDS }; /* a lane's stretch this
       * moment: what it holds of the wave and how it deals, what it gives the world's symbol and the ports below it, its credit */
enum { L_REQ, L_ETOUCH, L_FTOUCH, L_TOUCHED, L_BORN, L_NEED_E, L_NEED_F, L_GROW, L_FREED, /* a moment's lists and needs,
       * emptied as it begins; whether a tube's row must grow; the runs let go */
       L_DEEPEST, L_WIDEST, L_USED_E, L_USED_F, L_ELANES, L_FLANES, L_LANES, L_GONE_E, L_GONE_V, L_WORDS }; /* the deepest vertex, the most active a
       * place has had, the pools' use, the edges and the faces its vertices' new runs hold, the lanes of the places' paths */
enum { FA_COUNT, FA_BASE, FA_LEN, FA_OLD, FA_NEW, FA_WORDS }; /* a vertex asked for faces: its lanes merging them and the first,
                                                            * its faces before, their run before and after */
enum { EA_COUNT, EA_BASE, EA_LEN, EA_SORTED, EA_OLD, EA_NEW, EA_TOP, EA_WORDS }; /* a vertex whose new edges are merged in: its
                                                            * lanes merging them and the first, its edges before and those in order,
                                                            * their run before and after, its top's port */
typedef struct {
    size_t places, np, ports, ground, wave, n_v, cap, stride; /* counts: this moment's places, the ports as it began and
                                                     * once its new ones are made, the ground, W, the vertices once its ports are
                                                     * made, a place's room, the ranking's block */
    size_t from, to;                                /* counts: fresh room for vertices, from and to */
    size_t tube_p, tube_d;                          /* counts: the tubes' table's sides */
    size_t deep_most;                               /* counts: no context deeper is made active (nought: any) */
    size_t vx, ex, fx, tally, tube, gsums, port_v, port_held; /* the medium */
    Pack vp, ep, vq, eq;                            /* a vertex's and an edge's fields as packed; as they were, while laid again */
    size_t vx_to, ex_to;                            /* the vertices and edges laid again */
    size_t stage_at, stage_e, stage_f;              /* a part of the vertices brought back: where each one's runs gather, and them */
    size_t tube_row, tube_need;                     /* each row of the tubes' table: where its cells lie and how many, and how
                                                     * many it must hold once the moment ends */
    size_t tube_to, tube_row_to, n_cells;           /* the table laid again with longer rows: its cells, rows, how many cells */
    size_t free, freed;                             /* the runs let go, a list a room (edges' rooms, then faces'), and those a
                                                     * moment let go: where, its room, and whether faces */
    size_t y, act, alen, prev, plen;                /* each lane's port and place; each place's active and previous vertices */
    size_t pack, pack_at, pack_room, packs;         /* each place's active vertices end to end, where each place's begin, the
                                                     * room, and the places packed */
    size_t chain, chain_len, chain_in, chain_y, heard; /* each lane's wave's path: the junctions, the wave that reached each and
                                                     * what each gave the world's symbol; what the lane heard */
    size_t deal, part, has, tops, topflow, top_order, n_tops, left; /* on the path: how each deals, what it gave the ports before the world's
                                                     * symbol, whether it has met it, the port it holds most for and that port's flow
                                                     * from the path; a lane's junctions in the order of those ports, how
                                                     * many, and the wave left past the ground */
    size_t credit, n_credit, counted, n_counted, u0, u1; /* each lane's changes: credits, returning contexts, what it divides */
    size_t next, rv, ry, rp, re, fnext, lists, touched; /* the edges asked for (vertex, port, lane, the edge made) and the faces,
                                                     * listed a vertex */
    size_t edge_at, edge_tmp, erank, elevel;       /* each vertex asked for edges, EA_WORDS; its old edges copied aside, then
                                                     * its tail's and new ports in order; the ranking's blocks of their lanes;
                                                     * the binary place of the running sums laid at this launch */
    size_t lane_at, lane_first, n_lanes;            /* the lanes of the places' paths, a junction each: each one's place lane,
                                                     * each place lane's first, and how many */
    size_t forgets;                                 /* compaction lets go edges held once an epoch (Simplex.forgets) */
    size_t cnone;                                   /* the ports whose units are spelled by none below, a word each (nought: none) */
    size_t epochs, epoch;                           /* each vertex's last epoch crossed and how many epochs it was crossed in, two
                                                     * words; the moment's epoch (its moments' count's places past a byte's) */
    size_t cmark, cto, cbins, cvx, cbin, cdepth, cblock; /* letting go where it is laid (simplex_compact): each vertex's mark
                                                     * (nought kept, else its leaf's bin and one), its number anew (NONE: let go),
                                                     * the leaves by bin, the records moved, the last bin let go, the deepest depth
                                                     * and the run of vertices a lane numbers */
    size_t pairs;                                   /* by (port, port): the counts of the faces of the contexts of two that
                                                     * end in the first and lead to the second, and their squares */
    size_t face_at, face_tmp;                       /* each vertex asked for faces, FA_WORDS; its old faces copied aside */
    size_t creator, rank, rank_to, vid;             /* a new face's maker, ranked, and its vertex */
    size_t n_lent, lent_off, lent_n, lent, lent_w;  /* what is lent this moment: how many junctions, each lane's first and how
                                                     * many, the junctions, their ports and running masses */
    size_t lent_in, lent_win;                       /* compact uploaded lent headers and packed (port,mass) body */
    size_t inflect_bin, y_packed;                   /* Stage 36: inflection-weighted leaf_bin & 1-word packed (port,skip,place) */
    size_t lent_tube, lent_room;                    /* the lent junctions' tubes, and the junctions they have room for */
    size_t n_str, str, str_tube, str_lane;          /* the stretches: how many, where each one's places lie and its span (two
                                                     * words a stretch), their tubes, each lane's stretches this moment */
    size_t most_told, told_round;                   /* what is told this moment: the most tellings a lane has (nought: none), the
                                                     * one being told */
    size_t n_tell, tell_in;                         /* compact (lane, TELL_WORDS) tellings unpacked on-card */
    size_t tell_off, tell_n, tell, tell_rows;       /* each lane's first telling and how many, the tellings, their tilt rows */
    size_t told_held, told_left, told_y;           /* a telling's round: what each junction of a lane's path holds, the wave left,
                                                     * the world's symbol's flow */
    size_t told_n, told_rec, told_w, told_then, told_flowed, told_flow; /* each lane's junctions told so far and their records;
                                                     * where their ports lie in what is lent (words past its start); what those
                                                     * told before each held as it was told, the world's symbol's flow then, and
                                                     * a lane's flow over every port */
} MomentOps;

typedef struct {
    Card *card, *loaded;         /* where the medium lies while laid; the card the moment's kernels are loaded on */
    MomentOps o;
    size_t span[S_SPANS], held[S_SPANS]; /* the medium's growing arrays, and what each holds in octets */
    size_t places, lanes, lane_cap; /* the room laid: places, lanes, and the place's room the lanes were laid for */
    size_t at_places, at_lanes;  /* where the places' arrays and the lanes' lie */
    size_t fresh_v;              /* the vertices' room made fresh on the card */
    size_t most_n, widest, deepest, tally_words; /* the most counts a vertex may hold, the most active vertices a place has had,
                                  * the deepest vertex, the tallies laid */
    size_t *h;                   /* the processor's side of what crosses each moment: the ports and places, the lists, the heard */
    size_t *act_h, act_h_room, act_p; /* where a knower asks for them (contexts): how many vertices each place has active as its
                                  * last moment left it, where each place's begin, then them end to end as they crossed; the places */
    size_t *lend, n_lend, lend_cap; /* what is lent for the next moment, compact JIN_WORDS each */
    size_t *lend_w, n_lend_w, lend_w_cap, n_lend_w_out; /* compact input words and unpacked output extent */
    size_t *lend_h, lend_h_cap;  /* all of it as it goes to the card (pinned host memory) */
    size_t *tell_pin, tell_pin_cap; /* pinned host staging for S_TELL */
    size_t *tell_h, n_tell_h, tell_h_cap; /* what is told for the next moment, its place and TELL_WORDS each, in the places' order */
    size_t *rows_h, n_rows, rows_cap, *row_key, row_key_cap; /* their tilt rows, a port each, and the rows in the order of their
                                                     * whose, least and sum, to find one told before */
    size_t *str, str_cap;        /* each stretch's places on the card and its span, as the card's table holds them */
    size_t str_places, str_lanes; /* the places each stretch's room holds, the lanes' stretches the lanes' room holds */
    size_t edge_room, face_room; /* the words the old edges copied aside may take, and the faces */
    size_t pend_n, grow_off, grow_gen; /* a moment launched and not yet finished: its places; deferred L_GROW slot and card mark */
    bool grow_pending;           /* async L_GROW fetch queued, drained before next launch or compact */
    size_t vwidth[M_FIELDS], ewidth[X_FIELDS]; /* the places each field of a vertex and of an edge is packed in */
} Laid;

/* The card's operands for her writing's kernels (simplex.c and simplex.card.c). */
typedef struct {
    size_t n_ports, flow, drive, tilt, ground_run, ground_len, g_held, g_total, g_shift;
    size_t stretch_run, stride, stretch_len, stretch_deal, n_stretch, base, rest;
    size_t sp_port, sp_flow, n_sp, gather, gathered, n_gather;
    size_t shift, block, n_blocks, blocks, red;
    size_t key, weight;                             /* each port's key and each key's weight, or nought */
    size_t plain;                                   /* each port driven by its flow alone, not met by itself */
} WriteOps;

typedef struct { size_t v, total, top; } SpentV;
typedef struct { size_t v, e, delta; } SpentE;

typedef struct Simplex {
    bool read_tables; /* private file views for an asking instance */
    size_t wave; /* W */
    size_t ground;
    size_t n_ports, port_cap;
    size_t *port_sym, *port_v;
    size_t *port_held;            /* how many edges and contexts hold each port, but for the ground's edges and the port's own vertex
                                   * (on the card while it is laid there: simplex_ports_held) */
    size_t *port_of, port_of_len; /* each symbol's port, NONE where it has none: as long as the largest symbol heard */

    size_t n_v, max_depth;
    Records vx;                   /* the vertices */
    Blocks ex, fx;                /* each vertex's edges, and its faces in the order of their ports: found by halving */
    size_t ex_shared;             /* immutable packed edge rows [0 .. ex_shared); any mutation splits before update */
    bool ex_clean;                /* canonical shared layout already holds without intervening mutations */
    size_t *u0_head, link_cap;    /* the faces each vertex starts as a list, newest first, once the card or a reader asks */
    size_t *v_wave, *prev_wave, wave_cap; /* the card's waves: every wave is one pulse W, and the cores read only who is active */

    size_t n_edges;
    size_t *ground_sums, ground_sums_cap; /* the ground's counts as a tree of running sums (Fenwick), its edges in port order */
    bool ground_unordered;               /* a ground edge was made out of port order: its running sums are not a port's */

    size_t n_faces, face_cap;
    Face *face;                   /* the faces as they were born, kept once the card or a reader asks (simplex_faces) */
    size_t *f_u0, *f_u1, f_cap;

    Tally *tally;
    size_t tally_len, tally_cap;
    TubeRow *tube; /* the junctions' tubes, by the places of a junction's counts, then by its successors */
    size_t tube_len, tube_cap;

    BitField act_v, prev_act_v, seen;
    size_t *act_list, act_len, act_cap;
    size_t *prev_list, prev_len, prev_cap;
    size_t *chain, chain_len, chain_cap; /* the active vertices deepest first, then the ground: the wave's path */
    size_t *chain_in, chain_in_cap;      /* the wave that reached each */
    size_t *chain_y, chain_y_cap;        /* and what each gave the world's symbol */

    size_t *subset, subset_cap; /* scratch for a sparse read, apart from the last full wave */
    size_t *flow, scratch_ports;
    bool flow_valid;

    Lent *lent;                  /* what the level above lends of the next symbol, met before the contexts in their order */
    size_t n_lent, lent_cap;
    Stretch *stretch;            /* stretches of what the medium last heard, shortest first */
    size_t n_stretch, stretch_cap;

    size_t *spent, n_spent, spent_cap; /* the counts writing spent, as (vertex, edge), given back when she hears (simplex_spend) */
    SpentV *spent_v;
    size_t n_sv, sv_cap;
    SpentE *spent_e;
    size_t n_se, se_cap;
    size_t *told, n_told, told_cap;      /* the junctions told this moment (simplex_tell), in the order told */
    size_t *by_mass, by_mass_cap, by_mark_cap; /* masses gathered a port each, and the ports met marked a binary place each:
                                                * nought between gatherings (simplex_lend) */
    span *by_mark;
    Tube (*lent_tubes)[SPAN_PLACES + 1]; /* every place's lent junction j learns in lent_tubes[j], by the places of its mass */
    size_t n_lent_tubes, lent_tubes_cap;
    Tube *stretch_tubes;                 /* and its stretch k in stretch_tubes[k], of span stretch_spans[k] */
    size_t *stretch_spans, n_stretch_tubes, stretch_tubes_cap, stretch_spans_cap;
    Place *waves;                        /* the places' waves, while another's is the medium's */
    size_t n_waves, waves_cap, here;     /* and the place whose wave it is */
    bool contexts;                       /* a knower reads each place's active vertices (simplex_active_at) */
    size_t *changes, n_changes, changes_cap; /* what a moment changes, met at its end: credits, counts, a division */
    size_t steps, heard, hits, births; /* steps: a place's moment each; moments: one however many places hear */
    size_t moments;
    bool learns;                 /* writing learns from what she writes, as hearing does */
    size_t heard_flow, most_flow; /* hearing: the world's symbol's flow as it came, and the flow of what she would have said */
    size_t remainder;            /* her one carried remainder, a whole number from one pulse up: its top span */
    word *places;                /* and the places below it, a half span each, the latest on top */
    size_t *epochs, epochs_cap, epochs_n; /* brought back from the card: each of the first epochs_n vertices' last epoch crossed and
                                  * its epochs, two words (none where it was never laid) */
    size_t n_places, places_cap;
    size_t captured_hi, captured_lo; /* the world's symbol's flow summed over what she heard, as hi W + lo */

    Card *card;
    Crew *crew;                  /* the cores the medium is brought back on from the card; none: the caller alone */
    Laid laid;                   /* the medium laid on the card, where moments are heard (simplex_lay) */
    Writes writes;               /* her writing's sweeps over every port, on the card once simplex_write_on gives one */
    const size_t *weigh_key, *weight; /* while she writes: the first n_weigh ports' keys, each key's weight to 2^-16 (simplex_weigh) */
    size_t n_weigh, n_weight;
    bool card_dirty;
    size_t begun_n;               /* a moment begun on the cores, held till it ends (simplex_moment_begin): its places and symbols */
    const size_t *begun_place, *begun_sym;
    size_t deep_most;             /* set by the caller: no context deeper than this is made active (nought: any). A place's active
                                   * contexts are its room on the card at every lane, so a long repeat at one place widened every
                                   * lane's (December 18: depth 492 after the rung's world, 610 wide, 3.2 GB for level 0's lanes) */
    bool forgets;                 /* its symbols are units of the level below, whose numbers are named again once nothing holds them:
                                   * compaction lets go an edge still held once an epoch after it was made (simplex_compact) */
    const bool *spelled_by_none;  /* set by the caller for a compaction (nought: none): by port, a unit the level below lets go and
                                   * spells by nothing, its number waiting till nothing here holds it. What holds it is let go first:
                                   * an edge to it, a context ending in it and that context's edges, a leaf of it before any other */
    size_t d_v_cap, d_f_cap, d_bf_cap;
    size_t d_prev_bf, d_act_bf, d_prev_wave, d_v_wave;
    size_t d_f_u0, d_f_u1, d_f_out;
    size_t banded, band_first, *band_key, *band_w, band_cap; /* her mouth draws `banded` symbols from `band_first` as one pixel's
                                                  * kinds (the mouth by bands), and the ports' keys and the kinds' weights it lays */
    bool resolved;               /* retain a place per positive port through the final allocation */
    bool unified;                /* unified single-law wave: bypass durations/release_text distortion (BoundaryDuality.lean) */
    bool rollout_probe;          /* Epoch 2: read-only rollout clamp without mutating spent/tally/steps/moments */
    bool born_readout;           /* opt-in diagnostic beta=2 readout warp (default false; strictly tapped in Carto) */
    size_t spell_port, spell_time; /* next port and remaining allowance denominator of a certified word, for one choice */
    const Agreement *future;     /* historical continuations by symbol, during one choice */
    const Agreement *local;      /* transitions in the same neighbourhood, before fixing the suffix */
    const size_t *region;        /* likelihood ratios on this decision only */
    const size_t *forbid;        /* writing-only closer retention in 2^-16 (one: untouched) */
    size_t n_forbid;
    bool entry_limit;            /* only for this choice after a self-supplied cue */
    size_t entry_room;           /* clock's allowance, in cells of this wave */
    bool inflect_bin;            /* Stage 36: track inflection hits in high half of epochs & weight leaf_bin by them */
    const bool *lane_skip;       /* Stage 36: optional per-lane locked-contour mask skipping redundant face birth */
    size_t lane_skip_n;
    size_t accept;               /* share paid for by the observed context */
    const Departures *waiting;   /* departures at this age of a repeated unit */
    size_t repeated;
    bool plain;                  /* her mouth drives each port by its flow alone (nothing comes back from ahead: an open stretch),
                                  * not by its flow met by itself; a pixel's kinds, a turn that closes, still drive as their flow met
                                  * by itself, shared by their flows */
    void (*bridge)(void *self, const struct Simplex *s, size_t *drive); /* age-0 upper-level bridge before depart/guard */
    void *bridge_self;
    void (*stage_traced)(void *self, const struct Simplex *s, size_t stage, const size_t *drive); /* read-only observer across resolve() stages */
    void *stage_trace_self;
    void (*drive_traced)(void *self, const struct Simplex *s, const size_t *drive); /* read-only observer of final resolved drive */
    void *drive_trace_self;
    void (*traced)(void *self, struct Simplex *s); /* a reader of the flow she writes from, before the mouth (on the cores), and its self */
    void *trace_self;
} Simplex;

enum {
    SIMPLEX_STAGE_FLOW = 0,
    SIMPLEX_STAGE_DURATIONS,
    SIMPLEX_STAGE_RELEASE,
    SIMPLEX_STAGE_REGION,
    SIMPLEX_STAGE_LOCAL,
    SIMPLEX_STAGE_FUTURE,
    SIMPLEX_STAGE_SPELLING,
    SIMPLEX_STAGE_RES_A1,
    SIMPLEX_STAGE_RES_A2,
    SIMPLEX_STAGE_RES_B1,
    SIMPLEX_STAGE_RES_B2,
    SIMPLEX_STAGE_RES_C,
    SIMPLEX_STAGE_RES_LIVE,
    SIMPLEX_STAGE_BRIDGE_OUT,
    SIMPLEX_STAGE_DEPART,
    SIMPLEX_STAGE_ENTRY,
    SIMPLEX_STAGE_GUARD,
    SIMPLEX_STAGE_BORN,
    SIMPLEX_STAGES
};

/* The card's operands for the face sweep (simplex.c and simplex.card.c). */
typedef struct {
    size_t n_faces, bf_words;
    size_t prev_bf, act_bf, prev_wave, v_wave;
    size_t f_u0, f_u1, f_out;
} SimplexOps;

extern const CardLane simplex_lanes[], moment_lanes[];

void simplex_write_on(Simplex *s, Card *card); /* her writing's sweeps over every port on the card: the same symbols written */

void simplex_init(Simplex *s, Card *card);
void simplex_free(Simplex *s);
void simplex_reset_wave(Simplex *s);
void simplex_partition(Simplex *s); /* all lanes begin new intervals, learned counts retained */
void simplex_retire_places(Simplex *s, const size_t *places, size_t n); /* retire only the listed lanes on CPU or laid card */
void simplex_laid_probe(Simplex *s, size_t n_fibers, size_t stride, size_t *act, size_t *meta, size_t *out); /* read-only GPU/laid probe/pick/hop */

size_t simplex_kind(const Simplex *s, size_t v);
/* An exact context already held, on the cores. No allocation or activation,
 * even if a query includes names the medium has never heard. */
size_t simplex_context(const Simplex *s, const size_t *symbols, size_t n);
/* Place k's active vertices as its last moment left them, into *n how many: laid on the card, as they crossed at that moment's end
 * (with `contexts` set). Nothing may move while they are read. */
const size_t *simplex_active_at(const Simplex *s, size_t k, size_t *n);
const Face *simplex_faces(Simplex *s); /* the faces as they were born, laid out on first asking and kept from then on */
/* Each context of two symbols b x held (both below K), with the contexts y b x deeper than it: into total[b K + x] the sum of their
 * counts' totals, into squares[b K + x] the sum of their squares (both added to). Read on the cores: not while laid on the card. */
void simplex_pairs_before(Simplex *s, size_t K, size_t *total, size_t *squares);
/* The medium kept to at most `keep` vertices: its leaves let go, the deepest first, then the fewest counts, then the oldest (on
 * the cores). */
void simplex_compact(Simplex *s, size_t keep);
/* Deduplicate identical immutable outgoing edge rows into [0 .. ex_shared) with zero persistent
 * index overhead. Any subsequent mutation splits the modified vertex before updating (COW). */
void simplex_share(Simplex *s);
/* The medium on the cores written to f, and read back into a medium made by simplex_init: hearing on from where it was saved is
 * hearing on without it, word for word (what it can make again, its faces' lists and the card's, is made again as asked). */
void simplex_save(const Simplex *s, void *file); /* a FILE * */
void simplex_load(Simplex *s, void *file); /* a FILE * */
size_t simplex_ensure_port(Simplex *s, size_t sym);

/* How many edges and contexts hold each port, by port, but for the ground's edges and the port's own vertex: a port none holds has
 * been let go but for its count at the ground and what its own vertex learned. simplex_port_holders counts them afresh on the
 * cores, as the sanitized checks do. */
const size_t *simplex_ports_held(Simplex *s);

/* The ports that have followed symbol a as a context of one symbol (its port's edges, in order), into out (room for every port):
 * how many. On the cores only: nought while the medium is laid on the card. */
size_t simplex_followers(const Simplex *s, size_t a, size_t *out);
size_t simplex_port_holders(const Simplex *s, size_t sym);

/* The one step: world_sym clamps the boundary (listening); NONE leaves it free (writing). Returns what she said: her best guess
 * when listening, the symbol dealt when writing. */
size_t simplex_step(Simplex *s, size_t world_sym);
/* At a clamped writing step the receiver supplies the successor.
 * Price it under both the current flow and the final circle of
 * choices before following it. Neither counts as a lesson. */
typedef struct { size_t symbol, flow, arc; } Choice;
size_t simplex_clamp(Simplex *s, Choice *choice);

/* The boundary set by another part of her: the symbol moves the medium on as a heard one would, and nothing learns. */
void simplex_follow(Simplex *s, size_t sym);

/* The world's symbol heeded, as she is asked: read as she hears it (heard_flow, most_flow; returns her guess), its stretches
 * moved on, and nothing counted, credited, divided or taken into the mouth. On the cores. */
size_t simplex_heed(Simplex *s, size_t sym);

/* Her own symbol taken as a heard one is, its counts returned and a context divided, without crossing the mouth: writing that
 * learns as hearing does. */
void simplex_learn(Simplex *s, size_t sym);


/* A stretch of the last `span` symbols the medium hears, from the next moment on. */
void simplex_stretch(Simplex *s, size_t span);

/* Lent junction j for the next moment only: a mass on each of n ports, given in any order, each port once. */
void simplex_lend(Simplex *s, size_t j, const size_t *port, const size_t *mass, size_t n);
/* The same for a share, whose masses are parts of the wave to 2^-16 and no counts: before its tube has learned, the junction
 * holds their sum and no more. (As counts, a share that claims a hundredth of the wave is held nearly whole until its tube has
 * learned otherwise.) On the cores and, laid, on the card. */
void simplex_lend_share(Simplex *s, size_t j, const size_t *port, const size_t *mass, size_t n);
/* On the cores. Honour this offer's own calibrated fraction of what
 * reaches it. Leave the unclaimed flow to the remaining junctions. */
void simplex_hold_share(Simplex *s, size_t j);
/* The same share met at the escape: after the contexts, just before the stretches and the ground, so it takes only what the
 * contexts hold nothing of (Fable's plan, work 4: the classes of a level's units). On the cores only. */
void simplex_lend_escape(Simplex *s, size_t j, const size_t *port, const size_t *mass, size_t n);
/* Lent junction j, just lent, holds the whole wave that reaches it and not what its tube has learned: for a share that is hers to
 * fix as she says (the figure she holds for a turn), where its tube's hold is how far it could be trusted as a guess. */
void simplex_hold_whole(Simplex *s, size_t j);
/* What lent junction j gives port p of the flow as it stands (nought for one not met this moment): for reading her wave. */
size_t simplex_lent_gives(const Simplex *s, size_t j, size_t p);

/* The one door for what the nearest past cannot hold. A knower is a part of her beside the contexts: it hears a medium's
 * symbols, keeps a state they act on (what is open, where a sum stands, the phase of a turn, the class of a passage) and says
 * what that state expects, for each symbol a tilt: its share after this state over its share after any, to 2^-16. The wave
 * is told (simplex_tell) by a junction lent for the next moment: a port's mass is the flow the wave gives it as it stands,
 * and one place more so that a port it gives nothing can still be said, by its symbol's tilt less the least tilt said. The
 * junction holds what the tilt would move and the contexts keep the rest; were its tube's hold what the tilt moves over
 * all, the flow would be the contexts' times the tilt exactly. The tube learns that hold from what the junction gave the
 * world's symbol, as every tube does: a saying is trusted as far as it has been right, when she hears and when she writes
 * alike. Told junction k is lent junction SIMPLEX_TOLD + k: a level's lendings, each stretch four times the last, are fewer
 * than half a span's places. The wave meets the junctions told this moment before the lent ones, the last told first: a
 * knower told after another was told the flow with the other's junction in it, so its junction holds that flow with its own
 * tilt over it, and what it leaves goes on to the other's. So of what it gives the world's symbol, the other's share of that
 * flow is the other's too: each told junction's tube is credited with what it gave and with its part of what those told
 * after it gave, against the symbol's whole flow. (Credited with what it held alone, a knower told before one that is always
 * right held nothing and learned nothing.) A saying is told just before its wave's own step. A tilt is at most 2^16 times (2^32 as written); a symbol at or past n_sym
 * has a tilt of one. Nothing is told while the medium is laid on the card. */
enum : size_t { SIMPLEX_TOLD = SPAN_PLACES >> 1 };
typedef struct {
    void *self;
    void (*hear)(void *self, size_t sym);   /* the world's symbol: its state moves on and its tables learn */
    void (*follow)(void *self, size_t sym); /* her own symbol: its state moves on and nothing learns */
    void (*rest)(void *self);               /* a new prompt: no state */
    /* What its state expects: tilt[sym] for each symbol below n_sym, and into *state a small number naming the state's
     * kind, a tube each. False: it says nothing now. */
    bool (*says)(void *self, size_t *tilt, size_t n_sym, size_t *state);
    /* Its saying is no tilt on what the contexts allow but a share of its own: tilt[sym] its state's share of sym, to 2^-16,
     * lent beside the contexts as a junction (simplex_lend) whose tube learns how much of the wave to hold. For a part whose
     * state gives the next symbol a whole distribution that already counts what the contexts count (the rings: the symbol
     * before), where a tilt multiplied onto the contexts' flow would count it twice. */
    bool beside;
    /* Its state is hers to fix as she says (the class she holds, what she has opened, the stretch's kind she just said): its
     * tilt is then told whole (simplex_tell_whole), where as she hears its tube's hold stands. */
    bool hers;
    /* The world's symbol as she is asked: its state moves on as when it hears, and nothing is counted. None: as it follows. */
    void (*heed)(void *self, size_t sym);
    /* Place k's state becomes the one it hears, follows, rests and says from, where many places of a world are heard at once:
     * what it has learned is one, and each place has its own state. None: it has one place, hers, and where many places are
     * heard at once it neither hears nor says there. */
    void (*enter)(void *self, size_t k);
    /* For a knower beside the contexts that is hers: whether its state is hers now (the rings: a figure held for the turn she is
     * saying). As she says, its share then holds the whole wave that reaches it (simplex_hold_whole). None: whenever she says.
     * For a share that is not hers to fix, a true hold asks for the
     * offered fraction itself in both directions (simplex_hold_share).
     * For a tilt at one place: the proposed ratio already includes its earned strength. Apply that ratio as it stands
     * (simplex_tell_whole), both hearing and writing. None: its tube learns the strength. */
    bool (*holds)(void *self);
    /* Where many places tell at once (a place each): `telling(self, true)` before, `false` after, and between them `says_at`,
     * place k's saying, on any core and many places at once, its states and tables held still. None: one place at a time. */
    void (*telling)(void *self, bool many);
    bool (*says_at)(void *self, size_t k, size_t *tilt, size_t n_sym, size_t *state);
    /* And where many places hear at once: `hear_at`, places from to to of the moment's n hearing their symbols, each place's own
     * part, on any core; then, place by place in order, `enter` and `hear_rest`, what they learn together (or `hear_rest_all`
     * over the whole moment in one call, skipping laminar places). None: `hear`. */
    void (*hear_at)(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to);
    void (*hear_rest)(void *self, size_t sym);
    void (*hear_rest_all)(void *self, size_t n, const size_t *place, const size_t *sym);
} Knower;
void simplex_tell(Simplex *s, size_t k, const size_t *tilt, size_t n_sym);
/* The same, told whole: the junction holds what its tilt moves over all, B / (the least tilt + B) of the wave that reaches it,
 * and not what its tube has learned, so the flow is the contexts' times the tilt exactly. For a state that is hers to fix as
 * she says: the tube's hold is how far the state could be trusted as a guess when she heard. */
void simplex_tell_whole(Simplex *s, size_t k, const size_t *tilt, size_t n_sym);
/* The same, its tilt over nothing: a port's mass is the flow the wave gives it times its tilt, the least tilt said not taken
 * off, so a symbol its tilt only floors is still said in the junction, by its floor. For a saying that foretells some symbols
 * and may be wrong about the rest (a letter no unit she has heard begins). */
void simplex_tell_floored(Simplex *s, size_t k, const size_t *tilt, size_t n_sym);

/* The ports' flow (sums to W) for the active vertices as they stand. */
void simplex_flow(Simplex *s);
size_t simplex_wave_susceptibility(const size_t *dist, size_t np, size_t wave, size_t *mean_q16);
size_t simplex_susceptibility(Simplex *s, size_t *mean_q16);
/* The same deal on just the requested ports, duplicates allowed, unknowns
 * get zero. Preserves s->flow. As with simplex_flow, the medium is on the cores. */
void simplex_flow_subset(Simplex *s, const size_t *ports, size_t n, size_t *out);
/* Read the part paid by active faces on the cores. Pass each
 * positive contribution as (context, symbol, cells) in deal order.
 * Symbols may occur more than once. The return is the total paid.
 * Only depths above one. Leaves the flow, tubes and scratch intact.
 * The receiver must not change the medium during the visit. */
typedef void (*FaceVisit)(void *, size_t, size_t, size_t);
size_t simplex_visit_faces(const Simplex *s, FaceVisit visit, void *ctx);
/* Read the part paid by active faces (and optionally depth-1 vertices and stretches)
 * after virtually following `pending_sym` (or NONE for current state). Leaves *s intact. */
size_t simplex_visit_after(const Simplex *s, size_t pending_sym, bool depth1, bool stretches,
                           FaceVisit visit, void *ctx);
/* What the flow would give the symbol `wall` were she to follow the n symbols of `path` from here: the wave moved by each, the
 * wall listened for, and the wave put back as it was (nothing learns, the stretches do not take the path). The flow back from a
 * wall to a candidate before it (Fable's plan after Neon's December 16 work, work 3). Nought for a symbol never heard. */
size_t simplex_flow_after(Simplex *s, const size_t *path, size_t n, size_t wall);
/* The dissection's readings, on the cores, the flow as it stands (simplex_flow) and left as it was. What the contexts give port p
 * (returned), of it the ground's escape (*ground), and the deepest context that gives p anything (*depth; nought: the ground
 * alone); each port's drive as her mouth would lay it untilted (the flow, or met by itself, a pixel's kinds weighed as they are
 * drawn); a symbol's followers and the counts it holds for each (ports; returns how many). */
size_t simplex_contexts_give(Simplex *s, size_t p, size_t *ground, size_t *depth);
void simplex_drives(Simplex *s, size_t *drive);
bool simplex_mixed_entry(const Simplex *s, size_t x);
size_t simplex_followers_counted(const Simplex *s, size_t a, size_t *port, size_t *count);
/* The most that flow gives one port, of the ports each active context holds most counts for: what a step leaves as its
 * certainty, with nothing moved. */
size_t simplex_most(Simplex *s);

/* The mouth: one map on her carried remainder x, crossed one way to write and the other to hear. The drives are laid end to end
 * as arcs that tile a circle of exactly W places (each running sum taken to its place in W).
 *     write (pick):     r = x mod W,  y = the arc [lo, lo + a) that holds r,  x <- a (x div W) + (r - lo)
 *     hear y (take):    x <- (x div a) W + lo + (x mod a)
 * x starts at one pulse W. Its top span is in a register and the half spans below it on a stack: taking, a half span leaves
 * first when x div W has reached a, and picking, one returns when x has fallen below W. So x stays at or above W while anything
 * is beneath it, each take is undone exactly by the pick under the same drives, and symbols taken come back last first with x
 * where it began (the program's `mouth` line). Each port fires in its share; nothing is owed between moments, nothing is drawn
 * and nothing strides. Below one pulse with nothing beneath there is nothing left to choose with, and the most driven port
 * fires. simplex_step takes the world's symbol under the flow, and picks under the flow met by itself. */
size_t simplex_pick(Simplex *s, const size_t *drive);
size_t simplex_pick_of(Simplex *s, const size_t *drive, size_t n); /* the same mouth over n drives of the writer's own */
/* Her next port: the flow over every port, and the mouth over it met by itself, each port's drive tilted by tilt[p] when
 * a tilt is given (its entries from `from` to `to` changed since the last), the drives shifted down until their sum times the
 * most tilt holds in a span. The caller moves on (simplex_follow or simplex_learn). */
size_t simplex_write(Simplex *s, const size_t *tilt, size_t from, size_t to);

/* Her writing weighed besides: port p (below n) by weight[key[p]] to 2^-16, the key below k; the caller keeps both, and keys once
 * given do not change. NULL: unweighed. */
void simplex_weigh(Simplex *s, const size_t *key, size_t n, const size_t *weight, size_t k);

/* A tilt t weighed by w, both to 2^-16: their product over 2^16, the tilt's low places let go where the product would pass a word,
 * and every place set where even its top would; the same on the cores and the card. */
static inline size_t simplex_weighed(size_t t, size_t w) {
    size_t z, a = 0, half = SPAN_PLACES >> 1 >> 1;
    while (a < SPAN_PLACES && ckd_mul(&z, t >> a, w)) a++;
    if (a == SPAN_PLACES) return ~(size_t)0;
    if (a <= half) return z >> (half - a);
    return z >> (SPAN_PLACES - (a - half)) ? ~(size_t)0 : z << (a - half);
}
/* The mouth by bands. The K = `banded` symbols from `band_first` are kinds of one thing (the greys of a pixel, or lit and not): the
 * pixel's drive is shared by the kinds' flows, each kind its flow times the pixel's. Met by itself over sixteen kinds at once, a
 * pixel half nought and half ink spread over fifteen greys gave the ink a sixteenth of its drive; on 2,000 grey digits her
 * pixels were 123 in 1,000 inked against the world's 179. Drawn a band at a time, the flow met by itself at each band's two
 * sides (nought or not, then the Gray code's places, the coarse first), 186 and 179; but two kinds were then one band, each
 * its flow's square, and a figure averaging many digits gave its faint strokes to nought: on the whole rung the centred figures
 * held 83 inked in 1,000 and were drawn as asked 87 of 160 by the outside judge, main's 1,772 figures 111 and 109. By their
 * flows, 135 and 126, main's 131 and 120 (December 16, Brandon). The kinds together drive as their flows met by themselves, so
 * a pixel or another symbol is drawn as before and only how the kinds share it moves. Laid as each kind's weight on her mouth
 * (simplex_weigh) from the kinds' flows as she writes, on the cores and the card alike. */
/* Writing spends what she heard: each context the wave came through, the ground aside, gives up one of its counts for port y,
 * never its last, so a path she has written wears as she writes it again. What she spent comes back when she next hears. */
void simplex_spend(Simplex *s, size_t y);
/* Give back spent counts before a receiver reads the wave to tell it on the next hearing.
 * A listening step itself calls this, but the receiver needs that same wave before the step. */
void simplex_restore(Simplex *s);

/* The ground's count of port p, and (into *all) all its counts. */
size_t simplex_ground_count(const Simplex *s, size_t p, size_t *all);
/* Places of the world heard at once, place[i] hearing sym[i], the places in ascending order: every one reads the medium as the
 * moment began, their changes (the tubes' credits, the counts' return, a division each) meet at its end in that order, and then
 * each wave moves on. One place is one step (simplex_step). */
void simplex_moment(Simplex *s, size_t n, const size_t *place, const size_t *sym, Heard *out);
/* The same in two calls: begun (laid, its kernels launched up to its asks and none waited on; on the cores, nothing yet) and
 * ended (what each place heard, into out), so that work of the caller's that needs nothing of it goes on between them while the
 * card works. place and sym are held until it ends; nothing else of the medium is asked of it between them. */
void simplex_moment_begin(Simplex *s, size_t n, const size_t *place, const size_t *sym);
void simplex_moment_end(Simplex *s, Heard *out);
void simplex_moment_pair_end(Simplex *s0, Heard *out0, Simplex *s1, Heard *out1);
/* The medium laid on the card: moments are heard there, a lane a place, until it is brought back to the cores (card NULL),
 * where she writes. The ground in port order, nothing lent and no stretch. */
void simplex_lay(Simplex *s, Card *card);
bool simplex_laid_transfer(const Simplex *s, size_t *gc, size_t *n_out, unsigned __int128 *cond_h_out, size_t *edges_out);
/* Place k's wave becomes the medium's: what she writes, follows or is lent goes through it. */
void simplex_enter(Simplex *s, size_t k);
void simplex_take(Simplex *s, const size_t *drive, size_t y);
void simplex_take_of(Simplex *s, const size_t *drive, size_t n, size_t y); /* the same over n drives of the hearer's own */
void simplex_take_at(Simplex *s, size_t below, size_t at, size_t total); /* the same, given the drives below y, y's, and all */
size_t simplex_probe_drive(Simplex *s, size_t *drive_out, size_t cap);
void simplex_prune_unheard(Simplex *s);   /* zero-mutation calibrated wave readout */

#endif
