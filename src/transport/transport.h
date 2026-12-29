/* Ordered contacts of a path. A reception is a column of directed counts. A passage keeps their sum
 * and its oriented area in each pair of channels. Both cross a join without the original receptions.
 * See research/READERS.md (contacts, clocks and the second reader) and HolonicsResearch.HNN.OrderedContact. */
#ifndef TRANSPORT_H
#define TRANSPORT_H

#include "hold/hold.h"

typedef struct {
    size_t channels;
    Ratio *sum, *area; /* (i,j) for i < j at j(j-1)/2 + i */
} Trail;

Trail passage_new(size_t channels);
void passage_free(Trail *p);
void passage_add(Trail *p, const Ratio *step);
void passage_join(Trail *p, const Trail *next); /* append next, including when next == p */

static inline Ratio opposed(size_t a, size_t b) {
    return a < b ? (Ratio){0, b - a} : (Ratio){a - b, 0};
}

static inline Ratio reverse_way(Ratio x) { return (Ratio){x.down, x.up}; }

static inline Ratio joint(Ratio x, Ratio y) {
    return opposed(hold_sum(x.up, y.up, "a contact"), hold_sum(x.down, y.down, "a contact"));
}

static inline Ratio crossed(Ratio x, Ratio y) {
    size_t a = hold_product(x.up | x.down, y.up | y.down, "a contact product");
    return ((x.down == 0) == (y.down == 0)) ? (Ratio){a, 0} : (Ratio){0, a};
}

static inline Ratio divided(Ratio x, size_t n) { return (Ratio){x.up / n, x.down / n}; }

/* A view holds a unit vector to one part in CONTACT_ONE, rounded toward rest. Each card word
 * carries two halves, of which at most one is occupied, for both the vector and its contacts. */
#define CONTACT_ONE (((size_t)1 << HOLD_FRACTION) - 1)
static inline word packed_way(Ratio x) {
    size_t u = x.up > x.down ? x.up - x.down : 0, d = x.down > x.up ? x.down - x.up : 0;
    return (word)((u > CONTACT_ONE ? CONTACT_ONE : u) | ((d > CONTACT_ONE ? CONTACT_ONE : d) << HOLD_FRACTION));
}
static inline Ratio unpacked_way(word x) { return (Ratio){x & CONTACT_ONE, x >> HOLD_FRACTION}; }

typedef struct {
    size_t times, channels, levels, width; /* levels of areas after the original and centred readings */
} Chart;

enum { ORIGINAL_VIEW, CENTRED_VIEW, FIRST_AREA };
size_t transport_root(size_t n); /* floor square root */
Chart transport_chart(size_t times, size_t channels);
void transport_project(word *out, const Ratio *x, size_t n);
void transport_read(Chart chart, const size_t *x, word *out); /* x time-major, out of chart.width words */

typedef struct {
    size_t data, out, count, length;
} ContactOps;
extern const CardLane transport_lanes[];

/* Dot of two views at a common stride. Projection bounds each squared norm by
 * CONTACT_ONE^2. By Cauchy the sum of absolute products fits even before the arms meet. */
static inline Ratio transport_dot_at(const word *x, const word *y, size_t n, size_t stride) {
    size_t up = 0, down = 0;
    for (size_t a = 0; a < n; a++) {
        Ratio u = unpacked_way(x[a*stride]), v = unpacked_way(y[a*stride]);
        up += u.up*v.up + u.down*v.down;
        down += u.up*v.down + u.down*v.up;
    }
    return divided(opposed(up, down), CONTACT_ONE);
}

/* The Gram matrix of one view, available as an accelerator for panels with many repeated trials.
 * The caller owns the returned count x count words. No labels enter. */
word *transport_contacts(Card *card, Chart chart, const word *paths, size_t count, size_t view);
Ratio transport_cube(Ratio k); /* a third tensor power without laying out its coordinates */

/* A balanced correction after the world has spoken. Each deposit belongs to one heard path.
 * Its contact with a later path adds to the world's port what it takes from its rival. */
typedef struct { size_t world, rival, mass; } Return;
Return transport_return(const Ratio *scores, size_t n, size_t world, Ratio self);
void transport_send(Ratio *scores, Return r, Ratio contact);
size_t transport_best(const Ratio *scores, size_t n, size_t except);

/* Streaming form. Only a nonzero correction keeps a path. Neither a matrix of pairs
 * nor the raw sequence is stored. Initialise with { .chart = transport_chart(t,d), .ports = n }.
 * The caller supplies ports directed scores. With world == NONE this is a read only. */
typedef struct {
    Chart chart;
    size_t ports, n, cap;
    Return *pulse;
    word **path;
} Transport;

size_t transport_step(Transport *m, const size_t *x, size_t world, Ratio *scores);
void transport_free(Transport *m);

/* Compare a finer reading against its fallback on the same future, before either
 * learns it. Agreements are uninformative. The extra reading has to save more
 * mistakes than the binary length of its count of decisive comparisons. */
typedef struct { size_t wins, losses, trials, last; } Evidence;

static inline bool preserve(Evidence e) {
    return e.wins > e.losses && e.wins - e.losses > hold_places(hold_sum(e.wins, e.losses, "disagreements"));
}

static inline void witness(Evidence *e, bool finer, bool coarse) {
    e->trials = hold_sum(e->trials, 1, "receiver comparisons");
    if (finer != coarse) {
        e->last = e->trials;
        size_t *v = finer ? &e->wins : &e->losses;
        *v = hold_sum(*v, 1, "a witness");
    } else if (e->trials - e->last >= e->last) {
        /* A distinction that has done nothing in the entire recent half
         * of its life must earn its place again. Keep the clock running. */
        e->wins = e->losses = 0;
    }
}

/* A bounded projection of the same readings. Each scale holds one covector
 * per output. No prior path is kept. The finer reading must justify itself
 * on subsequent observations. The optional trace has room for stages entries. */
typedef struct Scale Scale;
typedef struct {
    Chart chart;
    size_t ports, stages, cells, heard, remaining;
    Scale *scale;
} Resolution;

Resolution resolution_new(Chart c, size_t ports);
size_t resolution_step(Resolution *r, const size_t *x, size_t world, size_t *trace);
size_t resolution_choice(const Resolution *r);
Evidence resolution_evidence(const Resolution *r, size_t stage);
void resolution_free(Resolution *r);

/* Learn whether two directions of arrival need separate coefficients. Given
 * just the next path, the routing decision is made before the label is seen.
 * Sealing throws away challengers, leaving only the chosen readouts. */
typedef struct {
    Resolution parent, left, right, saved;
    Ratio *moments;
    size_t past, recent, past_power, recent_power, change, run;
    bool stationary, immediate;
    Ratio *sum;
    word *direction;
    size_t arrivals[1 << 1];
    Evidence split, former, latter, returns;
    size_t clock;
    bool revisited;
    bool sealed;
} Branch;

typedef struct { size_t parent, child, side, stage; } Reading;

Branch branch_new(Chart c, size_t ports);
size_t branch_step(Branch *b, const size_t *x, size_t world, Reading *reading, size_t *parent_trace);
bool branch_separate(const Branch *b, size_t side);
void branch_seal(Branch *b);
void branch_free(Branch *b);

/* Point the first factor of a contact at an occurrence. The last reception selects a
 * covector on the other factor. Its response can therefore reach a port new to the learner.
 * A row is a complete stretch of symbols, a prompt an initial part. IDs start at zero and
 * grow in order of first arrival. A query can include arbitrary further, unallocated IDs. */
typedef struct Receptor Receptor;
typedef struct Retained Retained;
typedef struct { size_t depth, wins, losses, cut, retained, pairs, receivers, promoted; } LiveTrace;
typedef struct { Receptor *port; size_t n, room; bool unoriented; Retained *policy; } Live;
typedef struct { size_t say, close; } Reply; /* NONE on a tie, no return, or no evidence */

/* Stage 37: Modality-agnostic learned boundary face & open-frame stack readout from Live. */
typedef struct {
    size_t open_depth;     /* unclosed paired frames currently on Live's stack */
    size_t expected_close; /* innermost expected closing port (NONE when open_depth == 0) */
    size_t reply;          /* predicted in-passage pointed return (NONE on silence/tie) */
    Ratio silence_margin;  /* margin of silence slot s[n] over strongest in-passage candidate */
    bool silence_wins;     /* true when silence strictly beats all in-passage ports */
    bool boundary_closed;  /* open_depth == 0 && reply == NONE */
} LiveBoundary;

/* Opt into past-only comparisons on a fresh Live. A depth limit of zero lets
 * Simplex grow the context. The other options are experimental controls. */
void live_preserve(Live *l, size_t limit, bool force_cut);
Reply live_trace(const Live *l, const size_t *row, size_t n, bool reduce, LiveTrace *trace);
void live_boundary_face(const Live *l, const size_t *row, size_t n, bool reduce, LiveBoundary *out);
void live_hear(Live *l, const size_t *row, size_t n);
Reply live_ask(const Live *l, const size_t *row, size_t n, bool reduce);
void live_free(Live *l);

/* The same pointed contact at every symbol of a Simplex on the cores. This receiver
 * owns its medium. An unallocated symbol is neutral until heard. */
typedef struct {
    Simplex medium;
    Live live;
    size_t history[SPAN_PLACES], len;
    size_t *latest, *tilt, room, symbols;
    bool recency;
} Relay;

void relay_init(Relay *r);
void relay_free(Relay *r);
size_t relay_step(Relay *r, size_t symbol); /* NONE leaves the boundary free */

/* Retain one last visit per port. The wave is apportioned over classes of
 * ages. Only redistributions that have saved places at this context are used. */
typedef struct LagLaw LagLaw;
typedef struct {
    Simplex medium;
    LagLaw *rule;
    size_t rules, room, *last, ports, *drive;
    size_t baseline, price, moved, farthest, deepest, previous, cells;
    size_t *followers, *counts;
    bool *inside;
    bool global, open, recent_only;
} Recall;

void recall_init(Recall *r, size_t alphabet);
size_t recall_step(Recall *r, size_t symbol);
void recall_free(Recall *r);
#endif
