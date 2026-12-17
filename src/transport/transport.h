/* transport.h: unified oriented-area membrane transport and bipolar dyadic-age recall.
 *
 * Bridges Astra's codex/transport (5d51332f4) with Holarchy on main:
 *   1. Passage & Chart: exact integer Chen level-2 signature (mass + antisymmetric oriented area A ^ B).
 *   2. Evidence: earned and lapsing distinctions (wins - losses > hold_places(wins + losses) with staleness clearing).
 *   3. Resolution: multi-scale covectors with optional PA-II ridge damping and lazy integer Polyak averaging
 *      for order invariance under non-i.i.d. class blocks.
 *   4. MembranePool: arbitrary-K self-spawning sensory membranes (generalizing binary Branch to K >= 2
 *      modalities and repeated regime changes) plus AreaKnower for Holarchy alongside Rings.
 *   5. AgeRecall: conserved bipolar dyadic-age transfer q = p + a p(1-p) over both Level-0 symbols and
 *      sparse Level-1 units (refractory inhibition at age 0, discourse sustain at ages 2..7).
 */
#ifndef TRANSPORT_H
#define TRANSPORT_H

#include "hold/hold.h"
#include "ring/ring.h"
#include "holarchy/holarchy.h"

typedef struct {
    size_t channels;
    Ratio *sum, *area; /* (i,j) for i < j at j(j-1)/2 + i */
} Trail;

Trail trail_new(size_t channels);
void trail_free(Trail *p);
void trail_add(Trail *p, const Ratio *step);
void trail_join(Trail *p, const Trail *next);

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

static inline bool ratio_greater(Ratio a, Ratio b) { return a.up > b.up || a.down < b.down; }

#define CONTACT_ONE (((size_t)1 << HOLD_FRACTION) - 1)
static inline word packed_way(Ratio x) { return (word)(x.up | (x.down << HOLD_FRACTION)); }
static inline Ratio unpacked_way(word x) { return (Ratio){x & CONTACT_ONE, x >> HOLD_FRACTION}; }

typedef struct {
    size_t times, channels, levels, width;
} Chart;

enum { ORIGINAL_VIEW, CENTRED_VIEW, FIRST_AREA };
size_t transport_root(size_t n);
Chart transport_chart(size_t times, size_t channels);
void transport_read(Chart chart, const size_t *x, word *out);

typedef struct {
    size_t data, out, count, length;
} ContactOps;
extern const CardLane transport_lanes[];

static inline Ratio transport_dot_at(const word *x, const word *y, size_t n, size_t stride) {
    size_t up = 0, down = 0;
    for (size_t a = 0; a < n; a++) {
        Ratio u = unpacked_way(x[a * stride]), v = unpacked_way(y[a * stride]);
        up += u.up * v.up + u.down * v.down;
        down += u.up * v.down + u.down * v.up;
    }
    return divided(opposed(up, down), CONTACT_ONE);
}

word *transport_contacts(Card *card, Chart chart, const word *paths, size_t count, size_t view);

typedef struct { size_t world, rival, mass; } Return;
Return transport_return(const Ratio *scores, size_t n, size_t world, Ratio self, bool damped);
size_t transport_best(const Ratio *scores, size_t n, size_t except);

/* Earned and lapsing distinction rule (Astra, HolonicsResearch.HNN.Preservation). */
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
        e->wins = e->losses = 0;
    }
}

/* Multi-scale integer covector receiver. Supports dynamic port growth, PA-II ridge damping
 * (damped = true), and lazy exact integer Polyak-Ruppert averaging (averaged = true). */
typedef struct Scale Scale;
typedef struct {
    Chart chart;
    size_t ports, cap, stages, cells, heard, remaining;
    bool damped, averaged;
    Scale *scale;
} Resolution;

Resolution resolution_new(Chart c, size_t ports, bool damped, bool averaged);
void resolution_grow(Resolution *r, size_t ports);
size_t resolution_step(Resolution *r, const size_t *x, size_t world, size_t *trace, Ratio *scores_out);
size_t resolution_choice(const Resolution *r);
Evidence resolution_evidence(const Resolution *r, size_t stage);
void resolution_free(Resolution *r);

/* Arbitrary-K self-spawning sensory membrane pool. Generalizes binary Branch to K >= 2
 * emergent modalities and repeated regime switches without hardcoded regime limits. */
typedef struct {
    Resolution fit, snap;
    Ratio *sum, *moments;
    word *dir;
    size_t arrivals, past, recent, past_power, recent_power, run, clock, spawned_at;
    Evidence vs_parent, returns;
    bool protect, revisited, has_snap;
} Membrane;

typedef struct {
    Chart chart;
    size_t ports, n_mem, mem_cap, changes, clock;
    bool damped, averaged, stationary, immediate, sealed;
    Resolution parent;
    Membrane *mem;
} MembranePool;

typedef struct { size_t parent, child, membrane, stage, used_child; } PoolReading;

MembranePool pool_new(Chart c, size_t ports, bool damped, bool averaged);
void pool_grow(MembranePool *p, size_t ports);
size_t pool_step(MembranePool *p, const size_t *x, size_t world, PoolReading *reading, Ratio *scores_out);
bool pool_uses_membrane(const MembranePool *p, size_t m);
void pool_seal(MembranePool *p);
void pool_free(MembranePool *p);

/* Holarchy Knower backed by MembranePool: discovers turn shape from Rings, collects each
 * closed turn's raw levels without peeking at the symbol before it, learns on the symbol
 * immediately following a closed turn, and tells a conserved integer tilt when naming. */
typedef struct {
    const Rings *rings;
    MembranePool pool;
    bool active, ready, scored, damped, averaged;
    size_t times, channels, n_buf, buf_cap, *buf;
    size_t *sym_of, *port_of, n_syms, sym_cap, port_of_cap;
    Ratio *scores;
    size_t scores_cap, turns_heard, turns_named;
} AreaKnower;

void area_knower_init(AreaKnower *a, const Rings *rings, bool damped, bool averaged);
void area_knower_free(AreaKnower *a);
Knower area_knower(AreaKnower *a);
void area_knower_hear(AreaKnower *a, size_t sym); /* feed full stream in order beside Rings */

/* Conserved bipolar dyadic-age transport q = p + a p(1-p), a = E / (1 + V + |E|).
 * Works standalone on a byte Simplex (Recall) and sparsely on Level-1 Holarchy units
 * in O(unique units in passage) per step, delivering tilts down via Saying. */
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

/* Sparse dyadic-age law over any dynamic alphabet (Level 0 bytes or Level 1 units).
 * Tracks seen ports in the active passage so O(passage unique symbols) per step. */
typedef struct {
    LagLaw *rule;
    size_t rules, room;
    size_t *last, *seen, n_seen, seen_cap, last_cap;
    size_t step, cells, moved, farthest;
    size_t by[SPAN_PLACES + 1], total, width, n_v_snap;
    size_t *act, n_act, act_cap, *seen_flow, seen_flow_cap;
    bool global, open, prepared, moved_any;
} AgeLaw;

void age_law_init(AgeLaw *a, bool global);
void age_law_free(AgeLaw *a);
void age_law_reset(AgeLaw *a); /* clear passage recency timestamps (keep learned age splits) */
void age_law_touch(AgeLaw *a, size_t port);
/* Causal two-phase interface for Holarchy (where knowers hear after simplex_moment):
 * 1) age_law_prepare snapshots m's seen-port flow and active contexts before the next symbol and writes scale[].
 * 2) age_law_reflect credits the arriving world_port against that exact pre-symbol snapshot. */
bool age_law_prepare(AgeLaw *a, Simplex *m, size_t *scale);
void age_law_reflect(AgeLaw *a, size_t world_port);
/* Single-call convenience wrapper (prepare + reflect) for standalone callers before simplex_learn. */
bool age_law_step(AgeLaw *a, Simplex *m, size_t world, size_t *scale);
/* Apply conserved redistribution directly to m->flow (total mass == m->wave). */
void age_law_apply_flow(const AgeLaw *a, Simplex *m, const size_t *scale);

/* Holarchy Level-1 Unit Age Knower: learns bipolar dyadic-age splits on Level 1's units
 * (refractory inhibition at age 0, discourse sustain at ages 2..7) and delivers them
 * cleanly down to Level 0 letters via Holarchy's Saying trie. */
typedef struct {
    Holarchy *h;
    AgeLaw law;
    Saying saying;
    size_t *scale;
    bool active, dirty, has_tilt;
} UnitAge;

void unit_age_init(UnitAge *u, Holarchy *h, bool global);
void unit_age_free(UnitAge *u);
void unit_age_hear_unit(UnitAge *u, size_t unit, bool learn);
void unit_age_reset(UnitAge *u);
Knower unit_age_knower(UnitAge *u);
Knower unit_age_above(UnitAge *u);

/* Holarchy Level-0 Byte Age Knower: learns conserved bipolar dyadic-age transfers on
 * Level 0's flow (naturally suppressing never-seen pixel bytes during text/code writes). */
typedef struct {
    Holarchy *h;
    AgeLaw law;
    size_t *scale;
    bool active, dirty, has_tilt;
} ByteAge;

void byte_age_init(ByteAge *b, Holarchy *h, bool global);
void byte_age_free(ByteAge *b);
Knower byte_age_knower(ByteAge *b);

#endif
