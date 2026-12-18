/* A learned comparison lives on an edge. Its two readings at the ends
 * are opposite. A reception changes only the incident edges. */
#ifndef TRANSPORT_COMPARISON_H
#define TRANSPORT_COMPARISON_H
#include "transport/transport.h"

typedef struct {
    size_t weight, input, partial, response, width, lanes, edges, name;
} ComparisonOps;

typedef struct {
    Chart chart;
    size_t n, cap, *label, heard, work;
    word *input;
    Ratio *weight, *response;
    Card *card;
    ComparisonOps op;
    bool ready;
} Comparisons;

typedef struct {
    size_t winner, next, potential, wins, defeats;
} Verdict;

/* chart.times and chart.channels are a turn's measured periods. The
 * alphabet grows on a return, after the prediction. The card, if given,
 * has the transport image loaded. Detaching keeps every low place. */
void comparisons_init(Comparisons *c, Chart chart, Card *card);
Verdict comparisons_read(Comparisons *c, const size_t *turn);
Verdict comparisons_frame(Comparisons *c, const word *input);
/* Read an induced subgraph of the same responses, indexed by label
 * order. Require at least one witnessed comparison to restrict it. */
Verdict comparisons_among(const Comparisons *c, const size_t *support, size_t stride);
void comparisons_hear(Comparisons *c, size_t name);
void comparisons_detach(Comparisons *c);
void comparisons_free(Comparisons *c);

static inline size_t edge_count(size_t n) { return n ? (n * (n - 1)) >> 1 : 0; }
static inline size_t edge_index(size_t i, size_t j) {
    return i < j ? edge_count(j) + i : edge_count(i) + j;
}

/* The full deposit keeps its phase. Only the high places are exposed to
 * the next dot. The projection has norm at most U−1. One correction has
 * size at most U, so after n arrivals a dot costs at most n U² before
 * division by U. Check the arrival bound before updating on either surface. */
#define COMPARISON_UNIT (CONTACT_ONE + 1)

static inline Ratio edge_partial(const Ratio *w, const word *x, size_t start, size_t n, size_t stride) {
    size_t up = 0, down = 0;
    for (size_t k = start; k < n; k += stride) {
        size_t a = w[k].up >> HOLD_FRACTION, b = w[k].down >> HOLD_FRACTION;
        Ratio t = unpacked_way(x[k]);
        up += a*t.up + b*t.down;
        down += a*t.down + b*t.up;
    }
    return (Ratio){up, down};
}

static inline Ratio edge_response(Ratio dot) {
    return divided(opposed(dot.up, dot.down), COMPARISON_UNIT);
}

/* The larger port's reading is stored. A positive step in one direction
 * is the very same negative step in the other. Slack is one unit of
 * self-contact, as in the damped transport experiment. */
static inline Ratio edge_impulse(Ratio s, bool higher) {
    size_t unit = COMPARISON_UNIT;
    Ratio a = higher ? s : reverse_way(s);
    if (a.up >= unit) return (Ratio){0,0};
    size_t d = a.down >= unit ? unit : (unit + a.down - a.up + 1) >> 1;
    return higher ? (Ratio){d,0} : (Ratio){0,d};
}

static inline Ratio edge_deposit(Ratio old, word x, Ratio step) {
    Ratio z = unpacked_way(x);
    return opposed(old.up + step.up*z.up + step.down*z.down,
                   old.down + step.up*z.down + step.down*z.up);
}

/* Independently test whether a distinction in the input needs a private
 * comparison. Boundaries of the two axes and reversal of intensity can
 * be observed without names. All local graphs use the same chart. */
enum Grain { INTERACTION, CHANGES, DIRECTION, AGREEMENT };
typedef struct Leaf Leaf;
typedef struct {
    Comparisons common;
    Leaf *leaf;
    size_t n, cap, selected;
    enum Grain grain;
    bool nearest, stationary, local_only;
    Verdict shared, local;
    size_t raw;
} Sheets;

void sheets_init(Sheets *s, Chart c, Card *card, enum Grain grain, bool nearest);
Verdict sheets_read(Sheets *s, const size_t *turn);
void sheets_hear(Sheets *s, size_t label);
void sheets_detach(Sheets *s);
void sheets_free(Sheets *s);
#endif
