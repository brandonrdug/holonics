#ifndef TRANSPORT_COHORT_H
#define TRANSPORT_COHORT_H
#include "transport/comparison.h"

typedef struct Population Population;
typedef struct Arrival Arrival;

/* The direction of a recent group can disagree with that of its parent
 * even after allowing for the spread in each. Answer and learn on every
 * turn. Hold at most two intervals of projected increments so that a
 * change of assignment can be made without rewriting earlier history. */
typedef struct {
    Chart chart;
    Population *population;
    size_t n, room, selected;
    Arrival *recent, *prior;
    size_t prior_n;
    size_t clock, pending, width, price, peak, reversed, transferred, reassigned;
    word *direction;
    bool ready, centre, stationary, single, inertia;
} Cohorts;

void cohorts_init(Cohorts *s, Chart chart, bool centre);
Verdict cohorts_read(Cohorts *s, const size_t *turn);
void cohorts_hear(Cohorts *s, size_t name);
const Comparisons *cohort_member(const Cohorts *s, size_t index);
void cohorts_free(Cohorts *s);

#endif
