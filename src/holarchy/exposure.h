/* Adaptive rates on an ordered sequence of observable fields. */
#ifndef HOLARCHY_EXPOSURE_H
#define HOLARCHY_EXPOSURE_H

#include "hold/hold.h"
#include "holarchy/runs.h"

size_t exposure_rate(size_t hits, size_t trials);
/* The extra mixture share needed to raise an existing event probability
 * from mass/wave to rate/2^H. Already stronger forecasts need no loan. */
size_t exposure_share(size_t rate, size_t mass, size_t wave);
/* Each finer cut has an independent clock. At any moment it can pay to
 * open or to hand the forecast back. The two rates are in units of
 * 2^-HOLD_FRACTION and have positive complements. */
typedef struct { size_t tick, places, lower; } Warrant;
bool warrant_step(Warrant *w, size_t incumbent, size_t alternative);
/* A receiver must pay to replace an incoming rate. Separate clocks in
 * the two directions by the binary width of the smaller share. */
typedef struct { Warrant clock; bool revise; } Review;
typedef struct { Review by[1+1][HOLD_FRACTION+1]; } Reviews;
size_t reviewed(Reviews *v, size_t received, size_t revised, size_t world);
typedef struct {
    Warrant clock, renewal;
    size_t hits, n, new_hits, new_n;
    bool open;
} Distinction;
typedef struct Exposure {
    Runs address;
    Distinction *by;
    size_t room, opened, closed, renewed;
} Exposure;

/* Zero-initialised. A previously offered binary result (0, 1) advances
 * every visited clock. NONE is a read. Both report the pre-arrival rate. */
size_t exposure(Exposure *s, const size_t *key, size_t n, size_t world, size_t *depth);
void exposure_free(Exposure *s);

/* An entrance after a spell outside. The observed duration is a lower
 * bound until a previous turn has actually been witnessed. */
typedef struct Cadence {
    Exposure rate;
    size_t *arrivals, room, peak;
    bool relative;
} Cadence;
size_t cadence(Cadence *c, size_t elapsed, bool origin, size_t before, size_t cue, size_t world);
void cadence_free(Cadence *c);
#endif
