/* Adaptive rates on an ordered sequence of observable fields. */
#ifndef HOLARCHY_EXPOSURE_H
#define HOLARCHY_EXPOSURE_H

#include "hold/hold.h"
#include "holarchy/runs.h"

/* The two margins adjacent to a return can support a rest
 * when no other reader supplies one. prior is the previous cut. */
size_t exposure_rest(size_t kinds, const size_t *pair, const size_t *tri, const bool *prior);
size_t exposure_rate(size_t hits, size_t trials);
/* Apportion the two unresolved counts by a coarser forecast.
 * A half restores the ordinary rate exactly. */
size_t exposure_prior(Tube observed, size_t prior);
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
/* Realised prices of any two positive distributions. Return the choice
 * at the start of the tick and price a change only for subsequent ticks. */
bool review_step(Review *v, size_t usual, size_t alternative);
size_t reviewed(Reviews *v, size_t received, size_t revised, size_t world);
enum ExchangeRule { NO_EXCHANGE, EXCHANGE_EARNED, EXCHANGE_SHARED_TIME, EXCHANGE_DIRECTED, EXCHANGE_POOLED };
/* A shared receipt and its two directions. The directed control uses
 * only the corresponding side. A return of zero means no earned vote. */
typedef struct {
    Tube both, side[1+1];
    Review test[1+1], refine;
} Exchange;
/* Price a distinction between the two directions independently of the
 * question whether an extra field earns its place in the address. */
typedef struct { size_t rate; bool ready; } Offer;
Offer exchange_offer(Exchange *e, bool reverse, enum ExchangeRule rule, size_t world, Offer parent);
size_t exchange_rate(Exchange *e, bool reverse, enum ExchangeRule rule, size_t world);

typedef struct {
    Warrant clock, renewal;
    size_t hits, n, new_hits, new_n;
    bool open;
} Distinction;
typedef struct Exposure {
    Runs address;
    Distinction *by;
    size_t room, opened, closed, renewed, limit;
} Exposure;

/* Zero-initialised. A previously offered binary result (0, 1) advances
 * every visited clock. NONE is a read. Both report the pre-arrival rate. */
size_t exposure(Exposure *s, const size_t *key, size_t n, size_t world, size_t *depth);
size_t exposure_path(const Exposure *s, const size_t *key, size_t n, size_t *nodes);
size_t exposure_along(Exposure *s, const size_t *key, size_t n, size_t world, size_t *depth,
                      const size_t *nodes, size_t n_nodes, size_t snap_nodes);
void exposure_free(Exposure *s);
void exposure_io(Io *io, Exposure *s);

/* A single competition between two allocations to the same alphabet.
 * The output has one entry per port. Their positive shares sum to U. */
typedef struct {
    size_t n, direct, children, best;
    bool open;
} AddressPrice;
typedef struct {
    Exposure policy;
    size_t ports, *counts, room, *scratch;
    /* Set on a fresh partition for the order-independent alternative.
     * Every arrival then has the same number of supplied fields. */
    bool portable;
    size_t fields;
    AddressPrice *price;
} Partition;
void partition_init(Partition *r, size_t ports);
size_t partition_read(Partition *r, const size_t *key, size_t n, size_t world, size_t *out);
void partition_free(Partition *r);

/* An entrance after a spell outside. The observed duration is a lower
 * bound until a previous turn has actually been witnessed. */
typedef struct Cadence {
    Exposure rate;
    size_t *arrivals, room, peak;
    bool relative;
} Cadence;
size_t cadence(Cadence *c, size_t elapsed, bool origin, size_t before, size_t cue, size_t world);
void cadence_free(Cadence *c);
void cadence_io(Io *io, Cadence *c);
#endif
