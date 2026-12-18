/* Which other returns have to be distinguished to forecast this one?
 * The history belongs to a place. Its law can be shared across places. */
#ifndef HOLARCHY_PREREQUISITES_H
#define HOLARCHY_PREREQUISITES_H

#include "holarchy/actions.h"

typedef struct {
    size_t tick, n, cap;
    struct Observation *at;
    BitField bits, spare; /* bit i reports the last value at entry i */
} Recent;
typedef struct Observation { size_t address, tick; } Observation;
typedef struct { size_t address, value; } Receipt;
enum Prior { PRIOR_PAIRS, PRIOR_SINGLE, PRIOR_CONTINUOUS, PRIOR_FIELD, PRIOR_EVENTS, PRIOR_ACTIONS };
typedef struct {
    Runs index, letters;
    struct Alternatives *table;
    size_t n, cap;
    enum Prior kind;
    Actions *actions;
    Partition *fields;
} Prerequisites;
typedef struct {
    Offer offer; /* rate zero when no distinction earned its cost */
    size_t gain, first, second, fields, depth;
} Condition;

/* Quote every simultaneous reading against the same prior field. Each
 * target address occurs at most once on a turn. NONE is an unpaid query.
 * Install heard bits together, in address order, only after all quotes. */
Condition prerequisite(Prerequisites *law, const Recent *r, size_t target, size_t world);
void recent_install(Recent *r, Receipt *heard, size_t n);
void recent_free(Recent *r);
void prerequisites_free(Prerequisites *law);

#endif
