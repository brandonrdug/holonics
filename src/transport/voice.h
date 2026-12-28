/* Receivers whose clock is a crossing of the holarchy, not a byte. */
#ifndef TRANSPORT_VOICE_H
#define TRANSPORT_VOICE_H
#include "holarchy/holarchy.h"
#include "transport/transport.h"

/* The last visit is local to this passage. The rule learned at a return
 * survives its end. Ages have the grain of the level above. */
typedef struct {
    Holarchy *h;
    Saying saying;
    LagLaw *rule;
    size_t *last, *seen, *flow, last_cap, seen_cap, flow_cap;
    size_t n, step, moved, trials, width, epoch;
    size_t mass[SPAN_PLACES + 1], scale[SPAN_PLACES + 1], total;
    Quota paid[SPAN_PLACES + 1];
    bool pending, dirty, active, relative, paired;
} UnitAge;

void unit_age_free(UnitAge *u);
void unit_age_train_hold(UnitAge *u);
void unit_age_io(Io *io, UnitAge *u);
Knower unit_age_above(UnitAge *u);
Knower unit_age_knower(UnitAge *u);
#endif
