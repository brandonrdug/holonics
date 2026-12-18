/* A single change of input can teach an action on the outcomes. A
 * failure at a corner can itself become a higher order action after
 * enough comparisons against the predictions made without it. */
#ifndef HOLARCHY_ACTIONS_H
#define HOLARCHY_ACTIONS_H

#include "holarchy/exposure.h"

typedef struct {
    size_t *to, *from, defined;
    bool inconsistent;
} Action;
typedef struct { size_t *at, n; } ActionFace;
typedef struct {
    ActionFace required;
    Action correction;
    size_t anchor;       /* the observed state on just this support */
    Tube ordering;       /* decisive victories of later versus earlier application */
    bool displaced;      /* direct evidence against carrying just the anchor */
} Interaction;

typedef struct {
    size_t width, ports;
    size_t *origin, *last, *active, base, previous;
    Runs keys;
    Action *map, **chosen;
    size_t n, cap, room;
    Interaction *joint;
    size_t used, space;
    size_t visits, edges, tested, right, founded, retired;
    bool ambiguous, ordered, carry;
} Actions;

enum ActionStatus {
    ACTION_OK, ACTION_UNSEEN, ACTION_PARTIAL, ACTION_CONFLICT, ACTION_ORDER, ACTION_UNRESOLVED, ACTION_UNDECIDED
};
typedef struct {
    size_t state, moves, interactions, share;
    enum ActionStatus status;
    bool provisional;
} ActionReading;

void actions_init(Actions *s, size_t width, size_t ports);
/* An observation in [0,ports) or NONE. A question leaves the evidence
 * and the last observed frame unchanged. Quote before learning. */
ActionReading actions_read(Actions *s, const size_t *x, size_t outcome);
void actions_free(Actions *s);

#endif
