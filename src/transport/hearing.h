#ifndef TRANSPORT_HEARING_H
#define TRANSPORT_HEARING_H
#include "ring/ring.h"
#include "transport/comparison.h"

/* The two readers compete on turns, before hearing the return. Eligibility
 * is by the number of distinct levels present, independent of the names
 * of the levels and of the symbols that begin and end a turn. */
typedef struct { size_t figure, pair, potential, granted; } TurnVote;
typedef struct {
    Comparisons fit;
    Card *card;
    Evidence *by, pooled;
    size_t room, kinds, grade, *x, cap, *counts, delay, tested;
    Verdict forecast;
    TurnVote vote;
    bool force, flat, shadow, strict;
} Hearing;

TurnReader hearing_init(Hearing *h, size_t kinds, Card *card);
void hearing_detach(Hearing *h);
void hearing_free(Hearing *h);
#endif
