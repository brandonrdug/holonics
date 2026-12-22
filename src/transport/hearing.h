#ifndef TRANSPORT_HEARING_H
#define TRANSPORT_HEARING_H
#include "ring/ring.h"
#include "transport/comparison.h"

/* The two readers compete on turns, before hearing the return. Eligibility
 * is by the number of distinct levels present, independent of the names
 * of the levels and of the symbols that begin and end a turn. */
typedef struct { size_t figure, pair, potential, granted, unsupported; } TurnVote;
typedef struct { size_t arrivals, delay; Evidence missing, supported; } Auditions;
typedef struct { size_t t, c, n; } Centroid;
enum VoteRule { VOTE_SHARE, VOTE_FRONTIER, VOTE_RESERVE, VOTE_LOCAL, VOTE_COVERAGE };
typedef struct {
    Comparisons fit;
    Card *card;
    const Rings *turns;  /* each figure's incidence at the two boundaries */
    Evidence *by, pooled;
    size_t room, kinds, grade, *x, cap, *counts, delay, tested;
    Verdict forecast;
    TurnVote vote;
    enum VoteRule rule;
    Auditions *audition;
    size_t groups;
    bool uncovered;
    size_t *support, support_cap;
    Centroid *origin;
    size_t origin_cap;
} Hearing;

TurnReader hearing_init(Hearing *h, size_t kinds, Card *card);
void hearing_detach(Hearing *h);
void hearing_free(Hearing *h);
/* The second reader written whole (io->out) or read back into one made as it was (hearing_init with its card, the rule set): its
 * chart's comparisons (their weights brought back from the card and laid again), its record by grade and pooled, the turn last
 * read. */
void hearing_io(Io *io, Hearing *h);
#endif
