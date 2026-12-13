/* kind.h: kinds of a level's units, and each kind's ring of last members (docs/THE_LAW.md, Kinds).
 *
 * A context has to be heard itself to say anything: after "the alpha sat", "the beta sat" and "the alpha jumps" the medium gives
 * "jumps" nothing after "the beta". A kind is a class of units that stand where one another stand, so that what comes before
 * them and after them is one table and not a table each. Kinds are not told, and neither is their number. The units are dealt
 * into K kinds by exchange: the commonest K - 1 units begin as a kind each and the rest as one, and each unit heard twice or
 * more, the commonest first, moves to the kind that leaves the kinds' order cheapest to say (the sum of n lg n over the cells of
 * the table of which kind followed which, less the same over its rows and its columns), until none moves or as many passes as
 * the binary places of the units heard. K doubles while what the kinds' order and each kind's members then take to say falls,
 * said one by one (lg of factorials: a row of the table over K kinds, a kind's tokens over its members), and the K that says
 * it in fewest places is kept. The kinds are chosen again when the caller asks (each time the units heard double).
 *
 * A kind says which sort of unit comes; which one of the sort is mostly one of its last. Each kind keeps a ring of its last
 * distinct members, the last first, and counts from which place of the ring each member came, or that it was new: not among
 * the ring's `reach` places, the binary places of the units heard when the kinds were chosen. A medium of its own hears the
 * kinds as its symbols: the kinds' path. What the path and the rings expect next is each ring member's share of the path's
 * wave: the flow of its kind by the share of its place among the kind's counts. That is a second path beside the level's own
 * contexts, for the caller to lend to its wave as a junction whose tube learns what it is worth; in the place of the units it
 * says a stream worse than they do. Twin: a class-based n-gram model (Brown and others, 1992) with exchange clustering
 * (Kneser and Ney, 1993), its emission a move-to-front cache within each class.
 */
#ifndef KIND_H
#define KIND_H

#include "hold/hold.h"
#include "simplex/simplex.h"

typedef struct {
    size_t *of, n_units;   /* each unit's kind; a unit past them is of the last kind, the rest's */
    size_t n;              /* how many kinds */
    Simplex path;          /* hears the kinds as its symbols */
    size_t *ring, *ring_n; /* by kind: its last distinct members, the last first, in `reach` places; how many it holds */
    size_t *slots;         /* by (kind, place): how often a member came from that place of its ring; at `reach`, new */
    size_t reach, heard;
    size_t places;         /* what the kinds' order and their members' names took to say when last chosen, in 2^-16 places */
    size_t *lgf, n_lgf, lgf_cap;       /* lg n!, as far as it has been asked */
    size_t *nlgn, n_nlgn;              /* n lg n for the least n */
    size_t *expected, expected_cap;    /* what is expected: the units, then their shares */
    Crew *crew;                        /* the cores a batch of the exchange is weighed on (none: the caller alone) */
} Kinds;

void kinds_init(Kinds *k);
void kinds_free(Kinds *k);

/* The kinds chosen again from the n units heard, their number the doubling that says them in fewest places; the path and the
 * rings heard again under them. */
void kinds_grow(Kinds *k, const size_t *seq, size_t n);

size_t kinds_of(const Kinds *k, size_t unit);

void kinds_hear(Kinds *k, size_t unit);   /* a unit of the world: its place in its kind's ring counted, the path and the ring moved on */
void kinds_follow(Kinds *k, size_t unit); /* her own unit: the path and the ring move on, and nothing is counted */

/* What the kinds' path and the rings expect next: each ring member with a share of the path's wave, in the kinds' order and
 * then the rings', into *unit and *share (the kinds' room, good until asked again). Returns how many. A member new to its
 * ring is no one's to name, and its share is not said. */
size_t kinds_expect(Kinds *k, const size_t **unit, const size_t **share);

#endif
