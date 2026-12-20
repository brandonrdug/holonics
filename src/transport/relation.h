/* What can cross between two charts of the same events?
 *
 * A paired observation has two nonnegative readings y and x. Their joint
 * rational span is a linear relation. No choice of map, inverse or rank
 * is needed. A query y selects a class of x modulo the unobservable
 * directions K = {x | (0,x) was in the span}. See research/READERS.md (contacts, clocks and the second reader). */
#ifndef TRANSPORT_RELATION_H
#define TRANSPORT_RELATION_H

#include "transport/transport.h"

typedef struct {
    size_t from, to, rank, lost, width, room;
    size_t *pivot;
    Pair **row;
    Count unit;
    bool sealed;
    Ratio *small;
} Relation;

void relation_init(Relation *r, size_t from, size_t to);
void relation_free(Relation *r);

/* Returns true just when the observation grew the joint span. */
bool relation_hear(Relation *r, const size_t *y, const size_t *x);

/* Exactly one of y and x must be supplied. y asks for the class of
 * compatible outputs. Return false if y has not been spanned. An x
 * asks for its projection onto the same quotient. Supply r->to empty
 * pairs. The result is signed, in units of 1/r->unit. */
bool relation_read(const Relation *r, const size_t *y, const size_t *x, Pair *out);

/* Does the joint span contain this particular pair? To read a name,
 * use its unit vector, with no order on names. Refuse a chart that
 * identifies even two of the observed names. */
bool relation_contains(const Relation *r, const size_t *y, const size_t *x);
size_t relation_label(const Relation *r, const size_t *y);

/* A covector on x is readable from y iff it annihilates K. */
bool relation_preserves(const Relation *r, const Ratio *form);

/* Optional after the last observation. Cancel a common scale and
 * compile a fast read when it fits. The release to ports refuses
 * unsupported, fractional, negative or too-large values. */
void relation_seal(Relation *r);
bool relation_ports(const Relation *r, const size_t *y, const size_t *x, size_t *out);

/* A different section of the same quotient. The rows give the
 * orthogonal projection onto the annihilator of the known losses,
 * in units of 1/unit. Snapshot, independent of subsequent observations. */
typedef struct { size_t width; Pair *matrix; Count unit; } Orthogonal;
Orthogonal relation_normal(const Relation *r);
void orthogonal_read(const Orthogonal *p, const Pair *x, Pair *out);
void orthogonal_free(Orthogonal *p);

/* The intersection of the spans left after omitting each arrival in
 * turn. Begin with a zeroed record and an empty receiving relation.
 * Use only this hearing rule on the receiver until sealing. */
typedef struct {
    Relation coordinates;
    size_t **pending;
    size_t from, room;
} Corroboration;
void corroborate(Corroboration *s, Relation *r, const size_t *y, const size_t *x);
void corroboration_free(Corroboration *s);
#endif
