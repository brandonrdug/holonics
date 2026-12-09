/* medium.h: the next medium's two primitives on the processor, the dealer and the meeting (reference/medium.py derives their lines).
 *
 * The dealer hands n counts to k exits one at a time, each to the exit most owed: every exit is owed its width for each count dealt,
 * and the exit chosen is paid the whole. What an exit is owed and what it was paid are kept as a pair and met, so the dealer's
 * position has no sign written in it; one exit is owed more than another when its owing and the other's payment together pass the
 * other's owing and its own payment. Nothing is split and nothing drawn: over the counts dealt, each exit's share stays within a
 * bounded number of counts of its width's share (herding, as sigma-delta modulation and Bresenham's line). Widths may change between
 * counts; the position carries over.
 *
 * A meeting takes the lesser of two halves out of both; heat takes the pair that met, twice the lesser (number.h's pair_meet, here
 * in registers).
 */
#ifndef MEDIUM_H
#define MEDIUM_H

#include "number/number.h"

typedef struct { size_t owed, paid; } Owed;   /* the dealer's position at one exit */

void medium_deal(size_t *got, size_t n, const size_t *width, Owed *at, size_t k); /* adds to got[i] the counts exit i takes; a
                                                  * junction whose widths are all nought keeps its pile (got unchanged) */
void medium_meet(size_t *fore, size_t *back, size_t *heat);

#endif
