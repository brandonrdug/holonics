/* hold.h: a class held across a stretch of a level's units (docs/THE_LAW.md, Holds).
 *
 * The medium's state is the nearest past, and every symbol heard overwrites it. What a passage is about, or whose voice it is, lies
 * across more symbols than any nearest past holds. A hold keeps a class for a stretch of units: set once, and left alone by the
 * units inside it.
 *
 * Classes are split, never founded one stretch at a time: one stretch speaks of too few of its symbols for a class of its own to
 * pay, so a class founded on it describes that stretch alone. One class holds every stretch, and a class splits in two where its
 * stretches' halves disagree by more than the split costs. A symbol pays for a share of its own on each side when Pearson's
 * statistic of its 2 x 2 table (this symbol or another, this side or the other) passes the binary places of the class's count, as
 * fusion's test does; each stretch moves to the side whose shares score it better until none moves, the first sides cut by the
 * symbol whose count varies most from stretch to stretch; the split stands when what the sides score above the class passes one
 * place a stretch, to say its side, and for each paying symbol half the places of the count and one more. The stretch is as long
 * as the split that pays most, trying each length twice the last while two stretches are left; it is chosen again each time what
 * she has heard doubles. Every logarithm is a whole number, log2 to 2^-16 of a place (hold_lg).
 *
 * Writing holds a class across a stretch: each symbol's drive is tilted by the class's share of it over the ground's, and at a
 * stretch's end the mouth picks the next class by how often each followed the one held, in what she heard. Plain twin: a mixture
 * of unigram topics over fixed blocks, grown by divisive clustering under a description-length stop, with a Markov chain over
 * the topics of successive blocks.
 */
#ifndef HOLD_H
#define HOLD_H

#include "simplex/simplex.h"

typedef struct {
    size_t sym, num, den; /* a paying symbol's share in the class over its share in the ground, num / den */
} Tilt;

typedef struct {
    Tilt *tilt;              /* the symbols that pay for a share of their own on the class's path from the first class */
    size_t n_tilt;
    size_t *by_sym;          /* the tilts in the order of their symbols: a symbol's found by halving */
    size_t rest_num, rest_den; /* every other symbol's */
} Class;

typedef struct {
    size_t *seq, n_seq, seq_cap; /* the units heard, in order */
    size_t n_sym;                /* every symbol heard is below it */
    size_t span;                 /* the stretch a class is held across: nought while no split pays */
    Class *cls;
    size_t n_cls;
    size_t *trans;               /* n_cls x n_cls: how often a class's stretch followed another's */
    size_t surplus;              /* what the splits paid above their cost, in 2^-16 places */
} Hold;

void hold_init(Hold *h);
void hold_free(Hold *h);
void hold_hear(Hold *h, size_t sym);

size_t hold_lg(size_t n); /* log2(n) to 2^-16 of a place, a place of the fraction a squaring; n not nought */

/* A symbol's tilt in class c: its share there over its share in the ground, num / den. */
void hold_ratio(const Hold *h, size_t c, size_t sym, size_t *num, size_t *den);

/* The class that scores the n units heard last best above the ground (the first of the best). */
size_t hold_begin(const Hold *h, const size_t *recent, size_t n);

/* At a stretch's end: the next class, picked by the mouth's carried remainder over how often each followed the held one (one more
 * each). */
size_t hold_next(const Hold *h, Simplex *mouth, size_t held);

#endif
