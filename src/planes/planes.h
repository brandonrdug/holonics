/* planes.h: counts held bit-sliced, sixty-four to a block (docs/NETWORK.md, module `planes`).
 *
 * Plane k of a block is one word whose bit j is binary place k of lane j. A block of w planes holds 64 counts of width up to w, and one
 * pass over its planes adds, compares, raises or lowers every lane at once. The carry runs from plane to plane as XOR and AND: the
 * carry of a sum, a + b = (a XOR b) + 2 (a AND b), taken one place at a time. A width costs its planes and nothing more, so a block
 * of counts that need 3 places is 3 words, and one that needs 193 is 193.
 *
 * The plane steps below are written once for both media. The processor runs them over a Block (planes.c); the card runs the same
 * functions on its own threads, one block a thread (planes.card.c), and the two are held to the same lines.
 */
#ifndef PLANES_H
#define PLANES_H

#include "number/number.h"

typedef struct { span *plane; size_t w, cap; } Block;   /* w planes in use, the top one not nought */

/* One place of a sum on every lane: the lanes' digits and carries in, the digits out, the carries on to the next place. */
static inline span plane_add(span a, span b, span *carry) {
    span s = a ^ b ^ *carry;
    *carry = (a & b) | (*carry & (a ^ b));
    return s;
}

/* One place of a count raised by one on the lanes still carrying, or lowered by one on the lanes still borrowing. */
static inline span plane_raise(span a, span *carry) { span s = a ^ *carry; *carry &= a; return s; }
static inline span plane_lower(span a, span *borrow) { span s = a ^ *borrow; *borrow &= ~a; return s; }

/* The steps over a block's planes. Plane k of a block lies at p[k * s]: on the processor s is one, a block's planes side by side; on
 * the card s is the number of blocks, so the threads of a warp, one block each, read neighbouring words of one plane together. */

/* A block's sum: z holds wz planes, at least the wider operand's plus one, which is the need. */
static inline void planes_add(span *z, size_t wz, const span *a, size_t wa, const span *b, size_t wb, size_t s) {
    span carry = 0;
    for (size_t k = 0; k < wz; k++) z[(size_t)k * s] = plane_add(k < wa ? a[(size_t)k * s] : 0, k < wb ? b[(size_t)k * s] : 0, &carry);
}

/* One raised on the given lanes; returns the lanes whose carry left the top plane (none, where z has a plane to spare). */
static inline span planes_raise(span *z, size_t w, span lanes, size_t s) {
    for (size_t k = 0; k < w; k++) z[(size_t)k * s] = plane_raise(z[(size_t)k * s], &lanes);
    return lanes;
}

/* One lowered on the given lanes that hold more than nought. A lane at nought is refused, not wrapped: nothing here goes below
 * nought. Returns the lanes that reached nought. */
static inline span planes_lower(span *z, size_t w, span lanes, span *refused, size_t s) {
    span held = 0, still = 0;
    for (size_t k = 0; k < w; k++) held |= z[(size_t)k * s];
    *refused = lanes & ~held;
    lanes &= held;
    span borrow = lanes;
    for (size_t k = 0; k < w; k++) z[(size_t)k * s] = plane_lower(z[(size_t)k * s], &borrow), still |= z[(size_t)k * s];
    return lanes & ~still;
}

/* Where each lane of a lies from the same lane of b, read from the top place down. */
static inline void planes_order(span *below, span *same, span *above, const span *a, size_t wa, const span *b, size_t wb, size_t s) {
    span level = ~(span)0, lo = 0, hi = 0;
    for (size_t k = wa > wb ? wa : wb; k--;) {
        span x = k < wa ? a[(size_t)k * s] : 0, y = k < wb ? b[(size_t)k * s] : 0, differ = (x ^ y) & level;
        lo |= differ & y, hi |= differ & x, level &= ~differ;
    }
    *below = lo, *same = level, *above = hi;
}

void block_free(Block *b);
void block_put(Block *b, size_t lane, const Count *x);    /* the block widens to x's need */
void block_get(Count *x, const Block *b, size_t lane);
void block_add(Block *z, const Block *a, const Block *b);
void block_raise(Block *z, span lanes);                 /* widens where a carry leaves the top */
span block_lower(Block *z, span lanes, span *refused);    /* returns the lanes emptied; refused: the lanes that were at nought */
void block_order(span *below, span *same, span *above, const Block *a, const Block *b);

#endif
