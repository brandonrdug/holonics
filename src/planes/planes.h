/* planes.h: counts held bit-sliced, sixty-four to a block (docs/NETWORK.md, module `planes`).
 *
 * Plane k of a block is one word whose bit j is binary place k of lane j. A block of w planes holds 64 counts of width up to w, and one
 * pass over its planes adds, compares, raises or lowers every lane at once. The carry runs from plane to plane as XOR and AND: the
 * carry of a sum, a + b = (a XOR b) + 2 (a AND b), taken one place at a time. A width costs its planes and nothing more, so a block
 * of counts that need 3 places is 3 words, and one that needs 193 is 193.
 *
 * The plane steps below are written once for both media. The processor runs them over a Block (planes.c); the card runs the same
 * functions on its own threads, one block a thread (planes.cu), and the two are held to the same lines.
 */
#ifndef PLANES_H
#define PLANES_H

#include "number/number.h"

#ifdef __CUDACC__
#define BOTH __host__ __device__
#else
#define BOTH
#endif

typedef struct { u64 *plane; u32 w, cap; } Block;   /* w planes in use, the top one not nought */

/* One place of a sum on every lane: the lanes' digits and carries in, the digits out, the carries on to the next place. */
static inline BOTH u64 plane_add(u64 a, u64 b, u64 *carry) {
    u64 s = a ^ b ^ *carry;
    *carry = (a & b) | (*carry & (a ^ b));
    return s;
}

/* One place of a count raised by one on the lanes still carrying, or lowered by one on the lanes still borrowing. */
static inline BOTH u64 plane_raise(u64 a, u64 *carry) { u64 s = a ^ *carry; *carry &= a; return s; }
static inline BOTH u64 plane_lower(u64 a, u64 *borrow) { u64 s = a ^ *borrow; *borrow &= ~a; return s; }

/* The steps over a block's planes. Plane k of a block lies at p[k * s]: on the processor s is one, a block's planes side by side; on
 * the card s is the number of blocks, so the threads of a warp, one block each, read neighbouring words of one plane together. */

/* A block's sum: z holds wz planes, at least the wider operand's plus one, which is the need. */
static inline BOTH void planes_add(u64 *z, u32 wz, const u64 *a, u32 wa, const u64 *b, u32 wb, u32 s) {
    u64 carry = 0;
    for (u32 k = 0; k < wz; k++) z[(size_t)k * s] = plane_add(k < wa ? a[(size_t)k * s] : 0, k < wb ? b[(size_t)k * s] : 0, &carry);
}

/* One raised on the given lanes; returns the lanes whose carry left the top plane (none, where z has a plane to spare). */
static inline BOTH u64 planes_raise(u64 *z, u32 w, u64 lanes, u32 s) {
    for (u32 k = 0; k < w; k++) z[(size_t)k * s] = plane_raise(z[(size_t)k * s], &lanes);
    return lanes;
}

/* One lowered on the given lanes that hold more than nought. A lane at nought is refused, not wrapped: nothing here goes below
 * nought. Returns the lanes that reached nought. */
static inline BOTH u64 planes_lower(u64 *z, u32 w, u64 lanes, u64 *refused, u32 s) {
    u64 held = 0, still = 0;
    for (u32 k = 0; k < w; k++) held |= z[(size_t)k * s];
    *refused = lanes & ~held;
    lanes &= held;
    u64 borrow = lanes;
    for (u32 k = 0; k < w; k++) z[(size_t)k * s] = plane_lower(z[(size_t)k * s], &borrow), still |= z[(size_t)k * s];
    return lanes & ~still;
}

/* Where each lane of a lies from the same lane of b, read from the top place down. */
static inline BOTH void planes_order(u64 *below, u64 *same, u64 *above, const u64 *a, u32 wa, const u64 *b, u32 wb, u32 s) {
    u64 level = ~(u64)0, lo = 0, hi = 0;
    for (u32 k = wa > wb ? wa : wb; k--;) {
        u64 x = k < wa ? a[(size_t)k * s] : 0, y = k < wb ? b[(size_t)k * s] : 0, differ = (x ^ y) & level;
        lo |= differ & y, hi |= differ & x, level &= ~differ;
    }
    *below = lo, *same = level, *above = hi;
}

void block_free(Block *b);
void block_put(Block *b, u32 lane, const Count *x);    /* the block widens to x's need */
void block_get(Count *x, const Block *b, u32 lane);
void block_add(Block *z, const Block *a, const Block *b);
void block_raise(Block *z, u64 lanes);                 /* widens where a carry leaves the top */
u64 block_lower(Block *z, u64 lanes, u64 *refused);    /* returns the lanes emptied; refused: the lanes that were at nought */
void block_order(u64 *below, u64 *same, u64 *above, const Block *a, const Block *b);

#endif
