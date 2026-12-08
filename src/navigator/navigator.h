/* navigator.h: the return (docs/THE_LAW.md, a navigator; experiment 11, reference/derive.py return).
 *
 * A navigator (t, a, hand) stands where a ring's brush stood when its landmark a's unit was read, and from the arrival of its trigger
 * t it moves one place for each arrival, on round the ring or back across it (the hand). With t = a and the hand back it is set at
 * that arrival itself: the reflection, set at its own junction. What lies on the place it comes to is its read: the unit whose
 * count waits there, heard when the ring's brush last stood on it. Its count lands on that unit, or where line 6 moved that unit's
 * landing. Lines 5 and 6 judge it as a contact at the boundary: its depth is one more where the world came to its landing and one
 * less where it did not, and so is the depth of the landing it used;
 * a landing worn to nothing lands where the world came instead; a miss ends its walk until its trigger comes again; at nought it is
 * let go. Every navigator over the symbols heard stands, at depth one.
 *
 * Symbols are held in the order first heard: navigator v = (t k + a) 2 + hand, over k symbols, and the order of v is the order
 * among equals. A lane is a navigator. The lane steps below are the module's own: the processor runs them lane after lane and the
 * card runs them from navigator.card.c. Whole numbers only; a hand is which way the ring is crossed, never a sign.
 */
#ifndef NAVIGATOR_H
#define NAVIGATOR_H

#include <stdint.h>

typedef uint32_t u32;
typedef uint64_t u64;

enum { NAV_NONE = UINT32_MAX };

/* One arrival: triggers, then every walking navigator moves and lands. stand: where each symbol's unit was read (before this
 * arrival); unit: what lies on each place of the ring, a symbol, or NAV_NONE. */
typedef struct {
    u32 *depth, *walk, *read, *landed; const u32 *to, *stand, *unit; u32 k, d, x, before, lanes;
} NavArrive;
/* The world came to x: each navigator that landed is judged. `refused` is set where a depth would pass its word. */
typedef struct { u32 *depth, *walk, *read, *landed, *to, *held, *refused; u32 k, x, lanes; } NavJudge;

static inline u32 nav_step(u32 at, u32 back, u32 d) { return back ? (at ? at - 1 : d - 1) : (at + 1 == d ? 0 : at + 1); }

static inline void nav_arrive_lane(const NavArrive *a, u32 v) {
    u32 back = v & 1, t = (v >> 1) / a->k, l = (v >> 1) % a->k;
    if (t == a->x && a->depth[v]) {
        if (l == a->x && back) a->walk[v] = a->before;
        else if (a->stand[l] != NAV_NONE) a->walk[v] = a->stand[l];
    }
    a->landed[v] = NAV_NONE;
    if (a->walk[v] == NAV_NONE) return;
    u32 at = a->walk[v] = nav_step(a->walk[v], back, a->d), u = a->unit[at];
    if (u == NAV_NONE || !a->depth[v]) return;
    u32 to = a->to[(u64)v * a->k + u];
    a->read[v] = u, a->landed[v] = to == NAV_NONE ? u : to;
}

static inline void nav_judge_lane(const NavJudge *j, u32 v) {
    u32 g = j->landed[v];
    if (g == NAV_NONE) return;
    j->landed[v] = NAV_NONE;
    u64 e = (u64)v * j->k + j->read[v];
    if (g == j->x) {
        if (j->depth[v] == UINT32_MAX || j->held[e] == UINT32_MAX) { *j->refused = 1; return; }
        j->depth[v]++, j->held[e]++;
        return;
    }
    j->depth[v]--, j->walk[v] = NAV_NONE;
    if (j->held[e] > 1) j->held[e]--;
    else j->to[e] = j->x, j->held[e] = 1;
}

#ifndef __NVPTX__
#include "card/card.h"

typedef struct {
    u32 k, d, lanes, nseen;            /* symbols it can hold, the ring's places, 2 k^2 navigators, symbols heard */
    u32 index[256];                    /* each symbol's place in the order heard, NAV_NONE if not heard */
    u32 *sym, *stand, *unit;           /* k: the symbols in that order, where each one's unit was read; d: what each place holds */
    u32 *depth, *walk, *read, *landed; /* a lane each */
    u32 *to, *held;                    /* a lane and a unit each: where its count lands (NAV_NONE: on the unit), that landing's depth */
    Card *card;                        /* where the lanes run; none: here */
    u64 ddepth, dwalk, dread, dlanded, dto, dheld, dstand, dunit, drefused;
} Navs;

extern const CardLane navigator_lanes[];

void nav_init(Navs *n, u32 k, u32 d, Card *card);  /* every navigator at depth one, none walking, every landing on its unit */
void nav_free(Navs *n);
u32 nav_symbol(Navs *n, u32 x);                    /* x's place in the order heard, taken on its first arrival */
void nav_judge(Navs *n, u32 x);                    /* the world came to symbol x */
void nav_arrive(Navs *n, u32 x, u32 before);       /* x arrived (heard or written) where the ring's brush stood on `before`;
                                                    * the ring's units in `unit` as they stand */
u32 nav_deepest(Navs *n);                          /* the symbol the deepest navigator landed on, the first among equals; NAV_NONE */
void nav_home(Navs *n);                            /* depths and landings read back from the card, to be read here */
#endif

#endif
