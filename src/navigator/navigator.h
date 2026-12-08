/* navigator.h: the return (docs/THE_LAW.md, a navigator; experiment 11, reference/derive.py return).
 *
 * A navigator (t, a, hand) stands where a ring's brush stood when its landmark a's unit was read, and from the arrival of its trigger
 * t it moves one place for each arrival, on round the ring or back across it (the hand). With t = a and the hand back it is set at
 * that arrival itself: the reflection, set at its own junction. A trigger or a landmark may be the turn, where the world lets the
 * brush go: no symbol, so the ring does not move and only the navigators the turn sets take a step. The place it comes to holds a
 * unit (what that place reaches, or what lies there), and its count lands on that unit, or where line 6 moved that unit's landing.
 * On the place where its own trigger stood it reads the meeting instead (when meetings are read): its walk ends, and the meeting's
 * read, holding no place until line 6 gives it one, reaches where the world comes next. Lines 5 and 6 judge it as a contact at the
 * boundary: its depth is one more where the world came to its landing and one less where it did not, and so is the depth of the
 * landing it used; a landing worn to nothing lands where the world came instead; a miss ends its walk until its trigger comes
 * again; at nought it is let go. Every navigator over the symbols and turns met stands, at depth one.
 *
 * Symbols are held in the order first met: navigator v = (t k + a) 2 + hand, over k symbols, and the order of v is the order among
 * equals. Each navigator has k + 1 reads, the last the meeting. A lane is a navigator; it has one landing at a time. The lane steps
 * below are the module's own: the processor runs them lane after lane and the card runs them from navigator.card.c. Whole numbers
 * only; a hand is which way the ring is crossed, never a sign.
 */
#ifndef NAVIGATOR_H
#define NAVIGATOR_H

#include <stdint.h>

typedef uint32_t u32;
typedef uint64_t u64;

enum { NAV_NONE = UINT32_MAX, NAV_TURN = 256 };   /* NAV_TURN: the turn, met beside the 256 symbols of a byte */

/* One arrival: triggers, then every walking navigator moves and lands (at a turn, only those it sets). stand: where each symbol's
 * unit was read (before this arrival); unit: what each place of the ring holds, a symbol, or NAV_NONE; at: where each navigator's
 * trigger stood. */
typedef struct {
    u32 *depth, *walk, *at, *read, *landed; const u32 *to, *stand, *unit; u32 k, d, x, before, lanes, turn, meet;
} NavArrive;
/* The world came to x: each navigator that landed is judged. `refused` is set where a depth would pass its word. */
typedef struct { u32 *depth, *walk, *read, *landed, *to, *held, *refused; u32 k, x, lanes; } NavJudge;

static inline u32 nav_step(u32 at, u32 back, u32 d) { return back ? (at ? at - 1 : d - 1) : (at + 1 == d ? 0 : at + 1); }

static inline void nav_arrive_lane(const NavArrive *a, u32 v) {
    u32 back = v & 1, t = (v >> 1) / a->k, l = (v >> 1) % a->k, set = 0;
    u64 row = (u64)v * (a->k + 1);
    if (t == a->x && a->depth[v]) {
        if (l == a->x && back) a->walk[v] = a->before, set = 1;
        else if (a->stand[l] != NAV_NONE) a->walk[v] = a->stand[l], set = 1;
        if (set) a->at[v] = a->before;
    }
    if (a->turn && !set) return;
    a->landed[v] = NAV_NONE;
    if (a->walk[v] == NAV_NONE) return;
    u32 q = a->walk[v] = nav_step(a->walk[v], back, a->d);
    if (a->meet && q == a->at[v]) {                      /* the meeting: the walk ends, its read lands where line 6 moved it */
        u32 to = a->to[row + a->k];
        a->walk[v] = NAV_NONE, a->read[v] = a->k, a->landed[v] = to == NAV_NONE ? a->k : to;
        return;
    }
    u32 u = a->unit[q];
    if (u == NAV_NONE || !a->depth[v]) return;
    u32 to = a->to[row + u];
    a->read[v] = u, a->landed[v] = to == NAV_NONE ? u : to;
}

static inline void nav_judge_lane(const NavJudge *j, u32 v) {
    u32 g = j->landed[v];
    if (g == NAV_NONE) return;
    j->landed[v] = NAV_NONE;
    u64 e = (u64)v * (j->k + 1) + j->read[v];
    if (g == j->k) { j->to[e] = j->x, j->held[e] = 1; return; }   /* a meeting's read held no place: it reaches where the world came */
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
    u32 k, d, lanes, nseen, meet;      /* symbols it can hold, the ring's places, 2 k^2 navigators, symbols met, meetings read */
    u32 index[NAV_TURN + 1];           /* each symbol's (and the turn's) place in the order met, NAV_NONE if not met */
    u32 *sym, *stand, *unit;           /* k: the symbols in that order, where each one's unit was read; d: what each place holds */
    u32 *depth, *walk, *at, *read, *landed;   /* a lane each */
    u32 *to, *held;                    /* a lane and k + 1 reads each: where its count lands (NAV_NONE: on the unit), its depth */
    Card *card;                        /* where the lanes run; none: here */
    u64 ddepth, dwalk, dat, dread, dlanded, dto, dheld, dstand, dunit, drefused;
} Navs;

extern const CardLane navigator_lanes[];

void nav_init(Navs *n, u32 k, u32 d, u32 meet, Card *card);   /* every navigator at depth one, none walking, landings on units */
void nav_free(Navs *n);
u32 nav_symbol(Navs *n, u32 x);                    /* x's place in the order met (x a byte or NAV_TURN), taken when first met */
void nav_judge(Navs *n, u32 x);                    /* the world came to symbol x */
void nav_arrive(Navs *n, u32 x, u32 before);       /* x arrived (heard, written, or the turn) where the ring's brush stood on
                                                    * `before`; the ring's units in `unit` as they stand */
u32 nav_deepest(Navs *n);                          /* the symbol the deepest navigator landed on (no meeting), the first among
                                                    * equals; NAV_NONE */
void nav_home(Navs *n);                            /* depths and landings read back from the card, to be read here */
#endif

#endif
