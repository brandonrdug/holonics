/* navigator.h: the return (docs/THE_LAW.md, a navigator; experiment 11, reference/derive.py return).
 *
 * A navigator (t, a, hand) covers the passage between where a ring's brush stood when its landmark a's unit was read and where it
 * stands when its trigger t arrives: on, it is set at the landmark's place and walks round toward the trigger's; back, it is set
 * at the trigger's place and walks back toward the landmark's. It is the same object in either hand, moving one place for each
 * arrival. A trigger or a landmark may be the turn, where the world lets the brush go: no symbol, so the ring does not move and
 * only the navigators the turn sets take a step. The place it comes to holds a unit (what that place reaches, or what lies
 * there), and its count lands on that unit, or where line 6 moved that unit's landing. On the far end of its passage it reads
 * the meeting instead (when meetings are read) and its walk ends; the meeting's read holds no road until a walk that comes to it
 * founds one where the world came next (line 6), and a walk whose meeting's read was then right has closed. Every navigator
 * whose landmark has a place is set at its trigger, and a miss ends its walk until its trigger comes again. One at a time is
 * entered and carries her count, and only its landings wear: a landing's depth is one more where the world came to it and one
 * less where not, and worn to nothing it lands where the world came instead. Which enters is read from her state at the
 * trigger: the navigators set at one arrival of t are an instance, resolved when t is heard again, its winner the walk that
 * closed right longest; each read beside a landmark's place keeps a depth at t, judged on every instance, and reaches by a
 * junction the winner it saw last; the reads deal their depths onto those navigators, and the largest pile enters and keeps the
 * entry while it lands (a meeting is a landing). At a turn what waited loses its road, and the entry with it. A navigator's own
 * depth (one more at each landing the world came to, one less to nought where not) is only reported.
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
 * unit was read (before this arrival); unit: what each place of the ring holds, a symbol, or NAV_NONE; at: the far end of each
 * navigator's passage; hits: its landings the world came to since it was set; closed: whether its meeting's read was right since. */
typedef struct {
    u32 *depth, *walk, *at, *read, *landed, *hits, *closed; const u32 *to, *stand, *unit; u32 k, d, x, before, lanes, turn, meet;
} NavArrive;
/* The world came to x: each navigator that landed is judged; `entry` is the one that carried her count. `refused` is set where a
 * count would pass its word. */
typedef struct { u32 *depth, *walk, *read, *landed, *hits, *closed, *to, *held, *refused; u32 k, x, entry, lanes; } NavJudge;

static inline u32 nav_step(u32 at, u32 back, u32 d) { return back ? (at ? at - 1 : d - 1) : (at + 1 == d ? 0 : at + 1); }

static inline void nav_arrive_lane(const NavArrive *a, u32 v) {
    u32 back = v & 1, t = (v >> 1) / a->k, l = (v >> 1) % a->k, set = 0;
    u64 row = (u64)v * (a->k + 1);
    if (t == a->x && a->stand[l] != NAV_NONE) {         /* set whatever its depth over the passage from l's place to t's */
        a->walk[v] = back ? a->before : a->stand[l], a->at[v] = back ? a->stand[l] : a->before;
        a->hits[v] = a->closed[v] = 0, set = 1;
    }
    if (a->turn && !set) return;
    a->landed[v] = NAV_NONE;
    if (a->walk[v] == NAV_NONE) return;
    u32 q = a->walk[v] = nav_step(a->walk[v], back, a->d);
    if (a->meet && q == a->at[v]) {                      /* the far end: the walk ends, its meeting lands where line 6 moved it */
        u32 to = a->to[row + a->k];
        a->walk[v] = NAV_NONE, a->read[v] = a->k, a->landed[v] = to == NAV_NONE ? a->k : to;
        return;
    }
    u32 u = a->unit[q];
    if (u == NAV_NONE) return;
    u32 to = a->to[row + u];
    a->read[v] = u, a->landed[v] = to == NAV_NONE ? u : to;
}

static inline void nav_judge_lane(const NavJudge *j, u32 v) {
    u32 g = j->landed[v];
    if (g == NAV_NONE) return;
    j->landed[v] = NAV_NONE;
    u64 e = (u64)v * (j->k + 1) + j->read[v];
    u32 mine = v == j->entry;                            /* only the navigator that carried her count wears */
    if (g == j->k) {                                     /* a meeting's read held no road: it founds one where the world came */
        j->to[e] = j->x, j->held[e] = 1;
        return;
    }
    if (g == j->x) {
        if (j->depth[v] == UINT32_MAX || j->hits[v] == UINT32_MAX || (mine && j->held[e] == UINT32_MAX)) { *j->refused = 1; return; }
        j->depth[v]++, j->hits[v]++;
        if (j->read[v] == j->k) j->closed[v] = 1;        /* its meeting's read was right: the walk closed */
        if (mine) j->held[e]++;
        return;
    }
    if (j->depth[v]) j->depth[v]--;
    j->walk[v] = NAV_NONE;
    if (!mine) return;
    if (j->held[e] > 1) j->held[e]--;
    else j->to[e] = j->x, j->held[e] = 1;
}

#ifndef __NVPTX__
#include "card/card.h"

typedef struct {
    u32 k, d, lanes, nseen, meet;      /* symbols it can hold, the ring's places, 2 k^2 navigators, symbols met, meetings read */
    u32 index[NAV_TURN + 1];           /* each symbol's (and the turn's) place in the order met, NAV_NONE if not met */
    u32 *sym, *stand, *unit;           /* k: the symbols in that order, where each one's unit was read; d: what each place holds */
    u32 *depth, *walk, *at, *read, *landed, *hits, *closed;   /* a lane each; hits and closed: since it was last set */
    u32 *to, *held;                    /* a lane and k + 1 reads each: where its count lands (NAV_NONE: on the unit), its depth */
    u32 *member, *feat, *open;         /* a trigger's last instance, by landmark and hand: set or not, her read beside the stand; open */
    u32 *key;                          /* a trigger and a read: its depth there, judged on every instance */
    u32 *jwalk, *jdepth;               /* a junction (trigger, read, unit): the navigator it reaches (NAV_NONE: none), its depth */
    u32 *slice, entry, got;            /* a trigger's lanes of two fields read home; the entered navigator, what it landed on */
    u64 *pile;                         /* a trigger's lanes: one more than the depths its reads dealt onto each (nought: none dealt) */
    Card *card;                        /* where the lanes run; none: here */
    u64 ddepth, dwalk, dat, dread, dlanded, dhits, dclosed, dto, dheld, dstand, dunit, drefused;
} Navs;

extern const CardLane navigator_lanes[];

void nav_init(Navs *n, u32 k, u32 d, u32 meet, Card *card);   /* every navigator at depth one, none walking, landings on units */
void nav_free(Navs *n);
u32 nav_symbol(Navs *n, u32 x);                    /* x's place in the order met (x a byte or NAV_TURN), taken when first met */
void nav_judge(Navs *n, u32 x);                    /* the world came to symbol x */
void nav_arrive(Navs *n, u32 x, u32 before, u32 heard);  /* x arrived (heard, written, or the turn) where the ring's brush
                                                    * stood on `before`, the ring's units in `unit` as they stand: x's last instance
                                                    * is resolved if heard, its navigators set, they walk, and one enters if none has */
u32 nav_entered(Navs *n);                          /* the symbol the entered navigator landed on (not an unmoved meeting); NAV_NONE */
void nav_home(Navs *n);                            /* depths and landings read back from the card, to be read here */
#endif

#endif
