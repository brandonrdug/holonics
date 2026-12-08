/* navigator.h: the return (docs/THE_LAW.md, a navigator; experiment 11, reference/derive.py return).
 *
 * A navigator (t, a, hand, L) covers the passage between where a ring's brush stood when its landmark a's unit was read and where
 * it stands when its trigger t arrives: on, it is set at the landmark's place and walks round toward the trigger's; back, it is set
 * at the trigger's place and walks back toward the landmark's. It is the same object in either hand, reading one place for each
 * arrival on its own clock: L places on, then a carry of one unit of L places in its hand. A trigger or a landmark may be the turn, where the world lets the brush go: no symbol, so the ring does not move and
 * only the navigators the turn sets take a step. The place it comes to holds a unit (what that place reaches, or what lies
 * there), and its count lands on that unit, or where line 6 moved that unit's landing. On the far end of its passage it reads
 * the meeting instead (when meetings are read: where its next unit does not fit) and its walk ends; the meeting's read holds no road until a walk that comes to it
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
 * Symbols are held in the order first met: navigator v = ((t k + a) 2 + hand) NAV_UNITS + L - 1, over k symbols, and the order of
 * v is the order among equals; a read beside a landmark is w = a 2 + hand. Each navigator has k + 1 reads, the last the meeting. A lane is a navigator; it has one landing at a time. The lane steps
 * below are the module's own: the processor runs them lane after lane and the card runs them from navigator.card.c. Whole numbers
 * only; a hand is which way the ring is crossed, never a sign.
 */
#ifndef NAVIGATOR_H
#define NAVIGATOR_H

#include <stdint.h>

typedef uint32_t u32;
typedef uint64_t u64;

enum { NAV_NONE = UINT32_MAX, NAV_TURN = 256 };   /* NAV_TURN: the turn, met beside the 256 symbols of a byte */
enum { NAV_UNITS = 2 };                           /* a navigator's unit L: one or two places */

/* One arrival: triggers, then every walking navigator moves and lands (at a turn, only those it sets). stand: where each symbol's
 * unit was read (before this arrival); unit: what each place of the ring holds, a symbol, or NAV_NONE; walk and at: the near and
 * far ends of each navigator's passage (walk NAV_NONE: not walking); tick: the places it has read; hits: its landings the world
 * came to since it was set; closed: whether its meeting's read was right since. */
typedef struct {
    u32 *depth, *walk, *at, *tick, *read, *landed, *hits, *closed; const u32 *to, *stand, *unit; u32 k, d, x, before, lanes, turn, meet;
} NavArrive;
/* The world came to x: each navigator that landed is judged; `entry` is the one that carried her count. `refused` is set where a
 * count would pass its word. */
typedef struct { u32 *depth, *walk, *read, *landed, *hits, *closed, *to, *held, *refused; const u32 *entry; u32 k, x, lanes; } NavJudge;
/* Before an arrival's lanes, one lane writes the words of the stands and units (one list: k stands, then d units) that changed. */
enum { NAV_POSTS = 8 };
typedef struct { u32 *words; u32 n, at[NAV_POSTS], value[NAV_POSTS]; } NavPost;
/* Trigger s arrived: its last instance is resolved where it was heard again (`resolve`), and each of its 2k reads keeps her read
 * beside its landmark's place in its hand for the new instance (`feat`). */
typedef struct {
    const u32 *hits, *closed, *stand, *unit; u32 *feat, *key, *jwalk, *jdepth, *refused; u32 k, d, s, resolve;
} NavResolve;
/* After the lanes walked, one lane keeps or finds the entry: `entry` holds the entered navigator and what it landed on. */
typedef struct { const u32 *landed, *feat, *key, *jwalk, *jdepth; u32 *entry; u64 *pile; u32 k, s, turn; } NavEnter;

static inline u32 nav_step(u32 at, u32 back, u32 d) { return back ? (at ? at - 1 : d - 1) : (at + 1 == d ? 0 : at + 1); }

static inline void nav_arrive_lane(const NavArrive *a, u32 v) {
    u32 L = v % NAV_UNITS + 1, r = v / NAV_UNITS, back = r & 1, t = (r >> 1) / a->k, l = (r >> 1) % a->k, set = 0;
    u64 row = (u64)v * (a->k + 1);
    if (t == a->x && a->stand[l] != NAV_NONE) {         /* set whatever its depth over the passage from l's place to t's */
        a->walk[v] = back ? a->before : a->stand[l], a->at[v] = back ? a->stand[l] : a->before;
        a->tick[v] = a->hits[v] = a->closed[v] = 0, set = 1;
    }
    if (a->turn && !set) return;
    a->landed[v] = NAV_NONE;
    if (a->walk[v] == NAV_NONE) return;
    u32 o = a->walk[v], i = a->tick[v]++, j = i / L, ph = i % L;   /* its own clock: unit j, place ph read on within it */
    u32 span = (back ? o + a->d - a->at[v] : a->at[v] + a->d - o) % a->d;
    if (a->meet && (u64)(j + 1) * L >= (span ? span : a->d)) {   /* the next unit does not fit: the walk ends, and its meeting
                                                                  * lands where line 6 moved it */
        u32 to = a->to[row + a->k];
        a->walk[v] = NAV_NONE, a->read[v] = a->k, a->landed[v] = to == NAV_NONE ? a->k : to;
        return;
    }
    u64 off = back ? (u64)a->d - ((u64)(j + 1) * L - ph) % a->d : ((u64)j * L + ph + 1) % a->d;
    u32 u = a->unit[(o + off) % a->d];
    if (u == NAV_NONE) return;
    u32 to = a->to[row + u];
    a->read[v] = u, a->landed[v] = to == NAV_NONE ? u : to;
}

static inline void nav_judge_lane(const NavJudge *j, u32 v) {
    u32 g = j->landed[v];
    if (g == NAV_NONE) return;
    j->landed[v] = NAV_NONE;
    u64 e = (u64)v * (j->k + 1) + j->read[v];
    u32 mine = v == *j->entry;                           /* only the navigator that carried her count wears */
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

static inline void nav_post_lane(const NavPost *p, u32 v) {
    if (v) return;
    for (u32 i = 0; i < p->n; i++) p->words[p->at[i]] = p->value[i];
}

/* The winner is the member whose walk closed right longest, the first among equals, if any closed right (a lane of s that closed
 * was set at s's last arrival: its member). Each read keys s one deeper where its junction reached the winner, one shallower (to
 * nought) where not, judged on this instance before the junction is: so every read of s is judged on the same instances. A
 * junction is a contact reaching one navigator: deeper where it reached the winner, shallower where not; founded, or worn to
 * nought, it reaches the winner. Each lane finds the winner itself and changes only its own read's key and junction. */
static inline void nav_resolve_lane(const NavResolve *r, u32 w) {
    u32 w2 = 2 * r->k, m = w2 * NAV_UNITS;
    if (w >= w2) return;
    u64 base = (u64)r->s * m, at = (u64)r->s * w2 + w;
    u32 f = r->feat[at], best = NAV_NONE;
    if (r->resolve && f != NAV_NONE) {
        for (u32 u = 0; u < m; u++)
            if (r->closed[base + u] && (best == NAV_NONE || r->hits[base + u] > r->hits[base + best])) best = u;
    }
    if (best != NAV_NONE && r->hits[base + best]) {
        u32 winner = (u32)(base + best), *key = &r->key[at];
        u64 j = at * r->k + f;
        u32 right = r->jwalk[j] == winner;
        if (right && (*key == UINT32_MAX || r->jdepth[j] == UINT32_MAX)) { *r->refused = 1; return; }
        if (right) ++*key;
        else if (*key) --*key;
        if (r->jwalk[j] == NAV_NONE || (!right && r->jdepth[j] == 1)) r->jwalk[j] = winner, r->jdepth[j] = 1;
        else if (right) r->jdepth[j]++;
        else r->jdepth[j]--;
    }
    u32 from = r->stand[w >> 1];              /* the new instance: her read beside landmark w/2's place, in its hand */
    r->feat[at] = from == NAV_NONE ? NAV_NONE : r->unit[nav_step(from, w & 1, r->d)];
}

/* The entered navigator keeps the entry while it lands, but not over a turn. With none entered, each read of s deals its depth at
 * s onto the navigator its confirmed junction (depth two or more) reaches, if that one landed; the largest pile enters, the first
 * among equals. A pile keeps one more than its deal, so a deal of nought still enters. One lane. */
static inline void nav_enter_lane(const NavEnter *e, u32 v) {
    if (v) return;
    u32 w2 = 2 * e->k, m = w2 * NAV_UNITS, best = NAV_NONE, in = e->entry[0];
    u64 base = (u64)e->s * m, reads = (u64)e->s * w2;
    if (!e->turn && in != NAV_NONE && e->landed[in] != NAV_NONE) { e->entry[1] = e->landed[in]; return; }
    for (u32 w = 0; w < m; w++) e->pile[w] = 0;
    for (u32 w = 0; w < w2; w++) {
        u32 f = e->feat[reads + w];
        if (f == NAV_NONE) continue;
        u64 j = (reads + w) * e->k + f;
        if (e->jwalk[j] == NAV_NONE || e->jdepth[j] < 2 || e->landed[e->jwalk[j]] == NAV_NONE) continue;
        u64 *pile = &e->pile[e->jwalk[j] - base];
        *pile += (u64)e->key[reads + w] + !*pile;
    }
    for (u32 w = 0; w < m; w++)
        if (e->pile[w] && (best == NAV_NONE || e->pile[w] > e->pile[best])) best = w;
    e->entry[0] = best == NAV_NONE ? NAV_NONE : (u32)(base + best);
    e->entry[1] = best == NAV_NONE ? NAV_NONE : e->landed[base + best];
}

#ifndef __NVPTX__
#include "card/card.h"

typedef struct {
    u32 k, d, lanes, nseen, meet;      /* symbols it can hold, the ring's places, 2 NAV_UNITS k^2 navigators, symbols met, meetings
                                        * read */
    u32 index[NAV_TURN + 1];           /* each symbol's (and the turn's) place in the order met, NAV_NONE if not met */
    u32 *sym, *stand, *unit;           /* k: the symbols in that order, where each one's unit was read; d: what each place holds */
    u32 *depth, *walk, *at, *tick, *read, *landed, *hits, *closed;   /* a lane each; hits and closed: since it was last set */
    u32 *to, *held;                    /* a lane and k + 1 reads each: where its count lands (NAV_NONE: on the unit), its depth */
    u32 *feat, *open;                  /* a trigger and a read: her read beside its landmark's place at the trigger's last arrival; a
                                        * trigger: arrived */
    u32 *key;                          /* a trigger and a read: its depth there, judged on every instance */
    u32 *jwalk, *jdepth;               /* a junction (trigger, read, unit): the navigator it reaches (NAV_NONE: none), its depth */
    u32 entry[2];                      /* the entered navigator and what it landed on (NAV_NONE: none) */
    u64 *pile;                         /* a trigger's lanes: one more than the depths its reads dealt onto each (nought: none dealt) */
    u32 *posted;                       /* the stands and units as the card holds them */
    Card *card;                        /* where the lanes run; none: here */
    u64 ddepth, dwalk, dat, dtick, dread, dlanded, dhits, dclosed, dto, dheld, dwords, drefused, dfeat, dkey, djwalk, djdepth, dentry,
        dpile;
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
