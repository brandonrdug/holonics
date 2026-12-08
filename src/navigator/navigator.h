/* navigator.h: the return (docs/THE_LAW.md, a navigator; experiment 11, reference/derive.py return).
 *
 * A navigator (t, a, hand) covers the passage between where a ring's brush stood when its landmark a's unit was read and where it
 * stands when its trigger t arrives: on, it is set where a was first read since the world last let go and walks round toward the
 * trigger's place; back, it is set at the trigger's place and walks back until it meets a, where it was last read. It is the same
 * object in either hand, reading one place an arrival on
 * its own clock, which ticks after a place whose symbol's pace ticks (its own store, ticking until worn): it carries from unit to
 * unit in its hand and reads each unit on. At a unit's first read the tick before it is one deeper where the world came to the
 * read, one shallower where it came to the place before, and worn to nought it no longer ticks. A trigger or a landmark may be the
 * turn, where the world lets the brush go: no symbol, so the ring does not move and only the navigators the turn sets take a step.
 * The place it comes to holds a unit (what that place reaches, or what lies there), and its count lands on that unit, or where line
 * 6 moved that unit's landing. Past its last unit it reads the meeting instead (when meetings are read) and its walk ends; the
 * meeting's read holds no road until a walk that comes to it founds one where the world came next (line 6), and a walk whose
 * meeting's read was then right has closed. A navigator is set at its trigger if its landmark was heard since the world last let
 * go and a place lies between them; otherwise its walk ends there, since its passage would cross a turn or hold nothing. A miss
 * ends a walk until its trigger comes again. One at a time is entered and carries her count, and only its landings wear, but for a
 * meeting's, which every walk that comes to it wears (a walk that missed has ended): a landing's depth is one more where the world
 * came to it and one less where not, and worn to nothing it lands where the world came instead. A landing that lies on its unit is
 * the navigator moving what it read, one move for every unit, so its depth is the navigator's own: a miss there moves it only where
 * the navigator is worn to nought. Which enters is read from her state
 * at the trigger: the navigators set at one arrival of t are an instance, resolved when t is heard again, its winner the walk that
 * closed right longest; each read beside a landmark's place reaches by a junction the winner it saw last, one deeper where that was
 * the instance's winner and one shallower where not; each confirmed junction deals its depth onto the navigator it reaches, and the
 * largest pile enters and keeps the entry while it lands (a meeting is a landing). At a turn what waited loses its road, and the
 * entry with it. A navigator's own depth is one more at each landing the world came to and one less, to nought, where not.
 * A landmark is a symbol, or a symbol known by the road it came by (the symbol heard just before it), as line 4 knows a place's
 * continuations by the road a count came by: among walks that closed alike the deeper road wins. A junction is one deeper where
 * the navigator it reaches closed in the instance, one shallower where not. The adjoint, at read-out: where the entered navigator
 * is a moved hand and the unit it read is one it never read where the world judged it (its landing's held depth is nought), one
 * other moved hand w carries the passage's unread units: u to w(u), the entered hand's own move there, and back by w's deepest
 * landing on what that move gave; w is the hand that carries every such unit, through loops whose weakest leg is strongest, then
 * with the most loops (twin: conjugation of a substitution, a change of basis).
 *
 * Symbols are held in the order first met, then landmarks known by their road in the order met (nl = k + room for roads), and the
 * order of a lane is the order among equals. Each navigator has k + 1 reads, the last the meeting. A lane is a navigator; it has one landing at a time. The lane steps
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
 * unit was read last (before this arrival); fresh: whether it was heard since the world last let go; first: where it was first read
 * since; unit: what each place of the ring holds, a symbol, or NAV_NONE. A navigator's places are
 * counted in its hand from `at` (the landmark's on, the trigger's back), `span` of them; `walk`: read so far on, the next to read
 * back (NAV_NONE: not walking); `place`: the place its landing read; `tick`: the symbol on the tick before a unit's first read; hits
 * and closed: since it was set. */
typedef struct {
    u32 *depth, *walk, *at, *span, *lo, *hi, *read, *place, *landed, *tick, *hits, *closed;
    const u32 *to, *stand, *fresh, *first, *unit, *pace;
    u32 k, d, x, before, lanes, turn, meet, nl;   /* nl: landmarks, the k symbols and the room for roads */
} NavArrive;
/* The world came to x: each navigator that landed is judged, and the tick before a unit's first read; `entry` is the one that
 * carried her count. `refused` is set where a count would pass its word. */
typedef struct {
    u32 *depth, *walk, *read, *landed, *hits, *closed, *to, *held, *pace, *pdepth, *refused; const u32 *tick, *entry;
    u32 k, x, lanes, nl;
} NavJudge;
/* Before an arrival's lanes, one lane writes the words of the stands, units, fresh marks and first places (one list: nl stands, d
 * units, nl marks, nl first places, a landmark's each) that changed. */
enum { NAV_POSTS = 8 };
typedef struct { u32 *words; u32 n, at[NAV_POSTS], value[NAV_POSTS]; } NavPost;
/* Trigger s arrived: its last instance is resolved where it was heard again (`resolve`), and each of its 8 nl lanes keeps her read
 * beside its landmark's place in its hand for the new instance (`feat`; an inner or moved lane keeps none). */
typedef struct {
    const u32 *hits, *closed, *stand, *unit; u32 *feat, *jwalk, *jdepth, *refused; u32 k, d, s, resolve, given, best, nl;
} NavResolve;   /* given: the winner was found once for every lane (here); else each lane finds it (the card) */
/* After the lanes walked, one lane keeps or finds the entry: `entry` holds the entered navigator, what it landed on and the place it
 * read. */
typedef struct { const u32 *landed, *place, *feat, *jwalk, *jdepth; u32 *entry; u64 *pile; u32 k, s, turn, nl; } NavEnter;
/* At read-out, the adjoint: each moved lane writes what it would carry the entered hand's read to (`carry`: its weakest loop, its
 * loops, the landing; noughts where it carries nothing), then one lane picks the strongest and moves the entry's landing there. */
typedef struct { const u32 *to, *held, *read, *at, *span, *unit; u32 *entry, *carry; u32 k, d, nl, nseen, lanes; } NavCarry;

static inline u32 nav_step(u32 at, u32 back, u32 d) { return back ? (at ? at - 1 : d - 1) : (at + 1 == d ? 0 : at + 1); }

/* The place c places from navigator v's origin in its hand, what lies there, and whether its clock ticks after it. */
static inline u32 nav_place(const NavArrive *a, u32 v, u32 c) {
    u32 o = a->at[v], r = c % a->d;
    return v & 1 ? (o + a->d - r) % a->d : (o + r) % a->d;
}

static inline u32 nav_lies(const NavArrive *a, u32 v, u32 c) { return a->unit[nav_place(a, v, c)]; }

/* A lane v is ((2 t + moved) nl + l) << 2 | inner << 1 | back: trigger t (a symbol), landmark l (a symbol, or past k a road), the
 * unit hand or the moved one. A moved lane's unit twin is 4 nl lanes before it. */
static inline u32 nav_moved(u32 v, u32 nl) { return (v >> 2) / nl & 1; }
static inline u32 nav_twin(u32 v, u32 nl) { return nav_moved(v, nl) ? v - 4 * nl : v; }

static inline u32 nav_ticks(const NavArrive *a, u32 v, u32 c) {
    u32 s = nav_lies(a, v, c);
    return s == NAV_NONE || a->pace[(u64)nav_twin(v, a->nl) * a->k + s];   /* a moved walk reads its units by its unit twin's pace */
}

static inline void nav_arrive_lane(const NavArrive *a, u32 v) {
    u32 back = v & 1, inner = v >> 1 & 1, t = (v >> 2) / a->nl >> 1, l = (v >> 2) % a->nl, set = 0;
    u64 row = (u64)v * (a->k + 1);
    u32 from = back || (!inner && !a->fresh[l]) ? a->stand[l] : a->first[l];   /* on, from l's first place since the turn */
    if (t == a->x && from != NAV_NONE) {                /* set whatever its depth over the passage from l's place to t's (inner:
                                                         * between l's first and last places), if it crosses no turn and holds a
                                                         * place; else its walk ends */
        u32 span = inner ? (a->stand[l] + a->d - a->first[l]) % a->d : (a->before + a->d - from) % a->d;
        span = (span ? span : a->d) - 1;
        a->hits[v] = a->closed[v] = 0;
        if (a->fresh[l] && span && (!inner || a->first[l] != a->stand[l]))
            a->walk[v] = 0, a->at[v] = back && !inner ? a->before : from, a->span[v] = span, a->lo[v] = 1, a->hi[v] = 0, set = 1;
        else a->walk[v] = NAV_NONE;
    }
    if (a->turn && !set) return;
    a->landed[v] = a->tick[v] = NAV_NONE;
    if (a->walk[v] == NAV_NONE) return;
    u32 c = NAV_NONE, tk = NAV_NONE, P = a->span[v], open = !a->meet;   /* open: a passage without end */
    if (!back && (open || a->walk[v] < P)) {             /* on: its units read in order, a unit's first after a tick */
        c = ++a->walk[v];
        if ((c > 1 || open) && (c == 1 || nav_ticks(a, v, c - 1))) tk = nav_lies(a, v, c - 1);
    } else if (back && (a->walk[v] >= a->lo[v] || open || a->hi[v] < P)) {   /* back: the unit [lo, hi] from the trigger, read
                                                                               * from hi */
        if (a->walk[v] < a->lo[v]) {
            u32 hi = a->lo[v] = a->hi[v] + 1;
            while ((hi < P || open) && hi - a->lo[v] < a->d && !nav_ticks(a, v, hi + 1)) hi++;
            a->hi[v] = a->walk[v] = hi;
        }
        c = a->walk[v]--;
        if (c == a->hi[v] && (c < P || open)) tk = nav_lies(a, v, c + 1);
    }
    if (c == NAV_NONE) {                                 /* past its last unit: the walk ends, its meeting lands where line 6
                                                          * moved it */
        u32 to = a->to[row + a->k];
        a->walk[v] = NAV_NONE, a->read[v] = a->k, a->place[v] = nav_place(a, v, P + 1), a->landed[v] = to == NAV_NONE ? a->k : to;
        return;
    }
    u32 u = nav_lies(a, v, c);
    if (u == NAV_NONE) return;
    u32 to = a->to[row + u];
    a->read[v] = u, a->place[v] = nav_place(a, v, c), a->landed[v] = to == NAV_NONE ? u : to, a->tick[v] = tk;
}

static inline void nav_judge_lane(const NavJudge *j, u32 v) {
    u32 g = j->landed[v];
    if (g == NAV_NONE) return;
    j->landed[v] = NAV_NONE;
    u64 e = (u64)v * (j->k + 1) + j->read[v];
    if (!j->held[e]) j->held[e] = 1;                     /* read where the world judged it: a landing's depth is nought only
                                                          * where its hand never read that unit */
    u32 moved = nav_moved(v, j->nl), mine = v == *j->entry || j->read[v] == j->k || moved, tk = j->tick[v];   /* the navigator
                                         * that carried her count wears, a meeting's road every walk that comes to it, and the moved
                                         * hand's landings every walk of it */
    u32 on = j->to[e] == NAV_NONE || j->to[e] == j->read[v];   /* the landing lies on its unit */
    if (tk != NAV_NONE && !moved) {                      /* its own clock: the tick before a unit's first read */
        u64 p = (u64)v * j->k + tk;
        if (g == j->x && j->pdepth[p] == UINT32_MAX) { *j->refused = 1; return; }
        if (g == j->x) j->pdepth[p]++;
        else if (j->x == tk && j->pdepth[p] > 1) j->pdepth[p]--;
        else if (j->x == tk) j->pace[p] = 0, j->pdepth[p] = 1;
    }
    if (g == j->k) {                                     /* a meeting's read held no road: it founds one where the world came */
        j->to[e] = j->x, j->held[e] = 1;
        return;
    }
    if (g == j->x) {
        if (j->depth[v] == UINT32_MAX || j->hits[v] == UINT32_MAX || (mine && j->held[e] == UINT32_MAX)) { *j->refused = 1; return; }
        j->depth[v]++, j->hits[v]++;
        if (j->read[v] == j->k) j->closed[v] = 1;        /* its meeting's read was right: the walk closed */
        if (mine && !(moved && on)) j->held[e]++;        /* the moved hand's landing on its unit holds no depth */
        return;
    }
    if (j->depth[v]) j->depth[v]--;
    j->walk[v] = NAV_NONE;
    if (!mine) return;
    if (moved) {                                         /* the moved hand: worn to nought, a landing reaches where the world
                                                          * came, the unit itself included */
        if (!on && j->held[e] > 1) j->held[e]--;
        else j->to[e] = j->x == j->read[v] ? NAV_NONE : j->x, j->held[e] = 1;
        return;
    }
    if (on) {                                            /* on its unit: the navigator's own move, held by its own depth */
        if (!j->depth[v]) j->to[e] = j->x, j->held[e] = 1;
        return;
    }
    if (j->held[e] > 1) j->held[e]--;
    else j->to[e] = j->x, j->held[e] = 1;
}

static inline void nav_post_lane(const NavPost *p, u32 v) {
    if (v) return;
    for (u32 i = 0; i < p->n; i++) p->words[p->at[i]] = p->value[i];
}

/* The winner is the member whose walk closed right longest, the first among equals, if any closed right (a lane of s that closed
 * was set at s's last arrival: its member). A junction is a contact from one read to one navigator: deeper where the navigator it
 * reaches closed, shallower where not; founded, or worn to nought, it reaches the winner. Each lane finds the winner itself and
 * changes only its own read's junction. */
static inline u32 nav_winner(const NavResolve *r) {
    u32 w2 = 8 * r->nl, best = NAV_NONE;
    u64 base = (u64)r->s * w2;
    for (u32 u = 0; u < w2; u++) {           /* the unit hand before the moved one, then the longest, then the deeper road, then the
                                              * first */
        if (!r->closed[base + u]) continue;
        if (best == NAV_NONE) { best = u; continue; }
        u32 uu = u >> 2 < r->nl, bu = best >> 2 < r->nl, uh = r->hits[base + u], bh = r->hits[base + best];
        u32 ur = (u >> 2) % r->nl >= r->k, br = (best >> 2) % r->nl >= r->k;
        if (uu > bu || (uu == bu && (uh > bh || (uh == bh && ur > br)))) best = u;
    }
    return best;
}

static inline void nav_resolve_lane(const NavResolve *r, u32 w) {
    u32 w2 = 8 * r->nl;
    if (w >= w2) return;
    u64 base = (u64)r->s * w2, at = base + w;
    u32 f = r->feat[at], best = NAV_NONE;
    if (r->resolve && f != NAV_NONE) best = r->given ? r->best : nav_winner(r);
    if (best != NAV_NONE && r->hits[base + best]) {
        u32 winner = (u32)(base + best);
        u64 j = at * r->k + f;
        u32 right = r->jwalk[j] == winner || (r->jwalk[j] != NAV_NONE && r->closed[r->jwalk[j]]);   /* it reaches one that closed */
        if (right && r->jdepth[j] == UINT32_MAX) { *r->refused = 1; return; }
        if (r->jwalk[j] == NAV_NONE || (!right && r->jdepth[j] == 1)) r->jwalk[j] = winner, r->jdepth[j] = 1;
        else if (right) r->jdepth[j]++;
        else r->jdepth[j]--;
    }
    u32 from = r->stand[(w >> 2) % r->nl];     /* the new instance: her read beside its landmark's place, in its hand; an inner
                                               * or moved lane keeps none, its read is its outer unit twin's */
    r->feat[at] = from == NAV_NONE || w >> 1 & 1 || w >> 2 >= r->nl ? NAV_NONE : r->unit[nav_step(from, w & 1, r->d)];
}

/* The entered navigator keeps the entry while it lands, but not over a turn. With none entered, each read's confirmed junction
 * (depth two or more) deals its depth onto the navigator it reaches, if that one landed; the largest pile enters, the first among
 * equals. One lane. */
static inline void nav_enter_lane(const NavEnter *e, u32 v) {
    if (v) return;
    u32 w2 = 8 * e->nl, best = NAV_NONE, in = e->entry[0];
    u64 base = (u64)e->s * w2;
    if (!e->turn && in != NAV_NONE && e->landed[in] != NAV_NONE) { e->entry[1] = e->landed[in], e->entry[2] = e->place[in]; return; }
    for (u32 w = 0; w < w2; w++) e->pile[w] = 0;
    for (u32 w = 0; w < w2; w++) {
        u32 f = e->feat[base + w];
        if (f == NAV_NONE) continue;
        u64 j = (base + w) * e->k + f;
        if (e->jwalk[j] == NAV_NONE || e->jdepth[j] < 2 || e->landed[e->jwalk[j]] == NAV_NONE) continue;
        u64 *pile = &e->pile[e->jwalk[j] - base];
        *pile += e->jdepth[j];
    }
    for (u32 w = 0; w < w2; w++)
        if (e->pile[w] && (best == NAV_NONE || e->pile[w] > e->pile[best])) best = w;
    e->entry[0] = best == NAV_NONE ? NAV_NONE : (u32)(base + best);
    e->entry[1] = best == NAV_NONE ? NAV_NONE : e->landed[base + best];
    e->entry[2] = best == NAV_NONE ? NAV_NONE : e->place[base + best];
}

/* The adjoint is asked for where the entered lane is a moved hand that read a unit it never read where the world judged it, and
 * would land it on itself. */
static inline u32 nav_asks(const NavCarry *c) {
    u32 v = c->entry[0];
    if (v == NAV_NONE || !nav_moved(v, c->nl)) return 0;
    u32 u = c->read[v];
    u64 e = (u64)v * (c->k + 1) + u;
    return u < c->k && c->to[e] == NAV_NONE && !c->held[e];
}

/* q through w, the entered hand's move there, and back by w's deepest landing on what that gave (each leg held at two or more); a
 * loop is as strong as its shallowest leg. */
static inline u32 nav_loop(const NavCarry *c, u64 rv, u64 rw, u32 q, u32 *strength) {
    u32 k = c->k, y = c->to[rw + q], back = NAV_NONE, deepest = 1;
    if (y == NAV_NONE || y == q || y >= k || c->held[rw + q] < 2) return NAV_NONE;
    u32 z = c->to[rv + y];
    if (z == NAV_NONE || z == y || z >= k || c->held[rv + y] < 2) return NAV_NONE;
    for (u32 r = 0; r < c->nseen; r++)
        if (c->to[rw + r] == z && c->held[rw + r] > deepest) back = r, deepest = c->held[rw + r];
    if (back != NAV_NONE && strength) {
        u32 s = c->held[rw + q];
        s = c->held[rv + y] < s ? c->held[rv + y] : s;
        *strength = deepest < s ? deepest : s;
    }
    return back;
}

/* Lane w: what moved hand w carries the entered hand's read to, if it carries every unit of the entered walk's passage that hand
 * never read: its weakest loop over them, its loops over every symbol, and the landing. */
static inline void nav_carry_lane(const NavCarry *c, u32 w) {
    if (w >= c->lanes) return;
    u32 *out = &c->carry[3 * (u64)w], v = c->entry[0];
    out[0] = out[1] = 0, out[2] = NAV_NONE;
    if (!nav_asks(c) || !nav_moved(w, c->nl) || w == v) return;
    u64 rv = (u64)v * (c->k + 1), rw = (u64)w * (c->k + 1);
    u32 weakest = 0, got = nav_loop(c, rv, rw, c->read[v], &weakest), loops = 0;
    if (got == NAV_NONE) return;
    for (u32 n = 1; n <= c->span[v] && weakest; n++) {
        u32 r = n % c->d, place = v & 1 ? (c->at[v] + c->d - r) % c->d : (c->at[v] + r) % c->d, x = c->unit[place], s = 0;
        if (x == NAV_NONE || x >= c->k || c->held[rv + x]) continue;
        if (nav_loop(c, rv, rw, x, &s) == NAV_NONE) weakest = 0;
        else if (s < weakest) weakest = s;
    }
    if (!weakest) return;
    for (u32 q = 0, s; q < c->nseen; q++) loops += nav_loop(c, rv, rw, q, &s) != NAV_NONE;
    out[0] = weakest, out[1] = loops, out[2] = got;
}

/* One lane: the strongest weakest loop, then the most loops, then the first, carries the entry's landing. */
static inline void nav_pick_lane(const NavCarry *c, u32 w) {
    if (w || !nav_asks(c)) return;
    u32 weakest = 0, loops = 0, to = NAV_NONE;
    for (u32 u = 0; u < c->lanes; u++) {
        const u32 *o = &c->carry[3 * (u64)u];
        if (o[0] > weakest || (o[0] && o[0] == weakest && o[1] > loops)) weakest = o[0], loops = o[1], to = o[2];
    }
    if (to != NAV_NONE) c->entry[1] = to;
}

#ifndef __NVPTX__
#include "card/card.h"

typedef struct {
    u32 k, d, lanes, nseen, meet;      /* symbols it can hold, the ring's places, 8 k nl navigators, symbols met, meetings read */
    u32 nl, nroads, last, *road, *roads;   /* landmarks (k symbols, then room for roads), roads met, the symbol heard last; each
                                            * (symbol before, symbol)'s road or NAV_NONE; each road's two symbols */
    u32 index[NAV_TURN + 1];           /* each symbol's (and the turn's) place in the order met, NAV_NONE if not met */
    u32 *sym, *stand, *fresh, *first, *unit;   /* k: the symbols in that order, where each one's unit was read last, whether it
                                                * was heard since the world last let go, where it was first read since; d: what
                                                * each place holds */
    u32 *depth, *walk, *at, *span, *lo, *hi, *read, *place, *landed, *tick, *hits, *closed;   /* a lane each; hits, closed: since set */
    u32 *pace, *pdepth;                /* a lane and a symbol: whether its clock ticks after that symbol (ticks until worn), the depth */
    u32 *to, *held;                    /* a lane and k + 1 reads each: where its count lands (NAV_NONE: on the unit), its depth
                                        * (nought: never read where the world judged it) */
    u32 *carry;                        /* a lane: what it would carry the entry's landing to (the adjoint) */
    u32 *feat, *open;                  /* a lane each: her read beside its landmark's place at its trigger's last arrival; a trigger:
                                                    * arrived */
    u32 *jwalk, *jdepth;               /* a junction (trigger, read, unit): the navigator it reaches (NAV_NONE: none), its depth */
    u32 entry[3];                      /* the entered navigator, what it landed on, the place it read (NAV_NONE: none) */
    u64 *pile;                         /* a trigger's lanes: the depths its reads' junctions dealt onto each (nought: none dealt) */
    u32 *posted;                       /* the stands, units, fresh marks and first places as the card holds them */
    u32 *active, nactive, *listed;     /* here: the lanes walking or holding a landing, and whether each is listed */
    Card *card;                        /* where the lanes run; none: here */
    u64 ddepth, dwalk, dat, dspan, dlo, dhi, dread, dplace, dlanded, dtick, dhits, dclosed, dpace, dpdepth, dto, dheld, dwords,
        drefused, dfeat, djwalk, djdepth, dentry, dpile, dcarry;
} Navs;

extern const CardLane navigator_lanes[];

void nav_init(Navs *n, u32 k, u32 roads, u32 d, u32 meet, Card *card);   /* room for k symbols and that many roads: every
                                                    * navigator at depth one, none walking, landings on units, none read */
void nav_free(Navs *n);
u32 nav_symbol(Navs *n, u32 x);                    /* x's place in the order met (x a byte or NAV_TURN), taken when first met */
void nav_judge(Navs *n, u32 x);                    /* the world came to symbol x */
void nav_arrive(Navs *n, u32 x, u32 before, u32 heard);  /* x arrived (heard, written, or the turn) where the ring's brush
                                                    * stood on `before`, the ring's units in `unit` as they stand: x's last instance
                                                    * is resolved if heard, its navigators set, they walk, and one enters if none has */
u32 nav_entered(Navs *n);                          /* the symbol the entered navigator landed on (not an unmoved meeting), carried
                                                    * by the adjoint where asked; NAV_NONE; entry[2] then holds the place it read */
void nav_home(Navs *n);                            /* depths and landings read back from the card, to be read here */
#endif

#endif
