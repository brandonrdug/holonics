/* step.h: the one step of docs/THE_LAW.md, on the processor.
 *
 * Whole numbers only. No float, no random draw, no hash, and nothing signed in the state: a distance is counted forward round a
 * ring, a depth is a count, and every count lies on exactly one place. What waits on a place is kept at that place, by the road
 * it came by, so a step touches the places its pile lands on, the place each brush comes to, and the roads that carry the piles.
 * The reference (reference/derive.py) scans every contact at each meeting instead; it is the arithmetic this is held to, not the machine.
 * A place's lists are linked through two pools and searched in order, never hashed.
 */
#ifndef STEP_H
#define STEP_H

#include "number/number.h"

#define NONE UINT32_MAX /* no ring, no place, no contact */

typedef struct { u32 base, len, brush, start, world; Count turns; } Ring; /* world: the boundary, whose brush the world sets;
                                                                          * turns: the ring's winding, its whole turns from start */
typedef struct { u32 from, count, next; } Wait;  /* counts that came by contact `from`, landed and not yet met */
typedef struct { u32 into, out, next; } Road;    /* counts that came by contact `into` go on by contact `out` */
typedef struct {
    u32 lying, stray, out;                       /* lying: met and staying on a rest; stray: landed on the boundary where the world
                                                  * did not come, its road lost; out: the plain road, for counts that came by none */
    u32 wait, road;                              /* first of its waits, by the contact they came by in its order, and of its roads:
                                                  * one for each road that comes in and has gone on from here; NONE if none */
} Place;
typedef struct { u32 ring, at, depth, gap, noted, taken, slot; } Reach; /* gap: how far ahead of the brush its counts last landed;
                                                                         * taken: its counts this round; slot: used while dealing */
typedef struct { Reach *reach; u32 n, cap, i; u64 changed, passed; } Contact; /* i: its position in the round, the place it tries next */
typedef struct { u32 ring, at, count; } Landing;
typedef struct { u32 contact, count; } Pile;
typedef struct { u32 contact, from, n; } Pending; /* landings on the boundary, kept in the pool from `from` */

typedef struct {
    Ring *ring;       u32 nrings, ringcap;
    Place *place;     u32 nplaces, placecap;
    Contact *contact; u32 ncontacts, contactcap;
    Pile *queue;      u32 head, inflight, queuecap; /* piles in flight, taken in the order they left */
    Pile *go;         u32 gocap;                    /* the piles leaving the place being met, before they are ordered */
    Wait *wait;       u32 nwait, waitcap, spare;    /* the pool of waits; spare: the first wait free for reuse */
    Road *road;       u32 nroad, roadcap;           /* the pool of roads */
    Landing *landed;  u32 nlanded, landedcap;       /* where the pile being dealt landed, in the order it first reached each place */
    u32 *from;        u32 fromcap;                  /* the reach each of those landings is */
    Pending *pend;    u32 npend, pendcap;           /* landings on the boundary, judged when the world next sets its brush */
    Landing *pool;    u32 npool, poolcap;
    u32 learn;        /* lines 5 and 6 run; an experiment may turn them off */
    u32 first;        /* where the first of her counts to land on the boundary since the world last set it landed; NONE if none */
} Net;

void net_init(Net *n, u32 learn);
void net_free(Net *n);
u32 net_ring(Net *n, u32 len, u32 brush, u32 world);
void net_arrivals(Count *a, const Net *n, u32 r);         /* a ring's arrivals, its time: its turns round, less its start */
u32 net_contact(Net *n, u32 ring, u32 at);               /* the plain road of (ring, at); NONE for a contact that leaves no place */
void net_reach(Net *n, u32 c, u32 ring, u32 at, u32 depth);

u32 net_next(Net *n, u32 c);                             /* the reach its next count lands on; a new round if every place is full */
u32 net_deal(Net *n, u32 c, u32 k);                      /* line 1; returns the places landed on, which n->landed holds */
u32 net_come(Net *n, u32 r);                             /* line 2; returns the place the brush came to */
void net_meet(Net *n, u32 r, u32 at);                    /* lines 3 and 4 */
u32 net_waiting(const Net *n, u32 r, u32 at);            /* the counts that landed on (r, at) and wait, strays with them */
void net_clear(Net *n, u32 r, u32 at);                   /* an experimenter's device: what waits on (r, at) is cleared */
void net_judge(Net *n, u32 c, const Landing *l, u32 nl, u32 r, u32 at); /* lines 5 and 6 */
void net_run(Net *n);                                    /* the step, for every pile in flight */
void net_send(Net *n, u32 c, u32 k);                     /* a pile of k counts leaves by contact c, and the step runs */
void net_pend(Net *n, u32 c, u32 r);                     /* the landings on boundary ring r wait for the world's brush */
void net_world_sets(Net *n, u32 r, u32 at);              /* the world sets the boundary's brush; what waited is judged */
void net_hear(Net *n, u32 r, u32 at);                    /* listening: the world sets the brush and one count enters there */
u32 net_write(Net *n, u32 r, u32 *out, u32 most);        /* writing: her first count to land sets the brush; returns how many */

#endif
