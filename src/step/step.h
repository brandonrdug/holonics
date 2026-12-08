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

#include "card/card.h"
#include "cores/cores.h"
#include "number/number.h"
#include "step/wiring.h"

#include <stdatomic.h>



/* A ring keeps its own places, the waits on them and the roads leaving them, each a pool of records (number.h) that only the core
 * holding the ring touches. Each is read here whole, a field a register. */
enum { WAIT_FROM, WAIT_COUNT, WAIT_NEXT, WAIT_FIELDS, WAIT_NONE = 1 << WAIT_NEXT };
enum { ROAD_INTO, ROAD_OUT, ROAD_FIELDS, ROAD_NONE = 1 << ROAD_OUT };
enum { PLACE_LYING, PLACE_STRAY, PLACE_OUT, PLACE_SINCE, PLACE_WAIT, PLACE_ROAD, PLACE_ROADS, PLACE_FIELDS,
       PLACE_NONE = 1 << PLACE_OUT | 1 << PLACE_WAIT };
typedef struct { size_t from, count, next; } Wait; /* counts that came by contact `from`, landed and not yet met */
typedef struct { size_t into, out; } Road;       /* counts that came by contact `into` go on by contact `out` */
typedef struct {
    u32 base, len, brush, start, world, first, seg, last, heard;
    Count turns;
    Records place, wait, road;                   /* its places; the waits on them; the roads leaving them, each place's together
                                                  * in its contacts' order */
    size_t spare;                                /* the first wait free for reuse */
} Ring; /* world: a boundary ring, whose brush the world sets; first: where her first count to land on it since then landed, NONE if
          * none; seg, last: under regions, the last segment that came to it and its last pile there; heard: the last frame that set it;
          * turns: the ring's winding, its whole turns from start */
typedef struct {
    size_t lying, stray, out, since;             /* lying: met and staying on a rest; stray: landed on the boundary where the world
                                                  * did not come, its road lost; out: the plain road, for counts that came by none;
                                                  * since: on the boundary, her counts landed here since the world last set it */
    size_t wait, road, roads;                    /* wait: first of its waits, by the contact they came by in its order, NONE if none;
                                                  * road, roads: where its roads lie among its ring's and how many, in the order of
                                                  * the contact they came in by: one for each road that comes in and has gone on from
                                                  * here, room for as many as the power of two at or above `roads` */
} Place;
typedef struct { u32 ring, turn; } Contact;      /* a contact as the rings know it, its wiring (wiring.h) apart: ring: the ring
                                                  * of the place it leaves, NONE if none; turn: under the regions schedule, its pile's
                                                  * turn in the segment it last dealt in (mark) */
typedef struct { u32 contact, count; } Pile;
typedef struct { size_t contact, count, deepest; } Going; /* a pile leaving a place, with its road's deepest depth as the meet read it */
typedef struct { u32 contact, from, n; } Pending; /* a pile's landings on the boundary, kept in the pool from `from` */
typedef struct { u32 ring, at; View after; u32 turn, next; } Came; /* next: the ring's next pile this segment */ /* under regions: where a pile's ring's brush came, and its contact once judged there */
typedef struct { Pile pile; u32 lfrom, ln, world, cfrom, cn; View before, judged; } Turn; /* a segment's pile: its landings in `lpool`,
                                                  * the rings it came to in `came`, its contact before the segment's judging and after;
                                                  * world: its landings on the boundary */
typedef struct { u32 contact; Landing l; } Bound;  /* a landing on the boundary, and the contact it came by */
typedef struct { Bound *bound; u32 n, cap; } Box; /* the boundary landings one core sends another, in the order the piles left */
typedef struct { u32 contact, count, turn, ring, order; } Leaving; /* a pile a segment's meet sent on, and where it goes in the queue */
typedef struct { u32 key, ring, at, contact; } Born; /* a split meet's road at (ring, at) for what came by contact (NONE: plain); at NONE: it reaches the world's next */
typedef struct { u32 contact, m, from; } Take;    /* m places taken at one moment, from `from` on; none: judged once more */
typedef struct { u32 contact, room; } Move;       /* a contact whose reaches outgrow their room, and the room they move to */
enum { ROOM_PILES, ROOM_LANDED, ROOM_FROM, ROOM_LN, ROOM_JUDGING, ROOM_CAME, ROOM_AFTER, ROOM_ORDER, ROOM_OGROUP, ROOM_GROUP,
       ROOM_SEEN, ROOM_VIEW, ROOM_WIRING, ROOM_BRUSH, ROOMS }; /* a phase's operands for the card: a room each */
typedef struct {                                  /* what one core holds while it works its part of a phase */
    Landing *landed;  u32 *from; u32 nlanded, landedcap, fromcap; /* where the pile it deals landed, and by which reach */
    Going *go;        u32 gocap;                  /* the piles leaving the place it meets, before they are ordered */
    Going *spare;     u32 sparecap;               /* room to order them in */
    u32 turn, now;                                /* the segment's pile whose meet it runs (NONE if none), and that ring's entry */
    u32 keep, key;                                /* keep: its meets' piles wait in `out` under `key`, and births in `born` */
    Leaving *out;     u32 nout, outcap;           /* the piles its meets sent on, for the queue in the order they would leave */
    Born *born;       u32 nborn, borncap;         /* the roads its split meets made, and the contacts that reach: in order */
    Road *made;       u32 nmade, madecap;         /* the roads a meet makes, in their contacts' order */
    u32 *bare;        u32 nbare, barecap;         /* the contacts it judged that were left holding no place, in order */
    u32 starts;                                   /* its run of a frame's grouped pending: the contacts it starts, then their first */
    u32 *digits;      u32 digitcap;               /* in its run of keys, each digit's count, then where its first goes */
    u32 nl;                                       /* a segment's run of piles: their room for landings, then where it starts */
    u32 nworld, npends, pool, pends;              /* its run of a segment's piles: their landings on the boundary and the piles
                                                  * that have any, then where in the pool and the pending they go */
    u32 *inner;       u32 ninner, innercap;       /* the piles of its run that landed on an inner ring */
    Box *box;                                     /* the boundary landings of its run, for each core that takes their rings */
    u32 *seen;        u32 nseen, seencap;         /* the boundary places on its rings that her counts landed on first now */
    Move *moves;      u32 nmoves, movescap, moved, move_at; /* its contacts that outgrow their room, the room they take
                                                  * together, and where in the reach pool it starts */
    u32 makes, made_at, reach_at, queue_at;       /* a frame's run of rings: the contacts it makes, and where they and its piles go */
    u32 seens;                                    /* a frame's run of contacts whose wear is the card's: its landings judged, then
                                                  * where they start */
    Order *orders;    u32 norders, orderscap;     /* the orders its contacts' takes made for the card, in order */
    u32 ogroups, oat, gat;                        /* the contacts they are for, and where its orders and contacts go among all */
    Take *takes;      u32 ntakes, takescap;       /* places a contact takes while the cores judge a frame, made in order after */
    u32 *tring, *tat; u32 ntaken, tringcap, tatcap; /* the rings and the places they take */
} Core;

enum {                                           /* the phases of a segment and of a frame, for reading where the time goes */
    NET_QUEUE, NET_DEAL, NET_BOUNDARY, NET_PEND, NET_JUDGE, NET_MEET, NET_LEAVE,
    NET_LOSE, NET_GROUP, NET_WEAR, NET_REACH, NET_FRAME_MEET, NET_COMMIT, NET_PHASES
};
extern const char *const net_phase[NET_PHASES];   /* their names */

typedef struct {
    Ring *ring;       u32 nrings, ringcap;
    u32 nplaces;                                    /* the places of every ring, numbered ring by ring */
    Contact *contact; u32 ncontacts, contactcap;
    u32 *mark;        u32 markcap;                  /* under regions, the last segment each contact dealt in */
    u32 *wiring;      u32 wiringcap;                /* each contact's wiring in the words of `wired` (wiring.h); wiringcap in words */
    u32 *reach;       u32 nreach, reachcap;         /* the reach pool, each reach in the words of `shape` (wiring.h); reachcap in words */
    Shape shape, wired; _Atomic u32 deep, wide;     /* deep, wide: no depth is deeper, no contact holds more places */
    u32 counting;                                   /* the experimenter's counts are kept: how often each contact was judged (its
                                                     * wiring) and how many counts it carried on (passed) */
    u64 *passed;      u32 passedcap;
    u32 longest;      u64 framed;                   /* the longest ring; the segments (piles, one at a time) dealt before the last
                                                     * frame's wear */
    Pile *queue;      u32 head, inflight, queuecap; /* piles in flight, taken in the order they left */
    Core *core;       u32 ncores;                   /* core 0 runs whatever is not split; net_deal leaves its landings in core[0] */
    Crew *crew;       u32 *order, ordercap;         /* the cores a phase is split over; the parts, in the order they are taken */
    u64 *key, *byte;  u32 keycap, bytecap, low;     /* sort keys, room to sort them, and the places a key gives a part's place */
    u32 *first;       u32 firstcap;                 /* a frame's pending by contact: where each contact's run starts in `order` */
    u32 *bare;        u32 barecap;                  /* a frame's contacts left holding no place, in their order */
    Pending *pend;    u32 npend, pendcap;           /* landings on the boundary, judged when the world next sets its brush */
    Landing *pool;    u32 npool, poolcap;
    u32 *seen;        u32 nseen, seencap;           /* the boundary places her counts landed on since the world last set it, in order */
    u32 learn;        /* lines 5 and 6 run; an experiment may turn them off */
    u64 piles;        /* piles dealt */
    u32 frames;       /* frames the world has set on a wide boundary */
    u32 regions;      /* the schedule: piles a segment at a time (reference/derive.py regions), or one at a time */
    u32 defer;        /* while a segment deals, counts landing on an inner ring wait for their pile's turn there */
    u32 segno;        /* the segment being taken */
    u64 segments, widest, rings;                    /* under regions: segments taken, the widest, and the rings they came to */
    Turn *seg;        u32 nseg, segcap;             /* the segment's piles */
    Landing *lpool;   u32 nl, lpoolcap;
    Came *came;       u32 nc, camecap;
    u64 spent[NET_PHASES];                          /* the processor's cycles each phase took, the experimenter's (net_phase) */
    Card *card;       u32 away, sent;               /* the card the wiring goes to (none: it stays on the processor), whether it is
                                                     * there, and how many contacts' wiring it holds. While it is there the processor
                                                     * keeps of each contact only its room (first, cap), its places and its deepest */
    u64 dwiring, dreach;                            /* the wiring and the reach pool on the card, each a span grown in place */
    u64 droom[ROOMS]; size_t droomcap[ROOMS];       /* a phase's operands on the card */
    void *hroom[ROOMS]; size_t hroomcap[ROOMS];     /* and on the processor, in memory the card copies from and into directly */
    u32 ngroups;                                    /* a frame's contacts with landings pending, while the card wears them */
    u32 *runmark;     u32 runmarkcap;               /* a segment's runs dealt on the card: the mark after each */
    Order *orders;    u32 norders, orderscap;       /* what the rings asked of the wiring there, in order, not yet sent */
} Net;

extern u32 net_regions;                             /* the schedule a network takes when it is made: the experimenter's */
extern Crew *net_crew;                              /* and the cores it splits its phases over (none: the caller's alone) */
extern Card *net_card;                              /* and the card its wiring lives on (none: the processor) */
extern const CardLane step_lanes[];                 /* step.card.c's kernels, for a stand-in */

typedef void Spread(Net *n, u32 c, const u32 *r, const u32 *at, u32 w); /* where a contact holding no place reaches on a wide
                                                  * boundary: the experimenter's, by net_take */

void net_init(Net *n, u32 learn);
void net_free(Net *n);
u32 net_ring(Net *n, u32 len, u32 brush, u32 world);
void net_arrivals(Count *a, const Net *n, u32 r);         /* a ring's arrivals, its time: its turns round, less its start */
u32 net_contact(Net *n, u32 ring, u32 at);               /* the plain road of (ring, at); NONE for a contact that leaves no place */
void net_reach(Net *n, u32 c, u32 ring, u32 at, u32 depth);  /* one place more, taken after those it holds */
Reach net_reached(Net *n, u32 c, u32 j);                 /* contact c's reach j, read whole, brought home if it was on the card */
void net_unpacked(Net *n, Reach *whole);                 /* the reach pool read whole for a store, and back */
void net_packed(Net *n, Reach *whole, u32 m);
Wiring net_wiring(Net *n, u32 c);                        /* contact c's wiring, read whole, brought home if it was on the card */
void net_unwired(Net *n, Wiring *whole);                 /* every contact's wiring read whole for a store, and back */
void net_wired(Net *n, const Wiring *whole);
void net_home(Net *n);                                   /* the wiring brought home from the card, to be read here */
void net_take(Net *n, u32 c, const u32 *ring, const u32 *at, u32 m); /* m places at depth one, taken at one moment */

u32 net_next(Net *n, u32 c);                             /* the reach its next count lands on; a new round if every place is full */
u32 net_deal(Net *n, u32 c, u32 k);                      /* line 1; returns the places landed on, which n->core[0].landed holds */
void net_wear(Net *n, u32 c, const Landing *l, u32 nl, u32 r, u32 at); /* line 5 */
u32 net_come(Net *n, u32 r);                             /* line 2; returns the place the brush came to */
void net_meet(Net *n, u32 r, u32 at);                    /* lines 3 and 4 */
size_t net_waiting(const Net *n, u32 r, u32 at);         /* the counts that landed on (r, at) and wait, strays with them */
Place net_place(const Net *n, size_t r, size_t at);            /* place (r, at) read whole */
Wait net_wait(const Net *n, size_t r, size_t w);            /* wait w of ring r read whole */
void net_lay(Net *n, size_t r, size_t at, size_t lying);       /* an experimenter's device: what lies on (r, at) */
void net_settle(Net *n, u32 r, u32 at);                  /* what waits on (r, at), in its contacts' order, one wait a contact */
void net_clear(Net *n, u32 r, u32 at);                   /* an experimenter's device: what waits on (r, at) is cleared */
void net_judge(Net *n, u32 c, const Landing *l, u32 nl, u32 r, u32 at); /* lines 5 and 6 */
void net_run(Net *n);                                    /* the step, for every pile in flight */
void net_send(Net *n, u32 c, u32 k);                     /* a pile of k counts leaves by contact c, and the step runs */
void net_pend(Net *n, u32 c);                            /* the pile's landings on the boundary wait for the world */
void net_world_sets(Net *n, u32 r, u32 at);              /* the world sets the boundary's brush; what waited is judged */
void net_hear(Net *n, u32 r, u32 at);                    /* listening: the world sets the brush and one count enters there */
u32 net_write(Net *n, u32 r, u32 *out, u32 most);        /* writing: her first count to land sets the brush; returns how many */

/* A wide boundary (experiment 10, proposed): the w boundary rings r are set at once. Writing picks on each ring the place her first
 * count landed on, or (`most`) the one most of hers landed on, or picks nothing: then every place she landed on meets, and a frame is
 * the landings, ring by ring (`frame` holds them, `size` how many each frame has). Each returns the frames written. */
void net_frame(Net *n, const u32 *r, const u32 *at, u32 w, Spread *spread);
u32 net_write_frames(Net *n, const u32 *r, u32 w, u32 most, u32 by_most, u32 *out);
u32 net_write_superposed(Net *n, u32 most, Landing *frame, u32 *size);

/* The network to a store on a drive and back (stored.c, src/store): every pool as it lies, each field a tensor packed at the width
 * its values need, so the run goes on as if it had not stopped. Each returns the store's octets. A store is written new, never
 * over. Under net_trip, the experimenter's, the network goes to a store in that directory and comes back after every pile sent,
 * symbol heard or written and frame, which must change no line an experiment prints. */
u64 net_store(Net *n, const char *path);
u64 net_load(Net *n, const char *path);        /* into a network not made, or freed */
void net_round_trip(Net *n);
extern const char *net_trip;

#endif
