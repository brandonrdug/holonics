/* step.h: the one step of docs/THE_LAW.md, on the processor.
 *
 * Whole numbers only. No float, no random draw, no hash, and nothing signed in the state: a distance is counted forward round a
 * ring, a depth is a count, and every count lies on one place and no other. What waits on a place is kept at that place, by the road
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
    size_t len, brush, start, world, first, open, most, most_at, seg, last, heard;
    Count turns;
    Records place, wait, road;                   /* its places; the waits on them; the roads leaving them, each place's together
                                                  * in its contacts' order */
    size_t spare, left;                          /* the first wait free for reuse; the rooms among its roads that places left behind */
} Ring; /* len: its places, which grow as they are born (net_born); world: a boundary ring, whose brush the world sets; first: the
          * place her first moment to land since then made first (NONE: none); open: the moment landing while none is; most_at: the
          * place holding the most of hers (NONE: two hold as many); seg, last: under regions, the last segment that came to it and its
          * last pile there; heard: the last frame that set it;
          * turns: the ring's winding, its whole turns from start */
typedef struct {
    size_t lying, stray, out, since;             /* lying: met and staying on a rest; stray: landed on the boundary where the world
                                                  * did not come, its road lost; out: the plain road, for counts that came by none;
                                                  * since: on the boundary, her counts landed here since the world last set it */
    size_t wait, road, roads;                    /* wait: first of its waits, by the contact they came by in its order, NONE if none;
                                                  * road, roads: where its roads lie among its ring's and how many, in the order of
                                                  * the contact they came in by: one for each road that comes in and has gone on from
                                                  * here, in a pool's room for `roads` (room_past) */
} Place;
enum { CONTACT_RING, CONTACT_TURN, CONTACT_MARK, CONTACT_FIELDS, CONTACT_NONE = 1 << CONTACT_RING }; /* a contact as the rings know
 * it, wiring apart: the ring of the place it leaves (NONE: none); under regions, the last segment it dealt in and its pile's turn
 * there. Kept in records; the work in flight (the queue, the pending, a core's lists) in the processor's register */
typedef struct { size_t contact, count, moment; } Pile; /* moment: when it left; a meet's roads of one depth leave at one */
typedef struct { size_t ring, at; } Where;          /* a place of a ring */
typedef struct { size_t contact, count, deepest; } Going; /* a pile leaving a place, with its road's deepest depth as the meet read it */
typedef struct { size_t contact, from, n; } Pending; /* a pile's landings on the boundary, kept in the pool from `from` */
typedef struct { size_t ring, at; View after; size_t turn, next; } Came; /* next: the ring's next pile this segment */ /* under regions: where a pile's ring's brush came, and its contact once judged there */
typedef struct { Pile pile; size_t lfrom, ln, world, cfrom, cn; View before, judged; } Turn; /* a segment's pile: its landings in `lpool`,
                                                  * the rings it came to in `came`, its contact before the segment's judging and after;
                                                  * world: its landings on the boundary */
typedef struct { size_t contact; Landing l; size_t moment; } Bound; /* a landing on the boundary, the contact it came by, when it left */
typedef struct { Bound *bound; size_t n, cap; } Box; /* the boundary landings one core sends another, in the order the piles left */
typedef struct { size_t contact, count, turn, ring, order; bool with; } Leaving; /* a pile a segment's meet sent on, where it goes in
                                                  * the queue, and whether it leaves with the pile before it */
typedef struct { size_t key, ring, at, contact; } Born; /* a split meet's road at (ring, at) for what came by contact (NONE: plain); at NONE: it reaches the world's next */
typedef struct { size_t contact, m, from; } Take;    /* m places taken at one moment, from `from` on; none: judged once more */
typedef struct { size_t contact, room; } Move;       /* a contact whose reaches outgrow their room, and the room they move to */
enum { ROOM_PILES, ROOM_LANDED, ROOM_FROM, ROOM_LN, ROOM_JUDGING, ROOM_CAME, ROOM_AFTER, ROOM_ORDER, ROOM_OGROUP, ROOM_GROUP,
       ROOM_SEEN, ROOM_VIEW, ROOM_WIRING, ROOM_BRUSH, ROOMS }; /* a phase's operands for the card: a room each */
typedef struct {                                  /* what one core holds while it works its part of a phase */
    Landing *landed;  word *from; size_t nlanded, landedcap, fromcap; /* where the pile it deals landed, and by which reach */
    Going *go;        size_t gocap;                  /* the piles leaving the place it meets, before they are ordered */
    Going *spare;     size_t sparecap;               /* room to order them in */
    size_t turn, now;                                /* the segment's pile whose meet it runs (NONE if none), and that ring's entry */
    size_t keep, key;                                /* keep: its meets' piles wait in `out` under `key`, and births in `born` */
    Leaving *out;     size_t nout, outcap;           /* the piles its meets sent on, for the queue in the order they would leave */
    Born *born;       size_t nborn, borncap;         /* the roads its split meets made, and the contacts that reach: in order */
    Road *made;       size_t nmade, madecap;         /* the roads a meet makes, in their contacts' order */
    size_t *bare;        size_t nbare, barecap;         /* the contacts it judged that were left holding no place, in order */
    size_t starts;                                   /* its run of a frame's grouped pending: the contacts it starts, then their first */
    size_t *digits;      size_t digitcap;               /* in its run of keys, each digit's count, then where its first goes */
    size_t nl;                                       /* a segment's run of piles: their room for landings, then where it starts */
    size_t nworld, npends, pool, pends;              /* its run of a segment's piles: their landings on the boundary and the piles
                                                  * that have any, then where in the pool and the pending they go */
    size_t *inner;       size_t ninner, innercap;       /* the piles of its run that landed on an inner ring */
    Box *box;                                     /* the boundary landings of its run, for each core that takes their rings */
    Where *seen;      size_t nseen, seencap;         /* the boundary places on its rings that her counts landed on first now */
    Move *moves;      size_t nmoves, movescap, moved, move_at; /* its contacts that outgrow their room, the room they take
                                                  * together, and where in the reach pool it starts */
    size_t makes, made_at, reach_at, queue_at, moment_at; /* a frame's run of rings: the contacts it makes, where they, its piles and
                                                     * their moments go */
    size_t seens;                                    /* a frame's run of contacts whose wear is the card's: its landings judged, then
                                                  * where they start */
    Order *orders;    size_t norders, orderscap;     /* the orders its contacts' takes made for the card, in order */
    size_t ogroups, oat, gat;                        /* the contacts they are for, and where its orders and contacts go among all */
    Take *takes;      size_t ntakes, takescap;       /* places a contact takes while the cores judge a frame, made in order after */
    size_t *tring, *tat; size_t ntaken, tringcap, tatcap; /* the rings and the places they take */
} Core;

enum {                                           /* the phases of a segment and of a frame, for reading where the time goes */
    NET_QUEUE, NET_DEAL, NET_BOUNDARY, NET_PEND, NET_JUDGE, NET_MEET, NET_LEAVE,
    NET_LOSE, NET_GROUP, NET_WEAR, NET_REACH, NET_FRAME_MEET, NET_COMMIT, NET_PHASES
};
extern const char *const net_phase[NET_PHASES];   /* their names */

typedef struct {
    Ring *ring;       size_t nrings, ringcap;
    Records contact;  size_t ncontacts;
    word *wiring;     size_t wiringcap;                /* each contact's wiring in the words of `wired` (wiring.h); wiringcap in words */
    word *reach;      size_t nreach, reachcap;         /* the reach pool, each reach in the words of `shape` (wiring.h); reachcap in words */
    Shape shape, wired; _Atomic size_t deep, wide;     /* deep, wide: no depth is deeper, no contact holds more places */
    size_t counting;                                   /* the experimenter's counts are kept: how often each contact was judged (its
                                                     * wiring) and how many counts it carried on (passed) */
    size_t *passed;      size_t passedcap;
    size_t longest;      size_t framed;                   /* the longest ring; the segments (piles, one at a time) dealt before the last
                                                     * frame's wear */
    Pile *queue;      size_t head, inflight, queuecap; /* piles in flight, taken in the order they left */
    Core *core;       size_t ncores;                   /* core 0 runs whatever is not split; net_deal leaves its landings in core[0] */
    Crew *crew;       size_t *order, ordercap;         /* the cores a phase is split over; the parts, in the order they are taken */
    size_t *key, *byte;  size_t keycap, bytecap, low;     /* sort keys, room to sort them, and the places a key gives a part's place */
    size_t *first;       size_t firstcap;                 /* a frame's pending by contact: where each contact's run starts in `order` */
    size_t *bare;        size_t barecap;                  /* a frame's contacts left holding no place, in their order */
    Pending *pend;    size_t npend, pendcap;           /* landings on the boundary, judged when the world next sets its brush */
    Landing *pool;    size_t npool, poolcap;
    Where *seen;      size_t nseen, seencap;           /* the boundary places her counts landed on since the world last set it, in order */
    size_t learn;        /* lines 5 and 6 run; an experiment may turn them off */
    size_t piles, moments; /* piles dealt, and the moments they left at */
    size_t frames;       /* frames the world has set on a wide boundary */
    size_t regions;      /* the schedule: piles a segment at a time (reference/derive.py regions), or one at a time */
    size_t defer;        /* while a segment deals, counts landing on an inner ring wait for their pile's turn there */
    size_t segno;        /* the segment being taken */
    size_t segments, widest, rings;                    /* under regions: segments taken, the widest, and the rings they came to */
    Turn *seg;        size_t nseg, segcap;             /* the segment's piles */
    Landing *lpool;   size_t nl, lpoolcap;
    Came *came;       size_t nc, camecap;
    size_t spent[NET_PHASES];                          /* the processor's cycles each phase took, the experimenter's (net_phase) */
    Card *card;       size_t away, sent;               /* the card the wiring goes to (none: it stays on the processor), whether it is
                                                     * there, and how many contacts' wiring it holds. While it is there the processor
                                                     * keeps of each contact only its room (first, cap), its places and its deepest */
    size_t dwiring, dreach;                            /* the wiring and the reach pool on the card, each a span grown in place */
    size_t droom[ROOMS]; size_t droomcap[ROOMS];       /* a phase's operands on the card */
    void *hroom[ROOMS]; size_t hroomcap[ROOMS];     /* and on the processor, in memory the card copies from and into directly */
    size_t ngroups;                                    /* a frame's contacts with landings pending, while the card wears them */
    size_t *runmark;     size_t runmarkcap;               /* a segment's runs dealt on the card: the mark after each */
    Order *orders;    size_t norders, orderscap;       /* what the rings asked of the wiring there, in order, not yet sent */
} Net;

static inline size_t in_flight(const Net *n, size_t j) { size_t at = n->head + j; return at < n->queuecap ? at : at - n->queuecap; } /* where
                                                  * the j-th pile in flight lies in the queue, j within its room */

extern size_t net_regions;                             /* the schedule a network takes when it is made: the experimenter's */
extern Crew *net_crew;                              /* and the cores it splits its phases over (none: the caller's alone) */
extern Card *net_card;                              /* and the card its wiring lives on (none: the processor) */
extern const CardLane step_lanes[];                 /* step.card.c's kernels, for a stand-in */

typedef void Spread(Net *n, size_t c, const size_t *r, const size_t *at, size_t w); /* where a contact holding no place reaches on a wide
                                                  * boundary: the experimenter's, by net_take */

void net_init(Net *n, size_t learn);
void net_free(Net *n);
size_t net_ring(Net *n, size_t len, size_t brush, size_t world);
size_t net_born(Net *n, size_t r);                             /* a place born at the end of ring r; returns where it is */
void net_arrivals(Count *a, const Net *n, size_t r);         /* a ring's arrivals, its time: its turns round, less its start */
size_t net_contact(Net *n, size_t ring, size_t at);               /* the plain road of (ring, at); NONE for a contact that leaves no place */
void net_reach(Net *n, size_t c, size_t ring, size_t at, size_t depth);  /* one place more, taken after those it holds */
Reach net_reached(Net *n, size_t c, size_t j);                 /* contact c's reach j, read whole, brought home if it was on the card */
void net_unpacked(Net *n, Reach *whole);                 /* the reach pool read whole for a store, and back */
void net_packed(Net *n, Reach *whole, size_t m);
Wiring net_wiring(Net *n, size_t c);                        /* contact c's wiring, read whole, brought home if it was on the card */
void net_unwired(Net *n, Wiring *whole);                 /* every contact's wiring read whole for a store, and back */
void net_wired(Net *n, const Wiring *whole);
void net_home(Net *n);                                   /* the wiring brought home from the card, to be read here */
void net_take(Net *n, size_t c, const size_t *ring, const size_t *at, size_t m); /* m places at depth one, taken at one moment */

size_t net_next(Net *n, size_t c);                             /* the reach its next count lands on; a new round if every place is full */
size_t net_deal(Net *n, size_t c, size_t k);                      /* line 1; returns the places landed on, which n->core[0].landed holds */
size_t net_come(Net *n, size_t r);                             /* line 2; returns the place the brush came to */
void net_meet(Net *n, size_t r, size_t at);                    /* lines 3 and 4 */
size_t net_waiting(const Net *n, size_t r, size_t at);         /* the counts that landed on (r, at) and wait, strays with them */
Place net_place(const Net *n, size_t r, size_t at);            /* place (r, at) read whole */
Wait net_wait(const Net *n, size_t r, size_t w);            /* wait w of ring r read whole */
void net_lay(Net *n, size_t r, size_t at, size_t lying);       /* an experimenter's device: what lies on (r, at) */
void net_settle(Net *n, size_t r, size_t at);                  /* what waits on (r, at), in its contacts' order, one wait a contact */
void net_clear(Net *n, size_t r, size_t at);                   /* an experimenter's device: what waits on (r, at) is cleared */
void net_judge(Net *n, size_t c, const Landing *l, size_t nl, size_t r, size_t at); /* lines 5 and 6 */
void net_run(Net *n);                                    /* the step, for every pile in flight */
void net_send(Net *n, size_t c, size_t k);                     /* a pile of k counts leaves by contact c, and the step runs */
void net_pend(Net *n, size_t c);                            /* the pile's landings on the boundary wait for the world */
void net_world_sets(Net *n, size_t r, size_t at);              /* the world sets the boundary's brush; what waited is judged */
void net_hear(Net *n, size_t r, size_t at);                    /* listening: the world sets the brush and one count enters there */
size_t net_write(Net *n, size_t r, size_t *out, size_t most);        /* writing: her counts set the brush; returns how many */

/* A wide boundary (experiment 10, proposed): the w boundary rings r are set at once. Writing picks on each ring the place her first
 * count landed on, or (`most`) the one most of hers landed on, or picks nothing: then every place she landed on meets, and a frame is
 * the landings, ring by ring (`frame` holds them, `size` how many each frame has). Each returns the frames written. */
void net_frame(Net *n, const size_t *r, const size_t *at, size_t w, Spread *spread);
size_t net_write_frames(Net *n, const size_t *r, size_t w, size_t most, size_t by_most, size_t *out);
size_t net_write_superposed(Net *n, size_t most, Landing *frame, size_t *size);

/* The network to a store on a drive and back (stored.c, src/store): every pool as it lies, each field a tensor packed at the width
 * its values need, so the run goes on as if it had not stopped. Each returns the store's octets. A store is written new, never
 * over. Under net_trip, the experimenter's, the network goes to a store in that directory and comes back after every pile sent,
 * symbol heard or written and frame, which must change no line an experiment prints. */
size_t net_store(Net *n, const char *path);
size_t net_load(Net *n, const char *path);        /* into a network not made, or freed */
void net_round_trip(Net *n);
extern const char *net_trip;

#endif
