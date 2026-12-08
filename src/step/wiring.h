/* wiring.h: a contact's wiring, lines 1, 5 and 6 of docs/THE_LAW.md: the places it reaches, how deep, and where it is in its round.
 *
 * The steps here are plain C over a contact's own words and its reaches, which lie together in one pool. None grows a pool, prints
 * or stops, so the processor and the card run the same steps: the processor for each contact of a phase on its cores, the card for
 * each on a lane. Room is made by the network before a step needs it (step.c); a contact made with no reach has room for one, which
 * is all line 6 takes. A sum that would not fit is refused by WIRE_REFUSE, which the medium names. */
#ifndef WIRING_H
#define WIRING_H

#include "number/number.h"

#ifndef WIRE_REFUSE
#define WIRE_REFUSE(what) refuse(what)
#endif
#define WIRE_ADD(z, a, b, what) (ckd_add((z), (a), (b)) ? WIRE_REFUSE(what) : (void)0)
#define WIRE_NONE UINT32_MAX

typedef struct { u32 ring, at, depth, gap, noted, taken, slot, moment; } Reach; /* gap: how far ahead of the brush its counts last
                                                  * landed; taken: its counts this round; slot: used while dealing; moment: when it
                                                  * was taken, shared by places taken at once */
typedef struct { u32 first, n, cap, i, moments, held, deepest; u64 changed; } Wiring; /* its reaches lie in the pool from `first`,
                                                  * n of them in room for cap; i: its position in the round, the place it tries next;
                                                  * held: a remainder too few for the places it came to, waiting for its next pile;
                                                  * deepest: its deepest depth, kept as depths change; changed: its reaches judged */
typedef struct { u32 ring, at, count; } Landing;
typedef struct { u32 places, deepest; } View;     /* what a meet reads of a road's contact: how many places it reaches, how deep */

static inline View wire_view(const Wiring *k) { return (View){k->n, k->deepest}; }

/* The first place from the contact's position that has not taken its depth this round. When every place has, a new round begins
 * at that position. A scan passes over the places that are full, so a round costs the passes times the places. */
static inline u32 wire_next(Wiring *k, Reach *R) {
    for (u32 m = 0, j = k->i; m < k->n; m++, j = j + 1 == k->n ? 0 : j + 1)
        if (R[j].taken < R[j].depth) return j;
    for (u32 j = 0; j < k->n; j++) R[j].taken = 0;
    return k->i;
}

/* Line 1. The pile is dealt one count at a time, in passes over the places reached, in order: a pass gives one count to each place
 * that has not yet taken as many in the round as its depth. Places taken at one moment have no order: they take their counts of a
 * pass together, and a remainder too few for them waits at the contact for its next pile. Where the counts landed is written to
 * `landed`, a place once with its counts, and the reach each came by to `from`; both have room for the contact's places. */
static inline u32 wire_deal(Wiring *k, Reach *R, u32 count, Landing *landed, u32 *from) {
    u32 nl = 0;
    if (k->n == 0) return 0;                     /* a contact holding no place deals nothing: the pile is where it was */
    WIRE_ADD(&count, count, k->held, "a pile");
    k->held = 0;
    if (k->n == 1 && count && R[0].depth) {     /* one place takes every count of every pass: the pile lands whole */
        Reach *p = &R[0];
        u64 t = (u64)p->taken + count;           /* the round wraps here: a place takes its depth a round */
        p->taken = t > p->depth ? (u32)((t - p->depth - 1) % p->depth + 1) : (u32)t;
        landed[0] = (Landing){p->ring, p->at, count};
        from[0] = 0;
        return 1;
    }
    while (count) {
        u32 j = wire_next(k, R), a = j, b = j, m = 0;
        while (a && R[a - 1].moment == R[j].moment) a--;
        while (b < k->n && R[b].moment == R[j].moment) b++;
        for (u32 e = a; e < b; e++) m += R[e].taken < R[e].depth;
        if (count < m || !m) break;
        for (u32 e = a; e < b; e++) {
            Reach *p = &R[e];
            if (p->taken >= p->depth) continue;
            if (p->slot == WIRE_NONE) p->slot = nl, from[nl] = e, landed[nl++] = (Landing){p->ring, p->at, 0};
            landed[p->slot].count++;
            p->taken++;
        }
        count -= m;
        k->i = b == k->n ? 0 : b;
    }
    k->held = count;
    for (u32 e = 0; e < nl; e++) R[from[e]].slot = WIRE_NONE;
    return nl;
}

/* A place let go is forgotten with its distance; the contact keeps its position in the round. */
static inline void wire_let_go(Wiring *k, Reach *R, u32 j) {
    for (u32 e = j; e + 1 < k->n; e++) R[e] = R[e + 1];
    k->n--;
    if (j < k->i) k->i--;
    if (k->i >= k->n) k->i = 0;
}

static inline void wire_deepen(Wiring *k, Reach *p) {     /* a depth one more */
    WIRE_ADD(&p->depth, p->depth, 1u, "a depth");
    k->deepest = p->depth > k->deepest ? p->depth : k->deepest;
}

static inline u32 wire_shallow(Wiring *k, const Reach *R, Reach *p) { /* a depth one less; returns it */
    if (p->depth-- == k->deepest) {
        k->deepest = 0;
        for (u32 j = 0; j < k->n; j++) k->deepest = R[j].depth > k->deepest ? R[j].depth : k->deepest;
    }
    return p->depth;
}

static inline u32 wire_find(const Wiring *k, const Reach *R, u32 ring, u32 at) {
    for (u32 j = 0; j < k->n; j++)
        if (R[j].ring == ring && R[j].at == at) return j;
    return WIRE_NONE;
}

/* One place more, taken after those it holds, in room the network made. */
static inline void wire_reach(Wiring *k, Reach *R, u32 ring, u32 at, u32 depth) {
    WIRE_ADD(&k->moments, k->moments, 1u, "a contact's moments");
    R[k->n++] = (Reach){ring, at, depth, 0, 0, 0, WIRE_NONE, k->moments};
    k->deepest = depth > k->deepest ? depth : k->deepest;
}

/* Line 5, for a contact whose counts landed at l when the brush of ring r (len places; world: a boundary ring) came to `at`. */
static inline void wire_wear(Wiring *k, Reach *R, const Landing *l, u32 nl, u32 r, u32 len, u32 world, u32 at) {
    for (u32 e = 0; e < nl; e++) {
        u32 j = l[e].ring == r ? wire_find(k, R, r, l[e].at) : WIRE_NONE;
        if (j == WIRE_NONE) continue;
        Reach *p = &R[j];
        k->changed++;
        if (world) {             /* the world's brush jumps: in step only where it came to the counts */
            if (l[e].at == at) wire_deepen(k, p);
            else if (wire_shallow(k, R, p) == 0) wire_let_go(k, R, j);
            continue;
        }
        u32 gap = ring_ahead(len, at, l[e].at);  /* counted forward from where the brush arrived */
        if (p->noted && p->gap == gap) wire_deepen(k, p);
        else if (p->noted && wire_shallow(k, R, p) == 0) { wire_let_go(k, R, j); continue; }
        p->gap = gap;
        p->noted = 1;
    }
}

/* Lines 5 and 6: worn, a contact left holding no place reaches where the brush came, in the room for one every contact keeps. */
static inline void wire_judge(Wiring *k, Reach *R, const Landing *l, u32 nl, u32 r, u32 len, u32 world, u32 at) {
    wire_wear(k, R, l, nl, r, len, world, at);
    if (k->n) return;
    wire_reach(k, R, r, at, 1);
    if (!world) R[0].gap = 0, R[0].noted = 1;
    k->changed++;
}

/* The port, while the wiring lives on the card (step.card.c): each kernel takes its operands as one structure, and a lane is a
 * pile (deals, judges) or a contact (orders, wears). The rings ask for changes as orders, in the order asked; the room each needs
 * the processor has made already, so `move` gives where a contact's reaches go. */
typedef struct { u32 contact, kind, a, b, c; } Order;
enum { ORDER_MOVE, ORDER_REACH, ORDER_TOGETHER, ORDER_CHANGED }; /* move: its reaches to a, room b; reach: (ring a, place b, depth c);
                                                  * together: its last a places taken at one moment; changed: judged once more */
typedef struct { u32 ring, at, len, world; } Brush; /* where the brush of a ring of len places came (world: a boundary ring) */
typedef struct { Wiring *w; Reach *R; const Order *order; const u32 *contact, *from; u32 contacts; } Orders;
typedef struct { Wiring *w; Reach *R; const u32 *contact, *count, *lfrom; Landing *landed; u32 *from, *ln; u32 piles; } Deals;
typedef struct {
    Wiring *w; Reach *R; const u32 *contact, *lfrom, *ln, *cfrom, *cn; const Landing *landed; const Brush *came;
    View *after, *judged; u32 piles, learn;
} Judges;
typedef struct { Wiring *w; Reach *R; const u32 *contact, *from; const Landing *seen; const Brush *brush; View *view; u32 contacts; } Wears;
                                                  /* brush: where each ring's brush came, by ring */

static inline void wire_orders(Wiring *k, Reach *R, const Order *d, u32 m) { /* one contact's orders, in order */
    for (; m--; d++) {
        if (d->kind == ORDER_MOVE) {
            for (u32 j = 0; j < k->n; j++) R[d->a + j] = R[k->first + j];
            k->first = d->a, k->cap = d->b;
        } else if (d->kind == ORDER_REACH) wire_reach(k, R + k->first, d->a, d->b, d->c);
        else if (d->kind == ORDER_TOGETHER) for (u32 j = 0; j < d->a; j++) R[k->first + k->n - 1 - j].moment = k->moments;
        else k->changed++;
    }
}

#endif
