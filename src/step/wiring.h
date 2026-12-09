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
#define WIRE_NONE ((word)~(word)0)
static inline word wire_word(reg v, const char *what) { if (v > (word)~(word)0) WIRE_REFUSE(what); return (void)what, (word)v; } /* to the port */

/* A reach, and a contact's wiring, lie in their pools in as many binary places as each of their fields needs, a field whole within
 * one word: a shape says which word and where. The network widens a field before a step could pass it (step.c), never narrows one,
 * and the steps here refuse a value its field cannot hold. A field of no places holds nought only. */
enum { REACH_RING, REACH_AT, REACH_GAP, REACH_DEPTH, REACH_TAKEN, REACH_SLOT, REACH_NOTED, REACH_JOINED, REACH_FIELDS };
enum { WIRING_FIRST, WIRING_N, WIRING_CAP, WIRING_I, WIRING_HELD, WIRING_DEEPEST, WIRING_CHANGED, WIRING_FIELDS };
typedef struct { reg ring, at, gap, depth, taken, slot, noted, joined; } Reach; /* a reach read whole. gap: how far ahead of the
                                                  * brush its counts last landed; taken: its counts this round; slot: used while
                                                  * dealing, none (every place of its field) otherwise; joined: taken at one
                                                  * moment with the place before it */
typedef struct { reg first, n, cap, i, held, deepest, changed; } Wiring; /* read whole. Its reaches lie in the pool from `first`,
                                                  * n of them in room for cap; i: its position in the round, the place it tries next;
                                                  * held: a remainder too few for the places it came to, waiting for its next pile;
                                                  * deepest: its deepest depth, kept as depths change; changed: its reaches judged,
                                                  * the experimenter's count, kept where an experiment reads it (step.h, counting) */
typedef struct { word ring, at, count; } Landing;
typedef struct { word places, deepest; } View;     /* what a meet reads of a road's contact: how many places it reaches, how deep */

static inline reg wire_of(const Shape *s, const word *R, reg j, reg f) { return R[j * s->words + s->at[f]] >> s->shift[f] & s->mask[f]; }

static inline void wire_put(const Shape *s, word *R, reg j, reg f, reg v) {
    if (v > s->mask[f]) WIRE_REFUSE("a field of the wiring");
    word *w = R + j * s->words + s->at[f];
    *w = (*w & ~(s->mask[f] << s->shift[f])) | (word)v << s->shift[f];
}

static inline Reach wire_read(const Shape *s, const word *R, reg j) {
    return (Reach){wire_of(s, R, j, REACH_RING), wire_of(s, R, j, REACH_AT), wire_of(s, R, j, REACH_GAP), wire_of(s, R, j, REACH_DEPTH),
                   wire_of(s, R, j, REACH_TAKEN), wire_of(s, R, j, REACH_SLOT), wire_of(s, R, j, REACH_NOTED), wire_of(s, R, j, REACH_JOINED)};
}

static inline void wire_write(const Shape *s, word *R, reg j, Reach r) {
    for (reg w = 0; w < s->words; w++) R[j * s->words + w] = 0;
    wire_put(s, R, j, REACH_RING, r.ring), wire_put(s, R, j, REACH_AT, r.at), wire_put(s, R, j, REACH_GAP, r.gap);
    wire_put(s, R, j, REACH_DEPTH, r.depth), wire_put(s, R, j, REACH_TAKEN, r.taken), wire_put(s, R, j, REACH_SLOT, r.slot);
    wire_put(s, R, j, REACH_NOTED, r.noted), wire_put(s, R, j, REACH_JOINED, r.joined);
}

static inline Wiring wire_get(const Shape *s, const word *W, reg c) {
    const word *w = W + c * s->words;
    reg v[WIRING_FIELDS];
    for (reg f = 0; f < WIRING_FIELDS; f++) v[f] = w[s->at[f]] >> s->shift[f] & s->mask[f];
    return (Wiring){v[WIRING_FIRST], v[WIRING_N], v[WIRING_CAP], v[WIRING_I], v[WIRING_HELD], v[WIRING_DEEPEST], v[WIRING_CHANGED]};
}

static inline void wire_set(const Shape *s, word *W, reg c, const Wiring *k) { /* its words made whole, then written; a count of
                                                  * judgings only where it is kept */
    reg v[WIRING_FIELDS] = {k->first, k->n, k->cap, k->i, k->held, k->deepest, s->mask[WIRING_CHANGED] ? k->changed : 0}; word w[SHAPE_FIELDS] = {0};
    for (reg f = 0; f < WIRING_FIELDS; f++) {
        if (v[f] > s->mask[f]) WIRE_REFUSE("a field of the wiring");
        w[s->at[f]] |= (word)v[f] << s->shift[f];
    }
    for (reg j = 0; j < s->words; j++) W[c * s->words + j] = w[j];
}

static inline void wire_copy(const Shape *s, word *to, const word *from, reg m) { /* m reaches, in order, to room apart from them
                                                  * or before them */
    for (reg w = 0; w < m * s->words; w++) to[w] = from[w];
}

static inline View wire_view(const Wiring *k) { return (View){wire_word(k->n, "a contact's places"), wire_word(k->deepest, "a depth")}; }

/* The first place from the contact's position that has not taken its depth this round. When every place has, a new round begins
 * at that position. A scan passes over the places that are full, so a round costs the passes times the places. */
static inline reg wire_next(Wiring *k, const Shape *s, word *R) {
    for (reg m = 0, j = k->i; m < k->n; m++, j = j + 1 == k->n ? 0 : j + 1)
        if (wire_of(s, R, j, REACH_TAKEN) < wire_of(s, R, j, REACH_DEPTH)) return j;
    for (reg j = 0; j < k->n; j++) wire_put(s, R, j, REACH_TAKEN, 0);
    return k->i;
}

/* Line 1. The pile is dealt one count at a time, in passes over the places reached, in order: a pass gives one count to each place
 * that has not yet taken as many in the round as its depth. Places taken at one moment have no order: they take their counts of a
 * pass together, and a remainder too few for them waits at the contact for its next pile. Where the counts landed is written to
 * `landed`, a place once with its counts, and the reach each came by to `from`; both have room for the contact's places. */
static inline reg wire_deal(Wiring *k, const Shape *s, word *R, reg count, Landing *landed, word *from) {
    reg nl = 0, none = s->mask[REACH_SLOT];
    if (k->n == 0) return 0;                     /* a contact holding no place deals nothing: the pile is where it was */
    WIRE_ADD(&count, count, k->held, "a pile");
    k->held = 0;
    reg depth = wire_of(s, R, 0, REACH_DEPTH);
    if (k->n == 1 && count && depth) {           /* one place takes every count of every pass: the pile lands whole */
        size_t t = (size_t)wire_of(s, R, 0, REACH_TAKEN) + count; /* the round wraps here: a place takes its depth a round */
        wire_put(s, R, 0, REACH_TAKEN, t > depth ? (reg)((t - depth - 1) % depth + 1) : (reg)t);
        landed[0] = (Landing){wire_word(wire_of(s, R, 0, REACH_RING), "a ring"), wire_word(wire_of(s, R, 0, REACH_AT), "a place"), wire_word(count, "a pile")};
        from[0] = 0;
        return 1;
    }
    while (count) {
        reg j = wire_next(k, s, R), a = j, b = j + 1, m = 0;
        while (a && wire_of(s, R, a, REACH_JOINED)) a--;
        while (b < k->n && wire_of(s, R, b, REACH_JOINED)) b++;
        for (reg e = a; e < b; e++) m += wire_of(s, R, e, REACH_TAKEN) < wire_of(s, R, e, REACH_DEPTH);
        if (count < m || !m) break;
        for (reg e = a; e < b; e++) {
            reg taken = wire_of(s, R, e, REACH_TAKEN), slot = wire_of(s, R, e, REACH_SLOT);
            if (taken >= wire_of(s, R, e, REACH_DEPTH)) continue;
            if (slot == none) {
                slot = nl, from[nl] = wire_word(e, "a reach"), wire_put(s, R, e, REACH_SLOT, nl);
                landed[nl++] = (Landing){wire_word(wire_of(s, R, e, REACH_RING), "a ring"), wire_word(wire_of(s, R, e, REACH_AT), "a place"), 0};
            }
            landed[slot].count++;
            wire_put(s, R, e, REACH_TAKEN, taken + 1);
        }
        count -= m;
        k->i = b == k->n ? 0 : b;
    }
    k->held = count;
    for (reg e = 0; e < nl; e++) wire_put(s, R, from[e], REACH_SLOT, none);
    return nl;
}

/* A place let go is forgotten with its distance; the contact keeps its position in the round. The place after it is taken at one
 * moment with the place before it only if both were. */
static inline void wire_let_go(Wiring *k, const Shape *s, word *R, reg j) {
    reg joined = wire_of(s, R, j, REACH_JOINED);
    wire_copy(s, R + j * s->words, R + (j + 1) * s->words, k->n - 1 - j);
    k->n--;
    if (j < k->n) wire_put(s, R, j, REACH_JOINED, joined & wire_of(s, R, j, REACH_JOINED));
    if (j < k->i) k->i--;
    if (k->i >= k->n) k->i = 0;
}

static inline void wire_deepen(Wiring *k, const Shape *s, word *R, reg j) {   /* a depth one more */
    reg d;
    WIRE_ADD(&d, wire_of(s, R, j, REACH_DEPTH), 1u, "a depth");
    wire_put(s, R, j, REACH_DEPTH, d);
    k->deepest = d > k->deepest ? d : k->deepest;
}

static inline reg wire_shallow(Wiring *k, const Shape *s, word *R, reg j) { /* a depth one less; returns it */
    reg d = wire_of(s, R, j, REACH_DEPTH);
    wire_put(s, R, j, REACH_DEPTH, d - 1);
    if (d == k->deepest) {
        k->deepest = 0;
        for (reg e = 0; e < k->n; e++) k->deepest = wire_of(s, R, e, REACH_DEPTH) > k->deepest ? wire_of(s, R, e, REACH_DEPTH) : k->deepest;
    }
    return d - 1;
}

static inline reg wire_find(const Wiring *k, const Shape *s, const word *R, reg ring, reg at) {
    for (reg j = 0; j < k->n; j++)
        if (wire_of(s, R, j, REACH_RING) == ring && wire_of(s, R, j, REACH_AT) == at) return j;
    return WIRE_NONE;
}

/* One place more, taken after those it holds, at a moment of its own, in room the network made. */
static inline void wire_reach(Wiring *k, const Shape *s, word *R, reg ring, reg at, reg depth) {
    wire_write(s, R, k->n++, (Reach){ring, at, 0, depth, 0, s->mask[REACH_SLOT], 0, 0});
    k->deepest = depth > k->deepest ? depth : k->deepest;
}

static inline void wire_together(Wiring *k, const Shape *s, word *R, reg m) { /* its last m places, taken at one moment */
    for (reg j = 1; j < m; j++) wire_put(s, R, k->n - j, REACH_JOINED, 1);
}

/* Line 5 on an inner ring, for a contact whose counts landed at l when the brush of ring r (len places) came to `at`. */
static inline void wire_wear(Wiring *k, const Shape *s, word *R, const Landing *l, reg nl, reg r, reg len, reg at) {
    for (reg e = 0; e < nl; e++) {
        reg j = l[e].ring == r ? wire_find(k, s, R, r, l[e].at) : WIRE_NONE;
        if (j == WIRE_NONE) continue;
        k->changed++;
        reg gap = ring_ahead(len, at, l[e].at), noted = wire_of(s, R, j, REACH_NOTED); /* counted forward from where the brush arrived */
        if (noted && wire_of(s, R, j, REACH_GAP) == gap) wire_deepen(k, s, R, j);
        else if (noted && wire_shallow(k, s, R, j) == 0) { wire_let_go(k, s, R, j); continue; }
        wire_put(s, R, j, REACH_GAP, gap);
        wire_put(s, R, j, REACH_NOTED, 1);
    }
}

/* Line 5 at the boundary, whose brush jumps, so a distance there carries no time: a contact whose counts waited on ring r counts
 * where the world came, `at` one deeper or taken (in the room the network made for it), and nothing is made shallower. */
static inline void wire_count(Wiring *k, const Shape *s, word *R, reg r, reg at) {
    reg j = wire_find(k, s, R, r, at);
    if (k->changed++, j != WIRE_NONE) wire_deepen(k, s, R, j);
    else if (k->n < k->cap) wire_reach(k, s, R, r, at, 1);
    else WIRE_REFUSE("a count with no room");
}

/* Lines 5 and 6 on an inner ring: worn, a contact left holding no place reaches where the brush came, in the room for one it keeps. */
static inline void wire_judge(Wiring *k, const Shape *s, word *R, const Landing *l, reg nl, reg r, reg len, reg at) {
    wire_wear(k, s, R, l, nl, r, len, at);
    if (k->n) return;
    wire_reach(k, s, R, r, at, 1);
    wire_put(s, R, 0, REACH_GAP, 0), wire_put(s, R, 0, REACH_NOTED, 1);
    k->changed++;
}

/* The port, while the wiring lives on the card (step.card.c): each kernel takes its operands as one structure, and a lane is a
 * pile (deals, judges) or a contact (orders, wears). The rings ask for changes as orders, in the order asked; the room each needs
 * the processor has made already, so `move` gives where a contact's reaches go. */
typedef struct { word contact, kind, a, b, c; } Order;
enum { ORDER_MOVE, ORDER_REACH, ORDER_TOGETHER, ORDER_CHANGED }; /* move: its reaches to a, room b; reach: (ring a, place b, depth c);
                                                  * together: its last a places taken at one moment; changed: judged once more */
typedef struct { word ring, at, len; } Brush;      /* where the brush of a ring of len places came */
typedef struct { word *W, *R; Shape ws, s; const Order *order; const word *contact, *from; word contacts; } Orders;
typedef struct { word *W, *R; Shape ws, s; const word *contact, *count, *lfrom; Landing *landed; word *from, *ln; word piles; } Deals;
typedef struct {
    word *W, *R; Shape ws, s; const word *contact, *lfrom, *ln, *cfrom, *cn; const Landing *landed; const Brush *came;
    View *after, *judged; word piles, learn;
} Judges;
typedef struct { word *W, *R; Shape ws, s; const word *contact, *from; const Landing *seen; const Brush *brush; View *view; word contacts; } Wears;
                                                  /* brush: where each ring's brush came, by ring */
typedef struct { const word *from; word *to; Shape was, s; word records, fields, none; } Relays; /* a pool laid out again, a record
                                                  * to a lane */

static inline void wire_orders(Wiring *k, const Shape *s, word *R, const Order *d, reg m) { /* one contact's orders, in order */
    for (; m--; d++) {
        if (d->kind == ORDER_MOVE) wire_copy(s, R + (size_t)d->a * s->words, R + (size_t)k->first * s->words, k->n), k->first = d->a, k->cap = d->b;
        else if (d->kind == ORDER_REACH) wire_reach(k, s, R + (size_t)k->first * s->words, d->a, d->b, d->c);
        else if (d->kind == ORDER_TOGETHER) wire_together(k, s, R + (size_t)k->first * s->words, d->a);
        else k->changed++;
    }
}

static inline void wire_relay(const Relays *r, reg j) { /* record j in a wider shape, read whole first (`to` may be `from`); the
                                                  * field `none` is none in it (a reach's slot between deals) */
    reg v[SHAPE_FIELDS];
    for (reg f = 0; f < r->fields; f++) v[f] = f == r->none ? r->s.mask[f] : wire_of(&r->was, r->from, j, f);
    for (reg w = 0; w < r->s.words; w++) r->to[j * r->s.words + w] = 0;
    for (reg f = 0; f < r->fields; f++) wire_put(&r->s, r->to, j, f, v[f]);
}

#endif
