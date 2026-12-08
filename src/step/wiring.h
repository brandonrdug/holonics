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

/* A reach, and a contact's wiring, lie in their pools in as many binary places as each of their fields needs, a field whole within
 * one word: a shape says which word and where. The network widens a field before a step could pass it (step.c), never narrows one,
 * and the steps here refuse a value its field cannot hold. A field of no places holds nought only. */
enum { SHAPE_FIELDS = 8 };
enum { REACH_RING, REACH_AT, REACH_GAP, REACH_DEPTH, REACH_TAKEN, REACH_SLOT, REACH_NOTED, REACH_JOINED, REACH_FIELDS };
enum { WIRING_FIRST, WIRING_N, WIRING_CAP, WIRING_I, WIRING_HELD, WIRING_DEEPEST, WIRING_CHANGED, WIRING_FIELDS };
typedef struct { u32 ring, at, gap, depth, taken, slot, noted, joined; } Reach; /* a reach read whole. gap: how far ahead of the
                                                  * brush its counts last landed; taken: its counts this round; slot: used while
                                                  * dealing, none (every place of its field) otherwise; joined: taken at one
                                                  * moment with the place before it */
typedef struct { u32 words, word[SHAPE_FIELDS], shift[SHAPE_FIELDS], mask[SHAPE_FIELDS]; } Shape; /* a record's words, and
                                                  * where each field lies in them */
typedef struct { u32 first, n, cap, i, held, deepest, changed; } Wiring; /* read whole. Its reaches lie in the pool from `first`,
                                                  * n of them in room for cap; i: its position in the round, the place it tries next;
                                                  * held: a remainder too few for the places it came to, waiting for its next pile;
                                                  * deepest: its deepest depth, kept as depths change; changed: its reaches judged,
                                                  * the experimenter's count, kept where an experiment reads it (step.h, counting) */
typedef struct { u32 ring, at, count; } Landing;
typedef struct { u32 places, deepest; } View;     /* what a meet reads of a road's contact: how many places it reaches, how deep */

static inline Shape wire_shape(const u32 *width, u32 fields) { /* each field after the one before, in a word of its own when it
                                                  * would pass 32 */
    Shape s = {1, {0}, {0}, {0}};
    for (u32 f = 0, used = 0; f < fields; f++) {
        if (!width[f]) continue;                 /* no places: word 0, shift 0, nought */
        if (used + width[f] > 32) s.words++, used = 0;
        s.word[f] = s.words - 1, s.shift[f] = used, s.mask[f] = width[f] >= 32 ? UINT32_MAX : (1u << width[f]) - 1;
        used += width[f];
    }
    return s;
}

static inline u32 wire_of(const Shape *s, const u32 *R, u32 j, u32 f) { return R[j * s->words + s->word[f]] >> s->shift[f] & s->mask[f]; }

static inline void wire_put(const Shape *s, u32 *R, u32 j, u32 f, u32 v) {
    if (v > s->mask[f]) WIRE_REFUSE("a field of the wiring");
    u32 *w = R + j * s->words + s->word[f];
    *w = (*w & ~(s->mask[f] << s->shift[f])) | v << s->shift[f];
}

static inline Reach wire_read(const Shape *s, const u32 *R, u32 j) {
    return (Reach){wire_of(s, R, j, REACH_RING), wire_of(s, R, j, REACH_AT), wire_of(s, R, j, REACH_GAP), wire_of(s, R, j, REACH_DEPTH),
                   wire_of(s, R, j, REACH_TAKEN), wire_of(s, R, j, REACH_SLOT), wire_of(s, R, j, REACH_NOTED), wire_of(s, R, j, REACH_JOINED)};
}

static inline void wire_write(const Shape *s, u32 *R, u32 j, Reach r) {
    for (u32 w = 0; w < s->words; w++) R[j * s->words + w] = 0;
    wire_put(s, R, j, REACH_RING, r.ring), wire_put(s, R, j, REACH_AT, r.at), wire_put(s, R, j, REACH_GAP, r.gap);
    wire_put(s, R, j, REACH_DEPTH, r.depth), wire_put(s, R, j, REACH_TAKEN, r.taken), wire_put(s, R, j, REACH_SLOT, r.slot);
    wire_put(s, R, j, REACH_NOTED, r.noted), wire_put(s, R, j, REACH_JOINED, r.joined);
}

static inline Wiring wire_get(const Shape *s, const u32 *W, u32 c) {
    const u32 *w = W + c * s->words;
    u32 v[WIRING_FIELDS];
    for (u32 f = 0; f < WIRING_FIELDS; f++) v[f] = w[s->word[f]] >> s->shift[f] & s->mask[f];
    return (Wiring){v[WIRING_FIRST], v[WIRING_N], v[WIRING_CAP], v[WIRING_I], v[WIRING_HELD], v[WIRING_DEEPEST], v[WIRING_CHANGED]};
}

static inline void wire_set(const Shape *s, u32 *W, u32 c, const Wiring *k) { /* its words made whole, then written; a count of
                                                  * judgings only where it is kept */
    u32 v[WIRING_FIELDS] = {k->first, k->n, k->cap, k->i, k->held, k->deepest, s->mask[WIRING_CHANGED] ? k->changed : 0}, w[SHAPE_FIELDS] = {0};
    for (u32 f = 0; f < WIRING_FIELDS; f++) {
        if (v[f] > s->mask[f]) WIRE_REFUSE("a field of the wiring");
        w[s->word[f]] |= v[f] << s->shift[f];
    }
    for (u32 j = 0; j < s->words; j++) W[c * s->words + j] = w[j];
}

static inline void wire_copy(const Shape *s, u32 *to, const u32 *from, u32 m) { /* m reaches, in order, to room apart from them
                                                  * or before them */
    for (u32 w = 0; w < m * s->words; w++) to[w] = from[w];
}

static inline View wire_view(const Wiring *k) { return (View){k->n, k->deepest}; }

/* The first place from the contact's position that has not taken its depth this round. When every place has, a new round begins
 * at that position. A scan passes over the places that are full, so a round costs the passes times the places. */
static inline u32 wire_next(Wiring *k, const Shape *s, u32 *R) {
    for (u32 m = 0, j = k->i; m < k->n; m++, j = j + 1 == k->n ? 0 : j + 1)
        if (wire_of(s, R, j, REACH_TAKEN) < wire_of(s, R, j, REACH_DEPTH)) return j;
    for (u32 j = 0; j < k->n; j++) wire_put(s, R, j, REACH_TAKEN, 0);
    return k->i;
}

/* Line 1. The pile is dealt one count at a time, in passes over the places reached, in order: a pass gives one count to each place
 * that has not yet taken as many in the round as its depth. Places taken at one moment have no order: they take their counts of a
 * pass together, and a remainder too few for them waits at the contact for its next pile. Where the counts landed is written to
 * `landed`, a place once with its counts, and the reach each came by to `from`; both have room for the contact's places. */
static inline u32 wire_deal(Wiring *k, const Shape *s, u32 *R, u32 count, Landing *landed, u32 *from) {
    u32 nl = 0, none = s->mask[REACH_SLOT];
    if (k->n == 0) return 0;                     /* a contact holding no place deals nothing: the pile is where it was */
    WIRE_ADD(&count, count, k->held, "a pile");
    k->held = 0;
    u32 depth = wire_of(s, R, 0, REACH_DEPTH);
    if (k->n == 1 && count && depth) {           /* one place takes every count of every pass: the pile lands whole */
        u64 t = (u64)wire_of(s, R, 0, REACH_TAKEN) + count; /* the round wraps here: a place takes its depth a round */
        wire_put(s, R, 0, REACH_TAKEN, t > depth ? (u32)((t - depth - 1) % depth + 1) : (u32)t);
        landed[0] = (Landing){wire_of(s, R, 0, REACH_RING), wire_of(s, R, 0, REACH_AT), count};
        from[0] = 0;
        return 1;
    }
    while (count) {
        u32 j = wire_next(k, s, R), a = j, b = j + 1, m = 0;
        while (a && wire_of(s, R, a, REACH_JOINED)) a--;
        while (b < k->n && wire_of(s, R, b, REACH_JOINED)) b++;
        for (u32 e = a; e < b; e++) m += wire_of(s, R, e, REACH_TAKEN) < wire_of(s, R, e, REACH_DEPTH);
        if (count < m || !m) break;
        for (u32 e = a; e < b; e++) {
            u32 taken = wire_of(s, R, e, REACH_TAKEN), slot = wire_of(s, R, e, REACH_SLOT);
            if (taken >= wire_of(s, R, e, REACH_DEPTH)) continue;
            if (slot == none) {
                slot = nl, from[nl] = e, wire_put(s, R, e, REACH_SLOT, nl);
                landed[nl++] = (Landing){wire_of(s, R, e, REACH_RING), wire_of(s, R, e, REACH_AT), 0};
            }
            landed[slot].count++;
            wire_put(s, R, e, REACH_TAKEN, taken + 1);
        }
        count -= m;
        k->i = b == k->n ? 0 : b;
    }
    k->held = count;
    for (u32 e = 0; e < nl; e++) wire_put(s, R, from[e], REACH_SLOT, none);
    return nl;
}

/* A place let go is forgotten with its distance; the contact keeps its position in the round. The place after it is taken at one
 * moment with the place before it only if both were. */
static inline void wire_let_go(Wiring *k, const Shape *s, u32 *R, u32 j) {
    u32 joined = wire_of(s, R, j, REACH_JOINED);
    wire_copy(s, R + j * s->words, R + (j + 1) * s->words, k->n - 1 - j);
    k->n--;
    if (j < k->n) wire_put(s, R, j, REACH_JOINED, joined & wire_of(s, R, j, REACH_JOINED));
    if (j < k->i) k->i--;
    if (k->i >= k->n) k->i = 0;
}

static inline void wire_deepen(Wiring *k, const Shape *s, u32 *R, u32 j) {   /* a depth one more */
    u32 d;
    WIRE_ADD(&d, wire_of(s, R, j, REACH_DEPTH), 1u, "a depth");
    wire_put(s, R, j, REACH_DEPTH, d);
    k->deepest = d > k->deepest ? d : k->deepest;
}

static inline u32 wire_shallow(Wiring *k, const Shape *s, u32 *R, u32 j) { /* a depth one less; returns it */
    u32 d = wire_of(s, R, j, REACH_DEPTH);
    wire_put(s, R, j, REACH_DEPTH, d - 1);
    if (d == k->deepest) {
        k->deepest = 0;
        for (u32 e = 0; e < k->n; e++) k->deepest = wire_of(s, R, e, REACH_DEPTH) > k->deepest ? wire_of(s, R, e, REACH_DEPTH) : k->deepest;
    }
    return d - 1;
}

static inline u32 wire_find(const Wiring *k, const Shape *s, const u32 *R, u32 ring, u32 at) {
    for (u32 j = 0; j < k->n; j++)
        if (wire_of(s, R, j, REACH_RING) == ring && wire_of(s, R, j, REACH_AT) == at) return j;
    return WIRE_NONE;
}

/* One place more, taken after those it holds, at a moment of its own, in room the network made. */
static inline void wire_reach(Wiring *k, const Shape *s, u32 *R, u32 ring, u32 at, u32 depth) {
    wire_write(s, R, k->n++, (Reach){ring, at, 0, depth, 0, s->mask[REACH_SLOT], 0, 0});
    k->deepest = depth > k->deepest ? depth : k->deepest;
}

static inline void wire_together(Wiring *k, const Shape *s, u32 *R, u32 m) { /* its last m places, taken at one moment */
    for (u32 j = 1; j < m; j++) wire_put(s, R, k->n - j, REACH_JOINED, 1);
}

/* Line 5, for a contact whose counts landed at l when the brush of ring r (len places; world: a boundary ring) came to `at`. */
static inline void wire_wear(Wiring *k, const Shape *s, u32 *R, const Landing *l, u32 nl, u32 r, u32 len, u32 world, u32 at) {
    for (u32 e = 0; e < nl; e++) {
        u32 j = l[e].ring == r ? wire_find(k, s, R, r, l[e].at) : WIRE_NONE;
        if (j == WIRE_NONE) continue;
        k->changed++;
        if (world) {             /* the world's brush jumps: in step only where it came to the counts */
            if (l[e].at == at) wire_deepen(k, s, R, j);
            else if (wire_shallow(k, s, R, j) == 0) wire_let_go(k, s, R, j);
            continue;
        }
        u32 gap = ring_ahead(len, at, l[e].at), noted = wire_of(s, R, j, REACH_NOTED); /* counted forward from where the brush arrived */
        if (noted && wire_of(s, R, j, REACH_GAP) == gap) wire_deepen(k, s, R, j);
        else if (noted && wire_shallow(k, s, R, j) == 0) { wire_let_go(k, s, R, j); continue; }
        wire_put(s, R, j, REACH_GAP, gap);
        wire_put(s, R, j, REACH_NOTED, 1);
    }
}

/* Lines 5 and 6: worn, a contact left holding no place reaches where the brush came, in the room for one every contact keeps. */
static inline void wire_judge(Wiring *k, const Shape *s, u32 *R, const Landing *l, u32 nl, u32 r, u32 len, u32 world, u32 at) {
    wire_wear(k, s, R, l, nl, r, len, world, at);
    if (k->n) return;
    wire_reach(k, s, R, r, at, 1);
    if (!world) wire_put(s, R, 0, REACH_GAP, 0), wire_put(s, R, 0, REACH_NOTED, 1);
    k->changed++;
}

/* The port, while the wiring lives on the card (step.card.c): each kernel takes its operands as one structure, and a lane is a
 * pile (deals, judges) or a contact (orders, wears). The rings ask for changes as orders, in the order asked; the room each needs
 * the processor has made already, so `move` gives where a contact's reaches go. */
typedef struct { u32 contact, kind, a, b, c; } Order;
enum { ORDER_MOVE, ORDER_REACH, ORDER_TOGETHER, ORDER_CHANGED }; /* move: its reaches to a, room b; reach: (ring a, place b, depth c);
                                                  * together: its last a places taken at one moment; changed: judged once more */
typedef struct { u32 ring, at, len, world; } Brush; /* where the brush of a ring of len places came (world: a boundary ring) */
typedef struct { u32 *W, *R; Shape ws, s; const Order *order; const u32 *contact, *from; u32 contacts; } Orders;
typedef struct { u32 *W, *R; Shape ws, s; const u32 *contact, *count, *lfrom; Landing *landed; u32 *from, *ln; u32 piles; } Deals;
typedef struct {
    u32 *W, *R; Shape ws, s; const u32 *contact, *lfrom, *ln, *cfrom, *cn; const Landing *landed; const Brush *came;
    View *after, *judged; u32 piles, learn;
} Judges;
typedef struct { u32 *W, *R; Shape ws, s; const u32 *contact, *from; const Landing *seen; const Brush *brush; View *view; u32 contacts; } Wears;
                                                  /* brush: where each ring's brush came, by ring */
typedef struct { const u32 *from; u32 *to; Shape was, s; u32 records, fields, none; } Relays; /* a pool laid out again, a record
                                                  * to a lane */

static inline void wire_orders(Wiring *k, const Shape *s, u32 *R, const Order *d, u32 m) { /* one contact's orders, in order */
    for (; m--; d++) {
        if (d->kind == ORDER_MOVE) wire_copy(s, R + (u64)d->a * s->words, R + (u64)k->first * s->words, k->n), k->first = d->a, k->cap = d->b;
        else if (d->kind == ORDER_REACH) wire_reach(k, s, R + (u64)k->first * s->words, d->a, d->b, d->c);
        else if (d->kind == ORDER_TOGETHER) wire_together(k, s, R + (u64)k->first * s->words, d->a);
        else k->changed++;
    }
}

static inline void wire_relay(const Relays *r, u32 j) { /* record j in a wider shape, read whole first (`to` may be `from`); the
                                                  * field `none` is none in it (a reach's slot between deals) */
    u32 v[SHAPE_FIELDS];
    for (u32 f = 0; f < r->fields; f++) v[f] = f == r->none ? r->s.mask[f] : wire_of(&r->was, r->from, j, f);
    for (u32 w = 0; w < r->s.words; w++) r->to[j * r->s.words + w] = 0;
    for (u32 f = 0; f < r->fields; f++) wire_put(&r->s, r->to, j, f, v[f]);
}

#endif
