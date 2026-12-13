/* number.h: counts, and the closings of a graph of places (docs/NETWORK.md, module `number`).
 *
 * A count is a whole number held in spans, least first, each a place of radix two to a span's places. Its width is the binary places it uses: a need that a sum or a
 * product widens by the rule, and that nothing narrows except a release, which hands back its remainder. Nothing here has a sign: a
 * difference is a size and the way it was crossed. A closing edge returns its winding beside its residue, and a ring keeps its turns,
 * so no reduction throws a turn away. A count that a step widens grows its own places; none wraps.
 *
 * Every function that writes a count takes its destination first and may be handed one of its own operands as that destination.
 */
#ifndef NUMBER_H
#define NUMBER_H

#include <limits.h>
#include <stdckdint.h>
#include <stddef.h>
#include <stdint.h>

typedef unsigned long long span;                      /* the processor's widest register */
enum { SPAN_PLACES = sizeof(span) * CHAR_BIT };

typedef struct { span *limb; size_t n, cap; } Count; /* n places of radix 2^SPAN_PLACES in use, the top one not nought; nought uses none */
typedef enum { BELOW, SAME, ABOVE } Way;              /* which way one count lies from another */
typedef enum { PATH, RING, TWIST } Edge;              /* the closing of n places: Z/2^n, Z/(2^n - 1), Z/(2^n + 1) */
typedef struct { size_t d, at; Count turns; } Turning;   /* a ring of d places: where it stands, and how many times it has gone round */
typedef struct { Count fore, back; } Pair;               /* the two halves on one place; neither is the sign: which is left after a
                                                          * meeting is the way the pair lay */

void count_free(Count *x);
void count_of(Count *x, size_t v);
void count_copy(Count *z, const Count *a);
size_t count_width(const Count *x);                       /* the binary places it uses */
int count_bit(const Count *x, size_t k);                  /* binary place k */
Way count_order(const Count *a, const Count *b);       /* where a lies from b */

void count_add(Count *z, const Count *a, const Count *b);
void count_add_small(Count *z, size_t k);
void count_difference(Count *z, Way *way, const Count *a, const Count *b); /* the larger less the smaller, and where a lay from b */
void count_multiply(Count *z, const Count *a, const Count *b);
void count_release(Count *q, Count *r, const Count *x, size_t k);            /* x = q 2^k + r, r below 2^k */
void count_divide(Count *q, Count *r, const Count *x, const Count *m);    /* x = q m + r, r below m; m is not nought */
size_t count_modulo_small(const Count *x, size_t m);                             /* x's residue on a ring of m places, m not nought */
size_t count_decimal(char *out, size_t size, const Count *x);             /* x in decimal digits; returns their number */

void count_close(Count *winding, Count *residue, const Count *x, Edge e, size_t n); /* x = winding m + residue, residue below m */

int residues_coprime(const size_t *m, size_t k);                                /* no two of the k rings share a factor */
void residues_of(size_t *r, const Count *x, const size_t *m, size_t k);            /* x on each ring */
void residues_join(Count *x, const size_t *r, const size_t *m, size_t k);          /* the one count below the rings' product with those residues */

void turning_step(Turning *g, size_t stride);              /* stride places on: the turns made are counted, not dropped */

void pair_meet(Pair *p, Count *heat);   /* the halves annihilate: each loses the lesser, and heat takes the pair that met, twice it */
void pair_free(Pair *p);

/* Registers: a count held for a moment in the register of the medium the code runs on, a size on the processor and a word on the
 * card. A register's steps hand back what it would drop: a sum that does not fit is refused, which stops the program and names
 * the quantity; one place on round a ring adds its full turn to the ring's winding. Nothing here wraps. A count at rest lies in a
 * record (below), as wide as it needs. */
[[noreturn]] void refuse(const char *what);
void *resized(void *p, size_t n, size_t size);            /* p's room made n items of `size` octets, or refused where the medium has none */
void *nought(size_t n, size_t size);                   /* n items of nought */
size_t room_past(size_t need);                       /* the room a pool takes for `need`: the least Fibonacci number at or above */
void *room_for(void *p, size_t *cap, size_t need, size_t size); /* room for `need` items where p held *cap, room_past(need) of them */
void *nought_for(void *p, size_t *cap, size_t need, size_t size); /* the same, the new room nought */
void room_given_back(void);                          /* room freed but still held by the processor's pool, given back to it */
#define HELD_ADD(z, a, b, what) (ckd_add((z), (a), (b)) ? refuse(what) : (void)0)
#define NONE SIZE_MAX                                        /* no ring, no place, no contact */
typedef uint32_t word;                              /* the card's register */
#ifdef __NVPTX__
typedef word reg;
#else
typedef size_t reg;
#endif
static inline word in_word(size_t v, const char *what) { return v > (word)~(word)0 ? refuse(what), 0 : (word)v; } /* a register
                                                  * of the processor crossing to the card: refused past the card's word */

/* Records. A shape lays the card's records (the wiring, step/wiring.h) in its words, and nothing is counted in one. It lays a record's fields one after another, each in as many binary places as it needs and whole within a word, a field
 * that would pass the word's end starting the next; a field of no places holds nought. A field is read out of its word into the
 * reader's register. A field that may hold none holds it as every one of its places set, and keeps it so as it widens. */

enum { WORD_PLACES = sizeof(word) * CHAR_BIT, SHAPE_FIELDS = 8 };
typedef struct { word words, at[SHAPE_FIELDS], shift[SHAPE_FIELDS], mask[SHAPE_FIELDS]; } Shape; /* a record's words; the word
                                                  * each field lies in, where in it, and its places */

static inline Shape shape_of(const size_t *width, size_t fields) {
    Shape s = {1, {0}, {0}, {0}};
    for (size_t f = 0, used = 0; f < fields; f++) {
        if (!width[f]) continue;
        if (used + width[f] > WORD_PLACES) s.words++, used = 0;
        s.at[f] = s.words - 1, s.shift[f] = (word)used, s.mask[f] = (word)~(word)0 >> (WORD_PLACES - width[f]);
        used += width[f];
    }
    return s;
}

/* A pool of records on the processor, laid in its widest register, a span: each field as wide as the most it has held needs,
 * whole within a span, in the first with room; widened as a value would pass it (the pool laid out again where it lies), never
 * narrowed. Only the core that holds a pool widens it. A span is a type apart from a layout's registers, so a span written is never
 * taken for a part of one. */
typedef struct { size_t spans, at[SHAPE_FIELDS], shift[SHAPE_FIELDS], mask[SHAPE_FIELDS], none[SHAPE_FIELDS]; } Layout; /* a record
                                                  * takes the spans its fields fill; none: what a field holds for none (its mask),
                                                  * or a value it never holds */
typedef struct { span *w; Layout s; size_t n, cap; } Records; /* n records in room for cap */
Records records_of(size_t fields, size_t none);       /* a pool of no records, each field one place wide; none: a bit for each
                                                       * field that may hold none */
void records_add(Records *p, size_t k);              /* k records more, their fields nought or none */
void records_widen(Records *p, size_t f, size_t v);  /* field f as wide as v needs */
void records_free(Records *p);
void records_move(Records *p, size_t to, size_t from, size_t k); /* k records from `from` to `to`, as they lie */

static inline const span *record_at(const Records *p, size_t j) { return p->w + j * p->s.spans; }
static inline size_t field_in(const Records *p, const span *r, size_t f) { /* field f of the record at r */
    size_t v = (size_t)(r[p->s.at[f]] >> p->s.shift[f]) & p->s.mask[f];
    return v == p->s.none[f] ? NONE : v;
}
static inline size_t field_of(const Records *p, size_t j, size_t f) { return field_in(p, record_at(p, j), f); }

static inline void field_room(Records *p, size_t f, size_t v) { /* field f as wide as v needs: before cores write records apart */
    if (!(v == NONE && p->s.none[f] == p->s.mask[f]) && v > p->s.mask[f] - (p->s.none[f] == p->s.mask[f])) records_widen(p, f, v);
}
static inline void field_set(Records *p, size_t j, size_t f, size_t v) { /* a value the field has room for (field_room) */
    if (v == NONE && p->s.none[f] == p->s.mask[f]) v = p->s.mask[f];
    span *w = p->w + j * p->s.spans + p->s.at[f];
    *w = (*w & ~((span)p->s.mask[f] << p->s.shift[f])) | (span)v << p->s.shift[f];
}
static inline void field_put(Records *p, size_t j, size_t f, size_t v) { field_room(p, f, v), field_set(p, j, f, v); }

static inline size_t ring_on(size_t at, size_t d, Count *turns) { /* one place on round a ring of d places, its turn kept */
    if (++at < d) return at;
    count_add_small(turns, 1);
    return 0;
}

static inline reg ring_ahead(reg d, reg from, reg to) {  /* how far ahead of `from` `to` lies, counted forward round d places */
    return to >= from ? to - from : to + (d - from);
}

#endif
