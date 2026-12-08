/* number.h: counts, and the closings of a graph of places (docs/NETWORK.md, module `number`).
 *
 * A count is a whole number held as places of radix 2^64, least first. Its width is the binary places it uses: a need that a sum or a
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

typedef uint32_t u32;
typedef uint64_t u64;

typedef struct { u64 *limb; u32 n, cap; } Count;      /* n places of radix 2^64 in use, the top one not nought; nought uses none */
typedef enum { BELOW, SAME, ABOVE } Way;              /* which way one count lies from another */
typedef enum { PATH, RING, TWIST } Edge;              /* the closing of n places: Z/2^n, Z/(2^n - 1), Z/(2^n + 1) */
typedef struct { u64 d, at; Count turns; } Turning;   /* a ring of d places: where it stands, and how many times it has gone round */

void count_free(Count *x);
void count_of(Count *x, u64 v);
void count_copy(Count *z, const Count *a);
u64 count_width(const Count *x);                       /* the binary places it uses */
int count_bit(const Count *x, u64 k);                  /* binary place k */
Way count_order(const Count *a, const Count *b);       /* where a lies from b */

void count_add(Count *z, const Count *a, const Count *b);
void count_add_small(Count *z, u64 k);
void count_difference(Count *z, Way *way, const Count *a, const Count *b); /* the larger less the smaller, and where a lay from b */
void count_multiply(Count *z, const Count *a, const Count *b);
void count_release(Count *q, Count *r, const Count *x, u64 k);            /* x = q 2^k + r, r below 2^k */
void count_divide(Count *q, Count *r, const Count *x, const Count *m);    /* x = q m + r, r below m; m is not nought */
u64 count_modulo_small(const Count *x, u64 m);                             /* x's residue on a ring of m places, m not nought */
size_t count_decimal(char *out, size_t size, const Count *x);             /* x in decimal digits; returns their number */

void count_close(Count *winding, Count *residue, const Count *x, Edge e, u32 n); /* x = winding m + residue, residue below m */

int residues_coprime(const u64 *m, u32 k);                                /* no two of the k rings share a factor */
void residues_of(u64 *r, const Count *x, const u64 *m, u32 k);            /* x on each ring */
void residues_join(Count *x, const u64 *r, const u64 *m, u32 k);          /* the one count below the rings' product with those residues */

void turning_step(Turning *g, u64 stride);              /* stride places on: the turns made are counted, not dropped */

/* Registers: a count held in a machine word whose width is declared, for the quantities the step keeps in its pools. A register's
 * steps hand back what a word would drop: a sum that does not fit is refused, which stops the program and names the quantity;
 * one place on round a ring adds its full turn to the ring's winding. Nothing here wraps. */
[[noreturn]] void refuse(const char *what);
void *resized(void *p, size_t n, size_t size);            /* p's room made n items of `size` octets, or refused where the medium has none */
void *nought(size_t n, size_t size);                   /* n items of nought */
void *room_for(void *p, u32 *cap, size_t need, size_t size); /* room for `need` items where p held *cap, in a power of two of them */
#define HELD_ADD(z, a, b, what) (ckd_add((z), (a), (b)) ? refuse(what) : (void)0)
#define NONE UINT32_MAX                                      /* no ring, no place, no contact */
static inline u32 in_word(size_t v, const char *what) { return v > UINT32_MAX ? refuse(what), 0 : (u32)v; } /* a register's value
                                                  * put in a pool not yet laid out as records (below): refused past its word */

/* Records. A word is the binary places both media read alike, the card's register: a record lies in words, and nothing is counted in
 * one. A shape lays a record's fields one after another, each in as many binary places as it needs and whole within a word, a field
 * that would pass the word's end starting the next; a field of no places holds nought. A field is read out of its word into the
 * reader's register. A field that may hold none holds it as every one of its places set, and keeps it so as it widens. */
typedef uint32_t word;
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
typedef unsigned long long span;
enum { SPAN_PLACES = sizeof(span) * CHAR_BIT };
typedef struct { size_t lw, at[SHAPE_FIELDS], shift[SHAPE_FIELDS], mask[SHAPE_FIELDS], none[SHAPE_FIELDS]; } Layout; /* a record
                                                  * takes 2^lw spans, the power of two at or above its fields'; none: what a field
                                                  * holds for none (its mask), or a value it never holds */
typedef struct { span *w; Layout s; size_t n, cap; } Records; /* n records in room for cap */
Records records_of(size_t fields, size_t none);       /* a pool of no records, each field one place wide; none: a bit for each
                                                       * field that may hold none */
void records_add(Records *p, size_t k);              /* k records more, their fields nought or none */
void records_widen(Records *p, size_t f, size_t v);  /* field f as wide as v needs */
void records_free(Records *p);
void records_move(Records *p, size_t to, size_t from, size_t k); /* k records from `from` to `to`, as they lie */

static inline const span *record_at(const Records *p, size_t j) { return p->w + (j << p->s.lw); }
static inline size_t field_in(const Records *p, const span *r, size_t f) { /* field f of the record at r */
    size_t v = (size_t)(r[p->s.at[f]] >> p->s.shift[f]) & p->s.mask[f];
    return v == p->s.none[f] ? NONE : v;
}
static inline size_t field_of(const Records *p, size_t j, size_t f) { return field_in(p, record_at(p, j), f); }

static inline void field_put(Records *p, size_t j, size_t f, size_t v) {
    bool none = p->s.none[f] == p->s.mask[f];
    if (none && v == NONE) v = p->s.mask[f];
    else if (v > p->s.mask[f] - none) records_widen(p, f, v);
    span *w = p->w + (j << p->s.lw) + p->s.at[f];
    *w = (*w & ~((span)p->s.mask[f] << p->s.shift[f])) | (span)v << p->s.shift[f];
}

static inline u32 ring_on(u32 at, u32 d, Count *turns) { /* one place on round a ring of d places, its turn kept */
    if (++at < d) return at;
    count_add_small(turns, 1);
    return 0;
}

static inline u32 ring_ahead(u32 d, u32 from, u32 to) {  /* how far ahead of `from` `to` lies, counted forward round d places */
    return to >= from ? to - from : to + (d - from);
}

#endif
