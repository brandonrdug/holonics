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
enum : size_t { SPAN_PLACES = sizeof(span) * CHAR_BIT };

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
bool count_bit(const Count *x, size_t k);                  /* binary place k */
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

size_t common_stride(size_t a, size_t b); /* greatest common divisor, including (0,0) giving 0 */
bool residues_coprime(const size_t *m, size_t k);                                /* no two of the k rings share a factor */
void residues_of(size_t *r, const Count *x, const size_t *m, size_t k);            /* x on each ring */
void residues_join(Count *x, const size_t *r, const size_t *m, size_t k);          /* the one count below the rings' product with those residues */

void turning_step(Turning *g, size_t stride);              /* stride places on: the turns made are counted, not dropped */
/* Is there a multiple of stride in the given residue class between
 * minus back and fore, including either end? Both use the same ring. */
bool turning_reaches(const Turning *fore, const Turning *back, size_t stride, size_t residue);

/* Apportion a budget over weights of known total. Each call returns a
 * quotient and keeps its phase for the next port. Weights summing to
 * total spend the budget exactly and return to the initial phase. */
typedef struct { size_t budget, total, phase; } Quota;
size_t quota_take(Quota *q, size_t weight);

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
/* A state written whole to a file or read back from it by one walk over it: the same calls write it (out) and read it, so what is
 * read is what was written, field for field. A run is its length, then its items; read, it lies in room of its own, nought past
 * it (cap: one more than it holds). A word names what follows, and a state of another word is refused by name. */
typedef struct { void *file; bool out; } Io; /* a FILE * */
enum : size_t { IO_CHUNK_TAG = (size_t)1 << ((1 << 1) | 1) }; /* 8: fixed chunk tag width (tag[8] | byte_len | payload) */
typedef struct { size_t len_at, data_at, expect; } IoChunk;
void io_size(Io *io, size_t *x);
void io_bool(Io *io, bool *x);
void io_bytes(Io *io, void *p, size_t bytes);                         /* octets both sides know the number of */
void io_run(Io *io, void *at, size_t *n, size_t *cap, size_t each);  /* at: where the run's pointer lies; *n items of `each` octets */
void io_fixed(Io *io, void *at, size_t n, size_t each);               /* n items both sides know the number of (read: room for n + 1) */
void io_sparse_sizes(Io *io, size_t **at, size_t n);                  /* sparse minimal-byte-width size_t array (exact roundtrip) */
void io_word(Io *io, const char *word);
IoChunk io_chunk_begin(Io *io, const char *tag);
void io_chunk_end(Io *io, IoChunk c);
#define HELD_ADD(z, a, b, what) (ckd_add((z), (a), (b)) ? refuse(what) : (void)0)
#define NONE SIZE_MAX                                        /* no ring, no place, no contact */
typedef uint32_t word;                              /* the card's register */

/* Records. A record's fields lie one after another, each in as many binary places as it needs and whole within a span; a field
 * of no places holds nought. A field that may hold none holds it as every one of its places set, and keeps it so as it widens. */

enum { SHAPE_FIELDS = 8 };

/* A pool of records on the processor, laid in its widest register, a span: each field as wide as the most it has held needs,
 * whole within a span, in the first with room; widened as a value would pass it (the pool laid out again where it lies), never
 * narrowed. Only the core that holds a pool widens it. A span is a type apart from a layout's registers, so a span written is never
 * taken for a part of one. */
typedef struct { size_t spans, at[SHAPE_FIELDS], shift[SHAPE_FIELDS], mask[SHAPE_FIELDS], none[SHAPE_FIELDS]; } Layout; /* a record
                                                  * takes the spans its fields fill; none: what a field holds for none (its mask),
                                                  * or a value it never holds */
typedef struct {
    span *w;
    Layout s;
    size_t n, cap;
    unsigned char *mapping;
    size_t extent, origin;
} Records; /* n records in room for cap */
Records records_of(size_t fields, size_t none);       /* a pool of no records, each field one place wide; none: a bit for each
                                                       * field that may hold none */
void records_add(Records *p, size_t k);              /* k records more, their fields nought or none */
void records_widen(Records *p, size_t f, size_t v);  /* field f as wide as v needs */
void records_free(Records *p);
void records_move(Records *p, size_t to, size_t from, size_t k); /* k records from `from` to `to`, as they lie */

/* The ledger and earlier fields need not occupy a whole
 * number of spans. A private view of a stored word may begin
 * at any byte. Copy it to a local register before arithmetic. */
static inline unsigned char *record_data(const Records *p) {
    return p->mapping ? p->mapping+p->origin : (unsigned char *)p->w;
}

static inline unsigned char *record_at(const Records *p, size_t j) {
    return record_data(p)+j*p->s.spans*sizeof(span);
}

static inline span record_value(const unsigned char *r, size_t index) {
    span v;
    __builtin_memcpy(&v,r+index*sizeof v,sizeof v);
    return v;
}

static inline size_t field_in(const Records *p, const unsigned char *r, size_t f) {
    size_t v = (size_t)(record_value(r,p->s.at[f]) >> p->s.shift[f]) & p->s.mask[f];
    return v == p->s.none[f] ? NONE : v;
}
static inline size_t field_of(const Records *p, size_t j, size_t f) { return field_in(p, record_at(p, j), f); }

static inline void field_room(Records *p, size_t f, size_t v) { /* field f as wide as v needs: before cores write records apart */
    if (!(v == NONE && p->s.none[f] == p->s.mask[f]) && v > p->s.mask[f] - (p->s.none[f] == p->s.mask[f])) records_widen(p, f, v);
}
static inline void field_set(Records *p, size_t j, size_t f, size_t v) { /* a value the field has room for (field_room) */
    if (v == NONE && p->s.none[f] == p->s.mask[f]) v = p->s.mask[f];
    unsigned char *at = record_at(p,j)+p->s.at[f]*sizeof(span);
    span w = record_value(at,0);
    w = (w & ~((span)p->s.mask[f] << p->s.shift[f])) | (span)v << p->s.shift[f];
    __builtin_memcpy(at,&w,sizeof w);
}
static inline void field_put(Records *p, size_t j, size_t f, size_t v) { field_room(p, f, v), field_set(p, j, f, v); }

#endif
