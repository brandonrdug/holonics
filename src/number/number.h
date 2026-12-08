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
void *room_for(void *p, u32 *cap, u32 need, size_t size);  /* room for `need` items where p held *cap, in a power of two of them */            /* a value too wide for its register */
#define HELD_ADD(z, a, b, what) (ckd_add((z), (a), (b)) ? refuse(what) : (void)0)

static inline u32 ring_on(u32 at, u32 d, Count *turns) { /* one place on round a ring of d places, its turn kept */
    if (++at < d) return at;
    count_add_small(turns, 1);
    return 0;
}

static inline u32 ring_ahead(u32 d, u32 from, u32 to) {  /* how far ahead of `from` `to` lies, counted forward round d places */
    return to >= from ? to - from : to + (d - from);
}

#endif
