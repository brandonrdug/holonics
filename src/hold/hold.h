/* hold.h: a class held across a stretch of a level's units (docs/CONCEPTS.md, Holds).
 *
 * The medium's state is the nearest past, and every symbol heard overwrites it. What a passage is about, or whose voice it is, lies
 * across more symbols than any nearest past holds. A hold keeps a class for a stretch of units: set once, and left alone by the
 * units inside it.
 *
 * Classes are split, never founded one stretch at a time: one stretch speaks of too few of its symbols for a class of its own to
 * pay, so a class founded on it describes that stretch alone. One class holds every stretch, and a class splits in two where its
 * stretches' halves disagree by more than the split costs. A symbol pays for a share of its own on each side when Pearson's
 * statistic of its 2 x 2 table (this symbol or another, this side or the other) passes the binary places of the class's count, as
 * fusion's test does; each stretch moves to the side whose shares score it better until none moves, the first sides cut by the
 * symbol whose count varies most from stretch to stretch; the split stands when what the sides score above the class passes one
 * place a stretch, to say its side, and for each paying symbol half the places of the count and one more. The stretch is as long
 * as the split that pays most, trying each length twice the last while two stretches are left; it is chosen again each time what
 * she has heard doubles. Every logarithm is a whole number, log2 to 2^-16 of a place (hold_lg). Many places of a world are held
 * apart: a stretch is one place's, and a class follows another only within a place.
 *
 * Writing holds a class across a stretch: each symbol's drive is tilted by the class's share of it over the ground's, and at a
 * stretch's end the mouth picks the next class by how often each followed the one held, in what she heard. Plain twin: a mixture
 * of unigram topics over fixed blocks, grown by divisive clustering under a description-length stop, with a Markov chain over
 * the topics of successive blocks.
 */
#ifndef HOLD_H
#define HOLD_H

#include "cores/cores.h"
#include "simplex/simplex.h"

typedef struct {
    size_t sym, num, den; /* a paying symbol's share in the class over its share in the ground, num / den */
} Tilt;

typedef struct { size_t sym, count; } GroundCount;
typedef struct { size_t own, shared; } ClassCursor;

typedef struct {
    Tilt *tilt;              /* the individually stored shares on the class's path */
    size_t n_tilt;
    size_t *by_sym;          /* the tilts in the order of their symbols: a symbol's found by halving */
    size_t rest_num, rest_den; /* every other symbol's */
    size_t unit;             /* what one unit written takes from a tilt's numerator, the class's count and one times the ground's */
    size_t held;             /* the stretches it holds */
    BitField absent;         /* paying symbols with no local count, by column of the shared table */
} Class;

typedef struct {
    size_t *seq, n, cap;
} HoldPlace;

typedef struct {
    Departures record;
    size_t site, here;
} Duration;

typedef struct {
    Duration *at;
    size_t cap;
    bool read;
} Durations;

/* A second reading of the retained places. Each row is a unit
 * (or a spelling prefix) in each coarse class and in their union.
 * The index is discarded together with the locations it reads. */
/* A class with no observations in a row needs only one zero
 * bit. Nonzero counts occupy consecutive cells in class order.
 * A mask spans as many native registers as the partition needs. */
typedef struct {
    size_t n, classes, width, used;
    span *bits;
    size_t *start, *total, *count;
} ClassRows;

void class_rows(ClassRows *v, size_t rows, size_t classes);
void class_mark(ClassRows *v, size_t row, size_t column);
void class_pack(ClassRows *v);
void class_add(ClassRows *v, size_t row, size_t column);
size_t class_count(const ClassRows *v, size_t row, size_t column);
size_t class_read(const ClassRows *v, size_t row, const size_t *weights);
void class_unfold(const ClassRows *v, size_t row, size_t *out);
void class_merge(ClassRows *v, size_t row, const ClassRows *from, size_t which);
void class_release(ClassRows *v);

typedef struct {
    size_t classes, nodes, *distinct, *total, *row, rows, *edge_tot;
    ClassRows units, through, edge, end;
} Locale;

/* A degree is total squared divided by the sum of squared counts.
 * Keep both operands for the comparison under a withdrawal. */
typedef struct {
    size_t total, squares, most;
} ContactCounts;

typedef struct {
    ContactCounts in, out;
    span left, right, bit;
    size_t offset, locked, accepted, refused;
    bool converges;
} Junction;

typedef struct {
    Junction *joint;
    size_t *lock, n, cap, *first;
    BitField start;
    size_t active, passages, pairs;
} Interfaces;

/* Addresses in the retained sequences, rebuilt before asking and never
 * extended with the question. Each location belongs to one place. */
typedef struct {
    size_t *start, *at, *length, stride, places;
    Durations *wait;             /* consecutive copies of one unit */
    Durations *lap;              /* repeated runs of several units, by period */
    size_t lap_cap;
    Locale *locale;
    Interfaces sides;
} Crossings;

typedef struct {
    size_t *seq, n_seq, seq_cap; /* the units heard at the place she is at, in order */
    size_t here;                 /* that place */
    HoldPlace *place;            /* every other place's units */
    size_t n_place, place_cap;
    size_t heard;                /* every place's units together */
    size_t grow_heard;           /* h->heard when classes last grew (transient, for defer_grow flush) */
    bool defer_grow;             /* set during bulk streaming to defer grow() until hold_grow() */
    bool grow_owed;              /* set when defer_grow skips a doubling, cleared by grow() */
    size_t part_heard;           /* heard at the last partition, before any clipping. NONE for an unknown legacy origin */
    bool old_header;             /* transient, checks the outer tag on load */
    size_t *flat, n_flat, flat_cap;         /* while the classes grow, each place's units in a region of its own, the places in
                                             * order, back to back */
    size_t *off, off_cap;                   /* where each region begins in the flat (each as long as the longest place, the flat
                                             * held 16,384 of her own place's length, which she keeps whole, and grew 8 GB) */
    size_t longest;              /* the most units a place has heard, as the classes last grew */
    size_t *lens, n_regions, lens_cap;      /* how many units each region holds */
    size_t n_sym;                /* every symbol heard is below it */
    size_t span;                 /* the stretch a class is held across: nought while no split pays */
    size_t window;               /* set by the caller: the most of each place's last units kept (nought: all), a bounded medium's,
                                  * so what the hold keeps is bounded with it (the classes grow on what is kept) */
    size_t archive_room;         /* optional explicit archive unit ceiling decoupled from concurrency (nought: lanes * window) */
    size_t archive_units, archive_end, live_lanes, retired_heard, retired_at_thin; /* transient archive accounting and concurrency-invariant measure */
    size_t whole;                /* set by the caller with a window: the place whose units are all kept (hers, where a prompt
                                  * begins and the holarchy counts from where it began) */
    Class *cls;
    GroundCount *column;     /* by increasing symbol, one ground count for all its absent occurrences */
    size_t n_columns;
    size_t n_cls;
    ClassRows trans;               /* n_cls x n_cls: how often a class's stretch followed another's */
    size_t surplus;              /* what the splits paid above their cost, in 2^-16 places */
    size_t *tried_surplus, *tried_classes, n_tried; /* as the classes last grew, each span tried (two, four, ...): what its splits
                                                     * paid above their cost and its classes (the dissection's margins) */
    Crew *crew;                  /* the cores the spans are tried on, each span on one; none: the caller alone */
    Card *card;                  /* or the card, every count, test and score of the growth on its lanes (hold_card) */
    Crossings past;
} Hold;

void hold_index(Hold *h, size_t before); /* at h->here only the first before units belong to the history */
void hold_unindex(Hold *h);
typedef struct { size_t unit, mass; } Preserved;
size_t hold_preserved(size_t n, size_t left, size_t right, size_t joint, size_t whole);
/* Last is the open separator after the n earlier units in query.
 * Leave min(n,h->span) entries of room in out. Only positive
 * allocations are returned, one for each qualifying earlier unit. */
size_t hold_returns(const Hold *h, const size_t *query, size_t n,
                    size_t last, size_t whole, Preserved *out);
void hold_exposure(Durations *d, size_t age, size_t site, bool exited); /* sites visited in order */
const Departures *hold_duration(const Hold *h, size_t unit, size_t returns);
typedef struct {
    size_t unit, seen, strongest, second;
    Agreement vote;
} Following;
typedef struct {
    size_t cut, depth, unit, from, after, weight;
} Witness;
typedef struct { size_t unit, tests, boundary, endings; } Completion;
typedef struct {
    size_t unit, last, here, count, pairs;
} Continuation;
typedef struct {
    size_t *which, *query;
    Continuation *word;
    size_t n, cap, matched, depth, which_cap, query_cap;
} Phrase;
typedef struct {
    Witness *site;
    size_t n, cap, *which, length;
    Following *arrivals;
    size_t active, total, depth;
    Agreement *votes;
    size_t vote_cap;
    Completion completion;
    size_t *deficit, *prompt, *residue, *weights, *rate, room, observations, followed, earned, stake;
    size_t ground;
    bool ready;
} Crossing;
void locale_observe(const Hold *h, Crossing *c, size_t u);
void locale_read(const Hold *h, Crossing *c);
size_t contact_degree(ContactCounts a);
bool contact_kept(ContactCounts a, size_t count);
bool contact_converges(ContactCounts in, ContactCounts out);
void contact_rates(Junction *j, size_t population, size_t occupied, size_t repeated, size_t unique);
void hold_interfaces(Hold *h);
void interfaces_free(Interfaces *v);
bool hold_wall(const Hold *h, size_t left, size_t right);
void hold_phrase(const Hold *h, Phrase *p, const size_t *recent, size_t n, size_t next);
void phrase_free(Phrase *p);
/* A missing cell at a witnessed cut. No number, operation or order
 * is attached to the names of either the inputs or the outputs. */
Completion hold_complete(const Hold *h, const size_t *query, size_t n, size_t last);
void crossing_free(Crossing *c);
/* One contest among crossings of the last unit in each historical place.
 * Only units before a crossing may choose it. */
void hold_cross(const Hold *h, Crossing *c, const size_t *query, size_t n, size_t last);
/* At the current boundary find the deepest repeated continuation.
 * The current separator, if known, is already complete. Replaying
 * a prefix after a checkpoint spends the same historical locations. */
void hold_follow(const Hold *h, Crossing *c, const size_t *past, size_t n, size_t separator);
/* The cut and at most one span of following units. The return value
 * counts transitions, so the sequence has one more unit than that. */
size_t hold_window(const Hold *h, const Witness *w, const size_t **at);
size_t hold_beyond(const Hold *h, const Witness *w); /* unit after this vote at the same place */

void hold_init(Hold *h);
void hold_grow(Hold *h);
void hold_free(Hold *h);
void hold_hear(Hold *h, size_t sym);
void hold_hear_places(Hold *h, size_t n, const size_t *place, const size_t *sym); /* batch append across sorted places */
void hold_heed(Hold *h, size_t sym); /* a symbol heard at her place as she is asked: taken in order, and nothing grows */
void hold_enter(Hold *h, size_t k); /* place k's units become the ones she hears and writes after */
void hold_partition(Hold *h, size_t lanes); /* retire the current intervals before reusing their physical lanes */
void hold_retire_place(Hold *h, size_t p, size_t live_lanes); /* retire one completed lane into archive without touching live peers */
void hold_retire_places(Hold *h, const size_t *places, size_t n, size_t live_lanes); /* batch retire + single reservoir thin */
void hold_adapt_places(Hold *h, size_t old_lanes, size_t new_lanes);
void hold_clear_precut(Hold *h); /* re-home live lanes across concurrency changes */

void hold_card(Hold *h, Card *card); /* the growth on the card, its kernels loaded: the same classes as on the cores */

/* ---- the arithmetic both media run (hold.c and hold.card.c) ------------------------------------------------------------- */

#ifdef __NVPTX__
#define HOLD_REFUSE(what) ((void)(what), __builtin_trap()) /* the launch fails, and the processor stops on it */
#else
#define HOLD_REFUSE(what) refuse(what)
#endif

enum : size_t { HOLD_FRACTION = SPAN_PLACES >> 1 >> 1 }; /* a logarithm's binary places below the point: a quarter span */

static inline size_t hold_sum(size_t a, size_t b, const char *what) {
    size_t z;
    if (ckd_add(&z, a, b)) HOLD_REFUSE(what);
    return z;
}

static inline size_t hold_product(size_t a, size_t b, const char *what) {
    size_t z;
    if (ckd_mul(&z, a, b)) HOLD_REFUSE(what);
    return z;
}

static inline size_t hold_places(size_t n) { /* the binary places n uses */
#if !defined(__NVPTX__) && (defined(__clang__) || defined(__GNUC__))
    return n ? (size_t)(SPAN_PLACES - (size_t)__builtin_clzll((unsigned long long)n)) : 0;
#else
    size_t k = 0;
    for (; n; n >>= 1) k++;
    return k;
#endif
}

static inline size_t hold_lg(size_t n) { /* log2(n) to 2^-16 of a place, a place of the fraction a squaring; n not nought */
    size_t top = hold_places(n) - 1, half = SPAN_PLACES >> 1;
    if (!(n & (n - 1))) return top << HOLD_FRACTION;
    size_t y = top >= half - 1 ? n >> (top - (half - 1)) : n << ((half - 1) - top), r = top << HOLD_FRACTION;
    for (size_t i = 0; i < HOLD_FRACTION; i++) {
        y = (y * y) >> (half - 1);
        if (y >> half) y >>= 1, r |= (size_t)1 << (HOLD_FRACTION - 1 - i);
    }
    return r;
}

/* A log ratio lg(a) - lg(b), held as which way it goes and how far: up or down, the other nought. */
typedef struct {
    size_t up, down;
} Ratio;

static inline Ratio hold_ratio_of(size_t a, size_t b) {
    size_t la = hold_lg(a), lb = hold_lg(b);
    return la >= lb ? (Ratio){la - lb, 0} : (Ratio){0, lb - la};
}

/* The card's operands for the growth's kernels (hold.c and hold.card.c): addresses on the card, and the numbers a node holds. A
 * length's stretches are kept as their symbols in increasing order, each with its count: stretch r's in slots r cap on, len[r]
 * of them; the next length's are the merges of two neighbours. */
typedef struct {
    size_t seq, sym, cnt, len, cap, sym2, cnt2, len2, red;
    size_t rows, n_rows, side, width, lanes, sided, want, squares, into;
    size_t n, nl, nr, sq, pay, wl, wr, scl, scr, sy, n_sy, zero_all;
    size_t N, NL, NR, at_places, k, n_k, rest_l_up, rest_l_down, rest_r_up, rest_r_down;
    size_t g_nl, g_nr, g_pay;
} HoldOps;

enum { HOLD_WIDTH, HOLD_SPREAD, HOLD_SEED, HOLD_PAY, HOLD_PN, HOLD_PNL, HOLD_PNR, HOLD_REDUCED }; /* the reductions' cells */

extern const CardLane hold_lanes[];

/* A symbol's tilt in class c: its share there over its share in the ground, num / den. */
void hold_ratio(const Hold *h, size_t c, size_t sym, size_t *num, size_t *den);

/* A port's tilt in a stretch written under class c, to 2^-16: what the class still expects of its unit in the stretch, its share
 * times the stretch less one unit for each of the `drawn` it has written there, over the ground's share; and never below the
 * lesser of the class's share and the ground's, times the stretch. Spent, a unit the class favours falls to the ground's share
 * and one it shuns keeps its own; a symbol paying for no share of its own is drawn from the rest and keeps its tilt. */
size_t hold_bag(const Hold *h, size_t c, size_t sym, size_t drawn);
bool hold_pays(const Hold *h, size_t c, size_t sym); /* whether the symbol has a share of its own in class c */
/* A zero cursor begins an ordered walk over all the shares. Each
 * numerator and denominator is returned in its original scale. */
bool hold_member(const Hold *h, size_t c, ClassCursor *cursor, Tilt *out);
size_t hold_full_bag(const Hold *h, Tilt t); /* a collected share before its first draw */
size_t hold_members(const Class *k);         /* individually stored and shared together */

/* The class that scores the n units heard last best above the ground (the first of the best). */
size_t hold_begin(const Hold *h, const size_t *recent, size_t n);

/* At a stretch's end: the next class, picked by the mouth's carried remainder as a junction deals (Witten and Bell): how often
 * each followed the held one, and as many more as classes did shared as the classes hold stretches (all so where none followed). */
size_t hold_next(const Hold *h, Simplex *mouth, size_t held);

/* The hold written to f between growths, and read back into a hold made by hold_init: hearing on from it is hearing on without it. */
void hold_save(const Hold *h, void *file); /* a FILE * */
void hold_load(Hold *h, void *file); /* a FILE * */

#endif
