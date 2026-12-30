/* ring.h: state that turns, and a class held across a whole turn (docs/CONCEPTS.md, Rings).
 *
 * The medium's state is a window: every symbol sets it. A ring is state that turns. It is a circular line of d places with a head:
 * each time it is turned the head leaves the symbol of that moment at its place and moves on, so what lies under the head is the
 * symbol it took one turn ago, and the head's place is the ring's phase. The first ring is turned by every symbol and each ring
 * after it by the carry of the one before, so the phases together are a number in mixed radix: the place in a whole turn of all.
 *
 * No period is given. Every period from one up is tried at once: a period tried counts each symbol at its phase and at the place
 * the kept rings already give. What a table of counts costs is the places it would have taken to say its symbols one by one, each
 * by the counts before it and one more for every kind: lg (t + K - 1)! - lg (K - 1)! - sum lg c! for a cell of t symbols of K
 * kinds, which charges a table for its cells without a cost being named. A period is kept when its table says what it counted in
 * fewer places than the same counts without the phase, by more than it takes to name it: the places of how many periods are tried
 * and of how much she has heard. The period that saves most is kept, each time what she has heard doubles, and the periods tried
 * grow with what she has heard. A ring of one place has one phase and saves nothing; a ring whose period is a multiple of the true
 * one knows no more and has more cells; so the true one is kept.
 *
 * A figure is a class of whole turns, held across a turn: set at the carry of the last ring and left alone by every symbol inside
 * it. Each figure scores the turn being heard symbol by symbol; a figure not yet founded stands beside them with the ground's shares;
 * at the carry the turn joins the figure that scored it best. A symbol's share under a figure is its counts at (figure, place, what
 * the rings hold there and the symbol before), and below that the junction of its two parents, (figure, place) and (place, what the
 * rings hold and the symbol before), with (place) divided out. Hearing mixes the figures by what each has scored so far, and the
 * mouth's carried remainder takes each symbol by that mixture; writing, the same remainder picks one figure at the carry by how many
 * what each is given, and it is held for the turn. Plain twin: a mixture of templates over a raster (Bernoulli mixtures fitted in
 * one pass with hard assignment) with a causal neighbourhood.
 *
 * A ring kept among whole turns that figures already hold is weighed against them: it lengthens the turn, and the figures start
 * again over the longer one, only where its phase saves more a symbol than the figures do over the ground. Else it is kept above
 * the turn. The rings above turn on each whole turn, and what a figure is given before a turn is its share of the turns held at
 * that place of the rings above, over its share of all turns, a figure not yet founded counted as one turn.
 *
 * The card. The counts lie on the card (or on the processor standing in for it), and a whole turn is scored there at its carry:
 * a lane a figure runs the turn's symbols through that figure's shares, each figure on its own, its weight a mantissa in a span's
 * upper half and how many quarter spans it has been moved up; then a lane a symbol lines the figures' weights up and sums the
 * mixture's drive; then a lane a symbol adds the turn's counts to the figure it joined and to the ground. The processor keeps the
 * rings, takes each symbol into the mouth by its drive, and writes.
 */
#ifndef RING_H
#define RING_H

#include "card/card.h"
#include <stdatomic.h>
#include "hold/hold.h"
#include "simplex/simplex.h"
#include "transport/membrane.h"

typedef struct { size_t *at, n, cap; } Factorials; /* lg n!, the sum of hold_lg(i) for i to n, as far as it has been asked */

typedef struct {
    size_t period, at; /* its places, and the one under the head */
    size_t *line;      /* the symbol it took at each place when it last turned there (a ring above the turn keeps none) */
    size_t kept_at;    /* how much she had heard when it was kept */
} Ring;

typedef struct {
    size_t period, at, n; /* a period tried: its phase, and the symbols it has counted */
    size_t *count;        /* by (phase, the kept rings' place, kind) */
} Tried;

typedef struct { size_t *sym, *n, len, cap; } Named; /* symbols that are none of the rings' kinds, and how often each */

typedef struct {
    size_t held;          /* the turns it holds */
    size_t *held_at;      /* and how many at each place of the rings above */
    size_t weight, moves; /* what it is given before a turn: a mantissa, and how many quarter spans it has been moved up */
    Named before, after;  /* the symbols its turns began after, and those that followed them at once (names) */
    size_t then;          /* and how many of its turns she heard a pixel follow at once */
    size_t grade_mask;    /* bitmask of distinct sensory level-counts (grades) observed in turns joining this figure */
} Figure;

typedef struct {
    size_t place, context, kind; /* a symbol of the turn being heard: where it fell, what the rings held there, and what it was */
    size_t coarse;               /* and, centred, the coarse zone about the turn's centre its place falls in */
} Met;

typedef struct { size_t upper, began, after, then; } Waiting; /* a whole turn heard and not yet scored: the place of the rings
                                       * above, the symbol it began after and the one that followed it (NONE: none), and whether a pixel followed */

/* The card's operands for the figures' kernels (ring.c and ring.card.c): addresses on the card, and the turn's numbers. */
typedef struct {
    size_t kinds, places, contexts, n_turn, n_figure, batch, group; /* a turn's symbols; the turns scored or counted at once; the
                                                               * figures summed a lane, the least whose square is past them all */
    size_t bands, digits, band_contexts; /* a kind's bands; the symbols a context holds; the contexts a band reads them in */
    size_t ringed;                       /* by node, a binary place each: the figures hold that band */
    size_t turn;                    /* the turns heard, a Met a symbol */
    size_t g_place, g_context;      /* the ground's counts by (place, kind) and by (place, context, kind) */
    size_t f_place, f_context;      /* the figures', a figure after another */
    size_t g_coarse, f_coarse, zones_c; /* centred: the ground's and the figures' counts by (coarse zone, kind), and the coarse zones
                                     * (nought: not centred) */
    size_t weight, fin;             /* by (turn, figure), the unfounded one's last: its weight before the turn and after it, a
                                     * mantissa and its moves */
    size_t share, below, whole;     /* by (symbol, figure, turn): its share of the kind heard, of those below it, and of all */
    size_t mantissa, moves;         /* and its weight before that symbol */
    size_t drive, ground;           /* by turn and symbol: the mixture's drive below the kind heard, of it and of all; the ground's */
    size_t part, parts;             /* by (symbol, group, turn): the least moves of a group of figures, and its part of the drives */
    size_t chosen;                  /* by turn: the figure it joined */
    size_t figures;                 /* by figure lane, the figure whose counts it reads (nought: the lane's own) */
    size_t pools, p_place, p_context, p_coarse; /* by_name: the names' pools (nought: none), a pool after another, each a figure's
                                     * counts of every turn begun after one name, beneath that name's figures and above the ground */
    size_t f_pool, t_pool;          /* by figure, its name's pool (NONE: the ground); by turn, the pool of the name it began after */
} RingOps;

extern const CardLane ring_lanes[];

/* A return to a band. The last symbol is the ordinary cue. A preceding
 * symbol and the age outside the band have to earn their refinements. */
typedef struct {
    Tube total, *after, *age;
    size_t after_cap, age_cap;
    Ratio pair_saving, age_saving;
} EntryClock;

/* A second reading of a completed turn. No preceding name, following
 * name or figure prior is passed to read. A true return asks the figures
 * for a prediction with their preceding name withheld as well. */
typedef struct {
    void *self;
    bool (*read)(void *self, const Met *raw, size_t n, size_t period, bool learn);
    void (*answer)(void *self, size_t sym, size_t prediction, bool learn);
    bool (*share)(void *self, size_t *mass, size_t alphabet, size_t unsupported);
    void (*coverage)(void *self, size_t unsupported); /* blind trial, before the new turn joins */
} TurnReader;

typedef struct Rings {
    TurnReader peer;
    Membrane *membrane;
    bool reading;
    size_t predicted, unsupported;
    size_t kinds, first;         /* the kinds a symbol can be; as a knower, the medium's symbols first to first + kinds - 1 are they */
    Simplex *mouth;              /* whose carried remainder takes what she hears under the figures and picks what she writes */
    Card *card;                  /* where the counts lie and a turn is scored; the processor standing in where none was given */
    bool stands_in;
    Ring *ring;                  /* the rings of the turn */
    size_t n_ring, ring_cap;
    Ring *above;                 /* the rings kept above it: their phases deal the figures */
    size_t n_above, above_cap;
    Tried *tried;                /* period i + 1 at i */
    size_t n_tried, tried_cap;
    size_t heard, ticks, last;   /* symbols heard; turns of what would turn the next ring, since a ring was last kept; the last symbol */
    size_t root;                 /* the whole square root the periods tried are held under */
    Factorials factorial;        /* lg n!, as far as it has been asked */
    size_t places, contexts;     /* a whole turn's places, and the contexts a place can be met in */
    size_t bands, nodes, band_contexts; /* a kind's bands, the nodes of the tree of bands, and the contexts a band reads */
    size_t ringed;               /* by node, a binary place each: the figures hold that band (the coarse one, once a ring is kept on it) */
    bool unpaired;               /* an explicitly unnamed exposure carries no evidence of a name before it */
    bool unnamed;                /* set by the caller while no name is heard with the turns (shown and taught in turn): a turn joins
                                  * the figure that scored it best, as a turn with no name does, founding one only where none beat
                                  * the ground */
    bool fine;                   /* set by the caller: the figures hold the band below the coarse one too, reading contexts at their own */
    Figure *figure;
    size_t n_figure, figure_cap;
    size_t fresh, fresh_moves;   /* what a figure not yet founded is given before a turn */
    Met *turn;                   /* the turn being heard */
    size_t n_turn, turn_cap;
    /* Heard in order with nothing told or said of it (unsaid), whole turns wait and are scored a batch a launch against the
     * figures as they stand: as many as have closed since a figure was last founded, and no more than a figure holds on the
     * whole. A turn that founds one ends the batch, and those after it wait to be scored again. */
    Met *waiting, *as_heard;     /* zoned: each turn moved to its centre, and as heard (about the middle) */
    Waiting *wait;
    size_t n_wait, wait_cap, waiting_cap, as_heard_cap, turns, since_founded;
    bool wait_closed;            /* the last turn waiting has just closed: what follows it is its */
    bool whole;                  /* the turn being heard began at its first place */
    size_t code, ground_code, scored; /* what the symbols heard under the figures cost, and under the ground alone, in 2^-16
                                  * places, and how many they were, since the figures last began */
    RingOps on;                  /* the counts and a turn's room on the card */
    size_t laid;                 /* the figures whose counts are laid there */
    size_t *back, back_cap;      /* what comes back from the card: a turn's drives, or the counts she writes from */
    size_t *zeros, zeros_cap;
    /* As a knower (rings_knower): the counts mirrored on the cores, the weights as the turn is heard or said, each figure's
     * shares where she is, and the figure held for the turn she is saying (NONE: none). */
    bool knows;
    size_t *k_place, *k_context, *kf_place, *kf_context, kf_cap;
    size_t *live, live_cap, *q, q_cap, saying;
    /* Names: the symbol heard last where it was none of the rings' kinds, the figure the turn just closed joined (or she just
     * said), the symbol the turn being heard began after (NONE: none); what each figure scored the turn that closed; and by
     * such symbol, how often it was heard and how often a whole turn began right after it. */
    size_t other, closed, began;
    bool heard_close;            /* the turn that closed was heard, not said */
    bool undealt;                /* a symbol that is no pixel was heard since the figures were last dealt */
    bool q_said;                 /* each figure's shares (q) as her saying left them this moment, for her hearing to step on */
    Crew *crew;                  /* the cores the figures' shares are read on at her place (none: the caller alone) */
    struct RingBase *base; size_t base_cap; /* the shared branches at one position */
    size_t *rooms, rooms_cap;    /* a core's room each for them */
    bool unsaid;                 /* set by the caller: what is heard is neither told nor said, so the figures are not mixed symbol
                                  * by symbol; what they learn, scored of the whole turn, is the same (a world heard in order
                                  * beside the card) */
    bool deferred;               /* only the card's counts are live */
    bool card_only;              /* bulk hearings or a read through the processor's own mapping */
    size_t *ended, ended_n, ended_cap;
    bool timed, relative;
    Simplex *boundary;            /* the medium at the crossing, only while a single place is active */
    struct Cadence *entry;       /* optional shared clock on the approaches to this band */
    bool origin;                  /* a visit to the band has been observed since the last rest */
    bool composed;                /* the latest cue was produced during this writing */
    size_t gap, prior, pre, n_clocks;
    EntryClock *clock;
    size_t *o_seen, *o_began, o_cap, others, cut; /* and how many such symbols were heard, and how many cut a turn short */
    size_t runs, best_was;   /* the runs of kinds that another symbol ended; the period that saved most at the doubling before */
    bool in_run;
    size_t length, common, shortest, complete; /* observed durations between exterior symbols */
    /* The rings that name (rings_name): a tier of their own over the same rings, a figure a name, each turn joining the figure of
     * the symbol it began after (by_name), and a figure's cell counted at a zone about the turn's own centre (zoned), not at its
     * place, so a figure moved is the same figure. Along each ring the zone is the place less the centre in steps of two to the
     * binary places of an eighth of the period (4 of 28), the centre the mean place of the turn weighed by its kinds (a pixel's
     * grey). A whole turn heard is counted, and a turn heeded or said is named, at zones about its own centre; inside a turn,
     * about the middle of the rings. The tier keeps no ring of its own: it takes each ring the rings that own it keep (follows).
     * As a knower the rings say what follows a whole turn from the tier, and inside a turn from their own figures of whole turns
     * at each place: one figure a name draws blocks, its name's turns averaged at coarse zones (December 15, Neon's Phase B2:
     * these were two rings, each finding its own). */
    /* Zoned, a turn is scored by each figure in two frames, moved to its centre and as heard, and counted in the one its figure
     * codes it shorter (as heard where they tie); a figure is founded as its first turn was heard. A written digit moved is the same
     * digit, and a sound keeps where it lies among the bands (December 17, the whole rung: moved alone named 477 of the 500 written
     * and 305 of the 500 spoken, as heard alone 472 and 343, both 489 and 341; the frame of a new figure taken from the ground, 479
     * and 303, every spoken turn then joining moved). */
    bool centred;                /* set by the caller before it is laid: one set of figures, several a name, each turn joining the
                                  * one of its name that scored it best (or founding one), its cells at a fine place and a coarse
                                  * zone about the turn's own centre, the fine backing off to the coarse, in the context of the four
                                  * neighbours already heard (left, above-left, above, above-right); inside a turn, about the middle
                                  * (December 15, Fable's plan, work 2) */
    size_t zones_c;              /* the coarse zones (centred) */
    size_t *k_coarse, *kf_coarse; /* their counts on the cores' mirror: the ground's, the figures' */
    size_t upleft;               /* the symbol the first ring's head passed last: above-left of the next place (centred) */
    bool zoned, by_name, follows;
    struct Rings *names;         /* the tier that names, where they name */
    size_t zones;                /* the cells' places: the zones, or the turn's places where not zoned */
    Met *heeded, *heeded_as;     /* a turn being heeded, kept to be named at zones about its centre and as heard, and the weights
                                  * it was dealt */
    size_t heeded_cap, heeded_as_cap, *heed_w, heed_w_cap;
    size_t *framed, framed_cap;  /* zoned: what each figure scored a batch's turns at, moved or as heard, the better (moved: 1) */
    size_t *pool_of, n_pool, pools_laid; /* by_name: by symbol, the pool of the turns begun after it (NONE: none); the pools, and
                                  * those laid on the card */
    size_t *f_pools, f_pools_cap, *t_pools, t_pools_cap; /* a launch's: each figure's pool, each turn's */
    /* A question asked apart (a process forked from hers, which cannot reach the card): its whole turns heeded are scored where
     * the card is, as rings_named would score them here (fin: each figure's weight after the turn, the unfounded one's last). */
    void (*apart)(void *ctx, const Met *as_heard, const Met *moved, const size_t *w, size_t *fin);
    void *apart_ctx;
    bool naming;                 /* a turn heeded being named: each figure scored over its name's pool (the figures learn over the
                                  * ground: over the pools fewer were founded, 303 against 328 on the whole rung, and the written
                                  * lost their styles, 478 named against 489) */
} Rings;

void ring_io_words(Io *io, size_t **at, size_t n, size_t *cap);
void ring_io_atomic(Io *io, _Atomic(size_t) *x);
size_t ring_said(Factorials *f, const size_t *count, size_t kinds);

void rings_init(Rings *r, size_t kinds, Simplex *mouth, Card *card); /* card NULL: the processor stands in */
void rings_name(Rings *r); /* the rings name too, a tier over the same rings (above): before they are laid as a knower */
void rings_free(Rings *r);
void rings_surface(Rings *r, Card *card); /* the counts moved to another card (NULL: the processor standing in), as they stand */

/* One symbol of the world: every period tried counts it, the rings turn, a whole turn closed is scored and joins its figure, and
 * when what she has heard doubles the period that saves most is kept. */
void rings_hear(Rings *r, size_t sym);
void rings_settle(Rings *r); /* every turn waiting scored and joined: to be called once the world heard unsaid has been heard */
void rings_defer(Rings *r);   /* unsaid, on their own card: let the figures' host mirror go */
void rings_restore(Rings *r); /* when both hearings have ended, before speaking or saving */
/* The rings written whole (io->out) or read back into rings made as they were (rings_init, the caller's fields set): their rings,
 * tries, figures, names and the turn being heard, the counts on the card brought back for it and laid again where they are read.
 * No turn may wait to be scored (rings_settle first). */
void rings_io(Io *io, Rings *r);

size_t rings_places(const Rings *r); /* a whole turn's places */
size_t rings_figures_octets(const Rings *r); /* what the figures' cells hold on the card, in octets */
size_t rings_place(const Rings *r);  /* the place she is at in it */

/* A whole turn of her own into out (room for rings_places): the mouth picks a figure by what each is given, and it is held for
 * the turn. Returns how many symbols she wrote: the places, or nought while there is no figure. */
size_t rings_write(Rings *r, size_t *out);

/* The rings as a knower of a medium's symbols (simplex.h, Knower). The figures score a whole turn at its carry, each symbol by
 * the weights the symbols before it left; the same weights kept as the turn is heard are what the figures know before each
 * symbol comes. Their mixture's share of every kind at this place is the saying, a share of its own beside the contexts and no
 * tilt on them: the figures' shares already count the symbol before, as the contexts do. Her own symbol
 * turns the rings and steps the weights and nothing is counted; one figure is held for a turn she says, picked by the rings'
 * mouth when she begins and at each carry, as when the rings write. A new prompt deals the figures afresh and leaves the rings
 * where they stand: a ring has no first place to go back to. The counts are mirrored on the cores as each turn joins its figure,
 * so it says beside a card as beside the processor standing in.
 *
 * Names. A symbol that is none of the rings' kinds does not turn them. It rests the kept ones: a raster comes as pixels on end,
 * and what follows such a symbol begins a turn at its first place, a turn cut short let go (so a ring's phase, which has no first
 * place of its own, takes one from the text beside the raster). And it is heard: each figure counts the symbol its turns began
 * after and the symbol that followed them at once, and each such symbol how often a turn began after it. A symbol heard just
 * before a turn deals the figures by the turns that began after it. When a turn she heard has closed, every figure says which
 * symbols follow by what it scored of the whole turn, and a pixel only as often as one followed; when she said the turn, the
 * figure she held says it. After a symbol that is no pixel the rings say a pixel as often as a turn began after it. The state
 * says which of the three sayings it is (0 inside a turn, 1 after one, 2 after another symbol), a tube each. */
Knower rings_knower(Rings *r);
void rings_follow(Rings *r, size_t sym);
void rings_rest(Rings *r);
void rings_other(Rings *r, size_t sym, bool learns); /* a symbol that is none of the rings' kinds, heard (learns) or her own */
/* A symbol of the world heeded as she is asked: the weights step and the rings turn as when she hears, and a whole turn closed
 * is named by what each figure scored of it and joins none; nothing is counted. The heeding knower (rings_knower). */
void rings_heed(Rings *r, size_t sym);
/* A whole turn heeded, named: scored by every figure as heard and moved to its centre from the weights it was dealt (w), each
 * figure's the better (fin: (figures + 1) * 2, the unfounded one's last). Zoned. */
/* Add the distribution of exits from F scored figures to an initially
 * empty non-band alphabet. With F zero, the one figure held names it.
 * Returns their total claimed share of a turn. */
size_t rings_exits(const Rings *r, const size_t *fin, size_t F, size_t *mass, size_t n_sym);
/* Counts of turns with the present kind of beginning. A figure
 * certifies at least max(0, exits + this count - held) joint events. */
size_t rings_beginnings(const Rings *r, const Figure *f);
void rings_named(Rings *r, const Met *as_heard, const Met *moved, const size_t *w, size_t *fin);

/* The rings' second saying, a knower of its own told after rings_knower: whether one of the rings' kinds may come next or another
 * symbol, as a tilt for the door, nought for the kind of symbol that cannot come where she stands and one for the other. Which
 * pixel and which name are matters of degree and are lent as shares; that a name comes when a turn has closed, and none inside
 * a turn, is not. It forbids only what her counts have never seen: another symbol inside a turn where none ever cut one short;
 * a pixel after a turn where none ever followed a turn of any figure that could be it, or another symbol where none did.
 * Else it says nothing, and nothing after a symbol that is no pixel: the contexts hold that symbol and know what follows
 * it, and in a text that is every moment. It hears nothing itself: the rings it speaks for are heard as the knower before it. */
Knower rings_gate(Rings *r);

/* ---- counters ------------------------------------------------------------------------------------------------------------ */

/* State that holds a count. A counter is a pair of kinds: one raises it and the other lowers it. Its level is which half of the
 * pair is left when the two have met, and how many: no sign, a half. Every pair of kinds is a counter from the start, and each
 * keeps the most it has stood above its start and below, at any place; its span is their sum. A pair is tried, its table of
 * counts by (level, kind) kept, while its span is within the binary places of what the place that has heard most has heard and
 * both its kinds have been heard at one place as often as those places squared (where a level could wander as far): a pair that balances stays within its nesting, and one that does not wanders as the root of its count. A
 * pair tried is kept by the rings' law: when its table says what it counted in fewer places than the same counts without the
 * level, by more than it takes to name it. Twin: the depth of a Dyck language's counter, found by a test of boundedness.
 *
 * The kept pairs share one word: what is open, the innermost last. A pair's lesser kind opens a letter and its greater closes it.
 * A closer closes the last letter of its pair that is open, and the letters above that one were never closed; a closer with no
 * letter of its own leaves the word alone, so nothing said after it is read against it. (The marks' own algebra: an opener then
 * its closer is nothing, and a closer then an opener is not. Twin: the polycyclic monoid, a pushdown's stack.) A pair's level
 * alone drifts: one opener never closed, and every level after it is one too many. So a letter is let go when the odds pass even
 * that it will never close: when, of its pair's letters, those that closed after lasting as many binary places are no more than
 * those that never closed. A closer that finds its letter let go takes it back, and that letter is counted as lasting one place
 * more than it had when it was let go, at most: a record is raised a place at a time, so one closer far away cannot make every
 * later letter wait as long. The word's counts are by (the innermost letter, kind), nothing open first, and are laid anew when a
 * pair joins the word. */
typedef struct {
    size_t *table;           /* while tried: counts by (level, kind), its start and above first, then below */
    size_t counted, kept_at; /* the symbols its table holds; how much she had heard when it was kept, nought while it is not */
} Counter;

typedef struct {
    size_t letter, opened; /* a letter of the word: which, and the place's clock when it was said */
} Open;

typedef struct {
    size_t opened, places; /* a letter let go: when it was said, and the binary places it had lasted */
} Gone;

typedef struct {
    Gone *at;
    size_t n, cap;
} Graves; /* a letter's let go at a place, the last one last */

typedef struct {
    size_t pair;                        /* the kept pair it is */
    size_t lasted[SPAN_PLACES + 1 + 1]; /* how many of its letters closed after lasting each count of binary places */
    size_t gone, let_go_at;             /* its letters never closed; the places one lasts before it is let go */
} Letter;

/* A place's word. A pair's level there is how often its lesser kind was heard there since the place last rested less how often
 * its greater was, which half is left and how many: each kind's count is the place's, and nothing of the 2^16 pairs is. */
typedef struct {
    size_t *at;                 /* by kind: how often heard here since a rest */
    Open *word;                 /* what is open, the innermost last */
    size_t n_word, word_cap;
    Graves *grave;              /* by letter */
    size_t n_grave;
    size_t clock;               /* the symbols heard here: how long a letter lasts is told by it */
} Word;

typedef struct {
    size_t kinds, heard, bound; /* the bound: the binary places of what she had heard when the tables were last laid */
    size_t first, banded;       /* one observed event for the counter, interior odds left to the turn */
    size_t *count;              /* how often each kind was heard */
    Counter *pair;              /* by (lesser kind, greater kind): the lesser raises it */
    size_t *ahead, *level;      /* by (kind, other kind): the most the kind's count has passed the other's at a place (a pair's rise
                                 * is its lesser kind's, its fall its greater's), and the most it has been while not past it (a
                                 * pair's most, the more of its two): a kind's row read at once as it is heard, every other kind
                                 * beside it */
    size_t *tried, n_tried, tried_cap; /* the pairs whose tables were laid */
    Factorials factorial;
    Letter *letter;             /* the kept pairs that share the word, in the order kept */
    size_t n_letters, letters_cap;
    size_t *opens, *shuts;      /* by kind: one more than the letter it opens, or closes; nought for neither */
    Word *place;                /* each place's word; `here` the one heard, followed and told */
    size_t n_place, here, longest; /* and the most symbols one place has heard: a level wanders as the root of its place's */
    size_t *rows;               /* counts by (the innermost letter, nothing open first; kind) */
    size_t let_go, taken_back, seen_through, alone; /* letters let go and taken back, letters a closer saw through, closers alone */
    size_t *tilts, tilts_heard; /* the tilts under each row, as she had heard tilts_heard (one on) when they were found: every
                                 * place in a row is told the same until she hears again */
    bool *tilted;
    /* Read beside them (counters_letter_as): by kind, what they had heard when it became a letter's opener, or closer (nought:
     * never); what they had heard at the last doubling weighed, set as it ends; whether they hear on a thread of their own now,
     * and whether a reader asks of them as of what it has heard (set by the caller, before they first hear beside) */
    _Atomic(size_t) *opened_at, *closed_at;
    atomic_size_t weighed;
    atomic_bool beside;
    bool as_of;
} Counters;

void counters_init(Counters *c, size_t kinds);
size_t counters_reach(const Counters *c, size_t a, size_t b); /* the pair a b (a below b): how far it has stood above and below */
void counters_free(Counters *c);
void counters_hear(Counters *c, size_t sym);
void counters_follow(Counters *c, size_t sym); /* a symbol she wrote: the levels and the word move, and nothing is counted or let go */
void counters_rest(Counters *c);               /* a new prompt: every pair at its start and nothing open */
void counters_enter(Counters *c, size_t k);    /* place k's word becomes the one heard, followed and told */

/* The word's row: nought with nothing open, else one more than the innermost letter. */
size_t counters_innermost(const Counters *c);
size_t counters_guard(const Counters *c, size_t sym);
/* A kind's letter, 1 an opener, 2 a closer, nought none: as they are, or (as_of set) as they were once they had heard `heard`,
 * waiting while they hear beside and have not yet weighed that much. A reader on another thread so sees the same letters
 * however far they have got (December 16: the binder read them at its doublings as the counters stood, and a busy machine
 * changed her rows). */
size_t counters_letter_as(Counters *c, size_t sym, size_t heard);

/* Every kind's tilt under the word, to 2^-16, into tilt (room for the kinds): its share after the innermost letter over its
 * share after any. A closer whose letter is not the innermost has next to no share, and the innermost letter's closer more than
 * its own. One, for every kind, while no pair is kept. */
void counters_tilts(const Counters *c, size_t *tilt);
/* The counters written whole, or read back into counters made with the same kinds (counters_init). */
void counters_io(Io *io, Counters *c);

/* ---- steps --------------------------------------------------------------------------------------------------------------- */

/* State that kinds step. A counter is a state two kinds move, one each way; a ring is one every symbol moves by one. Here every
 * kind has a step of its own on one line, and a step is rigid: the same wherever the state stands. So one hearing of a kind's
 * step fixes it for every state, which a context that has to be heard itself cannot do.
 *
 * The steps are not tried one by one, for every kind has its own: they are solved. A try names a kind that rests the state and a
 * kind after which the world says where it is. Between two rests, what is heard before the second kind is a history and what
 * follows it is a label, and the try claims one equation a stretch: the history's steps are the label's. A kind's step is by its
 * place: how far it stands before the next boundary of the try. So a numeral is the sum of its digits' steps, a digit worth more
 * the further it stands from the numeral's end, and a numeral never heard still has a place. The equations are kept in echelon on
 * a ring of 2^61 - 1 places (that many has no factor, so every place but nought has an inverse); a stretch heard for the first
 * time whose equation the others already give was foretold (a sum the other way round is one).
 *
 * One line cannot hold two conventions: a sum and a product of the same two kinds would put two labels at one place. So a try may
 * have a third kind, a mark, that says which line: only the stretches whose history holds the mark are its, and the kinds before
 * the mark and after it have steps of their own. And a try says how it reads a label: whole, as one name with a place of its own
 * (a product's answers are such: their places are not the sums of their digits'); by its places; or by its places with one kind
 * that turns the kinds after it (a minus before a numeral).
 *
 * A try is kept when what it foretold, each label the places it takes to say one of the labels heard, is more than its name and
 * what it got wrong, each label a half span (what its tell put on the kind it said above every other), and no two labels heard
 * stand at one place. Where two do, it is mended by the one line to blame: a line no other line's equation leans on, without which
 * no two labels stand at one place and the others name another label at its history. That line's label it got wrong, and its
 * equations are solved again without it; one line is mended between two doublings. A kept try does not learn a label that would
 * put two at one place: it got that label wrong. A try ends when its equations pass the binary places of what she has heard,
 * squared, or two labels stand at one place with no one line to blame, or, kept, when what it got wrong passes what it foretold
 * less its name. A stretch longer than the places is passed over, and what is heard past the places squared since a kind is no
 * stretch of it. A rest and a reveal learn from a stretch only inside a run: where more of the rest's stretches in a row than
 * the places have each held the reveal exactly once. A school is such a run and a text is not, so nearly nothing is tried in
 * prose and code, and what a pair learned in a school is kept when the school gives way to a text. A rest and a reveal are
 * tried no more once their stretches pass the places squared with no living try of theirs kept or having foretold more than
 * the places. A kept try says what comes next: the label at the history's place, one heard or, where labels are read by their
 * places, one built, the shortest first, from the kinds heard at each place from the right of any label. A reading with a turn
 * learns every stretch of its mark, a label without the turn read by its places, and is weighed by the labels that hold its
 * turn alone. A code she holds is read in another order too, which needs no school: a difference is the sum she has solved read
 * with its label at the first place, the history before the mark (or after it) at the last, and a quotient is the ring's own
 * product read so. A mark in a stretch whose rest has a kept reading by places, with digits found, gets those four tries; a try
 * holds no equations and checks each line on the ring, each once; a wrong label ends it where its wrongs times the places pass
 * what it foretold; and it is kept at the line, not at a doubling, when what it foretold, each label the places one of the
 * code's labels takes, passes its name (the places of the kinds, two for the code and the order, and the places of what she
 * has heard) and no kept reading of its mark has foretold as much. A kept try is seldom wrong, so what it says is written outright. Twin: a weighted automaton over the integers; a
 * linear code's syndrome, by elimination over a prime field, its errors found as a code's are, by the one line that alone
 * carries the syndrome. */
enum { RING_PLACES = 61 };
enum { STEP_BEFORE, STEP_AFTER, LABEL_PLAIN, LABEL_TURNED, LABEL_UNTURNED, LABEL_WHOLE, STEP_SEGMENTS }; /* a column's segment: a
        * history before its mark (or all of it) and after it; a label with no turn in it, after its turn and before it; a label
        * read whole, its place the label's number */
enum { READ_PRODUCT_AFTER, READ_SUM_AFTER, READ_PRODUCT_BEFORE, READ_SUM_BEFORE, READ_PRODUCT, READ_WHOLE, READ_PLACED, READ_TURNED };
/* How a try reads a label: as a code she holds read in another order (the product's or the sum's first place, the history after
 * the mark or before it at the last); as the product of the worths before and after its mark; whole; by its places;
 * READ_TURNED and a kind more: by its places, turned after that kind. */

typedef struct {
    size_t col; /* a place from the right, a segment and a kind (steps_column) */
    span val;   /* how much of it, on the ring; never nought */
} Term;

typedef struct {
    Term *term; /* in increasing columns */
    size_t n, cap;
    struct SharedRow *source; /* only an immutable equation can have another owner */
} Vector;

typedef struct {
    size_t *sym, n; /* a stretch heard */
} Passage;

typedef struct { size_t *sym, n, cap; } Said; /* a label a try named */
typedef struct { size_t *at, n, cap; } Locations; /* indices in a single speaking place's line */

typedef struct {
    size_t rest, reveal, mark, read; /* the mark: a kind, or as many as the kinds for none */
    size_t **label, *label_n, n_labels, labels_cap; /* the labels heard, in the order first heard */
    Vector *row; /* the equations in echelon, by increasing first column, that column's value one */
    size_t n_rows, rows_cap;
    size_t foretold, kept_at, wrong; /* the labels it foretold and the labels it got wrong */
    Tube *returns;                  /* observed next symbols, by width of label prefix */
    size_t n_returns;
    bool code;                      /* derived before the places separate */
    Passage *wrongs;                  /* the stretches whose labels it got wrong, which it does not learn */
    size_t n_wrongs, wrongs_cap;
    Passage *seen;                    /* a reading in another order: the stretches it has checked, each once */
    size_t n_seen, seen_cap;
    Said answer;                      /* the label it last named in learning */
    size_t version;                   /* how often it has learned: a place's memory of what it named is of the try as it stands */
    size_t *worth, n_worth, worth_cap, worth_rows; /* the worths read off its columns as they stood at worth_rows (one on): (column
                                                    * and way, worth) pairs in order */
    size_t digit_rows, nought, one, base, *digit; /* a placed reading's numerals as its equations gave them when they were
                                                    * digit_rows (one on; nought: not found): by kind, the worth of a kind its
                                                    * labels end in (NONE for another), the nought, the one and the base */
    size_t *digit_kind;               /* the kinds that are its digits, in order (base of them) */
    Vector *left;                     /* what its equations leave of each heard label's steps, then of a placed reading's one and
                                       * of each number its frame begins (lefts), read at left_version (one on) and left_labels */
    size_t n_left, left_version, left_labels;
    size_t *held, n_held, held_version; /* the columns its equations hold, in order, as they stood at held_version (one on): made
                                         * before many places tell, read while they do */
    BitField *reachable;       /* the support of possible answers in a read-only projection */
    size_t col_at, col_wait;   /* progress of unmendable-collision checks (rows + labels, backoff interval) */
    bool dead, collided;
} Try;

typedef struct {
    size_t try, version, *asked, n_asked, asked_cap; /* a kept try's last history at a place, and the try's learning then */
    Said answer;                                      /* the label it named */
    bool has_answer;
} Named_at;

typedef struct { size_t mark, read; } Retired; /* a dead try remembered by its key alone */
typedef struct { size_t mark, *label, label_n, count; } Pending; /* a mark whose stretches all carried one label so far */

typedef struct {
    Passage *passage; /* the stretches heard, each once, in order */
    size_t n_passages, passages_cap;
    size_t *tries, n_tries, tries_cap, live; /* a rest and a reveal's tries, by mark and then by how the label is read; how many live */
    Retired *ended;                          /* retired tries never kept, by mark and then by how the label is read */
    size_t n_ended, ended_cap;
    Pending *pending;                        /* marks with one label seen so far, awaiting a second before building equations */
    size_t n_pending, pending_cap;
    bool dead;                               /* tried no more */
    bool valued;                             /* the passages have met their first established scale */
    size_t rest, reveal;                     /* whose */
} Reveals;

typedef struct {
    size_t rest, reveal, clean, last; /* a rest and a reveal at a place: how many of the rest's stretches in a row there have each
                                       * held the reveal once, and the last that did: the pair learns only past as many as the places */
} Clean;

typedef struct {
    size_t kind, last, turns; /* a kind heard at a place: the clock when it was last heard, and how many stretches of it have ended */
    bool open;                /* a stretch since it is running (not before the first of the kind, nor past the bound) */
} Since;

enum : size_t { STEPS_WORDS = 1 << 1 << 1, STEPS_GRID = SPAN_PLACES << 1 << 1 };

/* A place's line. What it heard since each rest kind is the line after that kind's last, so a place keeps the last of what it
 * heard (as many as twice the places and one: a stretch longer than the places is passed over) and where each kind last was. */
typedef struct {
    size_t *heard, heard_cap, clock; /* the last symbols heard here, a ring, and how many have been */
    Since *since;                    /* the kinds heard here, in order: when each was last, whether its stretch runs, its turns */
    size_t n_since, since_cap;
    unsigned char *since_at;         /* derived O(1) index into since for kinds < STEPS_GRID */
    size_t oldest;                   /* no later than the clock of the earliest kind open here: no gap passes the bound before it */
    Clean *clean;                    /* by pair, in order */
    size_t n_clean, clean_cap;
    size_t clean_mask[STEPS_WORDS];  /* derived bitset of rests < STEPS_GRID present in clean */
    size_t *line, n_line, line_cap;  /* what was heard or written since the prompt began, for the kept tries */
    Locations *positions;           /* derived from line, empty on a load */
    size_t positions_cap, indexed;
    size_t *seg, n_seg, seg_cap;     /* the stretch that ended at the last symbol heard here (NONE: none), till the tries learn it */
    bool seg_tail;                   /* true when unblind copied the trailing bound window of a long line into seg */
    Clean *undo;                     /* heard apart (own): each clean run as it was, the reveals not heard before, the ends then */
    size_t n_undo, undo_cap, *news, n_news, news_cap, *news_off, news_off_cap, stood, stood_skip, stood_bound;
    bool own, stood_tail, line_bits_ok;
    unsigned char *line_cnt;
    size_t line_bits[1 << 1 << 1];
    Named_at *named;                 /* what the kept tries last named here: each place's histories are its own (one memory for
                                      * all 4,096 places was named anew at 2,781,912 of 2,789,812 askings, a place's at 871,401) */
    size_t n_named, named_cap;
    size_t proposed, prediction, position; /* one-based try, pending only between prediction and receipt */
} Course;

typedef struct {
    size_t kinds, heard;
    size_t *count;                     /* how often each kind was heard */
    Course *place;                     /* each place's line; `here` the one heard, followed and told */
    size_t n_place, here;
    Try *tries;
    size_t n_tries, tries_cap, n_dead;
    size_t *free_try, n_free_try, free_try_cap; /* recycled try indices of retired unkept tries */
    size_t discarded;                  /* dead total at the last purge of kept tries, a derived cache */
    Reveals *pair;                     /* each (rest, reveal) met, made on its first stretch */
    size_t n_pair, pair_cap, *pair_order; /* and in the order of (rest, reveal), found by halving (by rest times kinds and reveal
                                        * the table was the kinds squared, and a level whose kinds are its units could not hold it) */
    size_t *pair_idx, *pair_skip, pair_grid_k; /* derived O(1) lookup & dead/spent bitset when kinds <= STEPS_GRID */
    size_t *kept, n_kept, kept_cap;    /* the tries kept, in the order kept */
    size_t *told, told_cap;            /* while many places tell: the kept tries by what they foretold, most first (steps_telling) */
    size_t *scale_of, scale_cap, scale_gen, scale_at; /* derived cache of steps_scale(s, z) by rest; rebuilt lazily when scale_gen moves */
    bool *scale_known;
    size_t kept_gen, told_at, told_limit, row_num; /* derived cache of steps_telling and rowed (NONE: none) */
    size_t reveal_mask[1 << 1 << 1], digit_mask[1 << 1 << 1];
    bool has_product, reveal_all;
    bool tellers;                      /* many places telling at once: what the tries keep of their worths is read, not grown */
    bool reading;                      /* the immutable projection keeps only established readings */
    bool calibrated;                   /* the instance measures a reading on its own opportunities */
    bool unblind;                      /* Stage 21.B: non-consecutive clean runs + inline prose/code math windows */
    size_t rest_sym;                   /* discovered record delimiter gating unblinded long-line tails (NONE = rate band) */
    bool *rest_mask;                   /* Stage 24.2: structural rest filter from settled Registers (NULL = unfiltered) */
    size_t rest_mask_n;
    size_t ends, skip_gen;                       /* how many pairs have ended; flips whenever pair_skipped changes */
    Crew *crew;                        /* set by the caller: the cores a stretch's tries learn on, each its own (none: hers alone) */
    const bool *chord_skip;            /* Epoch 3.4: warrant-guarded per-lane CondensedChord skip mask (stream only) */
    size_t chord_skip_n;
    const bool *prose_skip;            /* Holonics v2: skip plain prose lanes until arithmetic cue (=, +, -, *) */
    size_t prose_skip_n;
    bool grows;                        /* set by the caller: its kinds are named as they are heard, past the kinds it was given (a
                                        * level's units), its columns laid again each time they double */
} Steps;

void steps_init(Steps *s, size_t kinds);
void steps_free(Steps *s);
void steps_hear(Steps *s, size_t sym);
/* An ordered moment on distinct places. Equivalent to entering the
 * places and hearing their symbols one by one, including a wider kind. */
void steps_moment(Steps *s, size_t n, const size_t *place, const size_t *sym);
void steps_follow(Steps *s, size_t sym); /* a symbol she wrote: the kept tries' line runs on, and nothing is learned */
void steps_rest(Steps *s);               /* a new prompt: every state at rest, every stretch being heard let go */
void steps_separate(Steps *s);           /* none of the incoming places continues its previous stream */
void steps_retire_place(Steps *s, size_t p); /* retire one place's episode scratch while preserving all learned tries */
void steps_compact(Steps *s);            /* semelparous dissolution of sterile unkept scaffolds at budget compaction */
void steps_filter_rests(Steps *s, const bool *allowed, size_t n); /* couple rest discovery to settled structural rests */
/* The tries weighed now, as they are each time what she has heard doubles, and each kept placed reading's numerals found again:
 * a sitting's end (a school heard last, at 87 MB, would wait till 134 MB to be weighed, its sums kept by no try). */
void steps_weigh(Steps *s);
/* The first placed scale for this rest. Reconsider a complete
 * retained stretch in another order without hearing it again. */
size_t steps_scale(const Steps *s, size_t rest);
void steps_ordered(Steps *s, size_t rest, const size_t *seg, size_t n);
void steps_enter(Steps *s, size_t k);    /* place k's line becomes the one heard, followed and told */

/* The kind the kept tries say comes next: NONE where none says. Where they say different kinds, the kind of the try that has
 * foretold most, and NONE where two have foretold as much. */
size_t steps_said(Steps *s);
size_t steps_said_at(const Steps *s, size_t place); /* the same at place k, where many places tell at once and nothing moves */
/* The steps written whole, or read back into steps made with the same kinds (steps_init, the caller's crew and grows set). */
void steps_io(Io *io, Steps *s);

/* The counters and the steps as knowers of a medium's symbols, each through the one door (src/simplex, simplex_tell). The
 * counters' state is the innermost letter open, a kind of state each, and they say every kind's tilt under it, nothing while
 * no pair is kept. The steps say the kind a kept try foretells and no other, nothing where none foretells. A symbol past the
 * kinds a knower was given is not its to hear. */
Knower counters_knower(Counters *c);
Knower steps_knower(Steps *s);

/* A column: a kind at a place from the right of a segment. */
size_t steps_column(const Steps *s, size_t place, size_t segment, size_t kind);

/* How many of the unit column's step past the nought column's the column's step is, where the kept try's equations say; NONE
 * where they do not. The column's own nought is the nought's kind at the column's place and segment; `back`: the other way round. */
size_t steps_worth(const Steps *s, size_t kept, size_t col, size_t unit, size_t nought, bool back);

/* ---- the arithmetic both media run (ring.c and ring.card.c) --------------------------------------------------------------- */

/* A cell's shares out of one (2^16): each kind's count, and as many escapes as kinds seen, passed to the shares below. */
static inline void ring_share(const size_t *count, const size_t *lower, size_t kinds, size_t *out) {
    size_t total = 0, seen = 0;
    for (size_t x = 0; x < kinds; x++) total += count[x], seen += count[x] != 0;
    for (size_t x = 0; x < kinds; x++)
        out[x] = total ? hold_sum(hold_product(count[x], (size_t)1 << HOLD_FRACTION, "a share"), seen * lower[x], "a share") / (total + seen) : lower[x];
}

static inline void ring_above_nought(size_t *s, size_t kinds) {
    for (size_t x = 0; x < kinds; x++) s[x] += !s[x];
}

/* Two paths that share `meet`, multiplied with what they share divided out, out of one again. */
static inline void ring_junction(const size_t *a, const size_t *b, const size_t *meet, size_t kinds, size_t *out) {
    size_t whole = 0;
    for (size_t x = 0; x < kinds; x++) out[x] = a[x] * b[x] / (meet[x] ? meet[x] : 1), whole += out[x];
    for (size_t x = 0; x < kinds; x++) out[x] = whole ? (out[x] << HOLD_FRACTION) / whole : b[x];
}

/* The ground's shares at a coarse zone (pc, where centred: none, every kind alike), a place (p1) and in a context there (pg). */
static inline void ring_ground(const size_t *by_coarse, const size_t *by_place, const size_t *by_context, size_t kinds, size_t *pc, size_t *p1,
                               size_t *pg) {
    for (size_t x = 0; x < kinds; x++) pc[x] = ((size_t)1 << HOLD_FRACTION) / kinds; /* every kind alike, beneath the ground */
    if (by_coarse) {
        ring_share(by_coarse, pc, kinds, pg), ring_above_nought(pg, kinds);
        for (size_t x = 0; x < kinds; x++) pc[x] = pg[x];
    }
    ring_share(by_place, pc, kinds, p1), ring_above_nought(p1, kinds);
    ring_share(by_context, p1, kinds, pg), ring_above_nought(pg, kinds);
}

/* A figure's shares from its cells: its counts in the context, and beneath them the junction of its place with the ground; where
 * centred, its place beneath that its own coarse zone joined with the ground's place (a figure's fine cells back off to its coarse
 * ones, not to the ground alone). room: four kinds' room. */
static inline void ring_figure(const size_t *by_coarse, const size_t *by_place, const size_t *by_context, const size_t *pc, const size_t *p1,
                               const size_t *pg, size_t kinds, size_t *room, size_t *out) {
    const size_t *below = p1;
    if (by_coarse) ring_share(by_coarse, pc, kinds, room + kinds + kinds), ring_junction(room + kinds + kinds, p1, pc, kinds, room + kinds + kinds + kinds), below = room + kinds + kinds + kinds;
    ring_share(by_place, below, kinds, room);
    ring_junction(room, pg, p1, kinds, room + kinds);
    ring_share(by_context, room + kinds, kinds, out), ring_above_nought(out, kinds);
}

/* A kind is said a band at a time: its Gray code's binary places, the coarse band first (neighbouring kinds differ in one band),
 * each band one of two at its node in the tree of bands already said. A band's cells are (the place, the node) and (the place,
 * what each ring holds there and the symbol before, each read at that band, the node), two counts each, so sixteen greys are
 * four bands whose cells hold two counts where one cell of sixteen kinds held sixteen over every context of sixteen. A kind's
 * share is the product of its bands' along its path. Two kinds are one band, and the cells are the kinds' own. */
enum { BAND = 1 + 1, NODE_ROOM = BAND + BAND + BAND + BAND + (BAND << 1 << 1), DRIVES = BAND + 1 }; /* a band's two; a node's room: p1, pg,
                                                       * a figure's, the coarse zone's, and work; a symbol's drives: below the kind
                                                       * heard, of it, and of all */

/* In a mask of held nodes, the top binary place: the figures read a context at their own band alone, not with the coarse band's
 * places beside it (they hold a finer band too, and the contexts of every band would not fit beside the figures). */
#define RING_ONE_BAND ((size_t)1 << (SPAN_PLACES - 1))

static inline size_t ring_held(size_t held) { /* how many nodes a mask of them names */
    size_t c = 0;
    for (held &= ~RING_ONE_BAND; held; held &= held - 1) c++;
    return c;
}

static inline size_t ring_figure_context(size_t bc, size_t held, size_t digits) { /* a band context, as a figure reads it */
    return held & RING_ONE_BAND ? bc & (((size_t)1 << digits) - 1) : bc;
}


/* A figure's contexts: the coarse band's alone where it holds no finer band (its digits read at one band), else every band's. */
static inline size_t ring_figure_contexts(size_t held, size_t band_contexts, size_t digits) {
    return held & ~(size_t)1 & ~RING_ONE_BAND && !(held & RING_ONE_BAND) ? band_contexts : (size_t)BAND << (digits - 1);
}

static inline size_t ring_band(size_t bands, size_t n) { /* node n's band: the coarse one at the root */
    size_t depth = 0;
    for (size_t m = n + 1; m > 1; m >>= 1) depth++;
    return bands - 1 - depth;
}

/* What each ring holds and the symbol before (a context: `digits` symbols in the kinds' radix), each read at a band. */
static inline size_t ring_band_context(size_t context, size_t kinds, size_t digits, size_t band, size_t bands) {
    size_t out = 0;
    for (size_t i = 0; i < digits; i++, context /= kinds) { /* each digit at the band, and below the coarse band its coarse place too */
        size_t g = context % kinds ^ (context % kinds) >> 1;
        out |= (g >> band & 1) << i;
        if (band + 1 < bands) out |= (g >> (bands - 1) & 1) << (digits + i);
    }
    return out;
}

/* At one place in one frame the count tables below the figures
 * are identical for every figure. Work out their shares and the
 * two offsets into a figure once. The ranks are in the actual mask
 * of held nodes, independent of how many figures will use them. */
typedef struct RingBase {
    size_t coarse[BAND], place[BAND], context[BAND];
    size_t p, c;
} RingBase;

typedef struct { const size_t *coarse, *place, *context; } RingTables;

static inline void ring_basis(RingBase *b, RingTables g, size_t kinds, size_t bands,
                              size_t digits, size_t context, size_t held, size_t n) {
    size_t nodes = ((size_t)1 << bands)-1, bc = ring_band_context(context,kinds,digits,ring_band(bands,n),bands);
    ring_ground(g.coarse ? g.coarse+n*BAND : NULL,g.place+n*BAND,g.context+(bc*nodes+n)*BAND,BAND,
                b->coarse,b->place,b->context);
    b->p = b->c = NONE;
    if (n < SPAN_PLACES-1 && (held >> n & 1)) {
        b->p = ring_held(held & (((size_t)1 << n)-1))*BAND;
        b->c = ring_figure_context(bc,held,digits)*ring_held(held)*BAND+b->p;
    }
}

static inline void ring_node(const RingBase *b, RingTables f, RingTables pool, size_t *m) {
    if (b->p == NONE || !f.place) {
        m[0] = b->context[0], m[1] = b->context[1];
        return;
    }
    size_t place = b->p, context = b->c;
    const size_t *coarse = f.coarse ? f.coarse+place : NULL;
    const size_t *pc = b->coarse, *p1 = b->place, *pg = b->context;
    size_t work[NODE_ROOM], rest[NODE_ROOM];
    if (pool.place) {
        /* Take this figure out of its pool. As in the ordinary
         * count walk, back off halfway to the ground at each step. */
        size_t extra[BAND*((1<<1)|1)];
        for (size_t x = 0; x < BAND; x++) {
            size_t i = place+x, j = context+x;
            extra[x] = pool.coarse && coarse && pool.coarse[i] > coarse[x] ? pool.coarse[i]-coarse[x] : 0;
            extra[BAND+x] = pool.place[i] > f.place[i] ? pool.place[i]-f.place[i] : 0;
            extra[BAND+BAND+x] = pool.context[j] > f.context[j] ? pool.context[j]-f.context[j] : 0;
        }
        size_t *q = rest+(BAND<<1<<1);
        ring_figure(pool.coarse ? extra : NULL,extra+BAND,extra+BAND+BAND,pc,p1,pg,BAND,rest,q);
        for (size_t x = 0; x < BAND; x++) {
            rest[x] = (rest[x]+p1[x])>>1, q[x] = (q[x]+pg[x])>>1;
            if (pool.coarse) rest[BAND+BAND+x] = (rest[BAND+BAND+x]+pc[x])>>1;
        }
        pc = pool.coarse ? rest+BAND+BAND : pc, p1 = rest, pg = q;
    }
    ring_figure(coarse,f.place+place,f.context+context,pc,p1,pg,BAND,work,m);
}

/* The host wants every kind. Keep each branch once for the
 * distribution over the Gray paths at this symbol. */
static inline void ring_distribution(const RingBase *b, RingTables f, size_t kinds,
                                     size_t bands, size_t *room, size_t *q) {
    size_t n = ((size_t)1 << bands)-1;
    for (size_t i = 0; i < n; i++) ring_node(b+i,f,(RingTables){0},room+i*BAND);
    for (size_t y = 0; y < kinds; y++) {
        size_t g = y ^ (y>>1), v = (size_t)1 << HOLD_FRACTION, at = 0;
        for (size_t band = bands; band-- > 0;) {
            size_t bit = g>>band & 1;
            v = (v*room[at*BAND+bit])>>HOLD_FRACTION;
            at = (at<<1)+1+bit;
        }
        q[y] = v ? v : 1;
    }
}

/* Naming consumes only the observed kind. Walking the other
 * branches would change no factor in the product. */
static inline size_t ring_path(const RingBase *b, RingTables f, RingTables pool, size_t bands, size_t y) {
    size_t g = y ^ (y>>1), v = (size_t)1 << HOLD_FRACTION, at = 0;
    while (bands) {
        size_t bit = g >> --bands & 1, m[BAND];
        ring_node(b+at,f,pool,m);
        v = (v*m[bit])>>HOLD_FRACTION;
        at = (at<<1)+1+bit;
    }
    return v ? v : 1;
}

/* A complete walk keeps only pending right branches. Each share
 * needs the fraction and one place for unity. Where these fit in a
 * span no lane needs a stack in memory. A wider tree can always be
 * read path by path with the same rounding at every edge. */
static inline void ring_kinds(const RingBase *b, RingTables f, RingTables pool, size_t kinds, size_t bands,
                              size_t y, size_t *share, size_t *below, size_t *whole) {
    if (!below) {
        *share = ring_path(b,f,pool,bands,y);
        return;
    }
    *share = *below = *whole = 0;
    enum { FIELD_BITS = HOLD_FRACTION + 1 };
    if (bands > SPAN_PLACES/FIELD_BITS) {
        for (size_t x = 0; x < kinds; x++) {
            size_t v = ring_path(b,f,pool,bands,x);
            *whole += v, *below += x < y ? v : 0;
            if (x == y) *share = v;
        }
        return;
    }
    size_t first = (size_t)1 << bands, path = 1, q = (size_t)1 << HOLD_FRACTION;
    span pending = 0;
    for (;;) {
        while (path < first) {
            size_t m[BAND];
            ring_node(b+path-1,f,pool,m);
            pending = (pending << FIELD_BITS) | ((q*m[1])>>HOLD_FRACTION);
            q = (q*m[0])>>HOLD_FRACTION, path <<= 1;
        }
        size_t x = 0;
        for (size_t g = path-first; g; g >>= 1) x ^= g;
        if (x < kinds) {
            size_t v = q ? q : 1;
            *whole += v, *below += x < y ? v : 0;
            if (x == y) *share = v;
        }
        while (path & 1) path >>= 1;
        if (!path) break;
        path++, q = pending & (((span)1<<FIELD_BITS)-1), pending >>= FIELD_BITS;
    }
}

/* A weight's mantissa beside one moved up `moves` quarter spans fewer, a quarter span of it kept for the product. */
static inline size_t ring_aligned(size_t mantissa, size_t moves) {
    return hold_product(moves, HOLD_FRACTION, "a weight's moves") < SPAN_PLACES ? (mantissa >> (HOLD_FRACTION * moves)) >> HOLD_FRACTION : 0;
}

/* A weight times a share: the mantissa stays in a span's upper half, moved up a quarter span when it falls below. */
static inline void ring_step(size_t *mantissa, size_t *moves, size_t share) {
    *mantissa = hold_product(*mantissa, share, "a figure's weight") >> HOLD_FRACTION;
    if (!(*mantissa >> (SPAN_PLACES >> 1))) *mantissa <<= HOLD_FRACTION, *moves += 1;
}

#endif
