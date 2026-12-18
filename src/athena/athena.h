/* athena.h: Athena, the learner, as one object: the holarchy, its knowers, the rings that see and hear, and the binder, made on her
 * defaults and wired in her order (docs/THE_LAW.md, docs/NETWORK.md).
 *
 * She hears a world as many places at once on the card (athena_hear_places): the counters hear it in its order on a core of their
 * own and the rings in its order on a card of their own, each beside the places, and the places' moments go up the levels. She
 * hears one symbol at her place (athena_hear) and says one (athena_say). Asked (athena_ask, src/athena/ask.c), every question is
 * a process forked from her as the hearing left her, so a question teaches nothing.
 *
 * What she is made of is hers, not a choice: the laboratory (`holarchy panel`, programs/holarchy.c) may switch an organ off or
 * give a knower of its own at the three places her order leaves for them (AthenaSlot), for one plan; the instance (`athena`,
 * programs/athena.c) gives none.
 */
#ifndef ATHENA_H
#define ATHENA_H

#include "holarchy/holarchy.h"
#include "ring/ring.h"
#include "transport/hearing.h"

#include <stdio.h>

typedef struct { Counters *cs; const Registers *reg; } Bracketing; /* the counters' letters as the binder asks them */

typedef struct { Simplex *m; size_t remainder, n; word *places; } Kept; /* a medium's remainders as the hearing left them */

/* The rings' whole turns, named for the questions' processes where the card is (rings_named): a room shared with them, a slot to a
 * process, where a question puts its turn and waits, and her own process, holding the card, names it and says so. */
typedef struct { size_t n, F, slot; unsigned char *room; } Apart;

/* What she is made with: her levels, the places she hears a world as, a pixel's kinds (the octets first to first + kinds - 1), and
 * her organs (sight: the rings and their gate; bound: the binder; bare: no counters and no steps). athena_made() is hers. */
typedef struct {
    size_t levels, places, kinds, first;
    bool sight, bound, bare;
} Made;

typedef struct Athena {
    Made made;
    Holarchy h;               /* the levels, the hold and the lendings */
    Counters cs;              /* what is open, heard in the world's order */
    Steps st;                 /* where a sum stands, a place each */
    Simplex mouth;            /* the rings' remainder */
    Rings rings;              /* the figures of a turn: sight and sound laid as rasters */
    Registers reg;            /* the binder */
    Bracketing bk;
    Crew *crew;               /* the cores */
    Card *card, *eye;         /* the card, and the rings' own context on it where they hear beside the places */
    Knower opens, adds, sees; /* the counters, the steps and the rings as knowers */
    const char *knower_name[16]; /* the knowers' names, in the order known */
    bool hers;                /* the counters' and the steps' states told whole as she says (the laboratory's `hers`) */
    size_t budget;            /* the bottom level's medium kept within so many vertices (nought: unbounded) */
    FILE *log;                /* where the hearing says how far it has got, where it says (none: it says nothing) */
    /* The last hearing of places: the bulk heard as places, its moments, the rings' and the places' milliseconds, the bits her
     * letters cost over the second half of the moments, and how many (2^-HOLD_FRACTION places). */
    size_t bulk, moments, rings_ms, order_ms, places_ms, counters_ms, spent, counted, began_ms;
    size_t save_at;           /* the laboratory's: the holarchy alone saved after moment save_at to save_to, and the run ends */
    const char *save_to, *load_from;
    Kept *kept;               /* her media's remainders as the hearing left them, for every question to begin from */
    size_t n_kept, kept_cap;
    size_t ask_slot;          /* a question's process: its slot in the room the rings name whole turns in */
    Apart apart;
    Hearing *hearing;         /* the laboratory's second reader beside the figures (compare; none: no reader) */
    size_t asked_ms, sight_ms; /* the last questions' milliseconds: the panel's rows, then sight's */
} Athena;

Made athena_made(void);

/* Her organs made on `made`, none of them yet a knower: the laboratory may set their fields before athena_know. */
void athena_init(Athena *a, Crew *crew, Card *card, Made made);

/* Where in her order the laboratory gives a knower of its own: before the counters, after the steps, after the binder. */
enum { SLOT_FIRST, SLOT_STEPS, SLOT_BINDER };
typedef void AthenaSlot(void *ctx, Athena *a, int slot);

/* Her knowers given in her order: the counters, the steps, the binder, the rings and their gate (slot NULL: no other). */
void athena_know(Athena *a, AthenaSlot *slot, void *ctx);

/* A world of n octets heard as her places at once (the whole of it, from a line's end before `bulk`), on the card where she has
 * one: the counters and the rings each hear it in its order beside the places. Then every place's lendings but hers are let go. */
void athena_hear_places(Athena *a, const unsigned char *world, size_t bulk);

void athena_hear(Athena *a, size_t symbol);  /* one symbol at her place, everything learning */
size_t athena_say(Athena *a);                /* one symbol from her wave, nothing learning (NONE: she has heard nothing) */
void athena_free(Athena *a);

/* The questions a panel asks, after she has heard (src/athena/ask.c). */
typedef struct {
    const char *rows;          /* the panel: a row a line, its label, its prompt and the world's own going-on, tab apart */
    const char *gauged;        /* the kinds of row whose writes are heard back for the gauge (a comma between) */
    bool prices;               /* the world's going-on's flows kept in the gauge's log, a symbol each */
    size_t asks;               /* each name a raster began after, asked for so many times */
    const char *shown[2];      /* rasters kept back, shown for a name (the second counted apart), and how many of each */
    size_t shown_n[2];
    const char *judge;         /* named rasters: the judge of her drawings outside her (none: no judge) */
    const char *drawn;         /* her drawings as a picture (PGM; none: none) */
    bool taught;               /* after asking each shown raster apart, she is shown them in turn and taught, as she was before */
    size_t forks;              /* the questions asked over so many processes at once (nought: every core's) */
    /* The laboratory's tracer: whether a row labelled so is traced, in which case it hears the prompt itself; and what she said. */
    bool (*trace_begin)(void *ctx, Holarchy *h, const char *line, const char *prompt, const char *want, const size_t *want_sym,
                        size_t n_want);
    void (*trace_end)(void *ctx, Holarchy *h, const char *line, const size_t *said, size_t n);
    void *trace_ctx;
} Panel;

/* The panel asked: each row's line printed to `rows` as she answered it, and every count to `log`. Nothing is learned but in the
 * taught pass, and she is left as the hearing left her but for it. */
void athena_ask(Athena *a, const Panel *p, FILE *rows, FILE *log);

/* Her media's remainders kept as they are now, for every question to begin from (athena_ask keeps them as it begins). */
void athena_keep(Athena *a);
void athena_afresh(Athena *a); /* a question begins: her remainders as kept, and no crew came with the process */

#endif
