/* athena.h: Athena, the learner, as one object: the holarchy, its knowers, the rings that see and hear, and the binder, made on her
 * defaults and wired in her order (docs/CONCEPTS.md, docs/NETWORK.md).
 *
 * She hears a world as many places at once on the card (athena_hear_places): the counters hear it in its order on a core of their
 * own and the rings in its order on a card of their own, each beside the places, and the places' moments go up the levels. She
 * hears one symbol at her place (athena_hear) and says one (athena_say). Her state is written whole and read back (athena_save,
 * athena_load). The panel's questions, each a process forked from her, are the programs' (programs/panel.c).
 *
 * What she is made of is hers, not a choice: the laboratory (`holarchy panel`, programs/holarchy.c) may switch an organ off or
 * give a knower of its own at the three places her order leaves for them (AthenaSlot), for one plan; the instance (`athena`,
 * programs/athena.c) gives none.
 */
#ifndef ATHENA_H
#define ATHENA_H

#include "holarchy/holarchy.h"
#include "holarchy/shape.h"
#include "holarchy/pins.h"
#include "athena/carto.h"
#include "athena/codec.h"
#include "athena/fiber_pool.h"
#include "ring/ring.h"
#include "transport/hearing.h"
#include "transport/voice.h"

#include <limits.h>
#include <stdatomic.h>
#include <stdio.h>

typedef struct { Counters *cs; const Registers *reg; } Bracketing; /* the counters' letters as the binder asks them */

/* What she is made with: her levels, the places she hears a world as, a pixel's kinds (the octets first to first + kinds - 1), and
 * her organs (sight: the rings and their gate; bound: the binder; bare: no counters and no steps). The instance's: programs/athena.c. */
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
    bool turn_was;            /* whether a turn awaited its successor when the figures began seeing beside the places: the
                               * places read this, and not the figures' own mark, until the figures have been joined */
    Registers reg;            /* the binder */
    Bracketing bk;
    Crew *crew;               /* the cores */
    Card *card, *eye;         /* the card, and the rings' own context on it where they hear beside the places */
    Knower opens, adds, sees; /* the counters, the steps and the rings as knowers */
    const char **knower_name; /* the knowers' names, in the order known */
    size_t names_cap;
    bool hers;                /* the counters' and the steps' states told whole as she says (the laboratory's `hers`) */
    size_t budget;            /* the bottom level's medium kept within so many vertices (nought: unbounded) */
    size_t deep_most;         /* no context deeper than this made active at any level (nought: any); athena_bound */
    size_t line;              /* the octet that ends the world's lines: a place's stretch begins after one, where its share of the
                               * world has one (nought: anywhere). A sitting of 248,594 octets of sums at 16,384 places, 15 octets a
                               * place cut anywhere, heard almost no sum whole, and she named 71 of 200 she had heard in it */
    FILE *log;                /* where the hearing says how far it has got, where it says (none: it says nothing) */
    size_t (*clock)(void);    /* the caller's: the time, as a count that grows (none: nothing is timed) */
    size_t (*held_most)(void); /* the caller's: the most memory the cores have held, in MB (none: not read); each moment that raises
                               * it by an eighth is logged with what it did (K3: the host is to stay under 20 GB) */
    size_t held_told;
    void (*progress)(const struct Athena *a, size_t moment, size_t most); /* the caller's: told at each sixteenth of a hearing's moments */
    void (*organ)(const struct Athena *a, FILE *f, const char *name); /* the caller's: told as her state is written, before each
                                                                       * organ and at its end (name nought), what has been written */
    const atomic_bool *stop;  /* the caller's: she is to stop. A segment heard as places that would take her past `stop_within` of
                               * the clock more is let go. After both asides return, dropped tells the caller to discard this instance. */
    size_t stop_within;
    bool dropped;
    bool stay_laid;           /* Stage 36: keep Holarchy laid on card across consecutive segments until save/unlay */
    char *ledger;             /* what she has heard, a line a segment (programs/athena.c), kept in her state */
    size_t ledger_n;
    const char *loaded_format; /* outer format tag of the loaded state (ATHENA_FORMAT) */
    /* The last hearing of places: the bulk heard as places, its moments, the rings' and the places' time by the clock, the bits her
     * letters cost over the second half of the moments, and how many (2^-HOLD_FRACTION places). */
    size_t bulk, moments, rings_ms, order_ms, places_ms, counters_ms, spent, counted;
    size_t save_at;           /* the laboratory's: the holarchy alone saved after moment save_at to save_to, and the run ends */
    const char *save_to, *load_from;
    Hearing comparisons, *hearing; /* owned here on the instance, borrowed by the laboratory */
    Membrane membrane;             /* live cross-modal contact diffusion membrane */
    Saying mem_said;               /* Stage 21.B: sensory->symbolic prefix-telescoping projection */
    Cadence entrances;
    UnitAge unit_age;              /* Stage 35: crossing-clock dyadic lag-law knower (recall.c) */
    ShapeEngine shape;             /* Holonics v4: 3-layer zero-ASCII functional-shape & interpreter engine */
    CartoMobility hear_mob;        /* zero-extra-PCIe stratified mobility of the last bulk hearing */
    unsigned char *verified_buf;   /* Stage 40: PROV_EXTERNAL verified-skill consolidation ring */
    size_t *verified_off, n_verified, verified_consolidated, verified_bytes, verified_cap, verified_off_cap;
    bool consolidating;
    bool mem_rest_snap[UCHAR_MAX + 1]; /* Epoch 2.1.5: immutable boundary snapshot for concurrent seeing aside */
    bool mem_sep_snap[UCHAR_MAX + 1];
    bool mem_snap_live;
    PinStack live_pins; /* Epoch 3.2: live in-episode pivot deposition (InversionCascade.lean) */
    size_t pins_reset_gen;
    bool pins_suppressed;
    bool unauthored;          /* set by the caller and never written with her state: nothing that was written for her answers
                               * for her. The pins lay no drive and take no largest port, and her say is her mouth's alone.
                               * The caller sets shape.ablate_shape beside it, so that the shape engine is silent too. */
    size_t last_grow_moment;
    struct {
        size_t codec_bytes[CODEC_KINDS]; /* CODEC_SYMBOLIC, CODEC_SENSORY, CODEC_BINARY */
        size_t rings_frames;
        size_t counters_syms;
        size_t binder_cuts;
        size_t steps_seen;
        size_t shape_seen;
        size_t l2_closed;
        size_t l3_closed;
    } organs; /* live per-organ ingestion/firing counts, serialized in "organs\0\0" chunk */
    PlanesTowerReport planes; /* Phase v5.3: GPU planes bit-sliced dyadic-tower streaming microscope */
} Athena;

/* Shared hearing spine for both athena_hear_places and athena_hear_stream. */
typedef struct {
    const Athena *a;
    Knower sees;
    Rings *rings;
    const unsigned char *buf;
    const PortCodecSpans *spans;
    size_t ms, frames;
    const atomic_bool *cancel;
} HearSeen;

typedef struct {
    Counters *cs;
    const unsigned char *buf;
    const PortCodecSpans *spans;
    size_t syms;
    const atomic_bool *cancel;
} HearCounted;

typedef struct {
    PortCodecSpans cspans;
    atomic_bool cancel;
    HearSeen seen;
    HearCounted counted;
    Aside *counting, *seeing;
    Knower *was;
    size_t t0, t1, used, mem_ep0;
    bool defer_eye, defer_shape;
} HearSession;

void athena_hear_begin(Athena *a, HearSession *hs, const unsigned char *buf, size_t bulk,
                       size_t work_bytes, bool defer_eye, bool attach_membrane, bool defer_shape);
void athena_hear_start_eye(Athena *a, HearSession *hs);
void athena_hear_grow(Athena *a);
void athena_hear_end(Athena *a, HearSession *hs, size_t bulk, size_t moments, size_t spent, size_t counted);
void athena_sync_organs(Athena *a);

void athena_mem_snap_begin(Athena *a);
void athena_mem_snap_end(Athena *a);
bool athena_is_arch_sym(const Athena *a, size_t sym);

/* Her organs made on `made`, none of them yet a knower: the laboratory may set their fields before athena_know. */
void athena_init(Athena *a, Crew *crew, Card *card, Made made);

/* Where in her order the laboratory gives a knower of its own: before the counters, after the steps, after the binder. */
enum { SLOT_FIRST, SLOT_STEPS, SLOT_BINDER };
typedef void AthenaSlot(void *ctx, Athena *a, size_t slot);

/* Her knowers given in her order: the counters, the steps, the binder, the rings and their gate (slot NULL: no other). */
void athena_know(Athena *a, AthenaSlot *slot, void *ctx);
void athena_know_one(Athena *a, const char *name, Knower k); /* one knower given now, named (a slot's) */

/* A world of n octets heard as her places at once (the whole of it, from a line's end before `bulk`), on the card where she has
 * one: the counters and the rings each hear it in its order beside the places. Then every place's lendings but hers are let go. */
void athena_weigh(Athena *a); /* after a sitting. Newly admitted scales can address earlier places. */
void athena_hear_places(Athena *a, const unsigned char *world, size_t bulk);

/* Her state written whole to `path` (beside it first, then renamed over it, so a state is never torn): a format word, what she is
 * made with, then every organ; and read back into an Athena made and known as she was. A state of another format is refused. */
#define ATHENA_FORMAT "holon-state-2" /* Holonics v4 chunked ScaleHolon state format */
void athena_save(Athena *a, const char *path);
void athena_load(Athena *a, const char *path);
void athena_io(Io *io, Athena *a); /* the walk both take, over an open file */

/* Her bound: her bottom level kept within `budget` vertices, and no context deeper than `deep` made active at any level (each
 * nought: none). Hers from her room on the card, set when she is made (programs/athena.c) and kept in her state. */
void athena_bound(Athena *a, size_t budget, size_t deep);

void athena_hear(Athena *a, size_t symbol);  /* one symbol at her place, everything learning */
size_t athena_say(Athena *a);                /* one symbol from her wave, nothing learning (NONE: she has heard nothing) */
bool athena_verified_record(Athena *a, const unsigned char *prompt, size_t pl, const unsigned char *reply, size_t rl);
void athena_verified_consolidate(Athena *a);
void athena_unlay(Athena *a);                /* Stage 36: cleanly flush persistent card state and detach Membrane card */
void athena_free(Athena *a);

#endif
