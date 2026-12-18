/* athena.c: Athena as one object (athena.h). Her wiring, moved here from `holarchy panel` as it stood on December 17 (main
 * fd678b3d5), every row it answered the same. */
#include "athena/athena.h"

#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static size_t now_ms(void) {
    struct timespec ts = {0};
    return clock_gettime(CLOCK_MONOTONIC, &ts), (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

Made athena_made(void) { return (Made){.levels = 2, .places = 16384, .kinds = 8, .first = 0, .sight = true, .bound = true}; }

/* A symbol a kept try of the steps rests on: the registers' passages rest there. */
static bool rests_steps(const void *of, size_t sym) {
    const Steps *s = of;
    for (size_t k = 0; k < s->n_kept; k++)
        if (!s->tries[s->kept[k]].dead && s->tries[s->kept[k]].rest == sym) return true;
    return false;
}

static size_t brackets_counted(const void *of, size_t sym) { /* the counters' letters: 1 opens, 2 closes, as they were once they had
                                                              * heard as much as the binder asking has */
    const Bracketing *b = of;
    return counters_letter_as(b->cs, sym, b->reg->heard);
}

void athena_init(Athena *a, Crew *crew, Card *card, Made made) {
    *a = (Athena){.made = made, .crew = crew, .card = card};
    Holarchy *h = &a->h;
    holarchy_init(h, made.levels), holarchy_surfaces(h, crew, card);
    counters_init(&a->cs, 256), steps_init(&a->st, 256), a->st.crew = crew; /* a stretch's tries learn on every core */
    const char *why = "";
    a->eye = made.sight && made.places > 1 && card && card_processors(card) > 1 ? card_open(&why) : NULL; /* the rings' own: they
                                                                                    * hear in order beside the places */
    simplex_init(&a->mouth, NULL), rings_init(&a->rings, made.kinds, &a->mouth, a->eye ? a->eye : card), a->rings.first = made.first; /* with a
                                                                                    * card, every figure scores a turn there at once */
    a->rings.crew = crew;
    if (made.sight) a->rings.zoned = a->rings.by_name = a->rings.centred = true; /* one set of centred figures, several a name */
    a->rings.fine = true; /* the figures hold the band below the coarse one too */
    h->masked = true;     /* a run of the places not ended by a separator ends where the certainty halved a symbol before */
    holarchy_registers_init(&a->reg, h), a->reg.others = made.first, a->reg.n_others = made.sight ? made.kinds : 0; /* a raster is
                                                                                                                     * the rings' */
    a->bk = (Bracketing){&a->cs, &a->reg};
    a->reg.rests = rests_steps, a->reg.rests_of = &a->st, a->reg.bracket = brackets_counted, a->reg.bracket_of = &a->bk, a->reg.kinds = 256;
}

static void known(Athena *a, const char *name, Knower k) { a->knower_name[a->h.n_knowers] = name, holarchy_know(&a->h, k); }

void athena_know(Athena *a, AthenaSlot *slot, void *ctx) {
    Holarchy *h = &a->h;
    a->opens = counters_knower(&a->cs), a->adds = steps_knower(&a->st);
    a->opens.enter = NULL; /* the counters have one place, hers (above) */
    a->opens.hers = a->adds.hers = a->hers;
    if (slot) slot(ctx, a, SLOT_FIRST);
    if (!a->made.bare) known(a, "opens", a->opens), known(a, "steps", a->adds);
    if (slot) slot(ctx, a, SLOT_STEPS);
    if (a->made.bound) known(a, "registers", holarchy_registers(&a->reg));
    if (slot) slot(ctx, a, SLOT_BINDER);
    Knower sees = a->sees = rings_knower(&a->rings);
    if (a->made.sight) h->lv[0].m.banded = a->rings.kinds, h->lv[0].m.band_first = a->made.first; /* her mouth draws a pixel's kinds a
                                                                                                * band at a time */
    if (a->made.sight) known(a, "rings", sees), known(a, "gate", rings_gate(&a->rings));
}

typedef struct {
    Knower sees;
    Rings *rings;
    const unsigned char *buf;
    size_t n, ms;
} Seen;

static void rings_in_order(void *ctx) { /* the world heard by the rings in its order, unsaid, every turn scored */
    Seen *s = ctx;
    size_t t0 = now_ms();
    for (size_t i = 0; i < s->n; i++) s->sees.hear(s->sees.self, s->buf[i]);
    s->rings->unsaid = false, rings_settle(s->rings), s->ms = now_ms() - t0;
}

static void inert_hears(void *self, size_t sym) { (void)self, (void)sym; }
static void inert_rests(void *self) { (void)self; }
static bool inert_says(void *self, size_t *tilt, size_t n_sym, size_t *state) { return (void)self, (void)tilt, (void)n_sym, (void)state, false; }

typedef struct { Counters *cs; const unsigned char *buf; size_t n; } Counted;
static void counters_heard(void *ctx) { /* the world heard by the counters in its order */
    const Counted *c = ctx;
    for (size_t i = 0; i < c->n; i++) counters_hear(c->cs, c->buf[i]);
    atomic_store_explicit(&c->cs->beside, false, memory_order_release);
}

void athena_hear_places(Athena *a, const unsigned char *buf, size_t bulk) {
    Holarchy *h = &a->h;
    Rings *rings = &a->rings;
    size_t places = a->made.places;
    bool sight = a->made.sight, bare = a->made.bare;
    a->began_ms = now_ms();
    /* the steps have a place each: they hear the many places there, and tell each place's wave. The counters hear the world in
     * order on a core of their own, the rings here before the places: the counters' test of a pair's bounds is a test of one long
     * stream (at a place each, 4,096 places of an 83 MB world, it kept no pair) */
    Counted heard = {&a->cs, buf, bare ? 0 : bulk};
    a->cs.as_of = true, atomic_store(&a->cs.beside, true); /* read by the binder as of what it has heard, however far they have got */
    Aside *counting = aside_begin(a->crew, counters_heard, &heard); /* on a core of their own, beside the places */
    size_t t0 = now_ms();
    rings->unsaid = true; /* nothing is told or said of what the many places hear: the figures learn the same without it */
    Seen seen = {a->sees, rings, buf, sight ? bulk : 0, 0};
    Knower was[16]; /* with a card of their own the rings hear beside the places, and say nothing there till they have heard */
    if (h->n_knowers) memcpy(was, h->knower, h->n_knowers * sizeof *was); /* bare, there are none */
    for (size_t j = 0; j < h->n_knowers && a->eye; j++)
        if (h->knower[j].self == rings) h->knower[j] = (Knower){NULL, inert_hears, inert_hears, inert_rests, inert_says, h->knower[j].beside, h->knower[j].hers,
                                                                NULL, NULL, NULL, NULL, NULL, NULL, NULL};
    Aside *seeing = a->eye ? aside_begin(a->crew, rings_in_order, &seen) : NULL;
    if (!a->eye) rings_in_order(&seen);
    size_t t1 = now_ms();
    size_t *place = malloc(places * sizeof *place), *sym = malloc(places * sizeof *sym), most = 0;
    for (size_t k = 0; k < places; k++) most = (k + 1) * bulk / places - k * bulk / places > most ? (k + 1) * bulk / places - k * bulk / places : most;
    if (a->card) holarchy_lay(h, a->card);
    if (a->budget) h->lend_most = a->budget / places >> 3, h->hold.window = h->stretch_most = h->lend_most << 1 << 1, h->hold.whole = h->here; /* the
                * lendings, the hold and the stretches bounded with the medium: its budget shared by the places, a lending's units
                * some eight runs each (on a gigabyte at 16,384 places the lendings to 256 units held 33 million runs at 3,800
                * moments, and grew; and level 1's card moment, counting stretches to 16,384 units at every place, took 2 seconds a
                * sixteenth of 256 MB at first and 9 at last) */
    size_t spent = 0, counted = 0, W = hold_lg((size_t)1 << (SPAN_PLACES >> 1)), from = 0; /* the bits a letter, the second half of the moments */
    if (a->load_from) {
        FILE *lf = fopen(a->load_from, "rb");
        if (!lf || fread(&from, sizeof from, 1, lf) != 1) refuse("a holarchy to load");
        holarchy_load(h, lf), fclose(lf), from++;
    }
    for (size_t t = from; t < most; t++) {
        size_t m = 0;
        for (size_t k = 0; k < places; k++)
            if (k * bulk / places + t < (k + 1) * bulk / places) place[m] = k, sym[m++] = buf[k * bulk / places + t];
        holarchy_moment(h, m, place, sym);
        if (a->budget && h->lv[0].m.n_v > a->budget) holarchy_compact(h, a->budget - (a->budget >> 1 >> 1));
        if (a->save_to && t == a->save_at) {
            FILE *sf = fopen(a->save_to, "wb");
            if (!sf || fwrite(&t, sizeof t, 1, sf) != 1) refuse("a holarchy to save");
            holarchy_save(h, sf), fclose(sf);
            if (a->log) fprintf(a->log, "saved after moment %zu to %s\n", t, a->save_to);
            exit(0);
        }
        for (size_t i = 0; t >= most / 2 && i < m; i++, counted++) spent += h->lv[0].out[i].flow ? W - hold_lg(h->lv[0].out[i].flow) : W + ((size_t)1 << HOLD_FRACTION);
        if (bare && a->budget && a->log && (t + 1) % (most / 16 + 1) == 0) /* the bounded gate's way along, a sixteenth at a time */
            fprintf(a->log, "heard to moment %zu of %zu in %zu ms, vertices %zu and %zu\n", t + 1, most, now_ms() - t1, h->lv[0].m.n_v, h->n > 1 ? h->lv[1].m.n_v : 0);
    }
    holarchy_heard(h);
    a->places_ms = now_ms() - t1, a->spent = spent, a->counted = counted, a->bulk = bulk, a->moments = most;
    if (bare && a->budget) return; /* the bounded medium's gate: the stream heard, and nothing written (the caller ends) */
    if (a->card) holarchy_lay(h, NULL);
    free(place), free(sym);
    aside_end(seeing); /* the rings have heard: her place keeps the period they had */
    if (h->n_knowers) memcpy(h->knower, was, h->n_knowers * sizeof *was); /* the rings have heard */
    a->rings_ms = seen.ms, a->order_ms = t1 - t0, a->counters_ms = now_ms();
    aside_end(counting), a->counters_ms = now_ms() - a->counters_ms; /* what the counters took past the places */
}

void athena_hear(Athena *a, size_t symbol) { holarchy_hear(&a->h, symbol); }

size_t athena_say(Athena *a) { return holarchy_say(&a->h); }

void athena_free(Athena *a) {
    for (size_t i = 0; i < a->n_kept; i++) free(a->kept[i].places);
    free(a->kept);
    steps_free(&a->st), counters_free(&a->cs), holarchy_registers_free(&a->reg), holarchy_free(&a->h), rings_free(&a->rings), simplex_free(&a->mouth);
    card_close(a->eye);
    *a = (Athena){0};
}
