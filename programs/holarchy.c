/* holarchy.c: the holarchy's lines (reference/HOLARCHY.txt, derived by reference/holarchy.py), `holarchy panel` (a panel's prompts
 * answered, run_panel) and `holarchy free` (a long write for the reads, run_free). */
#include "holarchy/holarchy.h"
#include "ring/ring.h"
#include "transport/voice.h"
#include "transport/hearing.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <sched.h>
#include <unistd.h>

static Crew *crew; /* the cores the hold tries its spans on: every core, or as many as `cores=K` names (1, the caller alone) */
static Card *card; /* or the card, asked for by `card` (`card=here`: the processor standing in for it) */
static bool hers;  /* `hers`: the counters' and the steps' states are hers to fix as she says, told whole then (src/simplex) */
static bool voiced; /* `voiced`: the class held tells the letters as she says from the bottom's wave (holarchy_voice) */
static bool sight;  /* `sight`: the rings and their forbidding saying are knowers of the letters too (rings_knower, rings_gate) */
static size_t pixel_kinds = 2, pixel_first; /* `kinds=K`, `first=P`: a pixel is one of K kinds, the octets P to P + K - 1 (two from
                                             * nought: lit or not; sixteen greys from 16, octets the world's text never holds) */
static size_t asks, shown_n;                  /* `asks=N`: each name heard before a raster asked for N times after the panel */
static const char *asked_out, *shown_path;    /* `asked=OUT.pgm`; `shown=FILE:M`: M lines of FILE kept back, shown for a name */
static const char *shown_path2;               /* a second `shown=FILE:M`, counted apart (sound's rasters beside sight's) */
static size_t shown_n2;
static const char *judge_path; /* `judge=FILE`: named rasters (a name, its pixels, a line end, as the world lays them), the judge
                                * of her drawings outside her: the one of them nearest a drawing, each moved to its own centre of
                                * ink, by the pixels that differ (Fable's rule, December 15: a drawing is judged by a judge outside
                                * the table that drew it; on the 60,000 heard it names 1,867 of the first 2,000 test digits) */

/* A raster of side x side pixels (nought: no ink), moved so its whole-number centre of ink is the middle, as bits. */
static void centred_bits(const unsigned char *px, size_t side, uint64_t *bits, size_t words) {
    size_t sy = 0, sx = 0, ink = 0, cy = side >> 1, cx = side >> 1;
    for (size_t y = 0; y < side; y++)
        for (size_t x = 0; x < side; x++)
            if (px[y * side + x]) sy += y, sx += x, ink++;
    if (ink) cy = sy / ink, cx = sx / ink;
    memset(bits, 0, words * sizeof *bits);
    for (size_t y = 0; y < side; y++)
        for (size_t x = 0; x < side; x++) {
            size_t ty = y + (side >> 1), tx = x + (side >> 1); /* moved by (middle - centre), kept unsigned */
            if (!px[y * side + x] || ty < cy || tx < cx || ty - cy >= side || tx - cx >= side) continue;
            size_t at = (ty - cy) * side + (tx - cx);
            bits[at >> 6] |= (uint64_t)1 << (at & 63);
        }
}

typedef struct { uint64_t *bits; unsigned char *name; size_t n, words; } Judge;

static Judge judge_of(const char *path, size_t side, size_t first, size_t kinds) { /* the named rasters, each centred */
    Judge j = {0};
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    size_t line = side * side + 1 + 1 + 1, cap = 0;
    unsigned char *buf = malloc(line), *px = malloc(side * side);
    j.words = (side * side + 63) >> 6;
    while (fread(buf, 1, line, f) == line) {
        j.bits = room_for(j.bits, &cap, (j.n + 1) * j.words, sizeof *j.bits);
        j.name = resized(j.name, j.n + 1, 1), j.name[j.n] = buf[0];
        for (size_t k = 0; k < side * side; k++) px[k] = buf[1 + k] - first < kinds && (buf[1 + k] - first) << 1 >= kinds; /* inked */
        centred_bits(px, side, j.bits + j.n * j.words, j.words), j.n++;
    }
    fclose(f), free(buf), free(px);
    return j;
}

static unsigned char judged(const Judge *j, const unsigned char *grey, size_t side) { /* the name of the nearest */
    unsigned char *px = malloc(side * side), best_name = 0;
    uint64_t *b = malloc(j->words * sizeof *b);
    for (size_t k = 0; k < side * side; k++) px[k] = grey[k] >= 128;
    centred_bits(px, side, b, j->words);
    size_t best = NONE;
    for (size_t i = 0; i < j->n; i++) {
        size_t d = 0;
        for (size_t w = 0; w < j->words; w++) d += (size_t)__builtin_popcountll(j->bits[i * j->words + w] ^ b[w]);
        if (d < best) best = d, best_name = j->name[i];
    }
    free(px), free(b);
    return best_name;
}
static size_t tail;       /* `tail=N`: of a world heard as many places, the last N octets (from a line's start) are heard at one
                           * place after the rest, the knowers telling: there their junctions learn their trust */
static const char *save_to = NULL, *load_from = NULL; /* `save=FILE save_at=T`: the holarchy saved after moment T, and the run
                                                         * ends; `load=FILE`: it is read back and the world heard on from there */
static size_t save_at = 0;
static size_t budget = 0; /* `budget=V`: the bottom level's medium kept within V vertices, three quarters of it kept as it passes */
static size_t places = 1; /* `places=P`: the world heard as P places at once, each its own stretch of it, the bottom level on the
                           * card when there is one */
static const char *traced; /* `trace=again,bind`: the panel's rows so labelled are traced (trace_row) */
static size_t forks;       /* `forks=K`: the questions after the hearing asked over K processes at once (nought: every core's) */
static bool classes_known; /* `classes`: classes of level 1's units heard by a medium of their own, lent level 1 at her place */
static bool classes_letters; /* `letters`: the classes' mixture lent level 0 too, as the letters that may come next */
static bool classes_bind;    /* `bindclasses`: the binder's edges fall back to the classes */
static bool classes_alike;   /* `lexicon`: the letters lent as with `letters`, every class alike: her units' counts alone, spelled out */
static bool units_lent;      /* `spelled`: every place lent the units through its run, as the letters that may come next */
static const char *gauged = "prose,world"; /* `gauge=prose,world`: the kinds of row whose writes are heard back for the gauge */
static bool prices; /* retain paired per-symbol flows of the reference in the gauge log */
static bool walls;           /* `walls`: the counters' open mark's closer a wall, floating: the unit before it drawn by its flow met
                              * by the wall's flow back as near as the wall is, by the mean as far */
static bool carry;           /* `carry`: a raster's pixels cut into units at the first ring's carry, where the band begins and
                              * where it ends, as the rings had it having heard as much: no place waits on the card to cut */
static bool kinded_on;       /* `kinded`: the octets no UTF-8 text holds are kinds of a count, a unit of them ending where the kind
                              * changes (the plan's path of kinds, Work 5) */
static bool fine_figures = true; /* the rings' figures hold the band below the coarse one too (a sound's levels, not loud or quiet
                                  * alone); `coarse`: the coarse band alone */
static bool lines;           /* `lines`: the hold's stretches lie against the ends of lines (an utterance and its name one stretch) */
static bool plain;           /* `plain`: her mouth drives a symbol by its flow alone where nothing ahead sends flow back (an open
                              * stretch: text), at the letters and at level 1's units, not by its flow met by itself (simplex.h) */
static bool masked = true;   /* a run of the places not ended by a separator ends where the certainty halved a symbol before, so
                              * every moment of many places is queued on the card; `unmasked`: where it halves the symbol itself */
static bool units_known; /* `units`: a Steps over level 1's units (Fable's plan, work 3), the unit it foretells spelled to her letters */
static bool bare;          /* `bare`: no steps and no counters: the medium, its levels and the hold alone, as the bounded medium's
                            * gate streams them */
static bool bound;         /* `bound`: the registers a knower of her letters (holarchy_registers), at her place */
static bool eligible, unpaired, compare, host_compare;
static enum VoteRule vote_rule;
static bool meter, cycle, anchor, immediate, review, paths, boundary, continue_path, unitage, age_last, conditional, earned, surplus, timed, relative, exact_age, paired_age;
static bool notaught;      /* skip the second, unlabelled adaptation pass over the shown turns */
static bool nobindsec, grouped; /* controls for the binder's second-unit rule */
static bool mute_returns;  /* identical hearing, suppress only the register vote on the panel */
static bool portable, coupled;
static bool priced, extend_cut, remember, roles, retain_counts;
static enum Interval interval;
static bool conditioned, mute_prior, nearest;
static enum Prior prior_kind;
static enum ExchangeRule exchange_rule;
static const char *after;  /* `after=S`: heard at one place, how often she missed the letter after each S in the world */
static const char *knower_name[16]; /* the knowers' names, in the order known */
enum { P_START, P_COUNTERS, P_RINGS, P_PLACES, P_TAIL, P_PANEL, P_SIGHT, PARTS }; /* the panel's parts, timed (part[P_START]: when it began) */
static const char *const parts_named[PARTS] = {"", "counters past the places", "rings in order", "places", "tail", "panel", "sight"};
static size_t part[PARTS];

static size_t now_ms(void) {
    struct timespec ts = {0};
    return clock_gettime(CLOCK_MONOTONIC, &ts), (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

static char shown(size_t sym) { /* a symbol as the dissection prints it: a line end '/', octets 0 to 9 (a raster's kinds) the keys above the digits */
    return sym == '\n' ? '/' : sym < 10 ? ")!@#$%^&*("[sym] : (sym >= 32 && sym < 127) ? (char)sym : ' ';
}

/* A row traced: at each letter she says, the five her wave gives most, each with the part of the wave (to 1,000) each part of
 * her gives it: the contexts (with the medium's stretches), each lent junction by what lends it, each knower; and as a unit
 * begins, the five units level 1's wave gives most. On standard error. */
/* With `dissect` (holarchy dissect), each traced row's letters are also kept whole, a look a letter, and read once her write is
 * known (dissect_row): every port's flow and the drive her mouth lays on it; what the contexts alone give it (every organ's
 * junction held to nothing), of that the ground's escape, and the deepest context that gives it; and each organ's own push on it,
 * the flow with every organ less the flow with that organ held to nothing (an organ: each junction lent her letters, a lending
 * of level 1's units or a knower's telling). Integers throughout: parts of the wave W, to a thousand. */
typedef struct {
    size_t np, n_org, *sym, *flow, *drive, *ctx, *lent, *ground, *depth, *without, *alone; /* by port (lent: the lendings on, the tellings
                                                                                           * off); without and alone by (organ, port) */
    size_t *tilt;                                 /* by (organ, port): a telling's own tilt, its mass over the flow it was told, to 1,000 */
    char (*org)[16];
} Look;
typedef struct { Holarchy *h; const char *want; size_t at, cuts, *want_sym, n_want; Look *look; size_t n_look, look_cap; } Trace;
static bool dissecting; /* `dissect`: traced rows dissected, and the fold and margins read after the hearing */

static const char *part_name(const Holarchy *h, size_t j, char *buf) {
    size_t n = h->n_knowers ? h->n_knowers : 1;
    const Lendings *P = h->n_places > h->here ? &h->places[h->here] : NULL;
    if (P && j < P->n_lending) return snprintf(buf, 16, "lend%zu", P->lending[j].span), buf;
    size_t owner = holarchy_share_owner(h,j);
    if (owner != NONE) return snprintf(buf, 16, "%s", knower_name[owner]), buf;
    if (j < SIMPLEX_TOLD) return snprintf(buf, 16, "lent%zu", j), buf;
    return snprintf(buf, 16, "%s.%zu", knower_name[(j - SIMPLEX_TOLD) % n], (j - SIMPLEX_TOLD) / n), buf;
}

static void top_five(const size_t *flow, size_t n, size_t *top) { /* the five ports flow gives most, most first */
    for (size_t r = 0; r < 5; r++) top[r] = NONE;
    for (size_t p = 0; p < n; p++)
        for (size_t r = 0, x = p, y; r < 5 && x != NONE; r++)
            if (top[r] == NONE || flow[x] > flow[top[r]]) y = top[r], top[r] = x, x = y;
}

static void spelled(const Holarchy *h, size_t u, size_t most) { /* unit u of level 0, quoted */
    size_t part[64], len = holarchy_spell(h, 0, u, part, 64);
    fputs(" '", stderr);
    for (size_t i = 0; i < len && i < most; i++) fputc(shown(part[i]), stderr);
    fputc('\'', stderr);
}

static const char *part_name(const Holarchy *h, size_t j, char *buf);

static void looked(Trace *t, Simplex *m) { /* this letter's look, as her mouth is about to draw it */
    size_t np = m->n_ports, n_org = m->n_lent;
    t->look = room_for(t->look, &t->look_cap, t->n_look + 1, sizeof *t->look);
    Look *l = &t->look[t->n_look++];
    l->np = np, l->n_org = n_org;
    l->sym = nought(np * (1 + 1 + 1 + 1 + 1 + 1 + 1 + n_org + n_org + n_org) + 1, sizeof *l->sym);
    l->flow = l->sym + np, l->drive = l->flow + np, l->ctx = l->drive + np, l->lent = l->ctx + np, l->ground = l->lent + np, l->depth = l->ground + np;
    l->without = l->depth + np, l->alone = l->without + n_org * np, l->tilt = l->alone + n_org * np;
    l->org = nought(n_org + 1, sizeof *l->org);
    size_t *total = nought(n_org + 1, sizeof *total);
    for (size_t p = 0; p < np; p++) l->sym[p] = m->port_sym[p], l->flow[p] = m->flow[p];
    simplex_drives(m, l->drive);
    for (size_t j = 0; j < n_org; j++) total[j] = m->lent[j].total, m->lent[j].total = 0, part_name(t->h, j, l->org[j]);
    simplex_flow(m); /* the contexts alone */
    for (size_t p = 0; p < np; p++) {
        size_t d;
        l->ctx[p] = m->flow[p], (void)simplex_contexts_give(m, p, &l->ground[p], &d), l->depth[p] = d;
    }
    for (size_t j = 0; j < n_org; j++) { /* each organ alone, the others held to nothing */
        if (!total[j]) {
            memcpy(l->alone + j * np, l->ctx, np * sizeof *l->ctx);
            continue;
        }
        m->lent[j].total = total[j], simplex_flow(m), m->lent[j].total = 0;
        memcpy(l->alone + j * np, m->flow, np * sizeof *m->flow);
    }
    for (size_t j = 0; j < n_org; j++) m->lent[j].total = m->lent[j].flowed ? 0 : total[j];
    simplex_flow(m), memcpy(l->lent, m->flow, np * sizeof *m->flow); /* the lendings on, the tellings off */
    for (size_t j = 0; j < n_org; j++) m->lent[j].total = total[j];
    simplex_flow(m); /* every organ as she writes, what each holds read from it */
    for (size_t j = 0; j < n_org; j++) { /* each telling's own tilt where it keeps the flow it was told */
        const Lent *lj = &m->lent[j];
        size_t M = 0, F = 0;
        for (size_t i = 0; lj->flowed && i < lj->len; i++) M += lj->mass[i], F += lj->flowed[i];
        for (size_t i = 0; lj->flowed && i < lj->len && M && F; i++)
            if (lj->port[i] < np && lj->flowed[i]) l->tilt[j * np + lj->port[i]] = (size_t)(((unsigned __int128)lj->mass[i] * F * 1000) / ((unsigned __int128)lj->flowed[i] * M));
    }
    for (size_t j = 0; j < n_org; j++) { /* each organ held to nothing in turn; a told one (each told the flow as it stood, the
                                          * tellings before it in it) by its tilt alone: what it holds spread as that flow was */
        if (!total[j]) {
            memcpy(l->without + j * np, l->flow, np * sizeof *l->flow);
            continue;
        }
        const Lent *lj = &m->lent[j];
        if (lj->flowed && lj->held) {
            size_t held = lj->held, all = 0, *told = nought(np + 1, sizeof *told);
            for (size_t p = 0; p < np; p++) told[p] = l->flow[p]; /* the flow it was told where it keeps it, else as it stands */
            for (size_t i = 0; i < lj->len; i++)
                if (lj->port[i] < np) told[lj->port[i]] = lj->flowed[i];
            for (size_t p = 0; p < np; p++) all += told[p];
            for (size_t p = 0; p < np; p++) {
                size_t gift = simplex_lent_gives(m, j, p), spread = all ? (size_t)(((unsigned __int128)held * told[p]) / all) : 0;
                l->without[j * np + p] = l->flow[p] - gift + spread;
            }
            free(told);
            continue;
        }
        m->lent[j].total = 0, simplex_flow(m), m->lent[j].total = total[j];
        memcpy(l->without + j * np, m->flow, np * sizeof *m->flow);
    }
    simplex_flow(m); /* and the flow she writes from, as it was */
    free(total);
}

static void traced_flow(void *self, Simplex *m) {
    Trace *t = self;
    Holarchy *h = t->h;
    char buf[16];
    if (dissecting) { /* kept for the dissection, as far as the world's going-on runs (a free write's first 256) */
        if (t->at < (t->n_want ? t->n_want : (size_t)1 << 1 << 1 << 1 << 1 << 1 << 1 << 1 << 1)) looked(t, m);
        t->at++, t->cuts = h->lv[0].cuts;
        return;
    }
    size_t top[5], W = m->wave;
    if (h->n > 1 && h->lv[0].cuts != t->cuts && h->lv[1].m.n_ports) { /* a unit has closed: what level 1 expects next */
        Simplex *u = &h->lv[1].m;
        simplex_flow(u), top_five(u->flow, u->n_ports, top);
        fprintf(stderr, "    unit next:");
        for (size_t r = 0; r < 5 && top[r] != NONE; r++)
            spelled(h, u->port_sym[top[r]], 16), fprintf(stderr, " %zu", u->flow[top[r]] * 1000 / W);
        fprintf(stderr, "\n");
    }
    top_five(m->flow, m->n_ports, top);
    fprintf(stderr, "    letter %zu want '%c':", t->at, t->at < t->n_want ? shown(t->want_sym[t->at]) : '-');
    for (size_t r = 0; r < 5 && top[r] != NONE; r++) {
        size_t p = top[r], lent = 0;
        fprintf(stderr, "%s'%c' %zu =", r ? " |" : " ", shown(m->port_sym[p]), m->flow[p] * 1000 / W);
        for (size_t j = 0; j < m->n_lent; j++) {
            size_t g = simplex_lent_gives(m, j, p);
            if (g * 1000 / W) fprintf(stderr, " %s %zu", part_name(h, j, buf), g * 1000 / W);
            lent += g;
        }
        fprintf(stderr, " contexts %zu", (m->flow[p] - lent) * 1000 / W);
    }
    fprintf(stderr, "\n");
    t->at++, t->cuts = h->lv[0].cuts;
}

/* The dissection of a traced row, once her write (said, n) is known. At each letter: the letter she said and the world's (while
 * her write still runs with the world's); the depth of the deepest context giving what she said (nought: the ground's escape
 * alone); the five ports her mouth drives most, each with its flow and drive, the ground's and the deeper contexts' gifts and
 * each organ's; and where she left the world's letter, each organ's reflection, (what it gives hers - what it gives the world's)
 * over their sum, toward whichever it favours. Then each organ's power over the row: the mass it holds, what of it reaches the
 * letter she says and (while aligned) the world's, how often its own most-given letter is the one she says, and which organs'
 * most-given letters agree; and how often what she said was given by contexts of each depth. */
static size_t push_of(const Look *l, size_t j, size_t p, bool *toward) { /* organ j's push on port p, and its way */
    size_t with = l->flow[p], without = l->without[j * l->np + p];
    *toward = with >= without;
    return with >= without ? with - without : without - with;
}

static void dissect_row(const Trace *t, const char *label, const size_t *said, size_t n) {
    const Holarchy *h = t->h;
    size_t W = h->lv[0].m.wave, steps = t->n_look < n ? t->n_look : n, K = steps ? t->look[0].n_org : 0, half = SPAN_PLACES >> 1 >> 1;
    size_t *moved = nought(K + 1, sizeof *moved), *up = nought(K + 1, sizeof *up), *down = nought(K + 1, sizeof *down);
    size_t *w_up = nought(K + 1, sizeof *w_up), *w_down = nought(K + 1, sizeof *w_down), *steer = nought(K + 1, sizeof *steer), *top = nought(K + 1, sizeof *top);
    size_t *agree = nought(K * K + 1, sizeof *agree), by_depth[SPAN_PLACES + 1] = {0}, n_aligned = 0, n_read = 0, ctx_hers = 0, ground_hers = 0;
    bool still = t->n_want > 0;
    for (size_t i = 0; i < steps; i++) {
        const Look *l = &t->look[i];
        size_t ps = NONE, pw = NONE, best[5];
        unsigned __int128 all = 0;
        bool way, aligned;
        if (l->n_org != K) continue; /* the organs moved: read the letters where they stand as the row began */
        for (size_t p = 0; p < l->np; p++) {
            if (l->sym[p] == said[i]) ps = p;
            if (i < t->n_want && l->sym[p] == t->want_sym[i]) pw = p;
            all += l->drive[p];
        }
        if (ps == NONE) continue;
        aligned = still && pw != NONE, n_aligned += aligned, n_read++;
        by_depth[l->depth[ps] < SPAN_PLACES ? l->depth[ps] : SPAN_PLACES]++;
        ctx_hers += l->ctx[ps] >> half, ground_hers += l->ground[ps] >> half;
        fprintf(stderr, "DISSECT %s t=%zu she '%c' world '%c'%s depth=%zu%s:", label, i, shown(said[i]), i < t->n_want ? shown(t->want_sym[i]) : '-',
                aligned ? "" : " (apart)", l->depth[ps], l->depth[ps] ? "" : " (the ground's escape)");
        top_five(l->drive, l->np, best);
        for (size_t r = 0; r < 5 && best[r] != NONE; r++) {
            size_t p = best[r];
            fprintf(stderr, " | '%c' flow %zu drive %zu contexts %zu (ground %zu) lendings %s%zu tellings %s%zu", shown(l->sym[p]), l->flow[p] * 1000 / W,
                    all ? (size_t)((unsigned __int128)l->drive[p] * 1000 / all) : 0, l->ctx[p] * 1000 / W, l->ground[p] * 1000 / W, l->lent[p] >= l->ctx[p] ? "+" : "-",
                    (l->lent[p] >= l->ctx[p] ? l->lent[p] - l->ctx[p] : l->ctx[p] - l->lent[p]) * 1000 / W, l->flow[p] >= l->lent[p] ? "+" : "-",
                    (l->flow[p] >= l->lent[p] ? l->flow[p] - l->lent[p] : l->lent[p] - l->flow[p]) * 1000 / W);
            for (size_t j = 0; j < K; j++)
                if (l->tilt[j * l->np + p]) fprintf(stderr, " %s tilt %zu", l->org[j], l->tilt[j * l->np + p]);
            for (size_t j = 0; j < K; j++) {
                size_t m = push_of(l, j, p, &way), a = l->alone[j * l->np + p], c = l->ctx[p];
                if (m * 1000 / W || (a > c ? a - c : c - a) * 1000 / W)
                    fprintf(stderr, " %s %s%zu (alone %s%zu)", l->org[j], way ? "+" : "-", m * 1000 / W, a >= c ? "+" : "-", (a > c ? a - c : c - a) * 1000 / W);
            }
        }
        if (aligned && ps != pw) {
            fprintf(stderr, " || she left the world's '%c' (flow %zu, contexts %zu, ground %zu):", shown(l->sym[pw]), l->flow[pw] * 1000 / W, l->ctx[pw] * 1000 / W, l->ground[pw] * 1000 / W);
            for (size_t j = 0; j < K; j++) {
                bool ws, ww;
                size_t ms = push_of(l, j, ps, &ws), mw = push_of(l, j, pw, &ww);
                if ((ms + mw) * 1000 / W) fprintf(stderr, " %s %s%zu on hers %s%zu on the world's", l->org[j], ws ? "+" : "-", ms * 1000 / W, ww ? "+" : "-", mw * 1000 / W);
            }
        }
        fputc('\n', stderr);
        for (size_t j = 0; j < K; j++) {
            size_t most = NONE, mg = 0, sum_j = 0;
            for (size_t p = 0; p < l->np; p++) {
                size_t m = push_of(l, j, p, &way);
                sum_j += m >> half;
                if (way && m > mg) mg = m, most = p;
            }
            size_t ms = push_of(l, j, ps, &way);
            moved[j] += sum_j, (way ? up : down)[j] += ms >> half, top[j] = most, steer[j] += most == ps;
            if (aligned) {
                size_t mw = push_of(l, j, pw, &way);
                (way ? w_up : w_down)[j] += mw >> half;
            }
        }
        for (size_t a = 0; a < K; a++)
            for (size_t b = 0; b < K; b++) agree[a * K + b] += top[a] != NONE && top[a] == top[b];
        if (still && (pw == NONE || ps != pw)) still = false;
    }
    if (steps) { /* the organs, and how much of the wave each held at the first letter */
        fprintf(stderr, "DISSECT organs %s:", label);
        for (size_t j = 0; j < K; j++) {
            size_t moved1 = 0;
            bool way;
            size_t alone1 = 0;
            for (size_t p = 0; p < t->look[0].np; p++) {
                size_t a = t->look[0].alone[j * t->look[0].np + p], c = t->look[0].ctx[p];
                moved1 += push_of(&t->look[0], j, p, &way), alone1 += a > c ? a - c : c - a;
            }
            if (moved1 * 1000 / W || alone1 * 1000 / W) fprintf(stderr, " %s (moves %zu, alone %zu)", t->look[0].org[j], moved1 * 1000 / W, alone1 * 1000 / W);
        }
        fputc('\n', stderr);
    }
    size_t Wh = W >> half;
    if (n_read)
        fprintf(stderr, "DISSECT power %s contexts alone: to hers %zu, of it the ground's escape %zu, over %zu letters (%zu with the world)\n", label,
                ctx_hers * 1000 / Wh / n_read, ground_hers * 1000 / Wh / n_read, n_read, n_aligned);
    for (size_t j = 0; j < K && n_read; j++) {
        if (!(moved[j] * 1000 / Wh / n_read)) continue; /* an organ that moves nothing */
        fprintf(stderr, "DISSECT power %s organ=%s moves %zu: on hers +%zu -%zu, on the world's +%zu -%zu, steers %zu of %zu; its most pushed is another's:", label, t->look[0].org[j],
                moved[j] * 1000 / Wh / n_read, up[j] * 1000 / Wh / n_read, down[j] * 1000 / Wh / n_read, n_aligned ? w_up[j] * 1000 / Wh / n_aligned : 0,
                n_aligned ? w_down[j] * 1000 / Wh / n_aligned : 0, steer[j], n_read);
        for (size_t b = 0; b < K; b++)
            if (b != j && agree[j * K + b]) fprintf(stderr, " %s %zu", t->look[0].org[b], agree[j * K + b]);
        fputc('\n', stderr);
    }
    fprintf(stderr, "DISSECT momentum %s the letters she said, by the deepest context giving each (0: the ground's escape):", label);
    for (size_t d = 0; d <= SPAN_PLACES; d++)
        if (by_depth[d]) fprintf(stderr, " %zu:%zu", d, by_depth[d]);
    fputc('\n', stderr);
    free(moved), free(up), free(down), free(w_up), free(w_down), free(steer), free(top), free(agree);
}

static void trace_heard(Holarchy *h, const char *label, const char *prompt) { /* the prompt's cut, and level 1's units in it */
    fprintf(stderr, "TRACE %s cut: '", label);
    for (const char *c = prompt; *c; c++) {
        size_t before = h->lv[0].cuts;
        holarchy_hear(h, (unsigned char)*c);
        if (h->lv[0].cuts > before && c > prompt) fputc('|', stderr);
        fputc(shown((unsigned char)*c), stderr);
    }
    fprintf(stderr, "'\n    level 1 heard:");
    for (size_t i = h->prompt_at; i < h->hold.n_seq; i++) spelled(h, h->hold.seq[i], 64);
    fprintf(stderr, "\n");
}

static const size_t laps[3] = {37, 21, 13};

/* The 64 sentences of a subject, a verb and an object, the j-th taken at j = i m modulo 64, so no lap repeats another's order. */
static size_t lap(char *text, size_t cap, size_t m) {
    const char *subject[4] = {"the cat", "the dog", "a bird", "my aunt"}, *verb[4] = {"saw", "fed", "met", "heard"};
    const char *object[4] = {"the fox.", "a cow.", "her son.", "the king."};
    size_t len = 0;
    for (size_t i = 0; i < 64; i++) {
        size_t j = i * m % 64;
        len += (size_t)snprintf(text + len, cap - len, "%s %s %s ", subject[j % 4], verb[j / 4 % 4], object[j / 16 % 4]);
    }
    return len;
}

/* What she writes after a prompt, up to `most` symbols, into out (room for most + 1). */
static void written(Holarchy *h, const char *prompt, size_t most, char *out) {
    holarchy_reset(h);
    for (const char *c = prompt; *c; c++) holarchy_hear(h, (unsigned char)*c);
    holarchy_close(h);
    size_t sym[512], w = 0;
    while (w < most) {
        size_t m = holarchy_write(h, sym + w, 512 - w);
        if (!m) break;
        w += m;
    }
    for (size_t i = 0; i < w && i < most; i++) out[i] = (char)sym[i];
    out[w < most ? w : most] = 0;
}

/* A small world: three laps heard one after another; then where the bottom level cuts two sentences it has not heard, and what she
 * writes after a prompt. */
static void run_world(void) {
    char text[8192] = {0};
    size_t len = 0;
    for (size_t l = 0; l < 3; l++) len += lap(text + len, sizeof text - len, laps[l]);
    Holarchy h;
    holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card);
    for (size_t i = 0; i < len; i++) holarchy_hear(&h, (unsigned char)text[i]);
    const char *unheard[2] = {"the dog heard a cow. ", "my aunt fed the king. "};
    char shown[2][64] = {{0}};
    for (size_t k = 0; k < 2; k++) {
        size_t w = 0;
        for (const char *c = unheard[k]; *c; c++) {
            size_t before = h.lv[0].cuts;
            holarchy_hear(&h, (unsigned char)*c);
            if (h.lv[0].cuts > before) shown[k][w++] = '|';
            shown[k][w++] = *c;
        }
    }
    printf("units heard=%zu L0_units=%zu L1_symbols=%zu cuts='%s' '%s'\n", len, h.lv[0].n_units, h.lv[1].m.n_ports, shown[0], shown[1]);
    char out[121];
    written(&h, "the dog ", 120, out);
    printf("write prompt='the dog ' wrote='%s'\n", out);
    holarchy_free(&h);
}

/* Two voices, in runs of three paragraphs of eight sentences. A sentence is the voice's ("i fed my cat." or "she fed her cat.") when a
 * golden-section rotor (neighbouring Fibonacci numbers) is a multiple of three, and otherwise one both voices say ("the cow ran."),
 * so the voice is not in the nearest past of most sentences: it holds across the paragraphs alone. Then what she writes after a
 * prompt in each voice, with the class she holds. */
static char *two_voices(size_t *len_out) {
    const char *who[2][2] = {{"i", "my"}, {"she", "her"}}, *verb[4] = {"saw", "fed", "met", "heard"};
    const char *thing[4] = {"dog", "cat", "fox", "son"}, *both[4] = {"the cow ran.", "a bird sang.", "the sun set.", "it was late."};
    size_t lo = 1, hi = 1, len = 0, cap = 192 * 8 * 24;
    while (hi < 192 * 8) {
        size_t c = lo + hi;
        lo = hi, hi = c;
    }
    char *text = calloc(cap, 1);
    for (size_t b = 0; b < 192; b++)
        for (size_t i = 0; i < 8; i++) {
            size_t g = (8 * b + i) * lo / hi, v = b / 3 % 2;
            if (g % 3) len += (size_t)snprintf(text + len, cap - len, "%s ", both[(g + i) % 4]);
            else len += (size_t)snprintf(text + len, cap - len, "%s %s %s %s. ", who[v][0], verb[g % 4], who[v][1], thing[(8 * b + i + g) % 4]);
        }
    *len_out = len;
    return text;
}

static void print_trans(const Hold *t) {
    for (size_t c = 0; c < t->n_cls; c++)
        for (size_t d = 0; d < t->n_cls; d++) printf("%s%zu", d ? " " : c ? "," : "", t->trans[c * t->n_cls + d]);
    printf("\n");
}

static void run_voices(void) {
    size_t len;
    char *text = two_voices(&len);
    Holarchy h;
    holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card);
    for (size_t i = 0; i < len; i++) holarchy_hear(&h, (unsigned char)text[i]);
    printf("voices heard=%zu L1_symbols=%zu span=%zu classes=%zu trans=", len, h.lv[1].m.n_ports, h.hold.span, h.hold.n_cls);
    print_trans(&h.hold);
    const char *prompt[2] = {"i fed my cat. ", "she fed her cat. "};
    for (size_t k = 0; k < 2; k++) {
        char out[201];
        written(&h, prompt[k], 200, out);
        printf("voices prompt='%s' held=%zu wrote='%s'\n", prompt[k], h.held, out);
    }
    holarchy_free(&h);
    free(text);
}

/* Texts heard as places of one world at once, a moment a symbol, each place the symbol of its text at that moment while it lasts. */
static void moments(Holarchy *h, char *const *text, const size_t *len, size_t n) {
    size_t most = 0, place[3], sym[3];
    for (size_t k = 0; k < n; k++) most = len[k] > most ? len[k] : most;
    for (size_t t = 0; t < most; t++) {
        size_t m = 0;
        for (size_t k = 0; k < n; k++)
            if (t < len[k]) place[m] = k, sym[m++] = (unsigned char)text[k][t];
        holarchy_moment(h, m, place, sym);
    }
}

/* The world's three laps as three places heard at once, each level hearing the units its places cut in the next moment; then the
 * second place written from. The two voices in three places: the hold's stretches are each place's own. */
static void run_places(void) {
    char lapped[3][4096], *text[3] = {lapped[0], lapped[1], lapped[2]}, out[201];
    size_t len[3], heard = 0;
    for (size_t l = 0; l < 3; l++) heard += len[l] = lap(lapped[l], sizeof lapped[l], laps[l]);
    Holarchy h;
    holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card);
    if (card) holarchy_lay(&h, card); /* every level heard on the card */
    moments(&h, text, len, 3);
    if (card) holarchy_lay(&h, NULL);
    holarchy_enter(&h, 1);
    written(&h, "the dog ", 120, out);
    printf("places heard=%zu L0_units=%zu L1_symbols=%zu wrote='%s'\n", heard, h.lv[0].n_units, h.lv[1].m.n_ports, out);
    holarchy_free(&h);
    holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card); /* written from the bottom's wave */
    if (card) holarchy_lay(&h, card);
    moments(&h, text, len, 3);
    if (card) holarchy_lay(&h, NULL);
    holarchy_enter(&h, 1), holarchy_reset(&h);
    for (const char *c = "the dog "; *c; c++) holarchy_hear(&h, (unsigned char)*c);
    size_t w = 0;
    for (; w < 120; w++) out[w] = (char)holarchy_say(&h);
    out[w] = 0;
    printf("places said heard=%zu hits=%zu wrote='%s'\n", h.lv[0].m.heard, h.lv[0].m.hits, out);
    holarchy_free(&h);
    size_t all;
    char *voices = two_voices(&all);
    size_t third = all / 3;
    char *part[3] = {voices, voices + third, voices + third * 2};
    size_t plen[3] = {third, third, all - third * 2};
    holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card);
    if (card) holarchy_lay(&h, card);
    moments(&h, part, plen, 3);
    if (card) holarchy_lay(&h, NULL);
    printf("places voices L1_symbols=%zu span=%zu classes=%zu trans=", h.lv[1].m.n_ports, h.hold.span, h.hold.n_cls);
    print_trans(&h.hold);
    written(&h, "she fed her cat. ", 200, out);
    printf("places voices held=%zu wrote='%s'\n", h.held, out);
    holarchy_free(&h);
    free(voices);
}

/* Questions over `forks` forked processes, alone on the cores and off the card, each question beginning where the hearing left her,
 * so the answers (`size` octets each, shared) are the same from one process as from many. A row of text carries on only her carried
 * remainders, kept before the forks and taken again as each begins (afresh); a raster carries the rings' phases and the figures'
 * weights too, so from question `alone` on each is a process of its own, forked before any row is asked there. */
typedef struct { Simplex *m; size_t remainder, n; word *places; } Kept;
static Kept *kept;
static size_t n_kept, kept_cap;
static Rings *panel_rings; /* the panel's rings, whose crew no forked process has */

static void keep(Simplex *m) {
    kept = room_for(kept, &kept_cap, n_kept + 1, sizeof *kept);
    kept[n_kept] = (Kept){m, m->remainder, m->n_places, malloc(m->n_places * sizeof *m->places + 1)};
    if (m->n_places) memcpy(kept[n_kept].places, m->places, m->n_places * sizeof *m->places);
    n_kept++;
}

static void afresh(Holarchy *h) { /* a question begins: her remainders as the hearing left them, and no crew came with the process */
    for (size_t i = 0; i < n_kept; i++) {
        Simplex *m = kept[i].m;
        m->places = room_for(m->places, &m->places_cap, kept[i].n + 1, sizeof *m->places);
        memcpy(m->places, kept[i].places, kept[i].n * sizeof *m->places), m->n_places = kept[i].n, m->remainder = kept[i].remainder;
    }
    h->hold.crew = NULL;
    for (size_t k = 0; k < h->n; k++) h->lv[k].m.crew = NULL;
    if (panel_rings) panel_rings->crew = NULL;
}

/* The rings' whole turns, named for the questions' processes where the card is (rings_named): a room shared with them, a slot to a
 * process, where a question puts its turn and waits, and the panel's own process, holding the card, names it and says so. */
typedef struct { size_t n, F, slot; unsigned char *room; } Apart;
static Apart apart;
static size_t ask_slot; /* the slot of the process asking, set as it is forked */

static size_t *apart_state(size_t slot) { return (size_t *)(apart.room + slot * apart.slot); }

static void named_apart(void *ctx, const Met *as_heard, const Met *moved, const size_t *w, size_t *fin) { /* a question's side */
    (void)ctx;
    size_t *state = apart_state(ask_slot), L = (apart.F + 1) << 1;
    Met *m = (Met *)(state + 1);
    size_t *ws = (size_t *)(m + (apart.n << 1)), *fs = ws + L;
    memcpy(m, as_heard, apart.n * sizeof *m), memcpy(m + apart.n, moved, apart.n * sizeof *m), memcpy(ws, w, L * sizeof *ws);
    __atomic_store_n(state, 1, __ATOMIC_RELEASE);
    while (__atomic_load_n(state, __ATOMIC_ACQUIRE) != 1 + 1) sched_yield();
    memcpy(fin, fs, L * sizeof *fin), __atomic_store_n(state, 0, __ATOMIC_RELEASE);
}

static bool named_served(size_t slots) { /* the panel's side: each turn put, named; whether any was */
    bool any = false;
    for (size_t k = 0; k < slots; k++) {
        size_t *state = apart_state(k), L = (apart.F + 1) << 1;
        if (__atomic_load_n(state, __ATOMIC_ACQUIRE) != 1) continue;
        Met *m = (Met *)(state + 1);
        size_t *ws = (size_t *)(m + (apart.n << 1)), *fs = ws + L;
        rings_named(panel_rings, m, m + apart.n, ws, fs), __atomic_store_n(state, 1 + 1, __ATOMIC_RELEASE), any = true;
    }
    return any;
}

typedef void Ask(void *ctx, size_t i, unsigned char *out);
/* Questions 0 to n: those from `alone` on a process each, forked as the hearing left her from whichever process is free, and then
 * those under `alone` in the process each is dealt to, in turn (a raster asked after a row read what the row left in its process,
 * and its answer hung on which process asked it). */
static unsigned char *asked_apart(size_t n, size_t alone, size_t groups, size_t stride, size_t size, Ask *ask, void *ctx) {
    /* The first ask of a name writes its whole row of answers. Dispatch
     * that job once, without forking the empty slots that follow it. */
    size_t grouped = hold_product(groups,stride,"a panel's grouped asks");
    if (alone > n || grouped > n - alone || (groups && !stride)) refuse("a panel's answer slots");
    size_t tasks = n - grouped + groups;
    size_t bytes = hold_sum(hold_product(n,size,"a panel's slots"),1,"a panel's slots");
    unsigned char *all = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    size_t ways = forks ? forks : (size_t)sysconf(_SC_NPROCESSORS_ONLN);
    if (ways > tasks) ways = tasks;
    if (all == MAP_FAILED) fprintf(stderr, "holarchy: no room shared\n"), exit(1);
    fflush(stdout), fflush(stderr);
    bool served = card && card_processors(card) > 1 && panel_rings && panel_rings->zoned && panel_rings->n_ring && panel_rings->n_figure;
    if (served) { /* the whole turns named on the card, for every process */
        apart = (Apart){rings_places(panel_rings), panel_rings->n_figure, 0, NULL};
        apart.slot = sizeof(size_t) + (apart.n << 1) * sizeof(Met) + (((apart.F + 1) << 1) << 1) * sizeof(size_t);
        apart.room = mmap(NULL, ways * apart.slot + 1, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
        if (apart.room == MAP_FAILED) fprintf(stderr, "holarchy: no room shared\n"), exit(1);
        panel_rings->apart = named_apart, panel_rings->apart_ctx = NULL;
    }
    size_t *next = mmap(NULL, sizeof *next, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); /* the next question past the
                                                         * rows, taken by whichever process is free: a name's drawings are one
                                                         * question of seconds, and dealt in turn the 20 of them fell to 3 of 24 */
    if (next == MAP_FAILED) fprintf(stderr, "holarchy: no room shared\n"), exit(1);
    *next = alone;
    pid_t *worker = calloc(ways + 1, sizeof *worker);
    for (size_t w = 0; w < ways && w < n; w++) {
        worker[w] = fork();
        if (worker[w] < 0) refuse("a panel worker");
        if (!worker[w]) {
            crew_loose(crew); /* not on core 0 with the rest */
            ask_slot = w;
            for (size_t job; (job = __atomic_fetch_add(next, 1, __ATOMIC_RELAXED)) < tasks;) {
                size_t i = job - alone < groups ? alone + (job-alone)*stride : job - groups + grouped;
                pid_t c = fork();
                if (!c) ask(ctx, i, all + i * size), _exit(0);
                int child = 0;
                if (c < 0 || waitpid(c, &child, 0) != c || !WIFEXITED(child) || WEXITSTATUS(child)) _exit(1);
            }
            for (size_t i = w; i < alone && i < n; i += ways) ask(ctx, i, all + i * size); /* a row's process goes on to its next row */
            fflush(stderr), _exit(0);
        }
    }
    if (served) panel_rings->apart = NULL, rings_surface(panel_rings, card); /* here, the rings on the card while they ask */
    for (size_t w = 0, status = 0, left = ways < n ? ways : n; left;) { /* its own workers only: the caller may have children of its own */
        bool any = served && named_served(ways < n ? ways : n);
        for (w = 0; w < ways && w < n; w++) {
            int got = 0;
            pid_t r = worker[w] ? waitpid(worker[w], &got, served ? WNOHANG : 0) : 0;
            if (!r) continue;
            if (r != worker[w] || !WIFEXITED(got) || WEXITSTATUS(got)) status++;
            if (status) fprintf(stderr, "holarchy: a question's process failed\n"), exit(1);
            worker[w] = 0, left--, any = true;
        }
        if (!any) sched_yield();
    }
    if (served) rings_surface(panel_rings, NULL), munmap(apart.room, ways * apart.slot + 1), apart.room = NULL; /* and off it again */
    munmap(next, sizeof *next);
    free(worker);
    return all;
}

typedef struct { Holarchy *h; char (*line)[4096]; } Rows;

static size_t letter_cost(const Holarchy *h) { /* what the letter she has just heard cost her, to 2^-HOLD_FRACTION of a bit */
    size_t W = hold_lg((size_t)1 << (SPAN_PLACES >> 1)), f = h->lv[0].m.heard_flow;
    return f ? W - hold_lg(f) : W + ((size_t)1 << HOLD_FRACTION);
}

/* The gauge's commitment: a write heard back by her as its hearer, from where the prompt left her, and what its letters cost her
 * (the bits a letter, beside what the world's own going-on after the same prompt costs her). The questions teach nothing. */
static size_t heard_back(Holarchy *h, const char *prompt, const size_t *sym, size_t n, size_t *zero, size_t *flows) {
    size_t spent = 0;
    afresh(h), holarchy_reset(h);
    for (const char *c = prompt; *c; c++) holarchy_hear(h, (unsigned char)*c);
    for (size_t i = 0; i < n; i++) {
        holarchy_hear(h,sym[i]);
        spent += letter_cost(h), *zero += !h->lv[0].m.heard_flow;
        if (flows) flows[i] = h->lv[0].m.heard_flow;
    }
    return spent;
}

static size_t unescaped_syms(const char *c, size_t *out, size_t cap) { /* a field of a row, as she says or hears it, to its end */
    size_t n = 0;
    for (; *c && *c != '\t' && *c != '\n' && n < cap; c++)
        if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) out[n++] = c[1] == 'n' ? '\n' : '\t', c++;
        else if (c[0] == '\\' && (c[1] == '0' || c[1] == '1')) out[n++] = (size_t)(c[1] - '0'), c++; /* a pixel she said */
        else out[n++] = (unsigned char)*c;
    return n;
}

typedef struct { Holarchy *h; char (*line)[4096]; const unsigned char *answers; size_t each; const size_t *row; } Gauged;

/* Write the gauge from the original octets. The two-level display escapes cannot
 * distinguish 0 and 2, 1 and 3, or a backslash before n from a line end. */
enum { ROW_BYTES = 4096, WRITE_BYTES = ROW_BYTES * 2 };
typedef struct {
    char text[ROW_BYTES + WRITE_BYTES * 2 + 1];
    unsigned char raw[WRITE_BYTES];
    size_t length, named;
} Answer;
enum { GAUGE_HER, GAUGE_HER_N, GAUGE_WORLD, GAUGE_WORLD_N, GAUGE_HER_ZERO, GAUGE_WORLD_ZERO, GAUGE_PIXELS, GAUGE_WORDS };

/* A row of the gauge's kinds: her write heard back after its prompt, then the world's own going-on (none for a free write, whose
 * going-on is dots), each from where the hearing left her: what their letters cost her, and how many. */
static void ask_gauged(void *ctx, size_t i, unsigned char *out) {
    const Gauged *g = ctx;
    const char *line = g->line[g->row[i]], *tab1 = strchr(line, '\t'), *tab2 = strchr(tab1 + 1, '\t');
    const Answer *mine = (const Answer *)(g->answers + g->row[i] * g->each);
    char prompt[4096];
    size_t w = 0, sym[WRITE_BYTES], n, got[GAUGE_WORDS] = {0};
    for (const char *c = tab1 + 1; c < tab2; c++) /* the prompt as she hears it: \n a line end, \t a tab */
        if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) prompt[w++] = c[1] == 'n' ? '\n' : '\t', c++;
        else prompt[w++] = *c;
    prompt[w] = 0;
    n = mine->length;
    for (size_t j = 0; j < n; j++) {
        sym[j] = mine->raw[j];
        if (sight && sym[j] - pixel_first < pixel_kinds) got[GAUGE_PIXELS]++;
    }
    got[GAUGE_HER] = heard_back(g->h, prompt, sym, n, &got[GAUGE_HER_ZERO], NULL), got[GAUGE_HER_N] = n;
    bool dots = true;
    for (const char *c = tab2 + 1; *c && dots; c++) dots = *c == '.';
    if (!dots) {
        n = unescaped_syms(tab2+1,sym,ROW_BYTES);
        size_t *f = prices ? (size_t *)out + GAUGE_WORDS : NULL;
        got[GAUGE_WORLD] = heard_back(g->h,prompt,sym,n,&got[GAUGE_WORLD_ZERO],f), got[GAUGE_WORLD_N] = n;
    }
    memcpy(out, got, sizeof got);
}

static void ask_row(void *ctx, size_t i, unsigned char *answer) { /* a panel's row: its prompt heard, what she says, the line */
    const Rows *r = ctx;
    Holarchy *h = r->h;
    Answer *receipt = (Answer *)answer;
    char *line = r->line[i], prompt[4096], out[WRITE_BYTES], *tab1 = strchr(line, '\t'), *tab2 = strchr(tab1 + 1, '\t');
    afresh(h), *tab1 = *tab2 = 0;
    size_t w = 0, ref = 0, at = 0, cap = sizeof receipt->text, named = h->asked_names; /* the line, then the units
                                                                                                     * the question named */
    for (const char *c = tab1 + 1; *c; c++) /* the prompt as she hears it: \n a line end, \t a tab */
        if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) prompt[w++] = c[1] == 'n' ? '\n' : '\t', c++;
        else prompt[w++] = *c;
    prompt[w] = 0;
    for (const char *c = tab2 + 1; *c; c++) ref += !(c[0] == '\\' && (c[1] == 'n' || c[1] == 't'));
    size_t most = ref + ref / 2 + 8;
    h->prompt_at = h->hold.n_seq;
    holarchy_reset(h);
    Trace tr = {h, tab2 + 1, 0, NONE, NULL, 0, NULL, 0, 0};
    size_t said_syms[WRITE_BYTES], want_syms[4096], n_ws = 0;
    for (const char *c = tab2 + 1; *c && n_ws < sizeof want_syms / sizeof *want_syms; c++) /* the world's going-on as symbols */
        if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) want_syms[n_ws++] = c[1] == 'n' ? '\n' : '\t', c++;
        else if (c[0] == '\\' && (c[1] == '0' || c[1] == '1')) want_syms[n_ws++] = pixel_first + (size_t)(c[1] - '0'), c++;
        else want_syms[n_ws++] = (unsigned char)*c;
    bool dots = true;
    for (size_t i = 0; i < n_ws && dots; i++) dots = want_syms[i] == '.';
    tr.want_sym = want_syms, tr.n_want = dots ? 0 : n_ws;
    bool trace = false;
    for (const char *t = traced; t && *t && !trace; t = strchr(t, ',') ? strchr(t, ',') + 1 : "")
        trace = !strncmp(line, t, strcspn(t, ",")) && !line[strcspn(t, ",")]; /* the label whole (cut at its tab) */
    if (trace) trace_heard(h, line, prompt), h->lv[0].m.traced = traced_flow, h->lv[0].m.trace_self = &tr;
    else
        for (const char *c = prompt; *c; c++) holarchy_hear(h, (unsigned char)*c);
    if (trace && h->binder) h->binder->traced = line;
    for (w = 0; w < most; w++) {
        size_t sym = holarchy_say(h);
        if (sym == NONE) break;
        receipt->raw[w] = (unsigned char)sym;
        out[w] = sym < 2 ? (char)(sym + 1 + 1) : (char)sym, said_syms[w] = sym; /* a pixel she says among letters: kept as octets 2 and 3 */
    }
    out[w] = 0;
    if (trace && dissecting) {
        char label[256];
        snprintf(label, sizeof label, "%.*s", (int)strcspn(line, "\t"), line);
        dissect_row(&tr, label, said_syms, w);
        for (size_t i = 0; i < tr.n_look; i++) free(tr.look[i].sym), free(tr.look[i].org);
        free(tr.look);
    }
    if (trace) {
        h->lv[0].m.traced = NULL, h->lv[0].m.trace_self = NULL;
        if (h->binder) h->binder->traced = NULL;
    }
    at += (size_t)snprintf((char *)answer, cap, "%s\t%s\t", line, tab1 + 1);
    for (const char *c = out; *c && at + 4 < cap; c++)
        if (*c == '\n') answer[at++] = '\\', answer[at++] = 'n';
        else if (*c == '\t') answer[at++] = '\\', answer[at++] = 't';
        else if (*c == 2 || *c == 3) answer[at++] = '\\', answer[at++] = (unsigned char)('0' + *c - 2); /* written \0 and \1 */
        else answer[at++] = (unsigned char)*c;
    snprintf((char *)answer + at, cap - at, "\t%s\n", tab2 + 1);
    receipt->length = w, receipt->named = h->asked_names - named;
}

typedef struct { Holarchy *h; const size_t *names; const unsigned char *shown; size_t asks, turn, line_n, each; Hearing *hearing; } Sight;

/* A name's asks are one process: the first begins where the hearing left her, and each after it where the one before left her
 * remainders, so its drawings differ as hers do. Begun alike, the 16 asks of a name were one drawing 16 times (December 14: "112
 * of 160 drawn as asked" was 7 names of 10). The question of the name's first ask asks them all, into its own slot and the next. */
static void ask_drawn(void *ctx, size_t i, unsigned char *out) { /* a name asked for: the raster she draws after it, each pixel's
                                                                 * grey, then whether she names it, then its lit pixels */
    const Sight *g = ctx;
    Holarchy *h = g->h;
    if (i % g->asks) return; /* asked with the name's first */
    for (size_t a = 0; a < g->asks; a++, out += g->each) {
        size_t name = g->names[i / g->asks], lit = 0, named;
        if (!a) afresh(h);
        holarchy_reset(h), holarchy_hear(h, '\n'), holarchy_hear(h, name), holarchy_hear(h, pixel_first);
        for (size_t k = 1; k < g->turn; k++) {
            size_t y = holarchy_say(h);
            out[k] = (unsigned char)(y - pixel_first < pixel_kinds ? (y - pixel_first) * 255 / (pixel_kinds - 1) : 128);
            lit += y != pixel_first && y - pixel_first < pixel_kinds;
        }
        named = holarchy_say(h) == name, memcpy(out + g->turn, &named, sizeof named), memcpy(out + g->turn + sizeof named, &lit, sizeof lit);
    }
}

static void ask_shown(void *ctx, size_t q, unsigned char *out) { /* a raster she never heard, with no name before it: the name she says */
    const Sight *g = ctx;
    Holarchy *h = g->h;
    if (g->hearing) g->hearing->vote = (TurnVote){NONE,NONE,NONE,0,0};
    afresh(h), holarchy_reset(h), holarchy_hear(h, '\n');
    for (size_t k = 0; k < g->turn; k++) holarchy_hear(h, g->shown[q * g->line_n + 1 + k]);
    size_t said = holarchy_say(h);
    memcpy(out, &said, sizeof said);
    if (g->hearing) memcpy(out + sizeof said, &g->hearing->vote, sizeof(TurnVote));
}

static void ask_began(void *ctx, size_t i, unsigned char *out) { /* a name alone, its asks in one process: what she says after it */
    const Sight *g = ctx;
    Holarchy *h = g->h;
    if (i % g->asks) return;
    for (size_t a = 0; a < g->asks; a++, out += sizeof(size_t)) {
        if (!a) afresh(h);
        holarchy_reset(h), holarchy_hear(h, '\n'), holarchy_hear(h, g->names[i / g->asks]);
        size_t said = holarchy_say(h);
        memcpy(out, &said, sizeof said);
    }
}

typedef struct { Rows *rows; Sight *sight; size_t n_rows, n_drawn; } Questions;

static void ask_any(void *ctx, size_t i, unsigned char *out) { /* a row, a name asked for, or a raster shown */
    const Questions *q = ctx;
    if (i < q->n_rows) ask_row(q->rows, i, out);
    else if (i < q->n_rows + q->n_drawn) ask_drawn(q->sight, i - q->n_rows, out);
    else ask_shown(q->sight, i - q->n_rows - q->n_drawn, out);
}

/* What a Steps over level 1's units foretells, told to her letters: at a place whose run has spelled a part of the unit foretold
 * (none: where a separator came last), its next letter, as the steps say a kind. Each place's last letter is kept as it hears. */
typedef struct { Holarchy *h; Steps *s; size_t *last, n_last, here; } UnitsTold;

static void units_last(UnitsTold *u, size_t k, size_t sym) {
    if (k >= u->n_last) {
        size_t cap = room_past(k + 1);
        u->last = resized(u->last, cap, sizeof *u->last);
        for (size_t q = u->n_last; q < cap; q++) u->last[q] = NONE;
        u->n_last = cap;
    }
    u->last[k] = sym;
}

static void units_heard(void *self, size_t sym) { UnitsTold *u = self; units_last(u, u->h->here, sym); }
static void units_rested(void *self) { (void)self; }
static void units_entered(void *self, size_t k) { ((UnitsTold *)self)->here = k; }
static void units_telling(void *self, bool many) { steps_knower(((UnitsTold *)self)->s).telling(((UnitsTold *)self)->s, many); }

static void units_hear_at(void *self, size_t n, const size_t *place, const size_t *sym, size_t from, size_t to) {
    UnitsTold *u = self;
    (void)n;
    for (size_t i = from; i < to; i++) u->last[place[i]] = sym[i]; /* room made before the places hear (units_room) */
}

static void units_hear_rest(void *self, size_t sym) { (void)self, (void)sym; }

static void units_moment(void *self, size_t n, const size_t *place, const size_t *sym) {
    steps_moment(self,n,place,sym);
}

static bool units_says_at(void *self, size_t k, size_t *tilt, size_t n_sym, size_t *state) {
    UnitsTold *u = self;
    const Holarchy *h = u->h;
    const Level *L = &h->lv[0];
    size_t unit = steps_said_at(u->s, k);
    if (unit == NONE || k >= L->n_places) return false;
    size_t len = holarchy_spell(h, 0, unit, NULL, 0), part = 0;
    if (!len) return false;
    size_t *spell = nought(len + 1, sizeof *spell);
    holarchy_spell(h, 0, unit, spell, len);
    size_t run = L->places[k].at;
    for (size_t x = run; x; x = L->runs.node[x].parent) part++;
    if (part == 1 && L->runs.node[run].sym < h->n_cut0 && h->cut0[L->runs.node[run].sym] == CUT_SEP) /* a separator's own run, closed */
        part = 0, run = 0;                                                                           /* at the next letter: after it */
    bool fits = part < len, at_start = !part;
    if (at_start && !L->places[k].at) { /* a unit begins where a separator came last */
        size_t last = k < u->n_last ? u->last[k] : NONE;
        fits = last != NONE && last < h->n_cut0 && h->cut0[last] == CUT_SEP;
    }
    bool whole = part == len; /* the unit spelled whole: a separator comes next (its contexts went on: "sixteen" for "six") */
    if (whole) fits = true;
    for (size_t x = run, i = part; fits && x; x = L->runs.node[x].parent) fits = spell[--i] == L->runs.node[x].sym;
    size_t next = fits && !whole ? spell[part] : NONE;
    free(spell);
    if (!fits || (!whole && next == NONE)) return false;
    for (size_t x = 0; x < n_sym; x++)
        tilt[x] = whole ? x < h->n_cut0 && h->cut0[x] == CUT_SEP ? (size_t)1 << HOLD_FRACTION << HOLD_FRACTION : 0
                        : x == next ? (size_t)1 << HOLD_FRACTION << HOLD_FRACTION : 0;
    *state = 0;
    return true;
}

static bool units_says(void *self, size_t *tilt, size_t n_sym, size_t *state) { return units_says_at(self, ((UnitsTold *)self)->h->here, tilt, n_sym, state); }

static Knower units_knower(UnitsTold *u) {
    return (Knower){u, units_heard, units_heard, units_rested, units_says, false, false, units_heard, units_entered, NULL, units_telling,
                    units_says_at, units_hear_at, units_hear_rest};
}

/* Walls (`walls`, Fable's plan after Neon's December 16 work, work 3). Where the counters hold a mark open, its closer is a wall:
 * a unit known to come. As she says, at a unit's start, level 1 draws the next unit from its candidates' flows each met by the
 * wall's flow back to it (holarchy_walled), and her letters are told it whole, a letter at a time, until it is spelled. */
typedef struct { Holarchy *h; const Counters *cs; size_t *spell, len, cap; } Walls;

static void walls_hears(void *self, size_t sym) { (void)self, (void)sym; }
static void walls_rests(void *self) { ((Walls *)self)->len = 0; }

static bool walls_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    Walls *w = self;
    Holarchy *h = w->h;
    const Level *L = &h->lv[0];
    if (!h->saying || h->here >= L->n_places) return false;
    size_t run = L->places[h->here].at, part = 0;
    for (size_t x = run; x; x = L->runs.node[x].parent) part++;
    bool fits = w->len && part <= w->len; /* the run so far a part of the unit being spelled; spelled whole, it is done */
    for (size_t x = run, i = part; fits && x; x = L->runs.node[x].parent) fits = w->spell[--i] == L->runs.node[x].sym;
    if (!fits || part == w->len) w->len = 0;
    if (part == 1 && L->runs.node[run].sym < h->n_cut0 && h->cut0[L->runs.node[run].sym] == CUT_SEP) part = 0, run = 0; /* a
                                                                         * separator's own run, closed at the next letter */
    if (!w->len && !part) { /* a unit begins: the innermost open mark's closer, the wall, and the unit drawn before it; how near the
                             * wall is: its letter's share at each letter while the mark is innermost, over the letters a unit holds */
        const Counters *c = w->cs;
        size_t open = counters_innermost(c), closer = NONE, K = c->kinds, all = 0;
        for (size_t x = 0; open && x < K && closer == NONE; x++)
            if (c->shuts[x] == open) closer = x;
        for (size_t x = 0; closer != NONE && c->rows && x < K; x++) all += c->rows[open * K + x];
        size_t per = h->lv[0].cuts ? h->lv[0].m.heard / h->lv[0].cuts : 1, one = (size_t)1 << HOLD_FRACTION;
        size_t near = all ? (size_t)(((unsigned __int128)c->rows[open * K + closer] * per << HOLD_FRACTION << 1) / all) : 0; /* now, or next */
        size_t wall = NONE; /* the closer's own unit: the run of it alone */
        for (size_t q = 0; closer != NONE && q < L->runs.node[0].kid_len && wall == NONE; q++) {
            size_t x = L->runs.kid[L->runs.node[0].kid_off + q];
            if (L->runs.node[x].sym == closer) wall = L->runs.node[x].n;
        }
        size_t *first = nought(K + 1, sizeof *first); /* what the counters say of each next letter: a closer not innermost, next to none */
        counters_tilts(c, first);
        size_t unit = wall != NONE && wall < L->n_units ? holarchy_walled(h, wall, near < one ? near : one, first, K) : NONE;
        free(first);
        size_t len = unit != NONE ? holarchy_spell(h, 0, unit, NULL, 0) : 0;
        if (len) w->spell = room_for(w->spell, &w->cap, len + 1, sizeof *w->spell), w->len = holarchy_spell(h, 0, unit, w->spell, len);
    }
    if (!w->len || part >= w->len) return false;
    size_t next = w->spell[part];
    for (size_t x = 0; x < n_sym; x++) tilt[x] = x == next ? (size_t)1 << HOLD_FRACTION << HOLD_FRACTION : 0;
    *state = 0;
    return true;
}

static Knower walls_knower(Walls *w) {
    return (Knower){w, walls_hears, walls_hears, walls_rests, walls_says, false, true, NULL, NULL, NULL, NULL, NULL, NULL, NULL};
}

/* Classes of level 1's units (`classes`, Fable's plan, work 4). Each unit keeps which hubs it stood beside, a feature a hub a side
 * (2 h: after hub h, 2 h + 1: before it), the hubs the units heard so often that their count's square passes all heard, fixed at
 * each fit. At each doubling of the units heard the units with features are parted into classes by the hold's rule: a class
 * splits where its two sides code its units' features better than it does by more than a place a unit (its side) and, for each
 * feature, half the places of the class's count and one more; the sides first cut by the feature nearest half its units, each
 * unit then moved to the side that codes it better until none moves. A medium of the classes learns each place's units as their
 * classes; at her place it lends level 1, as a share, the units of the class it holds most for, by their counts. */
typedef struct {
    Holarchy *h;
    size_t *count, total, cap;           /* by unit: how often heard; and as many as were heard */
    size_t *seen_at, *seen_u, n_seen, seen_cap; /* the units heard since the classes were fitted, each with its place, in order */
    size_t *hub_of, n_hubs;              /* by unit: its hub's number, NONE for none */
    size_t **feat, *n_feat, *feat_cap;   /* by unit: its features, in order */
    size_t *class_of, n_class, *class_count; /* by unit its class (NONE: none); each class's count of its units' hearings */
    size_t **member, *n_member;          /* each class's units, in order */
    size_t *last, n_last, here, next_fit, fits;
    size_t *sx_off, *sx_cls, *sx_sum, sx_nodes; /* by level 0's run: its units' counts by class, for each run that begins them */
    bool sx_stale;                             /* the classes fitted again since they were summed */
    Simplex cm;
    size_t *port, *mass, room;           /* the share lent, its room */
    size_t *tilt, tilt_cap;              /* the tilt told, by symbol */
} Classes;

enum { LETTERS_TOLD = 1 << 1 << 1 << 1 << 1 << 1 << 1 }; /* the letters' tilt, told level 0 past every knower's junctions */

static void classes_room(Classes *c, size_t u) {
    if (u < c->cap) return;
    size_t cap = room_past(u + 1), was = c->cap;
    c->count = resized(c->count, cap, sizeof *c->count), c->hub_of = resized(c->hub_of, cap, sizeof *c->hub_of);
    c->feat = resized(c->feat, cap, sizeof *c->feat), c->n_feat = resized(c->n_feat, cap, sizeof *c->n_feat);
    c->feat_cap = resized(c->feat_cap, cap, sizeof *c->feat_cap), c->class_of = resized(c->class_of, cap, sizeof *c->class_of);
    for (size_t k = was; k < cap; k++) c->count[k] = 0, c->hub_of[k] = NONE, c->feat[k] = NULL, c->n_feat[k] = c->feat_cap[k] = 0, c->class_of[k] = NONE;
    c->cap = cap;
}

static void feat_add(Classes *c, size_t u, size_t f) {
    size_t lo = 0, hi = c->n_feat[u];
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (c->feat[u][mid] < f) lo = mid + 1;
        else hi = mid;
    }
    if (lo < c->n_feat[u] && c->feat[u][lo] == f) return;
    c->feat[u] = room_for(c->feat[u], &c->feat_cap[u], c->n_feat[u] + 1, sizeof **c->feat);
    memmove(c->feat[u] + lo + 1, c->feat[u] + lo, (c->n_feat[u] - lo) * sizeof **c->feat), c->feat[u][lo] = f, c->n_feat[u]++;
}

static size_t bits_of(size_t k, size_t n) { /* n lg n - k lg k - (n - k) lg (n - k): k of n coded, to 2^-16 */
    return n * hold_lg(n) - (k ? k * hold_lg(k) : 0) - (n - k ? (n - k) * hold_lg(n - k) : 0);
}

typedef struct { size_t *unit, n; } Side;

/* The features' counts over a set of units, into have (by feature, as many as the features), and its code; *heard, how many. */
static size_t side_code(const Classes *c, const size_t *unit, size_t n, size_t *have, size_t n_f, size_t *heard) {
    size_t N = 0;
    for (size_t f = 0; f < n_f; f++) have[f] = 0;
    for (size_t i = 0; i < n; i++) {
        N++;
        for (size_t q = 0; q < c->n_feat[unit[i]]; q++) have[c->feat[unit[i]][q]]++;
    }
    size_t code = 0;
    for (size_t f = 0; f < n_f; f++)
        if (have[f]) code += bits_of(have[f], N);
    if (heard) *heard = N;
    return code;
}

static size_t unit_code(const Classes *c, size_t u, const size_t *have, size_t n, size_t base) { /* u's features coded by a side's */
    size_t code = base; /* every feature absent: base; each present one swaps its absent code for its present code */
    for (size_t q = 0; q < c->n_feat[u]; q++) {
        size_t k = have[c->feat[u][q]];
        code += hold_lg(n + 1 + 1) - hold_lg(k + 1), code -= hold_lg(n + 1 + 1) - hold_lg(n - k + 1);
    }
    return code;
}

static void classes_fit(Classes *c) {
    size_t n_f = c->n_hubs << 1, *all = nought(c->cap + 1, sizeof *all), n_all = 0;
    for (size_t u = 0; u < c->cap; u++) {
        c->class_of[u] = NONE;
        if (c->n_feat[u]) all[n_all++] = u;
    }
    for (size_t k = 0; k < c->n_class; k++) free(c->member[k]);
    free(c->member), free(c->n_member), free(c->class_count), c->member = NULL, c->n_member = c->class_count = NULL, c->n_class = 0;
    size_t *have = nought(n_f + 1, sizeof *have), *ha = nought(n_f + 1, sizeof *ha), *hb = nought(n_f + 1, sizeof *hb);
    Side *stack = nought(1, sizeof *stack);
    size_t n_stack = 0, stack_cap = 1;
    if (n_all > 1 && n_f) stack[n_stack++] = (Side){all, n_all};
    else free(all);
    while (n_stack) {
        Side S = stack[--n_stack];
        size_t S_heard = 0, a_heard = 0, b_heard = 0;
        size_t whole = side_code(c, S.unit, S.n, have, n_f, &S_heard), cut = NONE, near = NONE, used = 0;
        for (size_t f = 0; f < n_f; f++) { /* the feature nearest half its units cuts first */
            if (!have[f]) continue;
            used++;
            size_t d = have[f] << 1 > S_heard ? (have[f] << 1) - S_heard : S_heard - (have[f] << 1);
            if (have[f] < S_heard && (near == NONE || d < near)) near = d, cut = f;
        }
        bool *in_a = nought(S.n + 1, sizeof *in_a);
        for (size_t i = 0; cut != NONE && i < S.n; i++) {
            const size_t *fs = c->feat[S.unit[i]];
            for (size_t q = 0; q < c->n_feat[S.unit[i]] && !in_a[i]; q++) in_a[i] = fs[q] == cut;
        }
        for (size_t round = 0, moved = 1; cut != NONE && moved && round < hold_places(S.n); round++) { /* each unit to the side
                                                                                                        * that codes it better */
            size_t a_n = 0, b_n = 0, *ua = nought(S.n + 1, sizeof *ua), *ub = nought(S.n + 1, sizeof *ub);
            for (size_t i = 0; i < S.n; i++) {
                if (in_a[i]) ua[a_n++] = S.unit[i];
                else ub[b_n++] = S.unit[i];
            }
            (void)side_code(c, ua, a_n, ha, n_f, &a_heard), (void)side_code(c, ub, b_n, hb, n_f, &b_heard);
            size_t base_a = 0, base_b = 0;
            for (size_t f = 0; f < n_f; f++)
                if (have[f]) base_a += hold_lg(a_heard + 1 + 1) - hold_lg(a_heard - ha[f] + 1), base_b += hold_lg(b_heard + 1 + 1) - hold_lg(b_heard - hb[f] + 1);
            moved = 0;
            for (size_t i = 0; i < S.n && a_n && b_n; i++) {
                size_t ca = unit_code(c, S.unit[i], ha, a_heard, base_a), cb = unit_code(c, S.unit[i], hb, b_heard, base_b);
                bool to_a = ca < cb || (ca == cb && in_a[i]);
                moved += to_a != in_a[i], in_a[i] = to_a;
            }
            free(ua), free(ub);
        }
        size_t a_n = 0;
        for (size_t i = 0; i < S.n; i++) a_n += in_a[i];
        Side A = {nought(a_n + 1, sizeof(size_t)), 0}, B = {nought(S.n - a_n + 1, sizeof(size_t)), 0};
        for (size_t i = 0; i < S.n; i++) {
            if (in_a[i]) A.unit[A.n++] = S.unit[i];
            else B.unit[B.n++] = S.unit[i];
        }
        free(in_a);
        size_t parts = A.n && B.n ? side_code(c, A.unit, A.n, ha, n_f, NULL) + side_code(c, B.unit, B.n, hb, n_f, NULL) : NONE;
        size_t cost = ((size_t)S.n << HOLD_FRACTION) + used * ((size_t)(hold_places(S_heard) / 2 + 1) << HOLD_FRACTION);
        if (parts != NONE && whole > parts + cost) { /* the split pays: each side split again */
            stack = room_for(stack, &stack_cap, n_stack + 1 + 1, sizeof *stack), stack[n_stack++] = A, stack[n_stack++] = B, free(S.unit);
            continue;
        }
        free(A.unit), free(B.unit);
        size_t k = c->n_class++; /* a class */
        c->member = resized(c->member, c->n_class, sizeof *c->member), c->n_member = resized(c->n_member, c->n_class, sizeof *c->n_member);
        c->class_count = resized(c->class_count, c->n_class, sizeof *c->class_count);
        c->member[k] = S.unit, c->n_member[k] = S.n, c->class_count[k] = 0;
        for (size_t i = 0; i < S.n; i++) c->class_of[S.unit[i]] = k, c->class_count[k] += c->count[S.unit[i]];
    }
    free(stack), free(have), free(ha), free(hb);
    c->n_hubs = 0; /* the hubs for what is heard next, and their features anew */
    for (size_t u = 0; u < c->cap; u++) {
        c->n_feat[u] = 0, c->hub_of[u] = NONE;
        if (c->count[u] && c->count[u] * c->count[u] >= c->total) c->hub_of[u] = c->n_hubs++;
    }
    simplex_free(&c->cm), simplex_init(&c->cm, NULL), c->fits++, c->sx_stale = true;
    for (size_t i = 0; i < c->n_seen && c->n_class; i++) { /* what was heard since the last fit heard again as the new classes:
                                                            * the medium was left with nothing at every doubling */
        size_t u = c->seen_u[i];
        simplex_enter(&c->cm, c->seen_at[i]), simplex_learn(&c->cm, c->class_of[u] != NONE ? c->class_of[u] : c->n_class);
    }
    c->n_seen = 0;
}

static int by_node_class(const void *a, const void *b) {
    const size_t *x = a, *y = b;
    return x[0] != y[0] ? (x[0] > y[0]) - (x[0] < y[0]) : (x[1] > y[1]) - (x[1] < y[1]);
}

/* Each run of level 0 with its units' counts by class: every unit heard adds its count to each run that begins it (as many runs
 * as letters), so a run's next letters each hold the counts of the units they begin. */
static void classes_summed(Classes *c) {
    const Level *L = &c->h->lv[0];
    size_t n = 0, cap = 1, *t = nought(cap * (1 + 1 + 1), sizeof *t);
    for (size_t u = 0; u < c->cap && u < L->n_units; u++) {
        if (!c->count[u] || !L->unit_node[u]) continue;
        size_t k = c->class_of[u] != NONE ? c->class_of[u] : c->n_class;
        for (size_t x = L->unit_node[u]; x; x = L->runs.node[x].parent) {
            if (n == cap) cap <<= 1, t = resized(t, cap * (1 + 1 + 1), sizeof *t);
            t[n * 3] = x, t[n * 3 + 1] = k, t[n * 3 + 1 + 1] = c->count[u], n++;
        }
    }
    qsort(t, n, (1 + 1 + 1) * sizeof *t, by_node_class);
    free(c->sx_off), free(c->sx_cls), free(c->sx_sum);
    c->sx_nodes = L->runs.n_nodes, c->sx_off = nought(c->sx_nodes + 1 + 1, sizeof *c->sx_off);
    c->sx_cls = nought(n + 1, sizeof *c->sx_cls), c->sx_sum = nought(n + 1, sizeof *c->sx_sum);
    size_t m = 0;
    for (size_t i = 0; i < n; i++) {
        if (m && c->sx_cls[m - 1] == t[i * 3 + 1] && t[(i - 1) * 3] == t[i * 3]) {
            c->sx_sum[m - 1] += t[i * 3 + 1 + 1];
            continue;
        }
        c->sx_cls[m] = t[i * 3 + 1], c->sx_sum[m] = t[i * 3 + 1 + 1], c->sx_off[t[i * 3] + 1]++, m++;
    }
    for (size_t x = 0; x < c->sx_nodes; x++) c->sx_off[x + 1] += c->sx_off[x];
    free(t), c->sx_stale = false;
}

static void classes_unit(Classes *c, size_t u, bool learn) {
    classes_room(c, u);
    if (c->here >= c->n_last) {
        size_t cap = room_past(c->here + 1);
        c->last = resized(c->last, cap, sizeof *c->last);
        for (size_t q = c->n_last; q < cap; q++) c->last[q] = NONE;
        c->n_last = cap;
    }
    size_t v = c->last[c->here];
    if (learn) {
        c->count[u]++, c->total++;
        c->seen_at = room_for(c->seen_at, &c->seen_cap, c->n_seen + 1, sizeof *c->seen_at);
        c->seen_u = resized(c->seen_u, c->seen_cap, sizeof *c->seen_u), c->seen_at[c->n_seen] = c->here, c->seen_u[c->n_seen++] = u;
        if (v != NONE && c->hub_of[v] != NONE) feat_add(c, u, c->hub_of[v] << 1);
        if (v != NONE && c->hub_of[u] != NONE) feat_add(c, v, (c->hub_of[u] << 1) + 1);
    }
    c->last[c->here] = u;
    if (c->n_class) {
        simplex_enter(&c->cm, c->here);
        size_t k = c->class_of[u] != NONE ? c->class_of[u] : c->n_class;
        (learn ? simplex_learn : simplex_follow)(&c->cm, k);
    }
    if (learn && c->total >= c->next_fit) classes_fit(c), c->next_fit = c->total << 1;
}

static void classes_heard(void *self, size_t u) { classes_unit(self, u, true); }
static void classes_followed(void *self, size_t u) { classes_unit(self, u, false); }
static void classes_rested(void *self) { (void)self; }
static void classes_entered(void *self, size_t k) { ((Classes *)self)->here = k; }
static bool classes_says(void *self, size_t *tilt, size_t n_sym, size_t *state) { (void)self, (void)tilt, (void)n_sym, (void)state; return false; }

/* The medium of the classes at her place: each class's flow as parts of the wave to 2^-16 (w, K = classes and one), and each
 * class's count of its units' hearings at the fit (held); false where nothing flows. */
static bool classes_weighed(Classes *c, size_t *w, size_t *held) {
    size_t K = c->n_class + 1, all = 0, classed = 0;
    simplex_enter(&c->cm, c->h->here), simplex_flow(&c->cm);
    for (size_t p = 0; p < c->cm.n_ports; p++)
        if (c->cm.port_sym[p] < K) w[c->cm.port_sym[p]] = c->cm.flow[p] >> (SPAN_PLACES / 2 - HOLD_FRACTION), all += w[c->cm.port_sym[p]];
    for (size_t k = 0; k < c->n_class; k++) held[k] = c->class_count[k], classed += c->class_count[k];
    held[c->n_class] = c->total > classed ? c->total - classed : 0;
    return all;
}

static void classes_below(void *self, Simplex *m, size_t at) { /* lent level 0 at her place: each letter that may come next in her
                                                                 * unit, the class mixture over the units it begins */
    Classes *c = self;
    const Runs *R = &c->h->lv[0].runs;
    if (!c->n_class || at >= R->n_nodes) return;
    if (c->sx_stale) classes_summed(c);
    size_t K = c->n_class + 1, *w = nought(K + K, sizeof *w), *held = w + K;
    const Spelling *a = &R->node[at];
    if (!classes_weighed(c, w, held) || !a->kid_len) return free(w);
    size_t n = 0, heard = 0, *port = nought((a->kid_len << 1) + 1, sizeof *port), *mass = port + a->kid_len;
    for (size_t q = 0; q < a->kid_len; q++) {
        size_t x = R->kid[a->kid_off + q], sym = R->node[x].sym, p = sym < m->port_of_len ? m->port_of[sym] : NONE, f = 0;
        if (p == NONE || x >= c->sx_nodes) continue;
        for (size_t e = c->sx_off[x]; e < c->sx_off[x + 1]; e++)
            heard += c->sx_sum[e], f += classes_alike ? c->sx_sum[e] << HOLD_FRACTION : held[c->sx_cls[e]] ? ((w[c->sx_cls[e]] * c->sx_sum[e]) << HOLD_FRACTION) / (held[c->sx_cls[e]] + 1) : 0;
        if (!f) continue;
        size_t i = n++;
        for (; i && port[i - 1] > p; i--) port[i] = port[i - 1], mass[i] = mass[i - 1];
        port[i] = p, mass[i] = f;
    }
    if (n) { /* told as the letters' tilt, the most foretold one at the top of a tilt (a wave tilted by more than that is not), and
              * every letter at least the share of the units she heard that were new, over nothing: a letter no unit she has heard
              * begins is still said (with none, as she said her mouth fell into one line of markup again and again) */
        size_t most = 0, top = (size_t)1 << HOLD_FRACTION << HOLD_FRACTION;
        size_t floor = (size_t)(((unsigned __int128)top * n) / (heard + n)); /* the units through her run heard so often, beginning
                                                                              * so many letters: what is new there, as a junction
                                                                              * deals (Witten and Bell) */
        for (size_t i = 0; i < n; i++) most = mass[i] > most ? mass[i] : most;
        c->tilt = room_for(c->tilt, &c->tilt_cap, m->port_of_len + 1, sizeof *c->tilt);
        for (size_t s = 0; s < m->port_of_len; s++) c->tilt[s] = floor;
        for (size_t i = 0; i < n; i++) {
            size_t t = (size_t)(((unsigned __int128)mass[i] << HOLD_FRACTION << HOLD_FRACTION) / most);
            c->tilt[m->port_sym[port[i]]] = t > floor ? t : floor;
        }
        simplex_tell_floored(m, LETTERS_TOLD, c->tilt, m->port_of_len);
    }
    free(port), free(w);
}

static void classes_share(void *self, Simplex *m) { /* told level 1 at her place: every unit tilted by how much more its class is
                                                     * foretold in the medium of the classes than it is heard (the units of no class a
                                                     * class of their own), so its wave times the tilt is the whole class mixture, none
                                                     * left out, and the tube learns how far to trust it (the class foretold alone,
                                                     * lent as a share, gained nothing; every class lent over the units holding half
                                                     * its count cost 12.9 bits a unit after a pair never heard, the rest given none;
                                                     * the whole mixture lent as a share claimed all of the escape and cost 5.8) */
    Classes *c = self;
    if (!c->n_class || m->laid.card || classes_alike) return; /* `lexicon`: the letters alone */
    size_t K = c->n_class + 1, *w = nought(K + K, sizeof *w), *held = w + K, all = 0, one = (size_t)1 << HOLD_FRACTION;
    if (!classes_weighed(c, w, held)) return free(w);
    for (size_t k = 0; k < K; k++) all += held[k];
    c->tilt = room_for(c->tilt, &c->tilt_cap, m->port_of_len + 1, sizeof *c->tilt);
    for (size_t p = 0; p < m->n_ports; p++) { /* the ported units only: the rest are not read */
        size_t u = m->port_sym[p], k = u < c->cap && c->class_of[u] != NONE ? c->class_of[u] : c->n_class, t = held[k] ? w[k] * all / held[k] : one;
        if (u < m->port_of_len) c->tilt[u] = t < one << HOLD_FRACTION ? t : one << HOLD_FRACTION;
    }
    size_t last = c->h->here < c->n_last ? c->last[c->h->here] : NONE, *fol = nought(m->n_ports + 1, sizeof *fol);
    bool escaped = last == NONE || !simplex_followers(m, last, fol); /* a tube where level 1 has heard units follow her last, and one
                                                                  * where it has heard none and escapes: one tube for both held
                                                                  * the trust of the many contexts it had heard, and gained nothing */
    simplex_tell(m, escaped ? LETTERS_TOLD : 0, c->tilt, m->port_of_len);
    free(fol), free(w);
}

static size_t classes_class_of(const void *of, size_t u) { /* a unit's class, NONE for none (the binder's edges fall back to it) */
    const Classes *c = of;
    return u < c->cap ? c->class_of[u] : NONE;
}

static Knower classes_knower(Classes *c) {
    return (Knower){c, classes_heard, classes_followed, classes_rested, classes_says, false, false, classes_followed, classes_entered, NULL, NULL, NULL, NULL, NULL};
}

/* Level 1's units told her letters (`spelled`): each symbol that goes on from her run in some unit heard, by how many units heard
 * went through it (the counts kept as level 0's units close), the most at the top of a tilt and the rest not, so her wave is
 * multiplied by the units it may be spelling. On the kept-back tails after the whole rung, 3,216 millibits a letter for 4,976 on
 * prose and 2,961 for 3,642 on code. */
static bool spelled_says_at(void *self, size_t k, size_t *tilt, size_t n_sym, size_t *state) {
    const Holarchy *h = self;
    const Level *L = &h->lv[0];
    size_t at = k < L->n_places ? L->places[k].at : 0, most = 0;
    *state = 0;
    if (at >= L->runs.n_nodes) return false;
    const Spelling *a = &L->runs.node[at];
    for (size_t x = 0; x < n_sym; x++) tilt[x] = 0;
    for (size_t q = 0; q < a->kid_len; q++) {
        size_t ch = L->runs.kid[a->kid_off + q], w = ch < h->counted_cap ? h->through[ch] : 0;
        most = w > most ? w : most;
    }
    if (!most) return false;
    for (size_t q = 0; q < a->kid_len; q++) {
        size_t ch = L->runs.kid[a->kid_off + q], sym = L->runs.node[ch].sym, w = ch < h->counted_cap ? h->through[ch] : 0;
        if (sym < n_sym && w) tilt[sym] = (size_t)(((unsigned __int128)w << HOLD_FRACTION << HOLD_FRACTION) / most);
    }
    return true;
}

/* Told through the hook below her moment (h->below_share) as she hears, at the letters' junction of its own. As a knower among the
 * others' junctions it gained nothing (5,004 on prose); told at every place as the world is heard, her letters cost 1,326
 * millibits for 861 over the places' second half and the places took 433 seconds for 133; told as she says too, it ruled her
 * mouth (her prose fell into one line of markup again and again, 6 of 160 drawings named as asked). */
static void spelled_below(void *self, Simplex *m, size_t at) {
    Holarchy *h = self;
    size_t state;
    h->told = room_for(h->told, &h->told_cap, m->port_of_len + 1, sizeof *h->told); /* the knowers' room, told before this */
    if (spelled_says_at(h, h->here, h->told, m->port_of_len, &state)) simplex_tell(m, LETTERS_TOLD, h->told, m->port_of_len);
    (void)at;
}

static void steps_kept(const Steps *st, const char *when) { /* the tries the steps keep and what each foretold */
    fprintf(stderr, "steps%s heard=%zu tried=%zu dead=%zu kept=", when, st->heard, st->n_tries, st->n_dead);
    for (size_t k = 0; k < st->n_kept; k++) {
        const Try *t = &st->tries[st->kept[k]];
        fprintf(stderr, "%s%zu-%zu", k ? "," : "", t->rest, t->reveal);
        if (t->mark < st->kinds) fprintf(stderr, "-%zu", t->mark);
        if (t->read == READ_PLACED) fprintf(stderr, ":places");
        if (t->read == READ_PRODUCT) fprintf(stderr, ":product");
        if (t->read < READ_PRODUCT) fprintf(stderr, ":%s,first%s", t->read == READ_SUM_BEFORE || t->read == READ_SUM_AFTER ? "sum" : "product", t->read <= READ_SUM_AFTER ? ",after" : "");
        if (t->read >= READ_TURNED) fprintf(stderr, ":turn%zu", t->read - READ_TURNED);
        fprintf(stderr, "@%zu(labels=%zu equations=%zu foretold=%zu)", t->kept_at, t->n_labels, t->n_rows, t->foretold);
    }
    fprintf(stderr, "\n");
}

/* A symbol a kept try of the steps rests on: the registers' passages rest there. */
static bool rests_steps(const void *of, size_t sym) {
    const Steps *s = of;
    for (size_t k = 0; k < s->n_kept; k++)
        if (!s->tries[s->kept[k]].dead && s->tries[s->kept[k]].rest == sym) return true;
    return false;
}

static bool line_end(const void *of, size_t sym) { return (void)of, sym == '\n'; } /* the binding test's rest */

typedef struct { Counters *cs; const Registers *reg; } Bracketing;
static size_t brackets_counted(const void *of, size_t sym) { /* the counters' letters: 1 opens, 2 closes, as they were once they had
                                                              * heard as much as the binder asking has */
    const Bracketing *b = of;
    return counters_letter_as(b->cs, sym, b->reg->heard);
}

typedef struct {
    Knower sees;
    Rings *rings;
    const unsigned char *buf;
    size_t n, ms;
    size_t heard, period, kept_at; /* as the rings hear in order: how much, and their first ring's period and where it was kept
                                    * (read by the places beside them, carry) */
} Seen;

/* The first ring's period as the rings had it on hearing `heard` of the world in order (nought: none yet): the places wait for
 * them to have heard that much, so where a raster's unit ends is the same however the two run beside each other. */
static size_t carried(void *of, size_t heard) {
    Seen *s = of;
    while (__atomic_load_n(&s->heard, __ATOMIC_ACQUIRE) < heard && __atomic_load_n(&s->heard, __ATOMIC_ACQUIRE) < s->n) {
        struct timespec ms = {0, 1000000};
        nanosleep(&ms, NULL);
    }
    size_t at = __atomic_load_n(&s->kept_at, __ATOMIC_ACQUIRE);
    return at && at <= heard ? __atomic_load_n(&s->period, __ATOMIC_ACQUIRE) : 0;
}
static void rings_in_order(void *ctx) { /* the world heard by the rings in its order, unsaid, every turn scored */
    Seen *s = ctx;
    size_t t0 = now_ms();
    for (size_t i = 0; i < s->n; i++) {
        s->sees.hear(s->sees.self, s->buf[i]);
        if (!s->kept_at && s->rings->n_ring) /* the first ring kept: its period, and where */
            __atomic_store_n(&s->period, s->rings->ring[0].period, __ATOMIC_RELEASE), __atomic_store_n(&s->kept_at, i + 1, __ATOMIC_RELEASE);
        __atomic_store_n(&s->heard, i + 1, __ATOMIC_RELEASE);
    }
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

/* The fold (dissect): how long level 0's units run (winding), by the binary places of their letters, over every unit ended; level
 * 0's letters a unit; and level 1's units parted by what follows them: a core (one follower holds half its counts or more), a
 * hinge (eight followers or more, none holding an eighth), an interface (its run's kind, a pixel's or not, not its commonest
 * follower's), each with the share of level 1's counts they hold. */
static void dissect_fold(Holarchy *h) {
    Level *L = &h->lv[0];
    size_t wind[SPAN_PLACES + 1] = {0}, units = 0;
    for (size_t x = 1; x < L->runs.n_nodes && x < h->counted_cap; x++) {
        if (!h->ended[x]) continue;
        size_t len = 0;
        for (size_t y = x; y; y = L->runs.node[y].parent) len++;
        wind[hold_places(len)] += h->ended[x], units += h->ended[x];
    }
    fprintf(stderr, "DISSECT fold level 0: letters a unit=%zu, units by the binary places of their letters (winding):", units ? L->m.heard / units : 0);
    for (size_t b = 0; b <= SPAN_PLACES; b++)
        if (wind[b]) fprintf(stderr, " %zu:%zu", b, wind[b] * 1000 / units);
    fputc('\n', stderr);
    if (h->n < 1 + 1) return;
    Simplex *m = &h->lv[1].m;
    size_t np = m->n_ports, *port = nought(np + 1, sizeof *port), *count = nought(np + 1, sizeof *count), kinds[4] = {0}, mass[4] = {0}, all = 0;
    for (size_t q = 0; q < np; q++) {
        size_t u = m->port_sym[q], n = simplex_followers_counted(m, u, port, count), total = 0, best = 0, bi = NONE;
        for (size_t i = 0; i < n; i++) total += count[i], bi = count[i] > best ? i : bi, best = count[i] > best ? count[i] : best;
        if (!total) continue;
        size_t first = NONE, ff = NONE, z = u < L->n_units ? L->unit_node[u] : 0, zf = bi != NONE && m->port_sym[port[bi]] < L->n_units ? L->unit_node[m->port_sym[port[bi]]] : 0;
        for (; z; z = L->runs.node[z].parent) first = L->runs.node[z].sym;
        for (; zf; zf = L->runs.node[zf].parent) ff = L->runs.node[zf].sym;
        bool band = first - pixel_first < pixel_kinds, fband = ff - pixel_first < pixel_kinds;
        size_t k = first != NONE && ff != NONE && band != fband ? 1 + 1 + 1 : best << 1 >= total ? 0 : n >= 1 << 1 << 1 << 1 && best << 1 << 1 << 1 < total ? 1 : 1 + 1;
        kinds[k]++, mass[k] += total, all += total;
    }
    fprintf(stderr, "DISSECT fold level 1: units %zu; core %zu (%zu of the counts in 1,000), hinges %zu (%zu), between %zu (%zu), interfaces %zu (%zu)\n",
            np, kinds[0], all ? mass[0] * 1000 / all : 0, kinds[1], all ? mass[1] * 1000 / all : 0, kinds[1 + 1], all ? mass[1 + 1] * 1000 / all : 0,
            kinds[1 + 1 + 1], all ? mass[1 + 1 + 1] * 1000 / all : 0);
    free(port), free(count);
}

/* The margins (dissect): at each learned boundary, how far the weakest kept stands from the strongest let go. Level 0's cut (the
 * binder's): the symbols by how much they scatter, the count of them cut at and its cost beside the counts one fewer and one more
 * (bits), each separator's veto (of what follows it past a space, the share that begins units as after the space does, in a
 * thousand: it stays a separator above 500); the hold's spans tried and what each split paid above its cost (bits), the classes
 * each made; and the rings' kept periods. */
static void dissect_margins(const Holarchy *h, const Registers *r, const Rings *rings) {
    if (r && r->n_cut_cost) {
        size_t k = r->cut_k, c0 = k && k - 1 < r->n_cut_cost ? r->cut_cost[k - 1] : 0, c1 = k < r->n_cut_cost ? r->cut_cost[k] : 0, c2 = k + 1 < r->n_cut_cost ? r->cut_cost[k + 1] : 0;
        fprintf(stderr, "DISSECT margins cut0: %zu cut of %zu that scatter, at %zu bits; one fewer costs %zu more (%zu in 100,000)", k, r->n_cut_order,
                c1 >> HOLD_FRACTION, c0 > c1 ? (c0 - c1) >> HOLD_FRACTION : 0, c1 && c0 > c1 ? (size_t)(((unsigned __int128)(c0 - c1) * 100000) / c1) : 0);
        if (c2) fprintf(stderr, ", one more %zu more (%zu in 100,000)", c2 >= c1 ? (c2 - c1) >> HOLD_FRACTION : 0, c1 && c2 > c1 ? (size_t)(((unsigned __int128)(c2 - c1) * 100000) / c1) : 0);
        fputc('\n', stderr);
        fprintf(stderr, "DISSECT margins cut0: this cut");
        for (size_t b = 0; b < r->kinds && r->was_sep; b++)
            if (r->was_sep[b]) fprintf(stderr, " \\%zu", b);
        fprintf(stderr, ", agreed with the cut before it");
        for (size_t b = 0; b < r->kinds && r->agreed; b++)
            if (r->agreed[b]) fprintf(stderr, " \\%zu", b);
        fprintf(stderr, "; settled %d after %zu reads\n", r->settled, r->reads);
        fprintf(stderr, "DISSECT margins cut0 order:");
        for (size_t i = 0; i < r->n_cut_order && i < k + (1 << 1 << 1); i++) {
            size_t b = r->cut_order[i];
            fprintf(stderr, " %s\\%zu", i < k ? "" : "-", b);
            if (r->veto_all && r->veto_all[b]) fprintf(stderr, "(veto %zu)", r->veto_in[b] * 1000 / r->veto_all[b]);
        }
        fprintf(stderr, "\n");
    }
    const Hold *t = &h->hold;
    if (t->n_tried) {
        fprintf(stderr, "DISSECT margins hold (span: bits paid above the cost, classes):");
        for (size_t i = 0; i < t->n_tried; i++) fprintf(stderr, " %zu: %zu, %zu", (size_t)1 << (i + 1), t->tried_surplus[i] >> HOLD_FRACTION, t->tried_classes[i]);
        fprintf(stderr, "\n");
    }
    for (size_t c = 0; c < t->n_cls; c++) { /* each class: the stretches it holds, and the units it tilts most, by how much */
        const Class *k = &t->cls[c];
        size_t best[3] = {NONE, NONE, NONE};
        for (size_t i = 0; i < k->n_tilt; i++) {
            size_t x = i;
            for (size_t r = 0; r < 3 && x != NONE; r++) {
                const Tilt *a = &k->tilt[x];
                if (best[r] == NONE || (unsigned __int128)a->num * k->tilt[best[r]].den > (unsigned __int128)k->tilt[best[r]].num * a->den) {
                    size_t y = best[r];
                    best[r] = x, x = y;
                }
            }
        }
        fprintf(stderr, "DISSECT hold class %zu: %zu stretches, %zu units tilted, most:", c, k->held, k->n_tilt);
        for (size_t r = 0; r < 3 && best[r] != NONE; r++) {
            const Tilt *a = &k->tilt[best[r]];
            spelled(h, a->sym, 16), fprintf(stderr, " x%zu", a->den ? a->num / a->den : 0);
        }
        fputc('\n', stderr);
    }
    if (rings) {
        fprintf(stderr, "DISSECT margins rings: periods");
        for (size_t i = 0; i < rings->n_ring; i++) fprintf(stderr, " %zu", rings->ring[i].period);
        fprintf(stderr, ", above");
        for (size_t i = 0; i < rings->n_above; i++) fprintf(stderr, " %zu", rings->above[i].period);
        fprintf(stderr, "\n");
    }
}

/* `holarchy panel WORLD N LEVELS PANEL.tsv`: she hears the first N octets of WORLD and writes after each prompt of a panel
 * (tools/logic_panel.py): a line `label<TAB>prompt<TAB>reference` in, `label<TAB>prompt<TAB>written<TAB>reference` out, with as many
 * symbols written as the reference holds, half as many again, and eight more. The counters and the steps (src/ring) are
 * knowers of the bottom level: they hear the world as she does, their sayings are told to her wave as she hears and as she
 * writes (src/simplex, simplex_tell), and she writes one symbol a moment from the bottom's wave at any number of levels
 * (holarchy_say), from where the prompt stopped. Where the world is heard as many places at once the steps have a place each:
 * each place's tell its wave there, on the card where the medium is laid, and hear its symbol, and their tubes learn as she
 * hears. The counters and the rings hear the world from here, in its order (the rings unsaid, their figures scoring each whole
 * turn on the card), and tell nothing of the many places: a share is held at what its masses give it; with `tail=N` the
 * world's last N octets are heard at one place after the rest, the knowers telling, and their tubes learn there. With `sight` the rings and their forbidding saying
 * are knowers too, for a world with rasters in it (octets 0 and 1 the pixels): after the panel each name a raster began after
 * is asked for `asks=N` times (the drawings to `asked=OUT.pgm`), and `shown=FILE:M` shows M kept-back lines for a name. With
 * `voiced` the class she holds tells her letters as she says. Heard as one
 * place, it prints what a pixel and another symbol cost her over the second half of each. Every question is asked without
 * teaching her (holarchy_ask): the shown rasters are named so and then again taught as each is shown, as they were before. */
static void run_panel(const char *path, size_t n, size_t levels, const char *panel) {
    FILE *f = fopen(path, "rb"), *p = fopen(panel, "r");
    if (!f || !p) fprintf(stderr, "holarchy: cannot open %s or %s\n", path, panel), exit(1);
    fseek(f, 0, SEEK_END);
    size_t got = (size_t)ftell(f) < n ? (size_t)ftell(f) : n; /* the world mapped, not copied: its pages the file's, let go as
                                                                * memory is wanted (a gigabyte held whole was a gigabyte gone) */
    unsigned char *buf = got ? mmap(NULL, got, PROT_READ, MAP_PRIVATE, fileno(f), 0) : NULL;
    if (buf == MAP_FAILED) fprintf(stderr, "holarchy: cannot map %s\n", path), exit(1);
    fclose(f);
    part[P_START] = now_ms();
    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card);
    Counters cs;
    Steps st;
    counters_init(&cs, 256), steps_init(&st, 256), st.crew = crew; /* a stretch's tries learn on every core */
    Knower opens = counters_knower(&cs), adds = steps_knower(&st);
    opens.enter = NULL; /* the counters have one place, hers (above) */
    opens.hers = adds.hers = hers;
    Simplex mouth;
    Rings rings;
    const char *why = "";
    Card *eye = sight && places > 1 && card && card_processors(card) > 1 ? card_open(&why) : NULL; /* the rings' own: they hear in
                                                                                                    * order beside the places */
    simplex_init(&mouth, NULL), rings_init(&rings, pixel_kinds, &mouth, eye ? eye : card), rings.first = pixel_first; /* with a card, every figure scores a turn there at once */
    rings.crew = crew, panel_rings = &rings;
    if (sight) rings.zoned = rings.by_name = rings.centred = true; /* one set of centred figures, several a name (Fable's plan, work 2) */
    Cadence entry = {.relative=cycle};
    if (meter) rings.entry = &entry, rings.boundary = &h.lv[0].m;
    rings.timed = timed, rings.relative = relative, rings.unpaired = unpaired, rings.eligible = eligible;
    rings.fine = fine_figures; /* `fine`: the figures hold the band below the coarse one too */
    if (voiced) knower_name[h.n_knowers] = "voice", h.voiced = true, holarchy_know(&h, holarchy_voice(&h)); /* told first, so met last: what forbids is met before it */
    UnitAge ua = {.h=&h, .relative=exact_age, .paired=paired_age};
    if (unitage && levels > 1) {
        holarchy_know_above(&h, unit_age_above(&ua));
        if (!age_last) knower_name[h.n_knowers] = "unitage", holarchy_know(&h, unit_age_knower(&ua));
    }
    if (!bare) knower_name[h.n_knowers] = "opens", holarchy_know(&h, opens), knower_name[h.n_knowers] = "steps", holarchy_know(&h, adds);
    Walls wl = {&h, &cs, NULL, 0, 0};
    if (walls && !bare) knower_name[h.n_knowers] = "walls", holarchy_know(&h, walls_knower(&wl));
    Classes cls = {.h = &h}; /* the classes of level 1's units (classes) */
    simplex_init(&cls.cm, NULL);
    if (classes_known && levels > 1) holarchy_know_above(&h, classes_knower(&cls)), h.above_share = classes_share, h.above_share_of = &cls;
    if (classes_known && levels > 1 && classes_letters) h.below_share = classes_below, h.below_share_of = &cls; /* `letters`: and to them */
    h.masked = masked;
    if (units_lent) h.below_share = spelled_below, h.below_share_of = &h; /* `spelled` */
    Steps ust; /* the steps of level 1's units (units): their kinds named as they are heard */
    steps_init(&ust, 1), ust.grows = true, ust.crew = crew;
    UnitsTold ut = {&h, &ust, NULL, 0, 0};
    if (units_known && levels > 1) {
        holarchy_know_above(&h, steps_knower(&ust)), units_last(&ut, places, NONE), knower_name[h.n_knowers] = "units", holarchy_know(&h, units_knower(&ut));
        if (h.n_above == 1) h.above_moment = units_moment;
    }
    Registers reg;
    holarchy_registers_init(&reg, &h), reg.others = pixel_first, reg.n_others = sight ? pixel_kinds : 0; /* a raster is the rings' */
    Bracketing bk = {&cs, &reg};
    reg.rests = rests_steps, reg.rests_of = &st, reg.bracket = brackets_counted, reg.bracket_of = &bk, reg.kinds = 256, reg.tell_cuts = dissecting;
    if (classes_known && levels > 1 && classes_bind) reg.class_of = classes_class_of, reg.class_of_of = &cls; /* `bindclasses`: the
                                                       * binder falls back to the classes (on kept-back prose her letters cost 6,253
                                                       * millibits with it, 4,976 without classes: it is asked for alone) */
    reg.no_seconds = nobindsec, reg.earned = earned, reg.conditional = conditional, reg.surplus = surplus;
    reg.portable = portable, reg.coupled = coupled, reg.priced = priced, reg.extend_cut = extend_cut;
    reg.exchange_rule = exchange_rule;
    reg.conditioned = conditioned, reg.prior.kind = prior_kind;
    reg.mute_prior = mute_prior, reg.nearest = nearest;
    reg.remember = remember, reg.roles = roles, reg.retain_counts = retain_counts, reg.interval = interval;
    reg.paths = paths, reg.grouped = grouped, reg.review = review, reg.immediate = immediate;
    reg.anchor = anchor, reg.boundary = boundary, reg.continue_path = continue_path;
    if (bound) knower_name[h.n_knowers] = "registers", holarchy_know(&h, holarchy_registers(&reg));
    if (age_last && levels > 1) knower_name[h.n_knowers] = "unitage", holarchy_know(&h, unit_age_knower(&ua));
    Hearing hearing = {0};
    if (sight && compare) {
        rings.peer = hearing_init(&hearing, rings.kinds, host_compare ? NULL : eye ? eye : card);
        hearing.rule = vote_rule;
    }
    Knower sees = rings_knower(&rings);
    if (sight) h.lv[0].m.banded = rings.kinds, h.lv[0].m.band_first = pixel_first; /* her mouth draws a pixel's kinds a band at a time */
    for (size_t k = 0; k < h.n; k++) h.lv[k].m.plain = plain; /* `plain`: each level's mouth drives by the flow alone */
    if (lines) h.line_sym = '\n';
    bool kinds_of[256] = {false}; /* `kinded`: the octets no UTF-8 text holds are a sound's kinds (the spoken digits' counts) */
    for (size_t b = 0; b < 256 && kinded_on; b++) kinds_of[b] = b == 0xC0 || b == 0xC1 || b >= 0xF5;
    if (kinded_on) h.kinded = kinds_of, h.n_kinded = 256;
    if (sight) knower_name[h.n_knowers] = "rings", holarchy_know(&h, sees), knower_name[h.n_knowers] = "gate", holarchy_know(&h, rings_gate(&rings));
    if (places > 1) {
        size_t bulk = tail && tail < got ? got - tail : got; /* the octets heard as many places */
        while (bulk < got && bulk && buf[bulk - 1] != '\n') bulk++;
        /* the steps have a place each: they hear the many places there, and tell each place's wave. The counters hear the world
         * in order on a core of their own, the rings here before the places: the counters' test of a pair's bounds is a test of
         * one long stream (at a place each, 4,096 places of an 83 MB world, it kept no pair) */
        Counted heard = {&cs, buf, bare ? 0 : bulk};
        cs.as_of = true, atomic_store(&cs.beside, true); /* read by the binder as of what it has heard, however far they have got */
        Aside *counting = aside_begin(crew, counters_heard, &heard); /* on a core of their own, beside the places */
        size_t t0 = now_ms();
        rings.unsaid = true; /* nothing is told or said of what the many places hear: the figures learn the same without it */
        Seen seen = {sees, &rings, buf, sight ? bulk : 0, 0, 0, 0, 0};
        if (carry && sight) h.turn_first = pixel_first, h.turn_kinds = rings.kinds, h.carry = carried, h.carry_of = &seen; /* `carry` */
        Knower was[16]; /* with a card of their own the rings hear beside the places, and say nothing there till they have heard */
        if (h.n_knowers) memcpy(was, h.knower, h.n_knowers * sizeof *was); /* bare, there are none */
        for (size_t j = 0; j < h.n_knowers && eye; j++)
            if (h.knower[j].self == &rings) h.knower[j] = (Knower){NULL, inert_hears, inert_hears, inert_rests, inert_says, h.knower[j].beside, h.knower[j].hers,
                                                                   NULL, NULL, NULL, NULL, NULL, NULL, NULL};
        Aside *seeing = eye ? aside_begin(crew, rings_in_order, &seen) : NULL;
        if (!eye) rings_in_order(&seen);
        size_t t1 = now_ms();
        size_t *place = malloc(places * sizeof *place), *sym = malloc(places * sizeof *sym), most = 0;
        for (size_t k = 0; k < places; k++) most = (k + 1) * bulk / places - k * bulk / places > most ? (k + 1) * bulk / places - k * bulk / places : most;
        if (card) holarchy_lay(&h, card);
        if (budget) h.lend_most = budget / places >> 3, h.hold.window = h.stretch_most = h.lend_most << 1 << 1, h.hold.whole = h.here; /* the lendings,
                    * the hold and the stretches bounded with the medium: its budget shared by the places, a lending's units some eight
                    * runs each (on a gigabyte at 16,384 places the lendings to 256 units held 33 million runs at 3,800 moments, and
                    * grew; and level 1's card moment, counting stretches to 16,384 units at every place, took 2 seconds a sixteenth of
                    * 256 MB at first and 9 at last) */
        size_t spent = 0, counted = 0, W = hold_lg((size_t)1 << (SPAN_PLACES >> 1)), from = 0; /* the bits a letter, the second half of the moments */
        if (load_from) {
            FILE *lf = fopen(load_from, "rb");
            if (!lf || fread(&from, sizeof from, 1, lf) != 1) fprintf(stderr, "holarchy: cannot load %s\n", load_from), exit(1);
            holarchy_load(&h, lf), fclose(lf), from++;
        }
        for (size_t t = from; t < most; t++) {
            size_t m = 0;
            for (size_t k = 0; k < places; k++)
                if (k * bulk / places + t < (k + 1) * bulk / places) place[m] = k, sym[m++] = buf[k * bulk / places + t];
            holarchy_moment(&h, m, place, sym);
            if (budget && h.lv[0].m.n_v > budget) holarchy_compact(&h, budget - (budget >> 1 >> 1));
            if (save_to && t == save_at) {
                FILE *sf = fopen(save_to, "wb");
                if (!sf || fwrite(&t, sizeof t, 1, sf) != 1) fprintf(stderr, "holarchy: cannot save %s\n", save_to), exit(1);
                holarchy_save(&h, sf), fclose(sf);
                fprintf(stderr, "saved after moment %zu to %s\n", t, save_to);
                exit(0);
            }
            for (size_t i = 0; t >= most / 2 && i < m; i++, counted++) spent += h.lv[0].out[i].flow ? W - hold_lg(h.lv[0].out[i].flow) : W + ((size_t)1 << HOLD_FRACTION);
            if (bare && budget && (t + 1) % (most / 16 + 1) == 0) /* the bounded gate's way along, a sixteenth at a time */
                fprintf(stderr, "heard to moment %zu of %zu in %zu ms, vertices %zu and %zu\n", t + 1, most, now_ms() - t1, h.lv[0].m.n_v, h.n > 1 ? h.lv[1].m.n_v : 0);
        }
        holarchy_heard(&h);
        size_t heard_ms = now_ms() - t1;
        if (bare && budget) { /* the bounded medium's gate: the stream heard, and nothing written (the medium is not brought back) */
            fprintf(stderr, "heard bounded: %zu places in %zu ms, second half millibits a letter=%zu, vertices %zu and %zu\n", places, heard_ms,
                    counted ? (spent / counted * 1000) >> HOLD_FRACTION : 0, h.lv[0].m.n_v, h.n > 1 ? h.lv[1].m.n_v : 0);
            exit(0);
        }
        if (card) holarchy_lay(&h, NULL);
        free(place), free(sym);
        aside_end(seeing), h.carry = NULL; /* the rings have heard: her place keeps the period they had */
        if (h.n_knowers) memcpy(h.knower, was, h.n_knowers * sizeof *was); /* the rings have heard */
        if (sight) {
            fprintf(stderr, "rings: %zu figures, %zu rings and %zu above, the turn %zu places; periods", rings.n_figure, rings.n_ring, rings.n_above, rings_places(&rings));
            for (size_t i = 0; i < rings.n_ring; i++) fprintf(stderr, " %zu", rings.ring[i].period);
            fprintf(stderr, ", above");
            for (size_t i = 0; i < rings.n_above; i++) fprintf(stderr, " %zu", rings.above[i].period);
            fputc('\n', stderr);
        }
        fprintf(stderr, "heard: the rings in order in %zu ms%s, %zu places in %zu ms, second half millibits a letter=%zu\n", seen.ms,
                eye ? " beside the places" : "", places, heard_ms, counted ? (spent / counted * 1000) >> HOLD_FRACTION : 0);
        part[P_RINGS] = t1 - t0, part[P_PLACES] = now_ms() - t1, part[P_COUNTERS] = now_ms();
        aside_end(counting), part[P_COUNTERS] = now_ms() - part[P_COUNTERS], part[P_TAIL] = now_ms(); /* what the counters took
                                                                                                        * past the places */
        if (bulk < got) holarchy_reset(&h); /* the last stretch at one place: the knowers hear it there and are told */
        size_t tail_spent = 0, tail_n = 0, cuts = h.lv[0].cuts, prev = NONE, unit_b = 0, n_fol = 0, *fol = NULL, fol_cap = 0;
        size_t pair_b[2] = {0, 0}, pair_n[2] = {0, 0}, pair_u[2] = {0, 0}; /* the units whose pair level 1 had not heard and had:
                                                                            * their letters' bits, and level 1's bits for each */
        for (size_t i = bulk; i < got; i++, tail_n++) {
            holarchy_hear(&h, buf[i]);
            size_t b = h.lv[0].m.heard_flow ? W - hold_lg(h.lv[0].m.heard_flow) : W + ((size_t)1 << HOLD_FRACTION);
            tail_spent += b, unit_b += b;
            if (h.n < 1 + 1 || h.lv[0].cuts == cuts) continue;
            cuts = h.lv[0].cuts; /* a unit closed before this letter: its letters' bits, by whether level 1 had heard its pair */
            size_t u = h.lv[0].cut[1], p = u < h.lv[1].m.port_of_len ? h.lv[1].m.port_of[u] : NONE;
            bool met = false;
            for (size_t k = 0; k < n_fol && !met && p != NONE; k++) met = fol[k] == p;
            size_t ub = h.lv[1].m.heard_flow ? W - hold_lg(h.lv[1].m.heard_flow) : W + ((size_t)1 << HOLD_FRACTION);
            if (prev != NONE) pair_b[met] += unit_b - b, pair_u[met] += ub, pair_n[met]++;
            unit_b = b, prev = u;
            fol = room_for(fol, &fol_cap, h.lv[1].m.n_ports + 1, sizeof *fol), n_fol = simplex_followers(&h.lv[1].m, u, fol);
        }
        free(fol);
        if (tail_n) fprintf(stderr, "heard the tail at one place: millibits a letter=%zu\n", (tail_spent / tail_n * 1000) >> HOLD_FRACTION);
        if (pair_n[0] + pair_n[1])
            fprintf(stderr, "the tail's units: after a pair level 1 never heard %zu, its letters' millibits=%zu, level 1's=%zu; after one it heard %zu, %zu and %zu\n",
                    pair_n[0], pair_n[0] ? (pair_b[0] / pair_n[0] * 1000) >> HOLD_FRACTION : 0, pair_n[0] ? (pair_u[0] / pair_n[0] * 1000) >> HOLD_FRACTION : 0,
                    pair_n[1], pair_n[1] ? (pair_b[1] / pair_n[1] * 1000) >> HOLD_FRACTION : 0, pair_n[1] ? (pair_u[1] / pair_n[1] * 1000) >> HOLD_FRACTION : 0);
    } else { /* one place: and what a pixel and another symbol each cost her over the second half of its own kind */
        size_t all[2] = {0, 0}, met[2] = {0, 0}, spent[4] = {0, 0, 0, 0}, counted[4] = {0, 0, 0, 0}, right[4] = {0, 0, 0, 0}, was = 0, was_right = 0;
        size_t unit_spent = 0, units = 0, n_after = 0, missed = 0, la = after ? strlen(after) : 0; /* and level 1 on the units it knew */
        for (size_t i = 0; i < got; i++) all[buf[i] >= 2]++;
        for (size_t i = 0; i < got; i++) { /* a pixel; another symbol; and of those, the one after a raster and the one before */
            size_t steps1 = h.n > 1 ? h.lv[1].m.steps : 0;
            holarchy_hear(&h, buf[i]);
            if (i >= got / 2 && steps1 && h.lv[1].m.steps > steps1 && h.lv[1].m.heard_flow)
                unit_spent += hold_lg((size_t)1 << (SPAN_PLACES >> 1)) - hold_lg(h.lv[1].m.heard_flow), units++;
            size_t flow = h.lv[0].m.heard_flow, k = buf[i] >= 2, is = flow >= h.lv[0].m.most_flow; /* told whole, the contexts give her best nothing */
            size_t cost = flow ? hold_lg((size_t)1 << (SPAN_PLACES >> 1)) - hold_lg(flow) : (size_t)((SPAN_PLACES >> 1) + 1) << HOLD_FRACTION;
            if (met[k]++ >= all[k] / 2) {
                spent[k] += cost, counted[k]++, right[k] += is;
                if (k && i && buf[i - 1] < 2) spent[2] += cost, counted[2]++, right[2] += is;
                if (!k && i && buf[i - 1] >= 2 && met[0] > all[0] / 2 + 1) spent[3] += was, counted[3]++, right[3] += was_right;
            }
            was = cost, was_right = is;
            if (la && i >= la && !memcmp(buf + i - la, after, la)) n_after++, missed += !is;
        }
        if (la) fprintf(stderr, "heard after '%s': missed %zu of %zu\n", after, missed, n_after);
        fprintf(stderr, "heard second half millibits:");
        for (size_t k = 0; k < 4; k++)
            fprintf(stderr, " %s=%zu right %zu of %zu", k == 0 ? "a pixel" : k == 1 ? "another symbol" : k == 2 ? "the symbol after a raster" : "the symbol before one",
                    counted[k] ? (spent[k] * 1000 / counted[k]) >> HOLD_FRACTION : 0, right[k], counted[k]);
        fprintf(stderr, " level 1 a known unit=%zu of %zu\n", units ? (unit_spent * 1000 / units) >> HOLD_FRACTION : 0, units);
    }
    if (buf) munmap(buf, got);
    steps_kept(&st, " after the hearing");
    if (h.knows_above) steps_kept(&ust, " of units after the hearing");
    if (dissecting) dissect_fold(&h), dissect_margins(&h, bound ? &reg : NULL, sight ? &rings : NULL);
    if (bound) { /* the binder's cut and edges */
        size_t hits, tries, edges = holarchy_registers_edges(&reg, &hits, &tries);
        fprintf(stderr, "binder heard=%zu settled=%d separators=", reg.heard, reg.settled);
        for (size_t b = 0; b < reg.kinds && reg.sep; b++)
            if (reg.sep[b]) fprintf(stderr, "\\%zu", b);
        if (reg.adjacent) {
            fprintf(stderr," initial=");
            for (size_t b = 0; b < reg.kinds; b++) if (reg.adjacent[b]) fprintf(stderr," \\%zu",b);
        }
        fprintf(stderr, " rests=");
        for (size_t b = 0; b < reg.kinds && reg.rest; b++)
            if (reg.rest[b]) fprintf(stderr, "\\%zu", b);
        fprintf(stderr, " units=%zu edges=%zu hits=%zu tries=%zu\n", holarchy_registers_units(&reg), edges, hits, tries);
    }
    if (sight && compare) {
        hearing_detach(&hearing);
        size_t edges = hearing.fit.op.edges;
        fprintf(stderr, "comparisons: turns=%zu names=%zu edges=%zu width=%zu tested=%zu wins=%zu losses=%zu",
                hearing.fit.heard, hearing.fit.n, edges, hearing.fit.op.width, hearing.tested, hearing.pooled.wins, hearing.pooled.losses);
        for (size_t i = 0; i < hearing.room; i++) {
            Evidence e = hearing.by[i];
            if (e.trials) fprintf(stderr, " levels%zu=%zu/%zu@%zu%s", i,e.wins,e.losses,e.trials,preserve(e) ? "*" : "");
        }
        fputc('\n',stderr);
    }
    if (meter) fprintf(stderr, "entrances: nodes=%zu opened=%zu closed=%zu renewed=%zu peak=%zu\n",
                       entry.rate.address.n_nodes,entry.rate.opened,entry.rate.closed,entry.rate.renewed,entry.peak);
    if (exchange_rule != NO_EXCHANGE) {
        size_t both = 0, separate = 0, refined = 0;
        for (size_t i = 0; i < reg.n_exchange; i++) {
            const Exchange *e = reg.exchange+i;
            both += e->test[0].clock.tick && e->test[1].clock.tick;
            separate += (size_t)e->test[0].revise+(size_t)e->test[1].revise;
            refined += e->refine.revise;
        }
        fprintf(stderr,"exchanges: nodes=%zu active=%zu both=%zu separate-sides=%zu refined=%zu\n",
                reg.encounters.n_nodes,reg.n_exchange,both,separate,refined);
    }
    if (conditioned) fprintf(stderr,"prerequisites: tables=%zu proposed=%zu joint=%zu\n",
                            reg.prior.n,reg.proposed,reg.jointly);
    if (paths) fprintf(stderr,"links: paths=%zu\n",reg.links.n_nodes);
    if (anchor) fprintf(stderr, "anchors: contacts=%zu addresses=%zu opened=%zu closed=%zu renewed=%zu\n", reg.cross.n_nodes,
                        reg.role.address.n_nodes,reg.role.opened,reg.role.closed,reg.role.renewed);
    if (conditional) fprintf(stderr, "conditions: nodes=%zu opened=%zu closed=%zu renewed=%zu\n", reg.condition.address.n_nodes,
                             reg.condition.opened,reg.condition.closed,reg.condition.renewed);
    if (earned) fprintf(stderr, "returns: trials=%zu hits=%zu\n", reg.offered, reg.arrived);
    if (portable) fprintf(stderr,"portable: nodes=%zu cost=%zu\n",reg.stationary.policy.address.n_nodes,
                          reg.stationary.price ? reg.stationary.price[0].best : 0);
    if (unitage) fprintf(stderr, "unitage: trials=%zu moved=%zu width=%zu\n", ua.trials, ua.moved, ua.width);
    if (mute_returns) {
        if (!bound) refuse("muting the registers requires bound");
        for (size_t j = 0; j < h.n_knowers; j++)
            if (h.knower[j].self == &reg) h.knower[j].says = inert_says;
    }
    holarchy_ask(&h, true); /* the questions teach nothing */
    if (card) holarchy_surfaces(&h, crew, NULL), rings_surface(&rings, NULL); /* one place a symbol at a time: on the cores */
    size_t asked_from = now_ms();
    part[P_TAIL] = part[P_TAIL] ? asked_from - part[P_TAIL] : 0;
    char (*line)[4096] = NULL;
    size_t n_rows = 0, rows_cap = 0, turn = rings_places(&rings), side = 1, names[256], n_names = 0, n_shown = 0, line_n = turn + 3;
    for (char one[4096]; fgets(one, sizeof one, p);) { /* the rows, each a label, a prompt and the world's own going on */
        char *tab1 = strchr(one, '\t'), *end = strchr(one, '\n');
        if (!tab1 || !strchr(tab1 + 1, '\t')) continue;
        if (end) *end = 0;
        line = room_for(line, &rows_cap, n_rows + 1, sizeof *line), memcpy(line[n_rows++], one, sizeof one);
    }
    fclose(p);
    while (side * side < turn) side++;
    bool drawing = sight && asks && side * side == turn; /* each name a raster began after, asked for: the line begun with the name
                                                         * and the dark corner every raster has, the turn she says and the
                                                         * symbol after it. A name may begin other lines too (a digit begins a
                                                         * sum), so last of all what she says after the name alone, a pixel or
                                                         * not: last, for a lone pixel and then a new line is a turn cut short,
                                                         * and she counts those */
    for (size_t x = 0; drawing && x < 256 && x < rings.o_cap; x++)
        if (rings.o_began[x]) names[n_names++] = x;
    FILE *sf = drawing && shown_path ? fopen(shown_path, "rb") : NULL, *sf2 = drawing && shown_path2 ? fopen(shown_path2, "rb") : NULL;
    unsigned char *shown = sf ? malloc((shown_n + shown_n2) * line_n + 1) : NULL;
    size_t n_shown1 = 0;
    if (sf) n_shown = n_shown1 = fread(shown, 1, shown_n * line_n, sf) == shown_n * line_n ? shown_n : 0, fclose(sf);
    if (sf2) {
        if (shown && fread(shown + n_shown1 * line_n, 1, shown_n2 * line_n, sf2) == shown_n2 * line_n) n_shown += shown_n2;
        fclose(sf2);
    }
    for (size_t k = 0; k < h.n; k++) keep(&h.lv[k].m);
    keep(&mouth);
    Rows rows = {&h, line};
    size_t each = sizeof(Answer);
    if (drawing && (turn > each - 2 * sizeof(size_t))) refuse("a drawing beyond the panel slot");
    Sight g = {&h, names, shown, asks, turn, line_n, each, compare ? &hearing : NULL};
    Questions qs = {&rows, &g, n_rows, n_names * asks}; /* the rows, the names asked for and the rasters shown, at once */
    size_t named, lit_one, as_asked = 0, lit = 0, began = 0, right = 0, a_name = 0;
    unsigned char *answers = asked_apart(n_rows + n_names * asks + n_shown, n_rows, n_names, asks, each, ask_any, &qs);
    for (size_t i = 0; i < n_rows; i++)
        fputs((const char *)answers + i * each, stdout), h.asked_names += ((const Answer *)answers)[i].named;
    { /* the gauge: each row of its kinds heard back, a process each, her write and the world's own going-on beside it */
        size_t *row = malloc((n_rows + 1) * sizeof *row), n_g = 0, kinds_cap = n_rows + 1, n_kinds = 0;
        for (size_t i = 0; i < n_rows; i++) {
            size_t len = strcspn(line[i], ":\t");
            for (const char *k = gauged; k && *k && (!n_g || row[n_g - 1] != i); k = strchr(k, ',') ? strchr(k, ',') + 1 : "")
                if (strcspn(k, ",") == len && !strncmp(line[i], k, len)) row[n_g++] = i;
        }
        Gauged gd = {&h, line, answers, each, row};
        size_t fields = GAUGE_WORDS + (prices ? ROW_BYTES : 0);
        size_t *got = n_g ? (size_t *)asked_apart(n_g, 0, 0, 1, fields * sizeof(size_t), ask_gauged, &gd) : NULL;
        size_t (*by_kind)[GAUGE_WORDS + 1] = calloc(kinds_cap, sizeof *by_kind), *first = calloc(kinds_cap, sizeof *first);
        for (size_t i = 0; i < n_g; i++) {
            const size_t *x = got + i * fields, len = strcspn(line[row[i]], ":\t");
            size_t k = 0;
            fprintf(stderr, "gauge row=%.*s her write millibits a letter=%zu of %zu", (int)strcspn(line[row[i]], "\t"), line[row[i]],
                    x[GAUGE_HER_N] ? (x[GAUGE_HER] * 1000 / x[GAUGE_HER_N]) >> HOLD_FRACTION : 0, x[GAUGE_HER_N]);
            if (x[GAUGE_WORLD_N]) fprintf(stderr, ", the world's going-on=%zu of %zu", (x[GAUGE_WORLD] * 1000 / x[GAUGE_WORLD_N]) >> HOLD_FRACTION, x[GAUGE_WORLD_N]);
            fprintf(stderr, ", zero-flow=%zu world-zero=%zu raster-octets=%zu world-price=%zu",
                    x[GAUGE_HER_ZERO], x[GAUGE_WORLD_ZERO], x[GAUGE_PIXELS], x[GAUGE_WORLD]);
            if (x[GAUGE_PIXELS]) {
                const Answer *a = (const Answer *)(answers + row[i]*each);
                size_t start = 0;
                while (start < a->length && (size_t)a->raw[start] - pixel_first >= pixel_kinds) start++;
                fprintf(stderr, " first-raster=%zu",start);
            }
            fputc('\n',stderr);
            if (prices && x[GAUGE_WORLD_N]) {
                fprintf(stderr,"gauge flows=%.*s",(int)strcspn(line[row[i]],"\t"),line[row[i]]);
                for (size_t j = 0; j < x[GAUGE_WORLD_N]; j++) fprintf(stderr," %zu",x[GAUGE_WORDS+j]);
                fputc('\n',stderr);
            }
            while (k < n_kinds && (strcspn(line[first[k]], ":\t") != len || strncmp(line[first[k]], line[row[i]], len))) k++;
            if (k == n_kinds) first[n_kinds++] = row[i];
            for (size_t q = 0; q < GAUGE_WORDS; q++) by_kind[k][q] += x[q];
            by_kind[k][GAUGE_WORDS]++;
        }
        for (size_t k = 0; k < n_kinds; k++) {
            const size_t *b = by_kind[k];
            fprintf(stderr, "gauge kind=%.*s rows=%zu her writes heard back millibits a letter=%zu of %zu", (int)strcspn(line[first[k]], ":\t"),
                    line[first[k]], b[GAUGE_WORDS], b[GAUGE_HER_N] ? (b[GAUGE_HER] / b[GAUGE_HER_N] * 1000) >> HOLD_FRACTION : 0, b[GAUGE_HER_N]);
            if (b[GAUGE_WORLD_N]) fprintf(stderr, ", the world's own going-on=%zu of %zu", (b[GAUGE_WORLD] / b[GAUGE_WORLD_N] * 1000) >> HOLD_FRACTION, b[GAUGE_WORLD_N]);
            fprintf(stderr, ", zero-flow=%zu world-zero=%zu raster-octets=%zu\n", b[GAUGE_HER_ZERO], b[GAUGE_WORLD_ZERO], b[GAUGE_PIXELS]);
        }
        if (got) munmap(got, n_g * fields * sizeof(size_t) + 1);
        free(row), free(by_kind), free(first);
    }
    fflush(stdout), free(line);
    fprintf(stderr, "asked: nothing taught, units the questions named=%zu, the panel and the rasters asked in %zu ms\n", h.asked_names,
            part[P_PANEL] = now_ms() - asked_from);
    part[P_SIGHT] = now_ms();
    if (drawing) {
        unsigned char *drawn = answers + n_rows * each;
        for (size_t i = 0; i < n_names * asks; i++)
            memcpy(&named, drawn + i * each + turn, sizeof named), memcpy(&lit_one, drawn + i * each + turn + sizeof named, sizeof lit_one),
                as_asked += named, lit += lit_one, drawn[i * each] = 0;
        FILE *o = asked_out ? fopen(asked_out, "wb") : NULL;
        if (o) {
            fprintf(o, "P5\n%zu %zu\n255\n", asks * side, n_names * side);
            for (size_t y = 0; y < n_names * side; y++)
                for (size_t x = 0; x < asks * side; x++) fputc(drawn[(y / side * asks + x / side) * each + y % side * side + x % side], o);
            fclose(o);
        }
        fprintf(stderr, "names=%zu asked=%zu of each: named as asked=%zu/%zu lit_permille=%zu\n", n_names, asks, as_asked, n_names * asks,
                n_names ? lit * 1000 / (n_names * asks * turn) : 0);
        if (judge_path) { /* and by the judge outside her */
            Judge jd = judge_of(judge_path, side, pixel_first, pixel_kinds);
            size_t right_j = 0;
            for (size_t i = 0; i < n_names * asks; i++) right_j += judged(&jd, drawn + i * each, side) == names[i / asks];
            fprintf(stderr, "names=%zu asked=%zu of each: judged as asked=%zu/%zu by the nearest of %zu named rasters\n", n_names, asks, right_j,
                    n_names * asks, jd.n);
            free(jd.bits), free(jd.name);
        }
        for (size_t way = 0; way < (notaught ? 1 : 1 + 1) && n_shown; way++) { /* asked, each apart (above); then taught, in turn, as she was before
                                                              * questions taught nothing */
            holarchy_ask(&h, !way), right = a_name = 0;
            size_t right1 = 0, a_name1 = 0, figures_were = rings.n_figure;
            rings.unnamed = way; /* taught in turn, a shown raster has no name before it: it teaches the figure that scored it best
                                  * (where it founded a figure of the line end its own, 198 of them took 61 of 304 names) */
            if (way && card) rings_surface(&rings, card); /* taught in turn, here: the rings' scoring back on the card */
            size_t fig = 0, pair = 0, pot = 0, active = 0, total = 0, outside = 0;
            size_t gained = 0, lost = 0, common = 0;
            for (size_t q = 0, said; q < n_shown; q++) { /* a raster she never heard, with no name before it */
                if (!way) memcpy(&said, answers + (n_rows + n_names * asks + q) * each, sizeof said);
                else {
                    hearing.vote = (TurnVote){NONE,NONE,NONE,0,0};
                    holarchy_reset(&h), holarchy_hear(&h, '\n');
                    for (size_t i = 0; i < turn; i++) holarchy_hear(&h, shown[q * line_n + 1 + i]);
                    said = holarchy_say(&h);
                }
                if (compare) {
                    TurnVote v = hearing.vote;
                    if (!way) memcpy(&v, answers + (n_rows + n_names * asks + q)*each + sizeof said, sizeof v);
                    size_t world = shown[q * line_n];
                    fig += v.figure == world, pair += v.pair == world, pot += v.potential == world;
                    gained += v.figure != world && v.pair == world;
                    lost += v.figure == world && v.pair != world;
                    common += v.figure == v.pair;
                    active += v.granted != 0, outside += v.unsupported > COMPARISON_UNIT/2, total++;
                    if (q + 1 == n_shown1 || q + 1 == n_shown) {
                        fprintf(stderr, "votes %s n=%zu figure=%zu pair=%zu potential=%zu granted=%zu outside=%zu agree=%zu pair-only=%zu figure-only=%zu\n",
                                way ? "taught" : "asked", total, fig, pair, pot, active, outside, common,gained,lost);
                        fig = pair = pot = active = total = outside = 0;
                        gained = lost = common = 0;
                    }
                }
                right += said == shown[q * line_n], a_name += said - pixel_first >= pixel_kinds;
                if (q + 1 == n_shown1) right1 = right, a_name1 = a_name;
            }
            if (n_shown > n_shown1) /* the second file's apart */
                fprintf(stderr, "names shown %s=%zu right=%zu said a name=%zu (%s)\nnames shown2 %s=%zu right=%zu said a name=%zu (%s)\n", way ? "taught" : "asked",
                        n_shown1, right1, a_name1, shown_path, way ? "taught" : "asked", n_shown - n_shown1, right - right1, a_name - a_name1, shown_path2);
            else fprintf(stderr, "names shown %s=%zu right=%zu said a name=%zu\n", way ? "taught" : "asked", n_shown, right, a_name);
            if (way) { /* the figures the taught pass founded: what each named (the symbol its turns began after most) */
                fprintf(stderr, "names shown taught: figures %zu before, %zu after; the new ones began after", figures_were, rings.n_figure);
                for (size_t f = figures_were; f < rings.n_figure && f < figures_were + 12; f++) {
                    const Named *b = &rings.figure[f].before;
                    size_t best = 0;
                    for (size_t i = 1; i < b->len; i++) best = b->n[i] > b->n[best] ? i : best;
                    fprintf(stderr, " %s%zu (%zu turns)", b->len && b->sym[best] == '\n' ? "line end " : "", b->len ? b->sym[best] : 0, rings.figure[f].held);
                }
                fputc('\n', stderr);
            }
        }
        holarchy_ask(&h, true), rings.unnamed = false;
        if (card) rings_surface(&rings, NULL); /* and off it again for the processes */
        for (size_t i = 0; i < n_kept; i++) free(kept[i].places);
        n_kept = 0; /* what the teaching left her with */
        for (size_t k = 0; k < h.n; k++) keep(&h.lv[k].m);
        keep(&mouth);
        unsigned char *after = asked_apart(n_names * asks, 0, n_names, asks, sizeof(size_t), ask_began, &g);
        for (size_t i = 0, said; i < n_names * asks; i++) memcpy(&said, after + i * sizeof said, sizeof said), began += said - pixel_first < pixel_kinds;
        munmap(after,n_names*asks*sizeof(size_t)+1);
        fprintf(stderr, "names began a raster on the name alone=%zu/%zu\n", began, n_names * asks);
    }
    munmap(answers,(n_rows+n_names*asks+n_shown)*each+1);
    free(shown);
    part[P_SIGHT] = now_ms() - part[P_SIGHT];
    { /* the pairs the counters keep in their word; the tries the steps keep and what each foretold; where the seconds went */
        size_t launches = 0, ns = 0, waited = card ? (card_waited(card, &launches, &ns) * 1000000000u + ns) / 1000000u : 0, wall = now_ms() - part[0];
        fprintf(stderr, "seconds: wall=%zu ms, the cores waiting on the card %zu ms (%zu launches), the cores alone %zu ms; largest:", wall, waited, launches, wall - waited);
        for (size_t k = 0; k < 3; k++) { /* the three largest parts */
            size_t b = 1;
            for (size_t q = 1; q < PARTS; q++) b = part[q] > part[b] ? q : b;
            fprintf(stderr, " %s=%zu ms", parts_named[b], part[b]), part[b] = 0;
        }
        fprintf(stderr, "\ncounters letters=%zu\n", cs.n_letters), steps_kept(&st, "");
        if (h.knows_above) steps_kept(&ust, " of units");
    }
    fprintf(stderr, "moments of many places begun on the card while the cores went on: %zu of %zu\n", h.moments_apart, h.moments_many);
    fprintf(stderr, "hold: %zu classes over stretches of %zu units, the line's end %s (%zu units)\n", h.hold.n_cls, h.hold.span, h.hold.ends ? "given" : "none", h.ends_cap);
    if (cls.fits) fprintf(stderr, "classes of units: %zu fits, %zu classes, %zu hubs next\n", cls.fits, cls.n_class, cls.n_hubs);
    for (size_t k = 0; k < cls.n_class; k++) free(cls.member[k]);
    for (size_t u = 0; u < cls.cap; u++) free(cls.feat[u]);
    free(cls.member), free(cls.n_member), free(cls.class_count), free(cls.count), free(cls.hub_of), free(cls.feat), free(cls.n_feat), free(cls.feat_cap);
    free(cls.class_of), free(cls.last), free(cls.port), free(cls.mass), simplex_free(&cls.cm), free(cls.sx_off), free(cls.sx_cls), free(cls.sx_sum), free(cls.tilt), free(cls.seen_at), free(cls.seen_u);
    cadence_free(&entry), hearing_free(&hearing), unit_age_free(&ua);
    free(wl.spell), steps_free(&st), steps_free(&ust), free(ut.last), counters_free(&cs), holarchy_registers_free(&reg), holarchy_free(&h), rings_free(&rings), simplex_free(&mouth);
    card_close(eye);
}

/* A long free write for the reads (tools/reads.py): she hears the first n bytes, then the prompt "I was " (in capitals if the world
 * has no lowercase), and writes `count` symbols from the top level of `levels`, raw, on standard output; with `hold` nought, writing
 * holds no class; with `noletters`, level 1's writing is not weighed by what the letters expect of each unit's first letter; with
 * `say`, she writes one symbol a moment from the bottom's wave (holarchy_say), from where the prompt stopped. Heard as one place,
 * the bits a letter of each tenth of the world are printed. */
static void run_free(const char *path, size_t n, size_t levels, size_t count, bool hold, bool learn, bool letters, bool say) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n);
    size_t got = buf ? fread(buf, 1, n, f) : 0;
    fclose(f);
    bool lower = false;
    for (size_t i = 0; i < got && !lower; i++) lower = buf[i] >= 'a' && buf[i] <= 'z';
    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card);
    if (voiced) h.voiced = true, holarchy_know(&h, holarchy_voice(&h));
    size_t t0 = now_ms();
    if (places > 1) { /* place k hears the k-th of `places` stretches of the world, all at once, a moment a symbol */
        size_t *place = malloc(places * sizeof *place), *sym = malloc(places * sizeof *sym), most = 0;
        for (size_t k = 0; k < places; k++) most = (k + 1) * got / places - k * got / places > most ? (k + 1) * got / places - k * got / places : most;
        if (card) holarchy_lay(&h, card);
        for (size_t t = 0; t < most; t++) {
            size_t m = 0;
            for (size_t k = 0; k < places; k++)
                if (k * got / places + t < (k + 1) * got / places) place[m] = k, sym[m++] = buf[k * got / places + t];
            holarchy_moment(&h, m, place, sym);
        }
        size_t back = now_ms();
        holarchy_heard(&h);
        if (card) holarchy_lay(&h, NULL);
        fprintf(stderr, "places=%zu heard in %zu ms, brought back in %zu ms\n", places, back - t0, now_ms() - back);
        free(place), free(sym);
    } else {
        size_t code = 0, heard = 0, tenth = got >= 10 ? got / 10 : got, wl = hold_lg((size_t)1 << 31) + ((size_t)1 << 16);
        for (size_t i = 0; i < got; i++) { /* one place: the bits a letter of each tenth of the world, in thousandths */
            size_t s0 = h.lv[0].m.steps;
            holarchy_hear(&h, buf[i]);
            if (s0) code += h.lv[0].m.heard_flow ? wl - hold_lg(h.lv[0].m.heard_flow) : wl + ((size_t)8 << 16), heard++;
            if ((i + 1) % tenth == 0 && heard) fprintf(stderr, "heard %zu: millibits a letter=%zu\n", i + 1, ((code / heard) * 1000u) >> 16), code = heard = 0;
        }
    }
    size_t classes = h.hold.n_cls, t1 = now_ms();
    fprintf(stderr, "hold heard=%zu span=%zu classes=%zu surplus=%zu\n", h.hold.heard, h.hold.span, classes, h.hold.surplus >> 16);
    for (size_t c = 0; c < classes; c++) { /* each class's eight most tilted symbols, spelled */
        const Class *k = &h.hold.cls[c];
        bool *shown = calloc(k->n_tilt + 1, sizeof *shown);
        size_t runs = 0, stay = h.hold.trans[c * classes + c];
        for (size_t d = 0; d < classes; d++) runs += h.hold.trans[c * classes + d];
        fprintf(stderr, "class %zu followed=%zu stayed=%zu paying=%zu rest=%zu/100:", c, runs, stay, k->n_tilt, k->rest_num / (k->rest_den / 100 + 1));
        for (size_t r = 0; r < 8 && r < k->n_tilt; r++) {
            size_t best = NONE, key = 0;
            for (size_t i = 0; i < k->n_tilt; i++) {
                size_t kk = hold_lg(k->tilt[i].num) + ((size_t)SPAN_PLACES << 16) - hold_lg(k->tilt[i].den);
                if (!shown[i] && (best == NONE || kk > key)) best = i, key = kk;
            }
            shown[best] = true;
            size_t part[256], len = holarchy_spell(&h, 0, k->tilt[best].sym, part, 256);
            fprintf(stderr, " '");
            for (size_t i = 0; i < len && i < 256; i++) fputc((int)part[i], stderr);
            fprintf(stderr, "' %zu/%zu", k->tilt[best].num / (k->tilt[best].den / 100 + 1), (size_t)100);
        }
        fprintf(stderr, "\n");
        free(shown);
    }
    if (!hold) h.hold.n_cls = 0;
    h.prompt_at = h.hold.n_seq;
    if (say) holarchy_reset(&h); /* a new prompt: her lendings begin with it */
    for (const char *p = "I was "; *p; p++) holarchy_hear(&h, (unsigned char)(!lower && *p >= 'a' && *p <= 'z' ? *p - 'a' + 'A' : *p));
    if (!say) holarchy_close(&h);
    for (size_t k = 0; k < h.n; k++) h.lv[k].m.learns = learn;
    h.letters = letters;
    size_t sym[4096], w = 0;
    while (w < count) {
        size_t m = say ? (sym[0] = holarchy_say(&h)) != NONE : holarchy_write(&h, sym, sizeof sym / sizeof *sym);
        if (!m) break;
        for (size_t i = 0; i < m && w < count; i++, w++) putchar((int)sym[i]);
    }
    fprintf(stderr, "heard %zu in %zu ms, wrote %zu in %zu ms\n", got, t1 - t0, w, now_ms() - t1);
    if (!hold) h.hold.n_cls = classes;
    holarchy_free(&h);
    free(buf);
}

/* The two voices heard at two levels; then what she says from the bottom's wave after each voice's sentence, with the class
 * held telling the letters (holarchy_voice) and without: the letters, and how many of the voice's own sentences and of the
 * other's she says. */
static size_t times_in(const char *text, const char *word) {
    size_t n = 0;
    for (const char *at = strstr(text, word); at; at = strstr(at + 1, word)) n++;
    return n;
}

static void run_voiced(void) {
    size_t len;
    char *text = two_voices(&len);
    const char *prompt[2] = {"i fed my cat. ", "she fed her cat. "}, *own[2] = {" my ", " her "};
    for (size_t on = 0; on < 2; on++) {
        Holarchy h;
        holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card);
        if (on) h.voiced = true, holarchy_know(&h, holarchy_voice(&h));
        for (size_t i = 0; i < len; i++) holarchy_hear(&h, (unsigned char)text[i]);
        for (size_t q = 0; q < 2; q++) {
            char out[601];
            size_t w = 0;
            holarchy_reset(&h);
            for (const char *c = prompt[q]; *c; c++) holarchy_hear(&h, (unsigned char)*c);
            for (; w < 600; w++) {
                size_t sym = holarchy_say(&h);
                if (sym == NONE) break;
                out[w] = (char)sym;
            }
            out[w] = 0;
            printf("voiced %s prompt='%s' own=%zu other=%zu class=", on ? "held" : "plain", prompt[q], times_in(out, own[q]), times_in(out, own[1 - q]));
            if (h.said_class == NONE) printf("None");
            else printf("%zu", h.said_class);
            printf(" said='%.200s'\n", out);
        }
        holarchy_free(&h);
    }
    free(text);
}

/* A lap of the school heard at one place with the registers a knower and without: the edges kept, and what she says after giving
 * lines asked with a line end first, one of them with names she never heard. */
static void run_bound(void) {
    const char *names[] = {"Emma", "Liam", "Olivia", "Hugo", "Noah", "Zoe", "Grace", "Victor", "Ella", "Oscar", "Ivy", "Felix", "Ruby",
                           "Leo", "Nora", "Max", "Lucy", "Sam", "Rosa", "Ben", "Iris", "Jack", "Mia", "Paul"};
    const char *beasts[] = {"dog", "fox", "hen", "owl", "bee", "rat", "bat", "cow", "pig", "ant", "elk", "yak", "goat", "lamb", "crow",
                            "wolf", "bear", "frog", "duck", "mole", "seal", "swan", "moth", "crab"};
    const char *verbs[] = {"gave", "lent", "sent", "showed"}, *things[] = {"book", "key", "map", "pen"};
    char text[65536], prompts[2][128];
    size_t len = 0;
    for (size_t k = 0; k < 800; k++) { /* a school of two shapes: a giving among 24 names, a chase among 24 beasts */
        size_t m = k / 2, i = m * 7 % 24, j = (i + 1 + m * 5 % 23) % 24;
        if (k % 2 == 0)
            len += (size_t)snprintf(text + len, sizeof text - len, "%s %s the %s to %s. %s thanked %s.\n", names[i], verbs[m % 4], things[m / 4 % 4],
                                    names[j], names[j], names[i]);
        else len += (size_t)snprintf(text + len, sizeof text - len, "The %s chased the %s. The %s ran from the %s.\n", beasts[i], beasts[j], beasts[j], beasts[i]);
    }
    snprintf(prompts[0], sizeof prompts[0], "%s gave the book to %s. %s thanked ", names[0], names[1], names[1]);
    snprintf(prompts[1], sizeof prompts[1], "Alice gave the book to Bob. Bob thanked ");
    for (size_t on = 0; on < 2; on++) {
        Holarchy h;
        Registers reg;
        holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card), holarchy_registers_init(&reg, &h), reg.rests = line_end, reg.kinds = 256;
        if (on) holarchy_know(&h, holarchy_registers(&reg));
        for (size_t i = 0; i < len; i++) holarchy_hear(&h, (unsigned char)text[i]);
        holarchy_ask(&h, true);
        char said[2][16];
        for (size_t q = 0; q < 2; q++) {
            holarchy_reset(&h);
            for (const char *c = prompts[q]; *c; c++) holarchy_hear(&h, (unsigned char)*c);
            size_t w = 0;
            for (size_t i = 0; i < 12; i++) {
                size_t y = holarchy_say(&h);
                if (y != NONE) said[q][w++] = y == '\n' ? '/' : (char)y;
            }
            said[q][w] = 0;
        }
        char seps[257], rests[257];
        size_t ns = 0, nr = 0, hits, tries, edges = holarchy_registers_edges(&reg, &hits, &tries);
        for (size_t b = 0; on && b < 256; b++) {
            if (reg.sep[b]) seps[ns++] = b == '\n' ? '/' : (char)b;
            if (reg.rest[b]) rests[nr++] = b == '\n' ? '/' : (char)b;
        }
        seps[ns] = rests[nr] = 0;
        printf("bound %s heard=%zu separators='%s' rests='%s' units=%zu edges=%zu hits=%zu tries=%zu said='%s|%s'\n", on ? "binder" : "plain", len, seps, rests,
               on ? holarchy_registers_units(&reg) : 0, edges, hits, tries, said[0], said[1]);
        holarchy_registers_free(&reg), holarchy_free(&h);
    }
}

int main(int argc, char **argv) {
    size_t cores = 0;
    for (int i = 1; i < argc; i++)
        if (!strncmp(argv[i], "cores=", 6)) cores = strtoull(argv[i] + 6, NULL, 10);
        else if (!strcmp(argv[i], "eligible")) eligible = true;
        else if (!strcmp(argv[i], "unpaired")) unpaired = true;
        else if (!strcmp(argv[i], "compare")) compare = true;
        else if (!strcmp(argv[i], "compare=local")) compare = true, vote_rule = VOTE_LOCAL;
        else if (!strcmp(argv[i], "compare=reserve")) compare = true, vote_rule = VOTE_RESERVE;
        else if (!strcmp(argv[i], "compare=frontier")) compare = true, vote_rule = VOTE_FRONTIER;
        else if (!strcmp(argv[i], "compare=both")) compare = true, vote_rule = VOTE_BOTH;
        else if (!strcmp(argv[i], "compare=strict")) compare = true, vote_rule = VOTE_STRICT;
        else if (!strcmp(argv[i], "compare=force")) compare = true, vote_rule = VOTE_FORCE;
        else if (!strcmp(argv[i], "compare=flat")) compare = true, vote_rule = VOTE_POOL;
        else if (!strcmp(argv[i], "compare=shadow")) compare = true, vote_rule = VOTE_SHADOW;
        else if (!strcmp(argv[i], "compare=host")) compare = host_compare = true;
        else if (!strcmp(argv[i], "meter=cycle")) cycle = meter = timed = relative = true;
        else if (!strcmp(argv[i], "meter")) meter = timed = relative = true;
        else if (!strcmp(argv[i], "relative")) timed = relative = true;
        else if (!strcmp(argv[i], "unitage=paired")) unitage = exact_age = paired_age = true;
        else if (!strcmp(argv[i], "unitage=ratio")) unitage = exact_age = true;
        else if (!strcmp(argv[i], "timed")) timed = true;
        else if (!strcmp(argv[i], "links") || !strcmp(argv[i], "links=share")) {
            earned = boundary = continue_path = anchor = immediate = review = paths = nobindsec = true;
            grouped = !strcmp(argv[i],"links=share");
        }
        else if (!strcmp(argv[i],"anchor=reciprocal") || !strcmp(argv[i],"anchor=shared-time") ||
                 !strcmp(argv[i],"anchor=directed") || !strcmp(argv[i],"anchor=pooled")) {
            earned = boundary = continue_path = anchor = immediate = review = true;
            exchange_rule = !strcmp(argv[i],"anchor=directed") ? EXCHANGE_DIRECTED :
                !strcmp(argv[i],"anchor=shared-time") ? EXCHANGE_SHARED_TIME :
                !strcmp(argv[i],"anchor=pooled") ? EXCHANGE_POOLED : EXCHANGE_EARNED;
        }
        else if (!strcmp(argv[i], "anchor=review")) earned = boundary = continue_path = anchor = immediate = review = true;
        else if (!strcmp(argv[i], "anchor=contact")) earned = boundary = continue_path = anchor = immediate = true;
        else if (!strcmp(argv[i], "anchor")) earned = boundary = continue_path = anchor = true;
        else if (!strcmp(argv[i], "boundary")) earned = boundary = true;
        else if (!strcmp(argv[i], "path")) earned = boundary = continue_path = true;
        else if (!strcmp(argv[i], "priced")) priced = earned = true;
        else if (!strcmp(argv[i], "extend-cut")) extend_cut = true;
        else if (!strcmp(argv[i], "remember=addresses")) remember = true;
        else if (!strcmp(argv[i], "remember=counts")) retain_counts = true;
        else if (!strcmp(argv[i], "remember")) remember = roles = true;
        else if (!strcmp(argv[i], "interval")) interval = DISTANCE;
        else if (!strcmp(argv[i], "interval=left")) interval = LEFT_FIRST;
        else if (!strcmp(argv[i], "interval=right")) interval = RIGHT_FIRST;
        else if (!strcmp(argv[i], "nearest")) nearest = true;
        else if (!strcmp(argv[i], "prior") || !strncmp(argv[i], "prior=", 6)) {
            conditioned = true, mute_prior = !strcmp(argv[i],"prior=shadow");
            if (!strcmp(argv[i], "prior=single")) prior_kind = PRIOR_SINGLE;
            else if (!strcmp(argv[i], "prior=continuous")) prior_kind = PRIOR_CONTINUOUS;
            else if (!strcmp(argv[i], "prior=field")) prior_kind = PRIOR_FIELD;
            else if (!strcmp(argv[i], "prior=events")) prior_kind = PRIOR_EVENTS;
            else if (!strcmp(argv[i], "prior=actions")) prior_kind = PRIOR_ACTIONS;
            else if (mute_prior || !strcmp(argv[i],"prior")) prior_kind = PRIOR_PAIRS;
            else refuse("unknown prerequisite rule");
        }
        else if (!strcmp(argv[i], "earned=coupled")) coupled = portable = earned = conditional = true;
        else if (!strcmp(argv[i], "earned=portable")) portable = earned = conditional = true;
        else if (!strcmp(argv[i], "earned=surplus")) surplus = earned = conditional = true;
        else if (!strcmp(argv[i], "earned=field")) earned = conditional = true;
        else if (!strcmp(argv[i], "earned")) earned = true;
        else if (!strcmp(argv[i], "unitage")) unitage = true;
        else if (!strcmp(argv[i], "unitage=last")) unitage = age_last = true;
        else if (!strcmp(argv[i], "notaught")) notaught = true;
        else if (!strcmp(argv[i], "nobindsec")) nobindsec = true;
        else if (!strcmp(argv[i], "mute-returns")) mute_returns = true;
        else if (!strncmp(argv[i], "forks=", 6)) forks = strtoull(argv[i] + 6, NULL, 10);
        else if (!strncmp(argv[i], "places=", 7)) places = strtoull(argv[i] + 7, NULL, 10);
        else if (!strcmp(argv[i], "bare")) bare = true;
        else if (!strcmp(argv[i], "units")) units_known = true;
        else if (!strcmp(argv[i], "classes")) classes_known = true;
        else if (!strcmp(argv[i], "letters")) classes_letters = true;
        else if (!strcmp(argv[i], "bindclasses")) classes_known = classes_bind = true;
        else if (!strcmp(argv[i], "masked")) masked = true;
        else if (!strcmp(argv[i], "unmasked")) masked = false;
        else if (!strncmp(argv[i], "gauge=", 6)) gauged = argv[i] + 6;
        else if (!strcmp(argv[i], "prices")) prices = true;
        else if (!strcmp(argv[i], "plain")) plain = true;
        else if (!strcmp(argv[i], "lines")) lines = true;
        else if (!strcmp(argv[i], "fine")) fine_figures = true;
        else if (!strcmp(argv[i], "coarse")) fine_figures = false;
        else if (!strcmp(argv[i], "kinded")) kinded_on = true;
        else if (!strcmp(argv[i], "carry")) carry = true;
        else if (!strcmp(argv[i], "walls")) walls = true;
        else if (!strcmp(argv[i], "dissect")) dissecting = true;
        else if (!strcmp(argv[i], "lexicon")) classes_known = classes_letters = classes_alike = true;
        else if (!strcmp(argv[i], "spelled")) units_lent = true;
        else if (!strncmp(argv[i], "save=", 5)) save_to = argv[i] + 5;
        else if (!strncmp(argv[i], "save_at=", 8)) save_at = strtoull(argv[i] + 8, NULL, 10);
        else if (!strncmp(argv[i], "load=", 5)) load_from = argv[i] + 5;
        else if (!strncmp(argv[i], "budget=", 7)) budget = strtoull(argv[i] + 7, NULL, 10);
        else if (!strncmp(argv[i], "tail=", 5)) tail = strtoull(argv[i] + 5, NULL, 10);
        else if (!strncmp(argv[i], "trace=", 6)) traced = argv[i] + 6;
        else if (!strcmp(argv[i], "hers")) hers = true;
        else if (!strcmp(argv[i], "voiced")) voiced = true;
        else if (!strcmp(argv[i], "bound")) bound = true;
        else if (!strncmp(argv[i], "after=", 6)) after = argv[i] + 6;
        else if (!strcmp(argv[i], "sight")) sight = true;
        else if (!strncmp(argv[i], "kinds=", 6)) pixel_kinds = strtoull(argv[i] + 6, NULL, 10);
        else if (!strncmp(argv[i], "first=", 6)) pixel_first = strtoull(argv[i] + 6, NULL, 10);
        else if (!strncmp(argv[i], "asks=", 5)) asks = strtoull(argv[i] + 5, NULL, 10);
        else if (!strncmp(argv[i], "asked=", 6)) asked_out = argv[i] + 6;
        else if (!strncmp(argv[i], "judge=", 6)) judge_path = argv[i] + 6;
        else if (!strncmp(argv[i], "shown=", 6) && strrchr(argv[i], ':') && shown_path)
            shown_path2 = argv[i] + 6, shown_n2 = strtoull(strrchr(argv[i], ':') + 1, NULL, 10), *strrchr(argv[i], ':') = 0;
        else if (!strncmp(argv[i], "shown=", 6) && strrchr(argv[i], ':')) shown_path = argv[i] + 6, shown_n = strtoull(strrchr(argv[i], ':') + 1, NULL, 10), *strrchr(argv[i], ':') = 0;
        else if (!strcmp(argv[i], "card=here")) card = card_here();
        else if (!strcmp(argv[i], "card")) {
            const char *why = "";
            if (!(card = card_open(&why))) fprintf(stderr, "holarchy: no card: %s\n", why), exit(1);
        }
    if ((conditioned || interval != CONTACTS || remember) && (!bound || exchange_rule == NO_EXCHANGE))
        refuse("prior, interval and remember need bound and a paired anchor");
    if (cores != 1) crew = crew_open(cores);
    if (argc >= 6 && !strcmp(argv[1], "dissect")) dissecting = true; /* `holarchy dissect`: the panel, dissected */
    if (argc >= 6 && (!strcmp(argv[1], "panel") || !strcmp(argv[1], "dissect"))) {
        run_panel(argv[2], strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10), argv[5]);
        crew_close(crew), card_close(card);
        return 0;
    }
    if (argc >= 6 && !strcmp(argv[1], "free")) {
        run_free(argv[2], strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10), strtoull(argv[5], NULL, 10),
                 argc < 7 || !strstr(argv[6], "nohold"), argc >= 7 && strstr(argv[6], "learn"),
                 argc < 7 || !strstr(argv[6], "noletters"), argc >= 7 && strstr(argv[6], "say"));
        crew_close(crew), card_close(card);
        return 0;
    }
    run_world();
    run_voices();
    run_places();
    run_voiced();
    run_bound();
    crew_close(crew), card_close(card);
    return 0;
}
