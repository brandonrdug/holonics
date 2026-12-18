/* holarchy.c: the holarchy's lines (reference/HOLARCHY.txt, derived by reference/holarchy.py), `holarchy panel` (a panel's prompts
 * answered, run_panel) and `holarchy free` (a long write for the reads, run_free). */
#include "panel.h"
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

static size_t tail;       /* `tail=N`: of a world heard as many places, the last N octets (from a line's start) are heard at one
                           * place after the rest, the knowers telling: there their junctions learn their trust */
static const char *save_to = NULL, *load_from = NULL; /* `save=FILE save_at=T`: the holarchy saved after moment T, and the run
                                                         * ends; `load=FILE`: it is read back and the world heard on from there */
static size_t save_at = 0;
static size_t budget = 0; /* `budget=V`: the bottom level's medium kept within V vertices, three quarters of it kept as it passes */
static size_t deep = 0;   /* `deep=D`: no context deeper than D made active at any level (athena_bound) */
static bool shares;       /* `shares`: each place's share of the world begun after a line's end (Athena's line) */
static size_t places = 1; /* `places=P`: the world heard as P places at once, each its own stretch of it, the bottom level on the
                           * card when there is one */
static const char *traced; /* `trace=again,bind`: the panel's rows so labelled are traced (trace_row) */
static size_t forks;       /* `forks=K`: the questions after the hearing asked over K processes at once (nought: every core's) */
static const char *gauged = "prose,world"; /* `gauge=prose,world`: the kinds of row whose writes are heard back for the gauge */
static bool prices; /* retain paired per-symbol flows of the reference in the gauge log */
static bool walls;           /* `walls`: the counters' open mark's closer a wall, floating: the unit before it drawn by its flow met
                              * by the wall's flow back as near as the wall is, by the mean as far */
static bool bare;          /* `bare`: no steps and no counters: the medium, its levels and the hold alone, as the bounded medium's
                            * gate streams them */
static bool bound;         /* `bound`: the registers a knower of her letters (holarchy_registers), at her place */
static bool compare;
static enum VoteRule vote_rule;
static bool meter, anchor, immediate, review, boundary, continue_path, conditional, earned, timed, relative;
static bool notaught;      /* skip the second, unlabelled adaptation pass over the shown turns */
static bool remember, roles, retain_counts;
static enum Interval interval;
static bool conditioned, mute_prior, nearest;
static enum Prior prior_kind;
static enum ExchangeRule exchange_rule;
static const char *after;  /* `after=S`: heard at one place, how often she missed the letter after each S in the world */
static const char **knower_name; /* the knowers' names, in the order known (hers, athena.h) */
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
typedef struct { Holarchy *h; const char *want; size_t at, cuts; const size_t *want_sym; size_t n_want; Look *look; size_t n_look, look_cap; } Trace;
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

/* What a Steps over level 1's units foretells, told to her letters: at a place whose run has spelled a part of the unit foretold
 * (none: where a separator came last), its next letter, as the steps say a kind. Each place's last letter is kept as it hears. */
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

static bool line_end(const void *of, size_t sym) { return (void)of, sym == '\n'; } /* the binding test's rest */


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
/* The laboratory's knowers, given at the places her order leaves for them (athena_know): for one plan each. */
typedef struct { size_t levels; Walls *wl; } Lab;

static void lab_know(Athena *a, const char *name, Knower k) { athena_know_one(a, name, k); }

static void lab_slot(void *ctx, Athena *a, size_t slot) {
    const Lab *l = ctx;
    Holarchy *h = &a->h;
    if (slot == SLOT_FIRST) {
        if (voiced) h->voiced = true, lab_know(a, "voice", holarchy_voice(h)); /* told first, so met last: what forbids is met before it */
    } else if (slot == SLOT_STEPS) {
        if (walls && !bare) lab_know(a, "walls", walls_knower(l->wl));
    }
}

static Trace tracing; /* the row being traced (trace=) */

static bool trace_begin(void *ctx, Holarchy *h, const char *line, const char *prompt, const char *want, const size_t *want_sym, size_t n_want) {
    (void)ctx;
    bool trace = false;
    for (const char *t = traced; t && *t && !trace; t = strchr(t, ',') ? strchr(t, ',') + 1 : "")
        trace = !strncmp(line, t, strcspn(t, ",")) && !line[strcspn(t, ",")]; /* the label whole (cut at its tab) */
    if (!trace) return false;
    tracing = (Trace){h, want, 0, NONE, want_sym, n_want, NULL, 0, 0};
    trace_heard(h, line, prompt), h->lv[0].m.traced = traced_flow, h->lv[0].m.trace_self = &tracing;
    if (h->binder) h->binder->traced = line;
    return true;
}

static void trace_end(void *ctx, Holarchy *h, const char *line, const size_t *said, size_t n) {
    (void)ctx;
    if (dissecting) {
        char label[256];
        snprintf(label, sizeof label, "%.*s", (int)strcspn(line, "\t"), line);
        dissect_row(&tracing, label, said, n);
        for (size_t i = 0; i < tracing.n_look; i++) free(tracing.look[i].sym), free(tracing.look[i].org);
        free(tracing.look);
    }
    h->lv[0].m.traced = NULL, h->lv[0].m.trace_self = NULL;
    if (h->binder) h->binder->traced = NULL;
}

/* A panel: she is made (src/athena) and hears the world, the laboratory's options with her, then the panel's questions are asked
 * of her (athena_ask). With `sight bound` and no other option she is as the instance makes her. */
static void run_panel(const char *path, size_t n, size_t levels, const char *panel) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    fseek(f, 0, SEEK_END);
    size_t got = (size_t)ftell(f) < n ? (size_t)ftell(f) : n; /* the world mapped, not copied: its pages the file's, let go as
                                                                * memory is wanted (a gigabyte held whole was a gigabyte gone) */
    unsigned char *buf = got ? mmap(NULL, got, PROT_READ, MAP_PRIVATE, fileno(f), 0) : NULL;
    if (buf == MAP_FAILED) fprintf(stderr, "holarchy: cannot map %s\n", path), exit(1);
    fclose(f);
    part[P_START] = now_ms();
    static Athena a; /* hers, and the questions' processes' */
    athena_init(&a, crew, card, (Made){levels, places, pixel_kinds, pixel_first, sight, bound, bare});
    Holarchy *h = &a.h;
    Rings *rings = &a.rings;
    Registers *reg = &a.reg;
    a.hers = hers, a.clock = now_ms, a.log = stderr, a.save_to = save_to, a.save_at = save_at, a.load_from = load_from;
    athena_bound(&a, budget, deep), a.line = shares ? '\n' : 0;
    Cadence entry = {0};
    if (meter) rings->entry = &entry, rings->boundary = &h->lv[0].m;
    rings->timed = timed, rings->relative = relative, rings->fine = true, h->masked = true; /* her ways: the figures hold the band below the
                                                                                          * coarse one too, a run ends where the certainty halved a
                                                                                          * symbol before */
    Walls wl = {h, &a.cs, NULL, 0, 0};
    reg->tell_cuts = dissecting;
    reg->earned = earned, reg->conditional = conditional;
    reg->exchange_rule = exchange_rule;
    reg->conditioned = conditioned, reg->prior.kind = prior_kind;
    reg->mute_prior = mute_prior, reg->nearest = nearest;
    reg->remember = remember, reg->roles = roles, reg->retain_counts = retain_counts, reg->interval = interval;
    reg->review = review, reg->immediate = immediate;
    reg->anchor = anchor, reg->boundary = boundary, reg->continue_path = continue_path;
    Hearing hearing = {0};
    if (sight && compare) {
        rings->peer = hearing_init(&hearing, rings->kinds, a.eye ? a.eye : card);
        hearing.rule = vote_rule, a.hearing = &hearing;
    }
    Lab lab = {levels, &wl};
    athena_know(&a, lab_slot, &lab);
    knower_name = a.knower_name;
    size_t W = hold_lg((size_t)1 << (SPAN_PLACES >> 1)); /* the bits a letter */
    if (places > 1) {
        size_t bulk = tail && tail < got ? got - tail : got; /* the octets heard as many places */
        while (bulk < got && bulk && buf[bulk - 1] != '\n') bulk++;
        size_t began = now_ms();
        athena_hear_places(&a, buf, bulk);
        if (bare && budget) { /* the bounded medium's gate: the stream heard, and nothing written (the medium is not brought back) */
            fprintf(stderr, "heard bounded: %zu places in %zu ms, second half millibits a letter=%zu, vertices %zu and %zu\n", places, a.places_ms,
                    a.counted ? (a.spent / a.counted * 1000) >> HOLD_FRACTION : 0, h->lv[0].m.n_v, h->n > 1 ? h->lv[1].m.n_v : 0);
            exit(0);
        }
        if (sight) {
            fprintf(stderr, "rings: %zu figures, %zu rings and %zu above, the turn %zu places; periods", rings->n_figure, rings->n_ring, rings->n_above, rings_places(rings));
            for (size_t i = 0; i < rings->n_ring; i++) fprintf(stderr, " %zu", rings->ring[i].period);
            fprintf(stderr, ", above");
            for (size_t i = 0; i < rings->n_above; i++) fprintf(stderr, " %zu", rings->above[i].period);
            fputc('\n', stderr);
        }
        fprintf(stderr, "heard: the rings in order in %zu ms%s, %zu places in %zu ms, second half millibits a letter=%zu\n", a.rings_ms,
                a.eye ? " beside the places" : "", places, a.places_ms, a.counted ? (a.spent / a.counted * 1000) >> HOLD_FRACTION : 0);
        part[P_RINGS] = a.order_ms, part[P_COUNTERS] = a.counters_ms, part[P_PLACES] = now_ms() - began - a.order_ms - a.counters_ms;
        part[P_TAIL] = now_ms();
        if (bulk < got) holarchy_reset(h); /* the last stretch at one place: the knowers hear it there and are told */
        size_t tail_spent = 0, tail_n = 0, cuts = h->lv[0].cuts, prev = NONE, unit_b = 0, n_fol = 0, *fol = NULL, fol_cap = 0;
        size_t pair_b[2] = {0, 0}, pair_n[2] = {0, 0}, pair_u[2] = {0, 0}; /* the units whose pair level 1 had not heard and had:
                                                                            * their letters' bits, and level 1's bits for each */
        for (size_t i = bulk; i < got; i++, tail_n++) {
            holarchy_hear(h, buf[i]);
            size_t b = h->lv[0].m.heard_flow ? W - hold_lg(h->lv[0].m.heard_flow) : W + ((size_t)1 << HOLD_FRACTION);
            tail_spent += b, unit_b += b;
            if (h->n < 1 + 1 || h->lv[0].cuts == cuts) continue;
            cuts = h->lv[0].cuts; /* a unit closed before this letter: its letters' bits, by whether level 1 had heard its pair */
            size_t u = h->lv[0].cut[1], p = u < h->lv[1].m.port_of_len ? h->lv[1].m.port_of[u] : NONE;
            bool met = false;
            for (size_t k = 0; k < n_fol && !met && p != NONE; k++) met = fol[k] == p;
            size_t ub = h->lv[1].m.heard_flow ? W - hold_lg(h->lv[1].m.heard_flow) : W + ((size_t)1 << HOLD_FRACTION);
            if (prev != NONE) pair_b[met] += unit_b - b, pair_u[met] += ub, pair_n[met]++;
            unit_b = b, prev = u;
            fol = room_for(fol, &fol_cap, h->lv[1].m.n_ports + 1, sizeof *fol), n_fol = simplex_followers(&h->lv[1].m, u, fol);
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
            size_t steps1 = h->n > 1 ? h->lv[1].m.steps : 0;
            athena_hear(&a, buf[i]);
            if (i >= got / 2 && steps1 && h->lv[1].m.steps > steps1 && h->lv[1].m.heard_flow)
                unit_spent += W - hold_lg(h->lv[1].m.heard_flow), units++;
            size_t flow = h->lv[0].m.heard_flow, k = buf[i] >= 2, is = flow >= h->lv[0].m.most_flow; /* told whole, the contexts give her best nothing */
            size_t cost = flow ? W - hold_lg(flow) : (size_t)((SPAN_PLACES >> 1) + 1) << HOLD_FRACTION;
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
    steps_kept(&a.st, " after the hearing");
    if (dissecting) dissect_fold(h), dissect_margins(h, bound ? reg : NULL, sight ? rings : NULL);
    if (bound) { /* the binder's cut and edges */
        size_t hits, tries, edges = holarchy_registers_edges(reg, &hits, &tries);
        fprintf(stderr, "binder heard=%zu settled=%d separators=", reg->heard, reg->settled);
        for (size_t b = 0; b < reg->kinds && reg->sep; b++)
            if (reg->sep[b]) fprintf(stderr, "\\%zu", b);
        if (reg->adjacent) {
            fprintf(stderr," initial=");
            for (size_t b = 0; b < reg->kinds; b++) if (reg->adjacent[b]) fprintf(stderr," \\%zu",b);
        }
        fprintf(stderr, " rests=");
        for (size_t b = 0; b < reg->kinds && reg->rest; b++)
            if (reg->rest[b]) fprintf(stderr, "\\%zu", b);
        fprintf(stderr, " units=%zu edges=%zu hits=%zu tries=%zu\n", holarchy_registers_units(reg), edges, hits, tries);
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
        for (size_t i = 0; i < reg->n_exchange; i++) {
            const Exchange *e = reg->exchange+i;
            both += e->test[0].clock.tick && e->test[1].clock.tick;
            separate += (size_t)e->test[0].revise+(size_t)e->test[1].revise;
            refined += e->refine.revise;
        }
        fprintf(stderr,"exchanges: nodes=%zu active=%zu both=%zu separate-sides=%zu refined=%zu\n",
                reg->encounters.n_nodes,reg->n_exchange,both,separate,refined);
    }
    if (conditioned) fprintf(stderr,"prerequisites: tables=%zu proposed=%zu joint=%zu\n",
                            reg->prior.n,reg->proposed,reg->jointly);
    if (anchor) fprintf(stderr, "anchors: contacts=%zu addresses=%zu opened=%zu closed=%zu renewed=%zu\n", reg->cross.n_nodes,
                        reg->role.address.n_nodes,reg->role.opened,reg->role.closed,reg->role.renewed);
    if (conditional) fprintf(stderr, "conditions: nodes=%zu opened=%zu closed=%zu renewed=%zu\n", reg->condition.address.n_nodes,
                             reg->condition.opened,reg->condition.closed,reg->condition.renewed);
    if (earned) fprintf(stderr, "returns: trials=%zu hits=%zu\n", reg->offered, reg->arrived);
    part[P_TAIL] = part[P_TAIL] ? now_ms() - part[P_TAIL] : 0;
    size_t times[2] = {0, 0};
    Panel questions = {.rows = panel, .gauged = gauged, .prices = prices, .asks = asks, .shown = {shown_path, shown_path2},
                       .shown_n = {shown_n, shown_n2}, .judge = judge_path, .drawn = asked_out, .taught = !notaught, .forks = forks,
                       .trace_begin = trace_begin, .trace_end = trace_end, .times = times};
    panel_ask(&a, &questions, stdout, stderr);
    part[P_PANEL] = times[0], part[P_SIGHT] = times[1];
    { /* the pairs the counters keep in their word; the tries the steps keep and what each foretold; where the seconds went */
        size_t launches = 0, ns = 0, waited = card ? (card_waited(card, &launches, &ns) * 1000000000u + ns) / 1000000u : 0, wall = now_ms() - part[0];
        fprintf(stderr, "seconds: wall=%zu ms, the cores waiting on the card %zu ms (%zu launches), the cores alone %zu ms; largest:", wall, waited, launches, wall - waited);
        for (size_t k = 0; k < 3; k++) { /* the three largest parts */
            size_t b = 1;
            for (size_t q = 1; q < PARTS; q++) b = part[q] > part[b] ? q : b;
            fprintf(stderr, " %s=%zu ms", parts_named[b], part[b]), part[b] = 0;
        }
        fprintf(stderr, "\ncounters letters=%zu\n", a.cs.n_letters), steps_kept(&a.st, "");
    }
    fprintf(stderr, "moments of many places begun on the card while the cores went on: %zu of %zu\n", h->moments_apart, h->moments_many);
    fprintf(stderr, "hold: %zu classes over stretches of %zu units, the line's end %s (%zu units)\n", h->hold.n_cls, h->hold.span, h->hold.ends ? "given" : "none", h->ends_cap);
    cadence_free(&entry), hearing_free(&hearing);
    free(wl.spell), athena_free(&a);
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
        else if (!strcmp(argv[i], "compare")) compare = true;
        else if (!strcmp(argv[i], "compare=local")) compare = true, vote_rule = VOTE_LOCAL;
        else if (!strcmp(argv[i], "compare=reserve")) compare = true, vote_rule = VOTE_RESERVE;
        else if (!strcmp(argv[i], "compare=frontier")) compare = true, vote_rule = VOTE_FRONTIER;
        else if (!strcmp(argv[i], "meter")) meter = timed = relative = true;
        else if (!strcmp(argv[i],"anchor=reciprocal") || !strcmp(argv[i],"anchor=shared-time") ||
                 !strcmp(argv[i],"anchor=directed") || !strcmp(argv[i],"anchor=pooled")) {
            earned = boundary = continue_path = anchor = immediate = review = true;
            exchange_rule = !strcmp(argv[i],"anchor=directed") ? EXCHANGE_DIRECTED :
                !strcmp(argv[i],"anchor=shared-time") ? EXCHANGE_SHARED_TIME :
                !strcmp(argv[i],"anchor=pooled") ? EXCHANGE_POOLED : EXCHANGE_EARNED;
        }
        else if (!strcmp(argv[i], "anchor=review")) earned = boundary = continue_path = anchor = immediate = review = true;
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
        else if (!strcmp(argv[i], "earned=field")) earned = conditional = true;
        else if (!strcmp(argv[i], "notaught")) notaught = true;
        else if (!strncmp(argv[i], "forks=", 6)) forks = strtoull(argv[i] + 6, NULL, 10);
        else if (!strncmp(argv[i], "places=", 7)) places = strtoull(argv[i] + 7, NULL, 10);
        else if (!strcmp(argv[i], "bare")) bare = true;
        else if (!strncmp(argv[i], "gauge=", 6)) gauged = argv[i] + 6;
        else if (!strcmp(argv[i], "prices")) prices = true;
        else if (!strcmp(argv[i], "walls")) walls = true;
        else if (!strcmp(argv[i], "dissect")) dissecting = true;
        else if (!strncmp(argv[i], "save=", 5)) save_to = argv[i] + 5;
        else if (!strncmp(argv[i], "save_at=", 8)) save_at = strtoull(argv[i] + 8, NULL, 10);
        else if (!strncmp(argv[i], "load=", 5)) load_from = argv[i] + 5;
        else if (!strncmp(argv[i], "budget=", 7)) budget = strtoull(argv[i] + 7, NULL, 10);
        else if (!strncmp(argv[i], "deep=", 5)) deep = strtoull(argv[i] + 5, NULL, 10);
        else if (!strcmp(argv[i], "shares")) shares = true;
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
