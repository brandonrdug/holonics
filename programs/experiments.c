/* experiments.c: the experiments of docs/THE_LAW.md, set up as reference/derive.py sets them up, run by the step in
 * src/step.
 *
 *   experiments            prints the lines of reference/OUTCOMES.txt
 *   experiments carriers   what a word would drop or have to hold: the lines of reference/CARRIERS.txt
 *   experiments time       experiment 3 measured: the time for a step with a thousand to a million contacts
 *   experiments wide       experiment 10, proposed: a wide boundary, the lines of reference/WIDE.txt
 *   experiments widths     the segments each experiment's piles make under the regions schedule: reference/WIDTH.txt
 *   experiments scale      how wide those segments get as a wide boundary widens: reference/SCALE.txt
 *   experiments scale S [DIR]  the same world widened until its hearing has taken S seconds, each width's time and peak memory and
 *                          the writing's phases, which no file holds; with DIR, the bar's network to a store there and back
 *   experiments books PATH N DIR  she hears the first N symbols of the text at PATH (its whitespace taken as one space), then
 *                          writes from five fixed prompts, each from the same state (the network to a store in DIR and back): her
 *                          share on the next symbol a tenth of the hearing at a time, each write read whole, and how much of it
 *                          lies in pieces of 20 or more symbols that stand in what she heard; the text she did not hear, cut the
 *                          same way, beside it. No file holds these lines.
 *   experiments regions .. any of these with every network on the regions schedule
 *   experiments cores ..   the same, its phases split over a thread on each physical core (cores=N: at most N)
 *   experiments card ..    the same, every contact's wiring (lines 1, 5 and 6) on the card; card=here: the processor stands in
 *   experiments trip=DIR ..  the same, every network gone to a store in DIR and back after each pile sent, symbol and frame
 *
 * Everything here is the experimenter's: the rings and contacts each experiment builds, the tick that stands for a steady stream
 * of arrivals from elsewhere (experiments 1 and 5), and in experiment 4 the clock set back, the boundary's guesses cleared and
 * the clock ticked. None of it is a line of the law.
 */
#define _POSIX_C_SOURCE 200809L
#include "step/step.h"
#include "store/store.h"

#include <limits.h>
#include <stdarg.h>
#include <stdbit.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

static void tick(Net *n, size_t r) { net_meet(n, r, net_come(n, r)); net_run(n); }

/* The world's side of a boundary ring: the symbol each of its places was born for, in order. Which symbol a place stands for is the
 * world's, not hers; a ring starts with no place, and one is born the first time the world sets its brush on a symbol. */
typedef struct { size_t ring; char *of; size_t n, cap; } World;

static World world(Net *n) { return (World){net_ring(n, 0, 0, 1), NULL, 0, 0}; }

static size_t place(Net *n, World *w, char ch) {  /* the place the world sets for ch, born at the ring's end the first time */
    for (size_t j = 0; j < w->n; j++)
        if (w->of[j] == ch) return j;
    w->of = room_for(w->of, &w->cap, w->n + 1, sizeof *w->of);
    w->of[w->n++] = ch;
    return net_born(n, w->ring);
}

/* Where the lines go, and under `widths` the segments of the networks an experiment ran (reference/derive.py width). */
static FILE *out;
static int widths;
static size_t piles, segments, widest, rings;
static char *text_of;
static size_t text_size;

static void gone(Net *n) {
    piles += n->piles, segments += n->segments, rings += n->rings, widest = n->widest > widest ? n->widest : widest;
    net_free(n);
}

static void begin(void) {
    piles = segments = widest = rings = 0;
    if (widths) out = open_memstream(&text_of, &text_size);
}

static void end(void) {                         /* the line's first three words, then how wide its segments were */
    if (!widths) return;
    fclose(out), out = stdout;
    size_t i = 0, spaces = 0;
    while (text_of[i] && text_of[i] != '\n' && !(text_of[i] == ' ' && ++spaces == 3)) i++;
    if (segments)
        printf("width %.*s piles=%llu segments=%llu widest=%llu rings=%llu\n", i < 48 ? (int)i : 48, text_of, (unsigned long long)piles,
               (unsigned long long)segments, (unsigned long long)widest, (unsigned long long)rings);
    free(text_of);
}
#define EACH(...) (begin(), (__VA_ARGS__), end())

/* The carriers of a network an experiment ran: each inner ring that has turned, by name, with its windings, and how many have not;
 * the binary width of the deepest depth, of the largest pile kept on a place, and of all the counts kept. */
static int carriers_only;
typedef struct { char *name; Count turns; } Wound;

static char *said(const char *form, ...) {      /* a line in as many octets as it takes */
    va_list a, b;
    va_start(a, form), va_copy(b, a);
    char *line = malloc((size_t)vsnprintf(NULL, 0, form, a) + 1);
    vsprintf(line, form, b), va_end(a), va_end(b);
    return line;
}

static char *decimal(const Count *x) {           /* x in decimal: no more digits than its binary places */
    char *d = malloc(count_width(x) + 2);
    count_decimal(d, count_width(x) + 2, x);
    return d;
}

static int by_name(const void *a, const void *b) { return strcmp(((const Wound *)a)->name, ((const Wound *)b)->name); }

static void report(Net *n, const char *names, const char *form, ...) {
    va_list a, b;
    va_start(a, form), va_copy(b, a);
    char *line = malloc((size_t)vsnprintf(NULL, 0, form, a) + 1);
    vsprintf(line, form, b), va_end(a), va_end(b);
    if (!carriers_only) { fprintf(out, "%s\n", line), free(line); return; }
    size_t spaces = 0, i = 0, nw = 0, still = 0, deepest = 0;
    size_t pile = 0;
    size_t kept = 0;
    fprintf(out, "carriers ");
    for (; line[i] && i < 48 && !(line[i] == ' ' && ++spaces == 3); i++) fputc(line[i], out);
    Wound *w = calloc(n->nrings + 1, sizeof *w);
    for (size_t r = 0; r < n->nrings; r++) {
        if (n->ring[r].world) continue;
        if (!n->ring[r].turns.n) { still++; continue; }
        w[nw].name = names[0] == '%' ? said(names + 1, r) : said("%c", names[r]);
        w[nw++].turns = n->ring[r].turns;
    }
    qsort(w, nw, sizeof *w, by_name);
    fprintf(out, " windings=");
    for (size_t j = 0; j < nw; j++) {
        char *digits = decimal(&w[j].turns);
        fprintf(out, "%s%s:%s", j ? "," : "", w[j].name, digits), free(digits), free(w[j].name);
    }
    if (still) fprintf(out, "%sstill:%zu", nw ? "," : "", still);
    if (!nw && !still) fprintf(out, "-");
    free(w);
    for (size_t c = 0; c < n->ncontacts; c++)
        for (size_t j = 0; j < net_wiring(n, c).n; j++) deepest = net_reached(n, c, j).depth > deepest ? net_reached(n, c, j).depth : deepest;
    for (size_t r = 0; r < n->nrings; r++)
        for (size_t x = 0; x < n->ring[r].len; x++) {
            net_settle(n, r, x);                 /* one wait a contact, so a pile is all one contact's counts */
            Place p = net_place(n, r, x);
            pile = p.lying > pile ? p.lying : pile, kept += p.lying;
            for (Wait v = {0, 0, p.wait}; v.next != NONE;) v = net_wait(n, r, v.next), pile = v.count > pile ? v.count : pile, kept += v.count;
        }
    fprintf(out, " deepest_width=%u pile_width=%u kept_width=%u\n", stdc_bit_width(deepest), stdc_bit_width(pile), stdc_bit_width(kept));
    free(line);
}

/* Experiment 1. Rings A and B are each moved one place a tick; each time A's brush comes to its place 0, one count leaves for B by
 * a contact that starts on B's place 0 at depth one. Only that contact lands on B, so what waits on B is its waiting. */
static void two_rings(size_t dA, size_t dB) {
    const size_t turns = 600;
    Net n;
    net_init(&n, 1);
    size_t B = net_ring(&n, dB, 0, 0), c = net_contact(&n, NONE, 0);
    net_reach(&n, c, B, 0, 1);
    for (size_t t = 0, a = 0; t < dA * turns; t++) {
        a = (a + 1) % dA;
        if (a == 0) net_send(&n, c, 1);
        tick(&n, B);
    }
    size_t deepest = 0;
    size_t waiting = 0;
    for (size_t j = 0; j < net_wiring(&n, c).n; j++)
        if (net_reached(&n, c, j).depth > deepest) deepest = net_reached(&n, c, j).depth;
    for (size_t j = 0; j < dB; j++) waiting += net_waiting(&n, B, j);
    report(&n, "B", "two_rings %zu %zu turns=%zu places=%zu deepest=%zu waiting=%zu", dA, dB, turns, net_wiring(&n, c).n, deepest, waiting);
    gone(&n);
}

/* Experiment 2. Three rings of ten, each with one way out (its place 0) and nine rests. A feeder reaches every place of the next
 * ring once, in the order the brush comes to them. Learning is off. */
static size_t held(const Net *n, size_t r) {
    size_t s = 0;
    for (size_t j = 0; j < n->ring[r].len; j++) s += net_place(n, r, j).lying;
    return s;
}

static void carry(size_t N) {
    const size_t d = 10;
    Net n;
    net_init(&n, 0);
    n.counting = 1;
    size_t R = net_ring(&n, d, 0, 0), S = net_ring(&n, d, 0, 0), T = net_ring(&n, d, 0, 0);
    size_t w = net_contact(&n, NONE, 0), r = net_contact(&n, R, 0), s = net_contact(&n, S, 0);
    for (size_t j = 0; j < d; j++) {
        net_reach(&n, w, R, (j + 1) % d, 1);
        net_reach(&n, r, S, (j + 1) % d, 1);
        net_reach(&n, s, T, (j + 1) % d, 1);
    }
    for (size_t k = 0; k < N; k++) net_send(&n, w, 1);
    size_t hR = held(&n, R), hS = held(&n, S), hT = held(&n, T), out = net_place(&n, T, 0).out;
    char *a[3];
    Count t = {0};
    for (size_t g = 0; g < 3; g++) net_arrivals(&t, &n, g), a[g] = decimal(&t);
    count_free(&t);
    report(&n, "RST", "carry N=%zu brushes=%zu,%zu,%zu arrivals=%s,%s,%s held=%zu,%zu,%zu total=%llu", N, n.ring[T].brush,
             n.ring[S].brush, n.ring[R].brush, a[R], a[S], a[T], hR, hS, hT,
             (unsigned long long)hR + hS + hT + (out == NONE ? 0 : n.passed[out]));
    free(a[0]), free(a[1]), free(a[2]);
    gone(&n);
}

/* Experiment 3. K rings of eight places, one contact a ring. Piles go through the first contact only (or, timed, through each in
 * turn). Reported: how many contacts had a depth changed, and how many depth changes there were. */
static void deposit_net(Net *n, size_t K) {
    net_init(n, 1);
    n->counting = 1;
    for (size_t i = 0; i < K; i++) net_reach(n, net_contact(n, NONE, 0), net_ring(n, 8, 0, 0), 0, 1);
}

static void deposit_counts(Net *n, size_t *changed, size_t *changes) {
    *changed = 0, *changes = 0;
    for (size_t c = 0; c < n->ncontacts; c++) *changed += net_wiring(n, c).changed > 0, *changes += net_wiring(n, c).changed;
}

static void deposit(size_t K) {
    const size_t steps = 1000;
    Net n;
    deposit_net(&n, K);
    for (size_t s = 0; s < steps; s++) net_send(&n, 0, 1);
    size_t changed;
    size_t changes;
    deposit_counts(&n, &changed, &changes);
    report(&n, "%b%zu", "deposit contacts=%zu steps=%zu contacts_changed=%zu depth_changes=%llu", K, steps, changed,
           (unsigned long long)changes);
    gone(&n);
}

static size_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (size_t)t.tv_sec * 1000000000u + (size_t)t.tv_nsec;
}

static bool before(struct timespec end) {       /* whether the clock has not yet come to `end` */
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec != end.tv_sec ? t.tv_sec < end.tv_sec : t.tv_nsec < end.tv_nsec;
}

/* Experiment 3 timed. `one`: every pile through the first contact, as derived. `each`: pile s through contact s mod K, so that a
 * step's place and contact are cold once the state outgrows the cache. Three holds of each; the counts are reported beside. */
static void deposit_time(void) {
    const size_t steps = 1000000;
    for (size_t K = 1000; K <= 1000000; K *= 10) {
        for (size_t each = 0; each < 2; each++) {
            size_t ns[3];
            size_t changed = 0;
            size_t changes = 0;
            for (size_t hold = 0; hold < 3; hold++) {
                Net n;
                deposit_net(&n, K);
                size_t t0 = now_ns();
                for (size_t s = 0; s < steps; s++) net_send(&n, each ? s % K : 0, 1);
                ns[hold] = now_ns() - t0;
                deposit_counts(&n, &changed, &changes);
                gone(&n);
            }
            fprintf(out, "deposit_time through=%s contacts=%zu steps=%zu ns=%llu,%llu,%llu ns_per_step=%llu,%llu,%llu contacts_changed=%zu "
                   "depth_changes=%llu\n", each ? "each" : "one", K, steps, (unsigned long long)ns[0], (unsigned long long)ns[1],
                   (unsigned long long)ns[2], (unsigned long long)(ns[0] / steps), (unsigned long long)(ns[1] / steps),
                   (unsigned long long)(ns[2] / steps), changed, (unsigned long long)changes);
        }
    }
}

/* Experiment 4. A clock ring of 35 rests and the boundary, a place for each symbol heard. Hearing: the world sets its brush on a symbol, which judges
 * the landings that waited for it; one count goes to the clock, lands where the clock's brush comes, and what lies there tries the
 * boundary by that place's contact (a rest takes one, which line 6 gives its first place). Then the experimenter sets the clock
 * back, lets the boundary's brush go and ticks the clock; what lands on the boundary is what she writes. */
typedef struct { Net n; World W; size_t C, drive; } Clock;

static void clear(Clock *k) {           /* the counts that guessed a symbol are cleared in this experiment; in the law they wait */
    for (size_t j = 0; j < k->n.ring[k->W.ring].len; j++) net_clear(&k->n, k->W.ring, j);
}

static void strike(Clock *k) {          /* one count to the clock; what lies where its brush comes tries the boundary */
    Net *n = &k->n;
    net_send(n, k->drive, 1);
    size_t p = n->ring[k->C].brush;
    size_t m = net_place(n, k->C, p).lying;
    net_lay(n, k->C, p, 0);
    if (net_place(n, k->C, p).out == NONE) net_contact(n, k->C, p);
    size_t c = (size_t)net_place(n, k->C, p).out;
    if (net_deal(n, c, (size_t)m) == 0) net_lay(n, k->C, p, m);
    net_pend(n, c);
}

static void hear(Clock *k, char ch) {
    net_world_sets(&k->n, k->W.ring, place(&k->n, &k->W, ch));
    clear(k);
    strike(k);
}

static void address(const char *name, const char *text, size_t back, size_t twice, const char *then) {
    const size_t d = 35;
    Clock k;
    net_init(&k.n, 1);
    k.C = net_ring(&k.n, d, 0, 0);
    k.W = world(&k.n);
    k.drive = net_contact(&k.n, NONE, 0);
    for (size_t j = 0; j < d; j++) net_reach(&k.n, k.drive, k.C, (j + 1) % d, 1);
    const char *parts[3] = {text, twice ? text : NULL, *then ? then : NULL};
    for (size_t i = 0; i < 3; i++) {
        if (!parts[i]) continue;
        k.n.ring[k.C].brush = 0;
        k.n.npend = k.n.npool = 0;
        hear(&k, '^');                  /* the start mark */
        for (const char *ch = parts[i]; *ch; ch++) hear(&k, *ch);
    }
    k.n.learn = 0;
    size_t L = (size_t)strlen(*then ? then : text), o = 0, cap = 0;
    char *said = NULL;
    k.n.ring[k.C].brush = back ? (L + 1) % d : 0;
    for (size_t s = 0; s < L; s++) {
        size_t p = (k.n.ring[k.C].brush + (back ? d - 1 : 1)) % d, c = (size_t)net_place(&k.n, k.C, p).out;
        k.n.ring[k.C].brush = p;
        size_t nl = c == NONE ? 0 : net_deal(&k.n, c, 1);
        said = room_for(said, &cap, o + nl + 2, sizeof *said);
        for (size_t e = 0; e < nl; e++) said[o++] = k.W.of[k.n.core[0].landed[e].at];
        if (!nl) said[o++] = '_';
        clear(&k);
    }
    said = room_for(said, &cap, o + 1, sizeof *said), said[o] = 0;
    fprintf(out, "address %s='%s'\n", name, said);
    free(said), free(k.W.of);
    gone(&k.n);
}

/* Experiment 5. Rings in a loop, each moved one place a tick, each with one way out (its place 0) whose contact starts on the next
 * ring's place 0. One count is put on the first ring's place 0. Returned: the counts passed by each way out in the last half. */
static void loop(const size_t *ds, size_t nr, const size_t *offs, size_t learn, size_t *got) {
    const size_t ticks = 2000;
    Net n;
    net_init(&n, learn);
    n.counting = 1;
    size_t *half = calloc(nr, sizeof *half);
    for (size_t i = 0; i < nr; i++) net_ring(&n, ds[i], offs[i], 0);
    for (size_t i = 0; i < nr; i++) net_reach(&n, net_contact(&n, i, 0), (i + 1) % nr, 0, 1);
    net_lay(&n, 0, 0, net_place(&n, 0, 0).lying + 1);
    for (size_t t = 0; t < ticks; t++) {
        if (t == ticks / 2)
            for (size_t i = 0; i < nr; i++) half[i] = (size_t)n.passed[i];
        for (size_t i = 0; i < nr; i++) tick(&n, i);
    }
    for (size_t i = 0; i < nr; i++) got[i] = (size_t)n.passed[i] - half[i];
    free(half), gone(&n);
}

static void loops(const size_t *ds, size_t nr) {
    size_t starting = 1, nlaps = 0, starts = 0, holds = 0;   /* starting: the starts, the later rings' offsets each way round */
    for (size_t i = 1; i < nr; i++) starting *= ds[i];
    size_t *offs = calloc(nr, sizeof *offs), *got = calloc(nr, sizeof *got), *laps = calloc(starting, sizeof *laps);
    for (;;) {
        starts++;
        loop(ds, nr, offs, 1, got);
        size_t lo = got[0], hi = got[0];
        for (size_t i = 1; i < nr; i++) lo = got[i] < lo ? got[i] : lo, hi = got[i] > hi ? got[i] : hi;
        if (lo > 0) {
            holds++;
            size_t j = 0;
            while (j < nlaps && laps[j] < hi) j++;
            if (j == nlaps || laps[j] != hi) { memmove(&laps[j + 1], &laps[j], (nlaps - j) * sizeof *laps); laps[j] = hi; nlaps++; }
        }
        size_t i = nr;                     /* the next start: the later rings' offsets, the last turning fastest */
        while (--i > 0 && ++offs[i] == ds[i]) offs[i] = 0;
        if (i == 0) break;
    }
    for (size_t i = 0; i < nr; i++) offs[i] = 0;
    loop(ds, nr, offs, 0, got);
    fprintf(out, "loop ");
    for (size_t i = 0; i < nr; i++) fprintf(out, i ? ",%zu" : "%zu", ds[i]);
    fprintf(out, " starts=%zu holds=%zu passes_in_1000_ticks=", starts, holds);
    for (size_t j = 0; j < nlaps; j++) fprintf(out, j ? ",%zu" : "%zu", laps[j]);
    fprintf(out, "%s learning_off=%zu\n", nlaps ? "" : "-", got[0]);
    free(offs), free(got), free(laps);
}

/* Experiment 6. One contact and the boundary alone. The contact starts reaching "a", which the world never says, at depth one.
 * Each turn the experimenter sends a pile through it; its counts land on the boundary and the world sets the brush on the
 * script's next symbol, which judges them. The boundary's places are rests here. Reported: her counts met at once (landed on the
 * symbol the world came to) of those sent, the places the contact reaches with their depths in its order, and the place her
 * next count lands on if the world let the brush go. */
static void boundary(const char *script, size_t pile) {
    Net n;
    net_init(&n, 1);
    World W = world(&n);
    size_t c = net_contact(&n, NONE, 0), met = 0, sent = 0;
    net_reach(&n, c, W.ring, place(&n, &W, 'a'), 1);   /* the experimenter's: a place for "a", which the world never sets */
    for (const char *ch = script; *ch; ch++, sent += pile) {
        net_send(&n, c, pile);
        const Pending *p = n.npend ? &n.pend[n.npend - 1] : NULL;
        size_t x = place(&n, &W, *ch);
        for (size_t e = 0; p && e < p->n; e++)
            if (n.pool[p->from + e].at == x) met += n.pool[p->from + e].count;
        net_world_sets(&n, W.ring, x);
    }
    Wiring k = net_wiring(&n, c);
    fprintf(out, "boundary script=%s pile=%zu met=%zu sent=%zu reach=", script, pile, met, sent);
    for (size_t j = 0; j < k.n; j++) fprintf(out, j ? ",%c:%zu" : "%c:%zu", W.of[net_reached(&n, c, j).at], net_reached(&n, c, j).depth);
    fprintf(out, "%s writes=%c\n", k.n ? "" : "-", k.n ? W.of[net_reached(&n, c, net_next(&n, c)).at] : '_');
    free(W.of);
    gone(&n);
}

/* Experiment 7. A ring of d places and one contact that reaches each of them at depth one, in the order the brush comes to them. A
 * pile of one count goes through it each turn, and nothing else moves the ring. Reported: the places it still reaches, their least
 * and greatest depth, and the counts that landed where the brush did not come. */
static void in_step(size_t d) {
    const size_t laps = 50;
    Net n;
    net_init(&n, 1);
    size_t R = net_ring(&n, d, 0, 0), c = net_contact(&n, NONE, 0), off = 0, lo = SIZE_MAX, hi = 0;
    for (size_t j = 0; j < d; j++) net_reach(&n, c, R, (j + 1) % d, 1);
    for (size_t s = 0; s < d * laps; s++) {
        size_t at = net_reached(&n, c, net_next(&n, c)).at;
        net_send(&n, c, 1);
        off += at != n.ring[R].brush;
    }
    Wiring k = net_wiring(&n, c);
    for (size_t j = 0; j < k.n; j++) {
        size_t d = net_reached(&n, c, j).depth;
        lo = d < lo ? d : lo, hi = d > hi ? d : hi;
    }
    report(&n, "R", "in_step ring=%zu sends=%zu places=%zu depths=%zu..%zu off_step=%zu", d, d * laps, k.n, lo, hi, off);
    gone(&n);
}

/* A string heard over and over, from just after the prompt where the prompt first stands in it: one lap of what comes next. */
static char *going_on(const char *text, const char *prompt) {
    size_t len = strlen(text);
    char *two = malloc(len + len + 1);
    strcpy(two, text), strcat(two, text);
    size_t i = ((size_t)(strstr(two, prompt) - two) + strlen(prompt)) % len;
    memmove(two, two + i, len), two[len] = 0;
    return two;
}

/* A writing shown whole: each moment's symbols, each with her counts on it, in the order of their places; then the counts standing
 * on `on`, one lap of the string's continuation, beside all she wrote. */
static char *written(const World *W, const Landing *l, const size_t *size, size_t m, const char *on) {
    size_t room = 1, hit = 0, all = 0, len = strlen(on);
    for (size_t t = 0; t < m; t++) room += size[t] * (sizeof "+c:" + sizeof all * CHAR_BIT / 3) + 1;
    char *s = malloc(room + sizeof " on_string=/" + 2 * sizeof all * CHAR_BIT / 3), *at = s;
    for (size_t t = 0; t < m; l += size[t++])
        for (size_t e = 0; e < size[t]; e++) {
            char c = W->of[l[e].at];
            at += sprintf(at, "%s%c:%zu", e ? "+" : t ? "|" : "", c, (size_t)l[e].count);
            all += l[e].count, hit += c == on[t % len] ? l[e].count : 0;
        }
    sprintf(at, " on_string=%zu/%zu", hit, all);
    return s;
}

/* Experiment 8. The boundary alone, with listening and writing as the page states them. She hears a string some times, then a
 * prompt, then writes. Reported: the symbols on which her counts were waiting when the world came (expected), the largest pile that
 * went on, the symbols holding a road and the deepest, the counts kept on places (one entered per symbol heard), and what she
 * writes: her counts on each symbol at each moment, and how many of them stand on the string's own continuation. */
static void listen(const char *text, size_t times, const char *prompt, size_t most) {
    Net n;
    net_init(&n, 1);
    World W = world(&n);
    size_t expected = 0, roads = 0, deepest = 0, *size = malloc(most * sizeof *size);
    size_t largest = 0, kept = 0;
    for (size_t t = 0; t <= times; t++)
        for (const char *ch = t < times ? text : prompt; *ch; ch++) {
            size_t x = place(&n, &W, *ch), lying = net_place(&n, W.ring, x).lying, waiting = net_waiting(&n, W.ring, x);
            expected += waiting > 0;
            largest = lying + waiting + 1 > largest ? lying + waiting + 1 : largest;
            net_hear(&n, W.ring, x);
        }
    for (size_t j = 0; j < n.ring[W.ring].len; j++) kept += net_place(&n, W.ring, j).lying + net_waiting(&n, W.ring, j);
    for (size_t c = 0; c < n.ncontacts; c++) {
        roads += net_wiring(&n, c).n > 0;
        for (size_t j = 0; j < net_wiring(&n, c).n; j++) deepest = net_reached(&n, c, j).depth > deepest ? net_reached(&n, c, j).depth : deepest;
    }
    Landing *l = malloc(most * n.ring[W.ring].len * sizeof *l);
    char *on = going_on(text, prompt), *said = written(&W, l, size, net_write(&n, most, l, size), on);
    report(&n, "W", "listen heard='%s'x%zu prompt='%s' expected=%zu largest=%zu roads=%zu deepest=%zu kept=%zu wrote=%s", text, times,
           prompt, expected, largest, roads, deepest, kept, said);
    free(W.of), free(size), free(l), free(on), free(said);
    gone(&n);
}

/* Experiment 9. The boundary alone hears "abcdbe" four times, then a prompt, then writes: whether a symbol two back changes what
 * follows the last one. */
static void two_back(const char *prompt) {
    Net n;
    net_init(&n, 1);
    World W = world(&n);
    size_t most = 12, *size = malloc(most * sizeof *size);
    for (size_t t = 0; t < 4; t++)
        for (const char *ch = "abcdbe"; *ch; ch++) net_hear(&n, W.ring, place(&n, &W, *ch));
    for (const char *ch = prompt; *ch; ch++) net_hear(&n, W.ring, place(&n, &W, *ch));
    Landing *l = malloc(most * n.ring[W.ring].len * sizeof *l);
    char *on = going_on("abcdbe", prompt), *said = written(&W, l, size, net_write(&n, most, l, size), on);
    fprintf(out, "two_back heard='abcdbe'x4 prompt='%s' wrote=%s\n", prompt, said);
    free(W.of), free(size), free(l), free(on), free(said);
    gone(&n);
}

/* Experiment 10 (proposed). A wide boundary of as many receptors as a frame is wide, each a ring whose brush the world sets, all at
 * once each frame, and whose places are born as the world first sets them: a bar moving right, the same bar moving left or
 * mirrored, two bars crossing. She hears the frames `laps` times and the first once more, then writes. Where a contact holding no
 * place reaches is the experimenter's: its own receptor, its neighbours too, or every receptor; one at a time in the receptors'
 * order (`listed`), or outward, a distance at a moment, both ways at once. */
static const char *scope;
static int together;

static void spread(Net *n, size_t c, const size_t *r, const size_t *at, size_t w) {
    size_t i = field_of(&n->contact, c, CONTACT_RING), lo = 0, hi = w;
    if (i != NONE && scope[0] == 'o') lo = i, hi = i + 1;
    if (i != NONE && scope[0] == 'n') lo = i ? i - 1 : 0, hi = i + 2 < w ? i + 2 : w;
    if (i == NONE || !together) {               /* every place at distance nought: listed, one at a time; or all at one moment */
        if (together) net_take(n, c, r + lo, at + lo, hi - lo);
        for (size_t y = lo; y < hi && !together; y++) net_take(n, c, r + y, at + y, 1);
        return;
    }
    for (size_t d = 0; d < w; d++) {               /* d receptors away, both ways at one moment */
        size_t rr[2], aa[2], m = 0;
        if (d <= i && i - d >= lo) rr[m] = r[i - d], aa[m++] = at[i - d];
        if (d && i + d < hi) rr[m] = r[i + d], aa[m++] = at[i + d];
        if (m) net_take(n, c, rr, aa, m);
    }
}

/* The receptors born so far, each a boundary ring and the world's symbols for its places, and the places the world sets on them. A
 * receptor is born where a frame is wider than the boundary has been. These networks hold no other ring, so receptor i is ring i. */
typedef struct { World *w; size_t *r, *at, n, wcap, rcap, atcap; } Field;

static void sees(Net *n, Field *f, const char *frame) {
    size_t w = strlen(frame);
    f->w = room_for(f->w, &f->wcap, w, sizeof *f->w), f->r = room_for(f->r, &f->rcap, w, sizeof *f->r);
    f->at = room_for(f->at, &f->atcap, w, sizeof *f->at);
    for (; f->n < w; f->n++) f->w[f->n] = world(n), f->r[f->n] = f->w[f->n].ring;
    for (size_t i = 0; i < w; i++) f->at[i] = place(n, &f->w[i], frame[i]);
    net_frame(n, f->r, f->at, w, spread);
}

static void unseen(Field *f) {
    for (size_t i = 0; i < f->n; i++) free(f->w[i].of);
    free(f->w), free(f->r), free(f->at);
}

static size_t places(const Net *n) {            /* the places of every ring: the most landings a frame she writes can hold */
    size_t p = 0;
    for (size_t r = 0; r < n->nrings; r++) p += n->ring[r].len;
    return p;
}

static char frames[4][8][9];                    /* right, left, mirror, cross */

static void wide(size_t s, const char *name, size_t laps, const char *kind, const char *writing) {
    const size_t most = 8, w = strlen(frames[s][0]);
    Net n;
    net_init(&n, 1);
    scope = kind;
    Field f = {0};
    size_t heard = laps * 8 + 1, nf, *size = malloc(most * sizeof *size), fig = 0, on = 0, ahead = 0, held = 0;
    for (size_t t = 0; t < heard; t++) sees(&n, &f, frames[s][t % 8]);
    size_t piles = n.piles;
    if (writing[0] == 's') {
        Landing *frame = malloc(most * places(&n) * sizeof *frame), *l = frame;
        nf = net_write(&n, most, frame, size);
        for (size_t t = 0; t < nf; l += size[t++])
            for (size_t e = 0; e < size[t]; e++) {
                if (f.w[l[e].ring].of[l[e].at] != '#') continue;
                fig += l[e].count;
                on += frames[s][(t + 1) % 8][l[e].ring] == '#' ? l[e].count : 0;
                ahead += frames[s][(t + 2) % 8][l[e].ring] == '#' ? l[e].count : 0;
            }
        net_home(&n);
        for (size_t c = 0; c < n.ncontacts; c++) held += net_wiring(&n, c).held;
        fprintf(out, "wide %s laps=%zu reach=%s dealt=%s writing=superposed figure_on_truth=%zu/%zu figure_a_frame_early=%zu/%zu frames=%zu "
               "piles/frame=%llu/%zu waiting=%zu\n", name, laps, kind, together ? "together" : "listed", on, fig, ahead, fig, nf,
               (unsigned long long)piles, heard, held);
        free(frame);
    } else {
        size_t *wrote = malloc(most * w * sizeof *wrote);
        nf = net_write_frames(&n, f.r, w, most, writing[0] == 'm', wrote);
        size_t right = 0, whole = 0, roads = 0, reached = 0;
        for (size_t t = 0; t < nf; t++) {
            size_t same = 0;
            for (size_t i = 0; i < w; i++) same += wrote[t * w + i] != NONE && f.w[i].of[wrote[t * w + i]] == frames[s][(t + 1) % 8][i];
            right += same, whole += same == w;
        }
        for (size_t c = 0; c < n.ncontacts; c++) roads += net_wiring(&n, c).n > 0, reached += net_wiring(&n, c).n;
        fprintf(out, "wide %s laps=%zu reach=%s writing=%s right=%zu/%zu whole=%zu/%zu roads=%zu places=%zu piles/frame=%llu/%zu wrote=", name,
               laps, kind, writing, right, most * w, whole, most, roads, reached, (unsigned long long)piles, heard);
        for (size_t t = 0; t < nf && t < 3; t++)
            for (size_t i = 0; i < w; i++) fprintf(out, "%s%c", t && !i ? "|" : "", wrote[t * w + i] == NONE ? '_' : f.w[i].of[wrote[t * w + i]]);
        fputc('\n', out);
        free(wrote);
    }
    free(size), unseen(&f);
    gone(&n);
}

static void wides(void) {
    for (size_t t = 0; t < 8; t++)
        for (size_t j = 0; j < 8; j++) {
            frames[0][t][j] = j == t ? '#' : '.';
            frames[1][t][j] = j == (8 - t) % 8 ? '#' : '.';
            frames[2][t][j] = j == 7 - t ? '#' : '.';
            frames[3][t][j] = j == t || j == (8 - t) % 8 ? '#' : '.';
        }
    static const char *kinds[3] = {"own", "near", "all"}, *names[4] = {"right", "left", "mirror", "cross"};
    static const size_t first[3] = {0, 1, 3}, then[3] = {0, 2, 3};
    for (size_t s = 0; s < 3; s++)
        for (size_t k = 0; k < 3; k++) wide(first[s], names[first[s]], 4, kinds[k], "first"), wide(first[s], names[first[s]], 4, kinds[k], "most");
    for (together = 0; together < 2; together++)
        for (size_t s = 0; s < 3; s++)
            for (size_t k = 0; k < 3; k++) wide(then[s], names[then[s]], 8, kinds[k], "superposed");
}

/* A frame of the bar or the grating, w receptors wide, at moment t: the bar crosses them one a moment; the grating, two on and two
 * off, moves one a moment. */
static void stimulus(char *frame, size_t grating, size_t w, size_t t) {
    for (size_t j = 0; j < w; j++) frame[j] = (grating ? (j + t) % 4 < 2 : j == t % w) ? '#' : '.';
    frame[w] = 0;
}

static void scaled(const char *name, const Net *n, size_t piles, size_t segments, const char *at, size_t w) {
    piles = n->piles - piles, segments = n->segments - segments;
    fprintf(out, "scale %s receptors=%zu%s piles=%zu segments=%zu mean=%zu widest=%zu contacts=%zu\n", name, w, at, piles, segments,
            segments ? piles / segments : 0, n->widest, n->ncontacts);
}

/* How wide the step gets as the boundary widens (reference/SCALE.txt): one network hears a world that widens, a receptor born at a
 * time. At each width the world shows as many frames as it has receptors, then is one receptor wider; at the widest she writes with
 * nothing picked. Each width's widest segment is read afresh. Held, the world widens to `widest`. Timed (no file holds it), it widens
 * until its hearing has taken `deadline` seconds, so the width is what the machine reaches; each width says the time it took and
 * the process's peak resident memory, and the writing each phase's time. With `dir`, the bar's network then goes to a store there
 * and back, its octets packed against the words it is kept in, and both write: whether they write the same. */
static int scale(size_t widest, size_t deadline, const char *dir) {
    scope = "near", together = 0;
    const size_t most = 8;
    char *frame = NULL;
    int differ = 0;
    for (size_t g = 0; g < 2; g++) {
        Net n;
        net_init(&n, 1);
        n.regions = 1;
        Field f = {0};
        struct timespec end;
        clock_gettime(CLOCK_MONOTONIC, &end), end.tv_sec += (time_t)deadline;
        size_t w = 0, t0 = now_ns(), c0 = __builtin_readcyclecounter();
        while (deadline ? before(end) : w < widest) {
            size_t piles = n.piles, segments = n.segments, t = now_ns();
            frame = realloc(frame, ++w + 1), n.widest = 0;
            for (size_t m = 0; m < w; m++) stimulus(frame, g, w, m), sees(&n, &f, frame);
            if (!deadline) { scaled(g ? "grating" : "bar", &n, piles, segments, "", w); continue; }
            struct rusage u;
            getrusage(RUSAGE_SELF, &u);
            fprintf(out, "scale %s receptors=%zu piles=%zu segments=%zu widest=%zu contacts=%zu reaches=%zu hear_ns=%zu maxrss=%ld\n",
                    g ? "grating" : "bar", w, n.piles - piles, n.segments - segments, n.widest, n.ncontacts, n.nreach, now_ns() - t, u.ru_maxrss);
        }
        size_t piles = n.piles, segments = n.segments, *size = malloc(2 * most * sizeof *size), room = most * places(&n), at = 0;
        Landing *l = malloc(2 * room * sizeof *l);
        Net back;
        char *path = NULL, *written = NULL;
        FILE *mem;
        size_t stored = dir && !g, s1 = now_ns(), octets = 0, s2 = s1, s3 = s1, words = 0, packed = 0;
        if (stored) {                             /* the bar's network to a store and back, before either writes */
            mem = open_memstream(&path, &at), fprintf(mem, "%s/bar-%zu.store", dir, w), fclose(mem);
            octets = net_store(&n, path), s2 = now_ns();
            net_load(&back, path), s3 = now_ns();
            const char *why;
            Store *st = store_open(path, NULL, &why);
            if (!st) return fprintf(stderr, "store: %s: %s\n", path, why), 1;
            for (size_t j = 0, k, width, o; j < store_tensors(st); j++)
                store_tensor(st, j, &k, &width, &o), words += k * o, packed += (k * width + CHAR_BIT - 1) / CHAR_BIT;
            store_end(st);
        }
        n.widest = 0;
        size_t t1 = now_ns(), nf = net_write(&n, most, l, size), t2 = now_ns(), c2 = __builtin_readcyclecounter();
        at = 0, mem = open_memstream(&written, &at);
        fprintf(mem, " written=%zu", nf);
        if (deadline) fprintf(mem, " hear_ns=%zu write_ns=%zu", s1 - t0, t2 - t1);
        for (size_t p = 0; deadline && p < NET_PHASES; p++)
            fprintf(mem, "%s%s=%zu", p ? "," : " ms:", net_phase[p], (size_t)((unsigned __int128)n.spent[p] * (t2 - t0) / (c2 - c0 ? c2 - c0 : 1) / 1000000));
        fclose(mem);
        scaled(g ? "grating" : "bar", &n, piles, segments, written, w);
        free(written);
        if (stored) {                             /* the network read back writes from the same state: whether the same */
            size_t m = net_write(&back, most, l + room, size + most), same = m == nf;
            for (size_t t = 0, e = 0; same && t < m; e += size[t], t++) {
                same = size[t] == size[most + t];
                for (size_t i = 0; same && i < size[t]; i++) {
                    const Landing *x = l + e + i, *y = l + room + e + i;
                    same = x->ring == y->ring && x->at == y->at && x->count == y->count;
                }
            }
            fprintf(out, "store bar receptors=%zu contacts=%zu reaches=%zu octets=%zu values=%zu words=%zu write_ns=%zu read_ns=%zu same=%zu\n",
                    w, back.ncontacts, back.nreach, octets, packed, words, s2 - s1, s3 - s2, same);
            differ |= !same, free(path), net_free(&back);
        }
        free(l), free(size), unseen(&f);
        net_free(&n);
    }
    free(frame);
    return differ;
}

/* The books, a reading for a person: no file holds its lines. A heard text's suffixes in order, to cut a writing into the longest
 * pieces that stand in what she heard (the experimenter's ruler, beside her, not in her). */
static const unsigned char *heard_text;
static size_t heard_size;
static int suffix_order(const void *a, const void *b) {
    size_t i = *(const size_t *)a, j = *(const size_t *)b, m = heard_size - (i > j ? i : j);
    int c = memcmp(heard_text + i, heard_text + j, m);
    return c ? c : (i < j) - (i > j);            /* the shorter suffix, a prefix of the other, first */
}

static size_t common(const unsigned char *a, size_t na, size_t i) {   /* how far a runs along the heard text from i */
    size_t k = 0;
    while (k < na && i + k < heard_size && a[k] == heard_text[i + k]) k++;
    return k;
}

static size_t longest_in(const size_t *sa, const unsigned char *a, size_t na) { /* the longest start of a that stands in the text */
    size_t lo = 0, hi = heard_size;
    while (lo < hi) {                            /* the first suffix not before a */
        size_t mid = lo + (hi - lo) / 2, i = sa[mid], m = heard_size - i < na ? heard_size - i : na;
        int c = memcmp(heard_text + i, a, m);
        if (c < 0 || (c == 0 && m < na)) lo = mid + 1;
        else hi = mid;
    }
    size_t best = 0;
    if (lo < heard_size) best = common(a, na, sa[lo]);
    if (lo) { size_t k = common(a, na, sa[lo - 1]); best = k > best ? k : best; }
    return best;
}

static void pieces(const size_t *sa, const unsigned char *a, size_t na, size_t *long_ones, size_t *longest) {
    *long_ones = *longest = 0;
    for (size_t i = 0; i < na;) {
        size_t k = longest_in(sa, a + i, na - i);
        k = k ? k : 1;
        if (k >= 20) *long_ones += k;
        *longest = k > *longest ? k : *longest;
        i += k;
    }
}

static int books(const char *path, size_t want, const char *dir) {
    FILE *f = fopen(path, "rb");
    if (!f) return fprintf(stderr, "books: %s: cannot read\n", path), 1;
    unsigned char *text = NULL;
    size_t size = 0, cap = 0;
    for (int c, space = 0; (c = fgetc(f)) != EOF;) {   /* whitespace taken as one space: the experimenter's preparation */
        int white = c == ' ' || c == '\n' || c == '\r' || c == '\t';
        if (white && space) continue;
        space = white;
        text = room_for(text, &cap, size + 1, 1);
        text[size++] = white ? ' ' : (unsigned char)c;
    }
    fclose(f);
    size_t n_heard = want < size ? want : size;
    Net n;
    net_init(&n, 1);
    World W = world(&n);
    size_t on = 0, all = 0, tenth = n_heard / 10 ? n_heard / 10 : 1, t0 = now_ns();
    fprintf(out, "books heard=%zu of %zu\n", n_heard, size);
    for (size_t t = 0; t < n_heard; t++) {
        size_t x = place(&n, &W, (char)text[t]);
        for (size_t s = 0; s < n.nseen; s++) {
            size_t k = net_place(&n, n.seen[s].ring, n.seen[s].at).since;
            all += k, on += n.seen[s].at == x ? k : 0;
        }
        net_hear(&n, W.ring, x);
        if ((t + 1) % tenth == 0)
            fprintf(out, "books to=%zu share=%zu/%zu contacts=%zu seconds=%zu\n", t + 1, on, all, n.ncontacts, (now_ns() - t0) / 1000000000), on = all = 0;
    }
    heard_text = text, heard_size = n_heard;
    size_t *sa = malloc(n_heard * sizeof *sa);
    for (size_t i = 0; i < n_heard; i++) sa[i] = i;
    qsort(sa, n_heard, sizeof *sa, suffix_order);
    char *store = NULL;
    size_t at = 0;
    FILE *mem = open_memstream(&store, &at);
    fprintf(mem, "%s/books-%zu.store", dir, n_heard), fclose(mem);
    net_store(&n, store);
    static const char *const prompts[] = {" said ", "I was ", " the ", "He ", "It was a "};
    enum { MOST = 200 };
    size_t *sizes = malloc(MOST * sizeof *sizes);
    for (size_t p = 0; p < sizeof prompts / sizeof *prompts; p++) {
        Net w;
        net_load(&w, store);
        for (const char *ch = prompts[p]; *ch; ch++) net_hear(&w, W.ring, place(&w, &W, *ch));
        Landing *l = malloc(MOST * (W.n + 1) * sizeof *l);
        size_t m = net_write(&w, MOST, l, sizes);
        unsigned char reading[MOST + 1];
        size_t e = 0;
        for (size_t t = 0; t < m; e += sizes[t++]) {       /* each moment read as the place most of her counts are on, the first on a tie */
            size_t best = e;
            for (size_t i = e; i < e + sizes[t]; i++) best = l[i].count > l[best].count ? i : best;
            reading[t] = (unsigned char)W.of[l[best].at];
        }
        reading[m] = 0;
        size_t long_ones, longest;
        pieces(sa, reading, m, &long_ones, &longest);
        fprintf(out, "books prompt=\"%s\" moments=%zu verbatim20=%zu/%zu longest=%zu reading=\"%s\"\n", prompts[p], m, long_ones, m, longest, reading);
        free(l);
        net_free(&w);
    }
    for (size_t k = 0; k < 5 && n_heard + (k + 1) * MOST <= size; k++) {   /* the text she did not hear, cut the same way */
        size_t from = n_heard + k * (size - n_heard) / 5, long_ones, longest;
        if (from + MOST > size) break;
        pieces(sa, text + from, MOST, &long_ones, &longest);
        fprintf(out, "books unheard=%zu verbatim20=%zu/%d longest=%zu\n", from, long_ones, MOST, longest);
    }
    remove(store);                               /* the store was the writes' starting state only */
    free(store), free(sizes), free(sa), free(text), free(W.of);
    net_free(&n);
    return 0;
}

int main(int argc, char **argv) {
    out = stdout;
    if (argc > 1 && !strcmp(argv[1], "regions")) net_regions = 1, argc--, argv++;
    if (argc > 1 && !strncmp(argv[1], "cores", 5)) {      /* cores, or cores=N: the regions schedule split over the cores */
        net_regions = 1, net_crew = crew_open(argv[1][5] == '=' ? (size_t)atoi(argv[1] + 6) : 0), argc--, argv++;
        fprintf(stderr, "cores=%zu\n", crew_size(net_crew));
    }
    if (argc > 1 && !strncmp(argv[1], "card", 4)) {       /* card: the wiring on the card; card=here: on the processor standing in */
        const char *why = NULL;
        net_card = !strcmp(argv[1], "card=here") ? card_here() : card_open(&why);
        if (!net_card) return fprintf(stderr, "experiments: no card: %s\n", why), 2;
        card_load(net_card, "step", step_lanes), argc--, argv++;
        fprintf(stderr, "card=%s\n", card_name(net_card));
    }
    if (argc > 1 && !strncmp(argv[1], "trip=", 5)) net_trip = argv[1] + 5, argc--, argv++; /* every network to a store and back */
    if (argc == 2 && !strcmp(argv[1], "time")) { deposit_time(); return 0; }
    if (argc == 5 && !strcmp(argv[1], "books")) return books(argv[2], (size_t)strtoull(argv[3], NULL, 10), argv[4]);
    if (argc == 2 && !strcmp(argv[1], "wide")) { wides(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "scale")) return scale(20, 0, NULL); /* the widest the reference derives in seconds */
    if ((argc == 3 || argc == 4) && !strcmp(argv[1], "scale")) { /* scale SECONDS [DIR]: widened until the deadline */
        size_t deadline = (size_t)strtoull(argv[2], NULL, 10);
        if (deadline < 1) return fprintf(stderr, "scale: a deadline of a second or more\n"), 2;
        return scale(0, deadline, argc == 4 ? argv[3] : NULL);
    }
    carriers_only = argc == 2 && !strcmp(argv[1], "carriers");
    widths = argc == 2 && !strcmp(argv[1], "widths");
    if (widths) net_regions = 1;
    static const size_t pairs[7][2] = {{6, 7}, {13, 7}, {9, 5}, {5, 5}, {5, 7}, {4, 6}, {7, 5}};
    for (size_t i = 0; i < 7; i++) EACH(two_rings(pairs[i][0], pairs[i][1]));
    static const size_t ns[6] = {7, 10, 99, 100, 347, 999};
    for (size_t i = 0; i < 6; i++) EACH(carry(ns[i]));
    for (size_t K = 10; K <= 1000; K *= 10) EACH(deposit(K));
    const char *text = "copy this string whole, please.", *other = "A SECOND STRING, AS LONG AS IT.";
    if (!carriers_only) {
        EACH(address("whole", text, 0, 0, "")), EACH(address("reversed", text, 1, 0, ""));
        EACH(address("forty_on_35", "0123456789012345678901234567890123456789", 0, 0, ""));
        EACH(address("once_then_another", text, 0, 0, other)), EACH(address("twice_then_another", text, 0, 1, other));
        static const size_t l1[] = {7, 7, 7}, l2[] = {5, 5, 5}, l3[] = {10, 10}, l4[] = {6, 6, 6, 6}, l5[] = {5, 7, 9}, l6[] = {4, 6};
        EACH(loops(l1, 3)), EACH(loops(l2, 3)), EACH(loops(l3, 2)), EACH(loops(l4, 4)), EACH(loops(l5, 3)), EACH(loops(l6, 2));
        EACH(boundary("bbbbcccccccc", 1)), EACH(boundary("bbbbbbcccccc", 1)), EACH(boundary("bbbcbcbcbcbc", 2));
        EACH(boundary("bbcbbcbbcbbcbbcbbc", 1));
    }
    EACH(in_step(2)), EACH(in_step(7)), EACH(in_step(35));
    EACH(listen("ab", 4, "a", 24)), EACH(listen("abc", 3, "a", 24)), EACH(listen("abcb", 3, "a", 24));
    EACH(listen(text, 1, "c", 24)), EACH(listen(text, 2, "c", 24)), EACH(listen(text, 8, "c", (size_t)strlen(text)));
    if (!carriers_only) EACH(two_back("ab")), EACH(two_back("db"));
    return 0;
}
