/* experiments.c: the experiments of docs/THE_LAW.md, set up as reference/derive.py sets them up, run by the step in
 * src/step.
 *
 *   experiments            prints the lines of reference/OUTCOMES.txt
 *   experiments carriers   what a word would drop or have to hold: the lines of reference/CARRIERS.txt
 *   experiments time       experiment 3 measured: the time for a step with a thousand to a million contacts
 *   experiments wide       experiment 10, proposed: a wide boundary, the lines of reference/WIDE.txt
 *   experiments widths     the segments each experiment's piles make under the regions schedule: reference/WIDTH.txt
 *   experiments scale      how wide those segments get as a wide boundary widens: reference/SCALE.txt
 *   experiments scale W    one width alone (to 1024), with the time its hearing and its writing took and each phase, which no file holds
 *   experiments regions .. any of these with every network on the regions schedule
 *   experiments cores ..   the same, its phases split over a thread on each physical core (cores=N: at most N)
 *   experiments card ..    the same, every contact's wiring (lines 1, 5 and 6) on the card; card=here: the processor stands in
 *   experiments trip=DIR ..  the same, every network gone to a store in DIR and back after each pile sent, symbol and frame
 *   experiments store W DIR   her state after a bar crossed W receptors, to a store in DIR and back: its size and times
 *
 * Everything here is the experimenter's: the rings and contacts each experiment builds, the tick that stands for a steady stream
 * of arrivals from elsewhere (experiments 1 and 5), and in experiment 4 the clock set back, the boundary's guesses cleared and
 * the clock ticked. None of it is a line of the law.
 */
#define _POSIX_C_SOURCE 200809L
#include "step/step.h"
#include "store/store.h"

#include <limits.h>
#include <stdbit.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void tick(Net *n, size_t r) { net_meet(n, r, net_come(n, r)); net_run(n); }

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
typedef struct { char name[16]; Count turns; } Wound;

static int by_name(const void *a, const void *b) { return strcmp(((const Wound *)a)->name, ((const Wound *)b)->name); }

static void report(Net *n, const char *line, const char *names) {
    if (!carriers_only) { fprintf(out, "%s\n", line); return; }
    size_t spaces = 0, i = 0, nw = 0, still = 0, deepest = 0;
    size_t pile = 0;
    size_t kept = 0;
    fprintf(out, "carriers ");
    for (; line[i] && i < 48 && !(line[i] == ' ' && ++spaces == 3); i++) fputc(line[i], out);
    Wound *w = calloc(n->nrings + 1, sizeof *w);
    for (size_t r = 0; r < n->nrings; r++) {
        if (n->ring[r].world) continue;
        if (!n->ring[r].turns.n) { still++; continue; }
        if (names[0] == '%') snprintf(w[nw].name, sizeof w[nw].name, names + 1, r);
        else snprintf(w[nw].name, sizeof w[nw].name, "%c", names[r]);
        w[nw++].turns = n->ring[r].turns;
    }
    qsort(w, nw, sizeof *w, by_name);
    fprintf(out, " windings=");
    char digits[64];
    for (size_t j = 0; j < nw; j++) count_decimal(digits, sizeof digits, &w[j].turns), fprintf(out, "%s%s:%s", j ? "," : "", w[j].name, digits);
    if (still) fprintf(out, "%sstill:%zu", nw ? "," : "", still);
    if (!nw && !still) fprintf(out, "-");
    free(w);
    for (size_t c = 0; c < n->ncontacts; c++)
        for (size_t j = 0; j < net_wiring(n, c).n; j++) deepest = net_reached(n, c, j).depth > deepest ? net_reached(n, c, j).depth : deepest;
    for (size_t r = 0; r < n->nrings; r++)
        for (size_t x = 0; x < n->ring[r].len; x++) {
            net_settle(n, r, x);                 /* one wait a contact, so a pile is all one contact's counts */
            Place p = net_place(n, r, x);
            pile = p.lying > pile ? p.lying : pile, pile = p.stray > pile ? p.stray : pile, kept += p.lying + p.stray;
            for (Wait v = {0, 0, p.wait}; v.next != NONE;) v = net_wait(n, r, v.next), pile = v.count > pile ? v.count : pile, kept += v.count;
        }
    fprintf(out, " deepest_width=%u pile_width=%u kept_width=%u\n", stdc_bit_width(deepest), stdc_bit_width(pile), stdc_bit_width(kept));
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
    char line[128];
    snprintf(line, sizeof line, "two_rings %zu %zu turns=%zu places=%zu deepest=%zu waiting=%zu", dA, dB, turns, net_wiring(&n, c).n, deepest, waiting);
    report(&n, line, "B");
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
    char a[3][32], line[256];
    Count t = {0};
    for (size_t g = 0; g < 3; g++) net_arrivals(&t, &n, g), count_decimal(a[g], sizeof a[g], &t);
    count_free(&t);
    snprintf(line, sizeof line, "carry N=%zu brushes=%zu,%zu,%zu arrivals=%s,%s,%s held=%zu,%zu,%zu total=%llu", N, n.ring[T].brush,
             n.ring[S].brush, n.ring[R].brush, a[R], a[S], a[T], hR, hS, hT,
             (unsigned long long)hR + hS + hT + (out == NONE ? 0 : n.passed[out]));
    report(&n, line, "RST");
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
    char line[128];
    snprintf(line, sizeof line, "deposit contacts=%zu steps=%zu contacts_changed=%zu depth_changes=%llu", K, steps, changed,
             (unsigned long long)changes);
    report(&n, line, "%b%zu");
    gone(&n);
}

static size_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (size_t)t.tv_sec * 1000000000u + (size_t)t.tv_nsec;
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

/* Experiment 4. A clock ring of 35 rests and the boundary of 256 symbols. Hearing: the world sets its brush on a symbol, which judges
 * the landings that waited for it; one count goes to the clock, lands where the clock's brush comes, and what lies there tries the
 * boundary by that place's contact (a rest takes one, which line 6 gives its first place). Then the experimenter sets the clock
 * back, lets the boundary's brush go and ticks the clock; what lands on the boundary is what she writes. */
typedef struct { Net n; size_t C, W, drive; } Clock;

static void clear(Clock *k) {           /* the counts that guessed a symbol are cleared in this experiment; in the law they wait */
    for (size_t j = 0; j < 256; j++) net_clear(&k->n, k->W, j);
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

static void hear(Clock *k, unsigned char ch) {
    net_world_sets(&k->n, k->W, ch);
    clear(k);
    strike(k);
}

static void address(char *out, const char *text, size_t back, size_t twice, const char *then) {
    const size_t d = 35;
    Clock k;
    net_init(&k.n, 1);
    k.C = net_ring(&k.n, d, 0, 0);
    k.W = net_ring(&k.n, 256, 0, 1);
    k.drive = net_contact(&k.n, NONE, 0);
    for (size_t j = 0; j < d; j++) net_reach(&k.n, k.drive, k.C, (j + 1) % d, 1);
    const char *parts[3] = {text, twice ? text : NULL, *then ? then : NULL};
    for (size_t i = 0; i < 3; i++) {
        if (!parts[i]) continue;
        k.n.ring[k.C].brush = 0;
        k.n.npend = k.n.npool = 0;
        hear(&k, '^');                  /* the start mark */
        for (const char *ch = parts[i]; *ch; ch++) hear(&k, (unsigned char)*ch);
    }
    k.n.learn = 0;
    size_t L = (size_t)strlen(*then ? then : text), o = 0;
    k.n.ring[k.C].brush = back ? (L + 1) % d : 0;
    for (size_t s = 0; s < L; s++) {
        size_t p = (k.n.ring[k.C].brush + (back ? d - 1 : 1)) % d, c = (size_t)net_place(&k.n, k.C, p).out;
        k.n.ring[k.C].brush = p;
        size_t nl = c == NONE ? 0 : net_deal(&k.n, c, 1);
        for (size_t e = 0; e < nl; e++) out[o++] = (char)k.n.core[0].landed[e].at;
        if (!nl) out[o++] = '_';
        clear(&k);
    }
    out[o] = 0;
    gone(&k.n);
}

/* Experiment 5. Rings in a loop, each moved one place a tick, each with one way out (its place 0) whose contact starts on the next
 * ring's place 0. One count is put on the first ring's place 0. Returned: the counts passed by each way out in the last half. */
static void loop(const size_t *ds, size_t nr, const size_t *offs, size_t learn, size_t *got) {
    const size_t ticks = 2000;
    Net n;
    net_init(&n, learn);
    n.counting = 1;
    size_t half[8] = {0};
    for (size_t i = 0; i < nr; i++) net_ring(&n, ds[i], offs[i], 0);
    for (size_t i = 0; i < nr; i++) net_reach(&n, net_contact(&n, i, 0), (i + 1) % nr, 0, 1);
    net_lay(&n, 0, 0, net_place(&n, 0, 0).lying + 1);
    for (size_t t = 0; t < ticks; t++) {
        if (t == ticks / 2)
            for (size_t i = 0; i < nr; i++) half[i] = (size_t)n.passed[i];
        for (size_t i = 0; i < nr; i++) tick(&n, i);
    }
    for (size_t i = 0; i < nr; i++) got[i] = (size_t)n.passed[i] - half[i];
    gone(&n);
}

static void loops(const size_t *ds, size_t nr) {
    size_t offs[8] = {0}, got[8], laps[512], nlaps = 0, starts = 0, holds = 0;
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
    size_t zero[8] = {0};
    loop(ds, nr, zero, 0, got);
    fprintf(out, "loop ");
    for (size_t i = 0; i < nr; i++) fprintf(out, i ? ",%zu" : "%zu", ds[i]);
    fprintf(out, " starts=%zu holds=%zu passes_in_1000_ticks=", starts, holds);
    for (size_t j = 0; j < nlaps; j++) fprintf(out, j ? ",%zu" : "%zu", laps[j]);
    fprintf(out, "%s learning_off=%zu\n", nlaps ? "" : "-", got[0]);
}

/* Experiment 6. One contact and the boundary alone. The contact starts reaching "a", which the world never says, at depth one.
 * Each turn the experimenter sends a pile through it; its counts land on the boundary and the world sets the brush on the
 * script's next symbol, which judges them. The boundary's places are rests here. Reported: her counts met at once (landed on the
 * symbol the world came to) of those sent, the places the contact reaches with their depths in its order, and the symbol her
 * first count would set if the world let the brush go. */
static void boundary(const char *script, size_t pile) {
    Net n;
    net_init(&n, 1);
    size_t W = net_ring(&n, 256, 0, 1), c = net_contact(&n, NONE, 0), met = 0, sent = 0;
    net_reach(&n, c, W, 'a', 1);
    for (const char *ch = script; *ch; ch++, sent += pile) {
        net_send(&n, c, pile);
        const Pending *p = n.npend ? &n.pend[n.npend - 1] : NULL;
        for (size_t e = 0; p && e < p->n; e++)
            if (n.pool[p->from + e].at == (unsigned char)*ch) met += n.pool[p->from + e].count;
        net_world_sets(&n, W, (unsigned char)*ch);
    }
    Wiring k = net_wiring(&n, c);
    fprintf(out, "boundary script=%s pile=%zu met=%zu sent=%zu reach=", script, pile, met, sent);
    for (size_t j = 0; j < k.n; j++) fprintf(out, j ? ",%c:%zu" : "%c:%zu", (char)net_reached(&n, c, j).at, net_reached(&n, c, j).depth);
    fprintf(out, "%s writes=%c\n", k.n ? "" : "-", k.n ? (char)net_reached(&n, c, net_next(&n, c)).at : '_');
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
    char line[128];
    snprintf(line, sizeof line, "in_step ring=%zu sends=%zu places=%zu depths=%zu..%zu off_step=%zu", d, d * laps, k.n, lo, hi, off);
    report(&n, line, "R");
    gone(&n);
}

/* Experiment 8. The boundary alone, with listening and writing as the page states them. She hears a string some times, then a
 * prompt, then writes. Reported: the symbols on which her counts were waiting when the world came (expected), the largest pile that
 * went on, the symbols holding a road and the deepest, the counts kept on places (one entered per symbol heard), and what she
 * writes. */
static void listen(const char *text, size_t times, const char *prompt, size_t most) {
    Net n;
    net_init(&n, 1);
    size_t W = net_ring(&n, 256, 0, 1), expected = 0, roads = 0, deepest = 0, wrote[64];
    size_t largest = 0, kept = 0;
    for (size_t t = 0; t <= times; t++)
        for (const char *ch = t < times ? text : prompt; *ch; ch++) {
            size_t lying = net_place(&n, W, (unsigned char)*ch).lying, waiting = net_waiting(&n, W, (unsigned char)*ch);
            expected += waiting > 0;
            largest = lying + waiting + 1 > largest ? lying + waiting + 1 : largest;
            net_hear(&n, W, (unsigned char)*ch);
        }
    for (size_t j = 0; j < 256; j++) kept += net_place(&n, W, j).lying + net_waiting(&n, W, j);
    for (size_t c = 0; c < n.ncontacts; c++) {
        roads += net_wiring(&n, c).n > 0;
        for (size_t j = 0; j < net_wiring(&n, c).n; j++) deepest = net_reached(&n, c, j).depth > deepest ? net_reached(&n, c, j).depth : deepest;
    }
    size_t w = net_write(&n, W, wrote, most);
    char line[256];
    int at = snprintf(line, sizeof line, "listen heard='%s'x%zu prompt='%s' expected=%zu largest=%zu roads=%zu deepest=%zu kept=%zu wrote='",
                      text, times, prompt, expected, largest, roads, deepest, kept);
    for (size_t j = 0; j < w; j++) line[at++] = (char)wrote[j];
    line[at++] = '\'', line[at] = 0;
    report(&n, line, "W");
    gone(&n);
}

/* Experiment 9. The boundary alone hears "abcdbe" four times, then a prompt, then writes: whether a symbol two back changes what
 * follows the last one. */
static void two_back(const char *prompt) {
    Net n;
    net_init(&n, 1);
    size_t W = net_ring(&n, 256, 0, 1), wrote[12];
    for (size_t t = 0; t < 4; t++)
        for (const char *ch = "abcdbe"; *ch; ch++) net_hear(&n, W, (unsigned char)*ch);
    for (const char *ch = prompt; *ch; ch++) net_hear(&n, W, (unsigned char)*ch);
    size_t w = net_write(&n, W, wrote, 12);
    fprintf(out, "two_back heard='abcdbe'x4 prompt='%s' wrote='", prompt);
    for (size_t j = 0; j < w; j++) fputc((int)wrote[j], out);
    fprintf(out, "'\n");
    gone(&n);
}

/* Experiment 10 (proposed). A wide boundary of eight receptors, each a ring of 256 places whose brush the world sets, all at once each
 * frame: a bar moving right, the same bar moving left or mirrored, two bars crossing. She hears the frames `laps` times and the first
 * once more, then writes. Where a contact holding no place reaches is the experimenter's: its own receptor, its neighbours too, or
 * every receptor; one at a time in the receptors' order (`listed`), or outward, a distance at a moment, both ways at once. */
enum { WIDEST = 1024 };                         /* the widest boundary a program here sets */
static const char *scope;
static int together;

static void spread(Net *n, size_t c, const size_t *r, const size_t *at, size_t w) {
    size_t i = field_of(&n->contact, c, CONTACT_RING), lo = 0, hi = w, rr[WIDEST], aa[WIDEST];
    if (i != NONE && scope[0] == 'o') lo = i, hi = i + 1;
    if (i != NONE && scope[0] == 'n') lo = i ? i - 1 : 0, hi = i + 2 < w ? i + 2 : w;
    for (size_t d = 0; d < w; d++) {               /* d receptors away; listed: every one alone, in order */
        size_t m = 0;
        for (size_t y = lo; y < hi; y++)
            if (i == NONE || !together ? d == 0 : y + d == i || y == i + d) rr[m] = r[y], aa[m++] = at[y];
        for (size_t j = 0; j < m && !together; j++) net_take(n, c, rr + j, aa + j, 1);
        if (m && together) net_take(n, c, rr, aa, m);
        if (i == NONE || !together) break;      /* listed: every place was taken at distance nought */
    }
}

static char frames[4][8][9];                    /* right, left, mirror, cross */

static void wide(size_t s, const char *name, size_t laps, const char *kind, const char *writing) {
    Net n;
    net_init(&n, 1);
    scope = kind;
    size_t r[8], at[8], heard = laps * 8 + 1, nf, wrote[64], size[8], fig = 0, on = 0, ahead = 0, held = 0;
    for (size_t i = 0; i < 8; i++) r[i] = net_ring(&n, 256, 0, 1);
    for (size_t t = 0; t < heard; t++) {
        for (size_t i = 0; i < 8; i++) at[i] = (unsigned char)frames[s][t % 8][i];
        net_frame(&n, r, at, 8, spread);
    }
    size_t piles = n.piles;
    if (writing[0] == 's') {
        Landing *f = malloc(8 * 8 * 256 * sizeof *f), *l = f;
        nf = net_write_superposed(&n, 8, f, size);
        for (size_t t = 0; t < nf; l += size[t++])
            for (size_t e = 0; e < size[t]; e++) {
                if (l[e].at != '#') continue;
                fig += l[e].count;
                on += frames[s][(t + 1) % 8][l[e].ring] == '#' ? l[e].count : 0;
                ahead += frames[s][(t + 2) % 8][l[e].ring] == '#' ? l[e].count : 0;
            }
        net_home(&n);
        for (size_t c = 0; c < n.ncontacts; c++) held += net_wiring(&n, c).held;
        fprintf(out, "wide %s laps=%zu reach=%s dealt=%s writing=superposed figure_on_truth=%zu/%zu figure_a_frame_early=%zu/%zu frames=%zu "
               "piles/frame=%llu/%zu waiting=%zu\n", name, laps, kind, together ? "together" : "listed", on, fig, ahead, fig, nf,
               (unsigned long long)piles, heard, held);
        free(f);
    } else {
        nf = net_write_frames(&n, r, 8, 8, writing[0] == 'm', wrote);
        size_t right = 0, whole = 0, roads = 0, places = 0;
        for (size_t t = 0; t < nf; t++) {
            size_t same = 0;
            for (size_t i = 0; i < 8; i++) same += wrote[t * 8 + i] == (unsigned char)frames[s][(t + 1) % 8][i];
            right += same, whole += same == 8;
        }
        for (size_t c = 0; c < n.ncontacts; c++) roads += net_wiring(&n, c).n > 0, places += net_wiring(&n, c).n;
        fprintf(out, "wide %s laps=%zu reach=%s writing=%s right=%zu/64 whole=%zu/8 roads=%zu places=%zu piles/frame=%llu/%zu wrote=", name, laps,
               kind, writing, right, whole, roads, places, (unsigned long long)piles, heard);
        for (size_t t = 0; t < nf && t < 3; t++)
            for (size_t i = 0; i < 8; i++) fprintf(out, "%s%c", t && !i ? "|" : "", wrote[t * 8 + i] == NONE ? '_' : (char)wrote[t * 8 + i]);
        fputc('\n', out);
    }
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

/* How wide the step gets as the boundary widens (reference/SCALE.txt): a bar crossing w receptors, a grating moving over them. With a
 * width named (`scale W`, at most WIDEST), that width alone, and the time its frames took and its writing took, which no file holds. */
static void scale(size_t from, size_t to, int timed) {
    scope = "near", together = 0;
    static size_t r[WIDEST], at[WIDEST];
    for (size_t w = from; w <= to; w *= 2)
        for (size_t g = 0; g < 2; g++) {
            Net n;
            net_init(&n, 1);
            n.regions = 1;
            size_t period = g ? 8 : w, laps = g ? 4 : 2, size[8];
            for (size_t i = 0; i < w; i++) r[i] = net_ring(&n, 256, 0, 1);
            size_t t0 = now_ns(), c0 = __builtin_readcyclecounter();
            for (size_t t = 0; t < period * laps + 1; t++) {
                for (size_t j = 0; j < w; j++) at[j] = (g ? (j + t) % 4 < 2 : j == t % period) ? '#' : '.';
                net_frame(&n, r, at, w, spread);
            }
            size_t t1 = now_ns();
            Landing *f = malloc((size_t)8 * w * 256 * sizeof *f);
            net_write_superposed(&n, 8, f, size);
            size_t t2 = now_ns(), c2 = __builtin_readcyclecounter();
            fprintf(out, "scale %s receptors=%zu laps=%zu piles=%llu segments=%llu mean=%llu widest=%llu", g ? "grating" : "bar", w, laps,
                    (unsigned long long)n.piles, (unsigned long long)n.segments, (unsigned long long)(n.piles / n.segments),
                    (unsigned long long)n.widest);
            if (timed) {
                fprintf(out, " hear_ns=%llu write_ns=%llu ms:", (unsigned long long)(t1 - t0), (unsigned long long)(t2 - t1));
                for (size_t p = 0; p < NET_PHASES; p++) fprintf(out, "%s%s=%llu", p ? "," : "", net_phase[p], (unsigned long long)((unsigned __int128)n.spent[p] * (t2 - t0) / (c2 - c0 ? c2 - c0 : 1) / 1000000));
            }
            fputc('\n', out);
            free(f);
            net_free(&n);
        }
}

/* Her state after the bar has crossed w receptors twice, to a store in `dir` and back (src/store): the octets it takes packed at
 * its widths against the words it is kept in, the time to write and read it, and whether the network read back writes the same
 * frames as the one that never stopped. Times are the drive's and no file holds them. */
static int stored(size_t w, const char *dir) {
    scope = "near", together = 0;
    static size_t r[WIDEST], at[WIDEST];
    char path[4096];
    snprintf(path, sizeof path, "%s/bar-%zu.store", dir, w);
    Net n, back;
    net_init(&n, 1);
    n.regions = 1;
    for (size_t i = 0; i < w; i++) r[i] = net_ring(&n, 256, 0, 1);
    for (size_t t = 0; t < 2 * w + 1; t++) {
        for (size_t j = 0; j < w; j++) at[j] = j == t % w ? '#' : '.';
        net_frame(&n, r, at, w, spread);
    }
    size_t t0 = now_ns(), octets = net_store(&n, path), t1 = now_ns();
    net_load(&back, path);
    size_t t2 = now_ns(), words = 0, packed = 0;
    const char *why;
    Store *s = store_open(path, NULL, &why);
    if (!s) return fprintf(stderr, "store: %s: %s\n", path, why), 1;
    for (size_t j = 0; j < store_tensors(s); j++) {
        size_t k, width;
        size_t octets;
        store_tensor(s, j, &k, &width, &octets);
        words += k * octets, packed += (k * width + CHAR_BIT - 1) / CHAR_BIT;
    }
    store_end(s);
    Landing *f = malloc((size_t)16 * w * 256 * sizeof *f);
    size_t size[16], m = net_write_superposed(&n, 8, f, size), mb = net_write_superposed(&back, 8, f + (size_t)8 * w * 256, size + 8);
    size_t same = m == mb;
    for (size_t t = 0, e = 0; same && t < m; e += size[t], t++) {
        same = size[t] == size[8 + t];
        for (size_t i = 0; same && i < size[t]; i++) {
            const Landing *a = f + e + i, *b = f + (size_t)8 * w * 256 + e + i;
            same = a->ring == b->ring && a->at == b->at && a->count == b->count;
        }
    }
    fprintf(out, "store bar receptors=%zu contacts=%zu reaches=%zu octets=%llu values=%llu words=%llu write_ns=%llu read_ns=%llu same=%zu\n", w,
            n.ncontacts, n.nreach, (unsigned long long)octets, (unsigned long long)packed, (unsigned long long)words,
            (unsigned long long)(t1 - t0), (unsigned long long)(t2 - t1), same);
    free(f);
    net_free(&n), net_free(&back);
    return !same;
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
    if (argc == 4 && !strcmp(argv[1], "store")) {
        size_t w = (size_t)atoi(argv[2]);
        if (w < 1 || w > WIDEST) return fprintf(stderr, "store: a width from 1 to %d\n", WIDEST), 2;
        return stored(w, argv[3]);
    }
    if (argc == 2 && !strcmp(argv[1], "time")) { deposit_time(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "wide")) { wides(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "scale")) { scale(8, 32, 0); return 0; }
    if (argc == 3 && !strcmp(argv[1], "scale")) {
        size_t w = (size_t)atoi(argv[2]);
        if (w < 1 || w > WIDEST) return fprintf(stderr, "scale: a width from 1 to %d\n", WIDEST), 2;
        scale(w, w, 1);
        return 0;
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
        char got[256];
        EACH(address(got, text, 0, 0, ""), fprintf(out, "address whole='%s'\n", got));
        EACH(address(got, text, 1, 0, ""), fprintf(out, "address reversed='%s'\n", got));
        EACH(address(got, "0123456789012345678901234567890123456789", 0, 0, ""), fprintf(out, "address forty_on_35='%s'\n", got));
        EACH(address(got, text, 0, 0, other), fprintf(out, "address once_then_another='%s'\n", got));
        EACH(address(got, text, 0, 1, other), fprintf(out, "address twice_then_another='%s'\n", got));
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
