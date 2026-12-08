/* experiments.c: the experiments of docs/THE_LAW.md, set up as reference/derive.py sets them up, run by the step in
 * src/step.
 *
 *   experiments            prints the lines of reference/OUTCOMES.txt
 *   experiments carriers   what a word would drop or have to hold: the lines of reference/CARRIERS.txt
 *   experiments time       experiment 3 measured: the time for a step with a thousand to a million contacts
 *   experiments wide       experiment 10, proposed: a wide boundary, the lines of reference/WIDE.txt
 *   experiments return     experiment 11, proposed: the return, the lines of reference/RETURN.txt
 *   experiments kept       experiment 11 with every count kept: the lines kept=back of reference/KEPT.txt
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
#include "navigator/navigator.h"
#include "places/places.h"
#include "pieces/pieces.h"
#include "step/step.h"
#include "store/store.h"

#include <stdbit.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void tick(Net *n, u32 r) { net_meet(n, r, net_come(n, r)); net_run(n); }

/* Where the lines go, and under `widths` the segments of the networks an experiment ran (reference/derive.py width). */
static FILE *out;
static int widths;
static u64 piles, segments, widest, rings;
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
    u32 i = 0, spaces = 0;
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
    u32 spaces = 0, i = 0, nw = 0, still = 0, deepest = 0, pile = 0;
    u64 kept = 0;
    fprintf(out, "carriers ");
    for (; line[i] && i < 48 && !(line[i] == ' ' && ++spaces == 3); i++) fputc(line[i], out);
    Wound *w = calloc(n->nrings + 1, sizeof *w);
    for (u32 r = 0; r < n->nrings; r++) {
        if (n->ring[r].world) continue;
        if (!n->ring[r].turns.n) { still++; continue; }
        if (names[0] == '%') snprintf(w[nw].name, sizeof w[nw].name, names + 1, r);
        else snprintf(w[nw].name, sizeof w[nw].name, "%c", names[r]);
        w[nw++].turns = n->ring[r].turns;
    }
    qsort(w, nw, sizeof *w, by_name);
    fprintf(out, " windings=");
    char digits[64];
    for (u32 j = 0; j < nw; j++) count_decimal(digits, sizeof digits, &w[j].turns), fprintf(out, "%s%s:%s", j ? "," : "", w[j].name, digits);
    if (still) fprintf(out, "%sstill:%u", nw ? "," : "", still);
    if (!nw && !still) fprintf(out, "-");
    free(w);
    for (u32 c = 0; c < n->ncontacts; c++)
        for (u32 j = 0; j < net_wiring(n, c).n; j++) deepest = net_reached(n, c, j).depth > deepest ? net_reached(n, c, j).depth : deepest;
    for (u32 r = 0; r < n->nrings; r++)
        for (u32 x = n->ring[r].base; x < n->ring[r].base + n->ring[r].len; x++) {
            net_settle(n, r, x - n->ring[r].base);  /* one wait a contact, so a pile is all one contact's counts */
            const Place *p = &n->place[x];
            const Wait *w = n->ring[r].wait;
            pile = p->lying > pile ? p->lying : pile, pile = p->stray > pile ? p->stray : pile, kept += (u64)p->lying + p->stray;
            for (u32 e = p->wait; e != NONE; e = w[e].next) pile = w[e].count > pile ? w[e].count : pile, kept += w[e].count;
        }
    fprintf(out, " deepest_width=%u pile_width=%u kept_width=%u\n", stdc_bit_width(deepest), stdc_bit_width(pile), stdc_bit_width(kept));
}

/* Experiment 1. Rings A and B are each moved one place a tick; each time A's brush comes to its place 0, one count leaves for B by
 * a contact that starts on B's place 0 at depth one. Only that contact lands on B, so what waits on B is its waiting. */
static void two_rings(u32 dA, u32 dB) {
    const u32 turns = 600;
    Net n;
    net_init(&n, 1);
    u32 B = net_ring(&n, dB, 0, 0), c = net_contact(&n, NONE, 0);
    net_reach(&n, c, B, 0, 1);
    for (u32 t = 0, a = 0; t < dA * turns; t++) {
        a = (a + 1) % dA;
        if (a == 0) net_send(&n, c, 1);
        tick(&n, B);
    }
    u32 deepest = 0, waiting = 0;
    for (u32 j = 0; j < net_wiring(&n, c).n; j++)
        if (net_reached(&n, c, j).depth > deepest) deepest = net_reached(&n, c, j).depth;
    for (u32 j = 0; j < dB; j++) waiting += net_waiting(&n, B, j);
    char line[128];
    snprintf(line, sizeof line, "two_rings %u %u turns=%u places=%u deepest=%u waiting=%u", dA, dB, turns, net_wiring(&n, c).n, deepest, waiting);
    report(&n, line, "B");
    gone(&n);
}

/* Experiment 2. Three rings of ten, each with one way out (its place 0) and nine rests. A feeder reaches every place of the next
 * ring once, in the order the brush comes to them. Learning is off. */
static u32 held(const Net *n, u32 r) {
    u32 s = 0;
    for (u32 j = 0; j < n->ring[r].len; j++) s += n->place[n->ring[r].base + j].lying;
    return s;
}

static void carry(u32 N) {
    const u32 d = 10;
    Net n;
    net_init(&n, 0);
    n.counting = 1;
    u32 R = net_ring(&n, d, 0, 0), S = net_ring(&n, d, 0, 0), T = net_ring(&n, d, 0, 0);
    u32 w = net_contact(&n, NONE, 0), r = net_contact(&n, R, 0), s = net_contact(&n, S, 0);
    for (u32 j = 0; j < d; j++) {
        net_reach(&n, w, R, (j + 1) % d, 1);
        net_reach(&n, r, S, (j + 1) % d, 1);
        net_reach(&n, s, T, (j + 1) % d, 1);
    }
    for (u32 k = 0; k < N; k++) net_send(&n, w, 1);
    u32 hR = held(&n, R), hS = held(&n, S), hT = held(&n, T), out = n.place[n.ring[T].base].out;
    char a[3][32], line[256];
    Count t = {0};
    for (u32 g = 0; g < 3; g++) net_arrivals(&t, &n, g), count_decimal(a[g], sizeof a[g], &t);
    count_free(&t);
    snprintf(line, sizeof line, "carry N=%u brushes=%u,%u,%u arrivals=%s,%s,%s held=%u,%u,%u total=%llu", N, n.ring[T].brush,
             n.ring[S].brush, n.ring[R].brush, a[R], a[S], a[T], hR, hS, hT,
             (unsigned long long)hR + hS + hT + (out == NONE ? 0 : n.passed[out]));
    report(&n, line, "RST");
    gone(&n);
}

/* Experiment 3. K rings of eight places, one contact a ring. Piles go through the first contact only (or, timed, through each in
 * turn). Reported: how many contacts had a depth changed, and how many depth changes there were. */
static void deposit_net(Net *n, u32 K) {
    net_init(n, 1);
    n->counting = 1;
    for (u32 i = 0; i < K; i++) net_reach(n, net_contact(n, NONE, 0), net_ring(n, 8, 0, 0), 0, 1);
}

static void deposit_counts(Net *n, u32 *changed, u64 *changes) {
    *changed = 0, *changes = 0;
    for (u32 c = 0; c < n->ncontacts; c++) *changed += net_wiring(n, c).changed > 0, *changes += net_wiring(n, c).changed;
}

static void deposit(u32 K) {
    const u32 steps = 1000;
    Net n;
    deposit_net(&n, K);
    for (u32 s = 0; s < steps; s++) net_send(&n, 0, 1);
    u32 changed;
    u64 changes;
    deposit_counts(&n, &changed, &changes);
    char line[128];
    snprintf(line, sizeof line, "deposit contacts=%u steps=%u contacts_changed=%u depth_changes=%llu", K, steps, changed,
             (unsigned long long)changes);
    report(&n, line, "%b%u");
    gone(&n);
}

static u64 now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (u64)t.tv_sec * 1000000000u + (u64)t.tv_nsec;
}

/* Experiment 3 timed. `one`: every pile through the first contact, as derived. `each`: pile s through contact s mod K, so that a
 * step's place and contact are cold once the state outgrows the cache. Three holds of each; the counts are reported beside. */
static void deposit_time(void) {
    const u32 steps = 1000000;
    for (u32 K = 1000; K <= 1000000; K *= 10) {
        for (u32 each = 0; each < 2; each++) {
            u64 ns[3];
            u32 changed = 0;
            u64 changes = 0;
            for (u32 hold = 0; hold < 3; hold++) {
                Net n;
                deposit_net(&n, K);
                u64 t0 = now_ns();
                for (u32 s = 0; s < steps; s++) net_send(&n, each ? s % K : 0, 1);
                ns[hold] = now_ns() - t0;
                deposit_counts(&n, &changed, &changes);
                gone(&n);
            }
            fprintf(out, "deposit_time through=%s contacts=%u steps=%u ns=%llu,%llu,%llu ns_per_step=%llu,%llu,%llu contacts_changed=%u "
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
typedef struct { Net n; u32 C, W, drive; } Clock;

static void clear(Clock *k) {           /* the counts that guessed a symbol are cleared in this experiment; in the law they wait */
    for (u32 j = 0; j < 256; j++) net_clear(&k->n, k->W, j);
}

static void strike(Clock *k) {          /* one count to the clock; what lies where its brush comes tries the boundary */
    Net *n = &k->n;
    net_send(n, k->drive, 1);
    u32 p = n->ring[k->C].brush, x = n->ring[k->C].base + p, m = n->place[x].lying;
    n->place[x].lying = 0;
    if (n->place[x].out == NONE) net_contact(n, k->C, p);
    u32 c = n->place[x].out;
    if (net_deal(n, c, m) == 0) n->place[x].lying += m;
    net_pend(n, c);
}

static void hear(Clock *k, unsigned char ch) {
    net_world_sets(&k->n, k->W, ch);
    clear(k);
    strike(k);
}

static void address(char *out, const char *text, u32 back, u32 twice, const char *then) {
    const u32 d = 35;
    Clock k;
    net_init(&k.n, 1);
    k.C = net_ring(&k.n, d, 0, 0);
    k.W = net_ring(&k.n, 256, 0, 1);
    k.drive = net_contact(&k.n, NONE, 0);
    for (u32 j = 0; j < d; j++) net_reach(&k.n, k.drive, k.C, (j + 1) % d, 1);
    const char *parts[3] = {text, twice ? text : NULL, *then ? then : NULL};
    for (u32 i = 0; i < 3; i++) {
        if (!parts[i]) continue;
        k.n.ring[k.C].brush = 0;
        k.n.npend = k.n.npool = 0;
        hear(&k, '^');                  /* the start mark */
        for (const char *ch = parts[i]; *ch; ch++) hear(&k, (unsigned char)*ch);
    }
    k.n.learn = 0;
    u32 L = (u32)strlen(*then ? then : text), o = 0;
    k.n.ring[k.C].brush = back ? (L + 1) % d : 0;
    for (u32 s = 0; s < L; s++) {
        u32 p = (k.n.ring[k.C].brush + (back ? d - 1 : 1)) % d, c = k.n.place[k.n.ring[k.C].base + p].out;
        k.n.ring[k.C].brush = p;
        u32 nl = c == NONE ? 0 : net_deal(&k.n, c, 1);
        for (u32 e = 0; e < nl; e++) out[o++] = (char)k.n.core[0].landed[e].at;
        if (!nl) out[o++] = '_';
        clear(&k);
    }
    out[o] = 0;
    gone(&k.n);
}

/* Experiment 11, proposed: the return (reference/derive.py navigate; src/navigator). Experiment 4's clock of d places with the
 * experimenter's hands taken away: each symbol heard or written moves it one place, and the place it comes to takes a contact
 * reaching the symbol heard next, so a place holds the passage's next unit. A script is what the world does: a symbol it sets, or
 * NAV_TURN, where it lets the brush go: no symbol, so the clock does not move and nothing is judged. Beside its brush stand the
 * navigators, each walking the clock in its hand on its own clock; the entered one's landing is what she writes, and she stops at a line's end. A
 * walk reads what lies on a place (the symbol whose count the clock left there last, replaced each lap); with `reach` (set aside)
 * it reads the place's reach instead. The navigators run where the card is, the clock where the step runs; the units of the
 * clock's places cross between them. */
typedef struct { Clock k; Navs v; u32 d, navigators, reach, left[128], full[128], lent, lentat; u64 lying[NAV_TURN + 1], heard; } Return;
static u32 kept;   /* every count kept (reference/KEPT.txt, kept=back): `full` the clock places a count lies on, `lying` the counts
                    * gone on to lie at their symbols, `lent` her count lent from place `lentat`, `heard` the symbols heard */
typedef struct { u32 s[2048], n; } Script;

static void put(Script *s, u32 x) {
    if (s->n == sizeof s->s / sizeof *s->s) { fputs("experiments: a script too long\n", stderr); exit(1); }
    s->s[s->n++] = x;
}

static void say(Script *s, const char *t) {
    for (; *t; t++) put(s, (unsigned char)*t);
}

static void units(Return *r) {          /* what lies on each place of the clock, or what it reaches (its deepest, the first among equals) */
    Net *n = &r->k.n;
    for (u32 q = 0; q < r->d; q++) {
        if (!r->reach) {
            r->v.unit[q] = r->left[q] == NAV_NONE ? NAV_NONE : nav_symbol(&r->v, r->left[q]);
            continue;
        }
        u32 c = n->place[n->ring[r->k.C].base + q].out, best = NONE, deepest = 0, m = c == NONE ? 0 : net_wiring(n, c).n;
        for (u32 j = 0; j < m; j++) {
            Reach h = net_reached(n, c, j);
            if (best == NONE || h.depth > deepest) best = h.at, deepest = h.depth;
        }
        r->v.unit[q] = best == NONE ? NAV_NONE : nav_symbol(&r->v, best);
    }
}

/* With every count kept: the world's next arrival sends her lent count back to the place it was read from, right, wrong or let go;
 * a symbol heard brings one count, which lies on the clock place it comes to, and what lay there a lap goes on to lie at its
 * symbol; a symbol she writes is her lent count, moved there. */
static void keep(Return *r, u32 x, u32 before, u32 learn) {
    if (r->lent != NAV_NONE && (learn || x == NAV_TURN)) r->full[r->lentat] = 1, r->lent = NAV_NONE;
    if (x == NAV_TURN) return;
    if (r->full[before]) r->lying[r->left[before]]++;
    if (learn) r->heard++;
    else if (r->lent == x) r->lent = NAV_NONE;
    else { fputs("experiments: she wrote a count not lent\n", stderr); exit(1); }
    r->full[before] = 1;
}

/* The entered navigator's landing is the count lying on the place it read, lent; a place holding none lends none. The ledger
 * (counts on places, at symbols, lent) equals the symbols heard. */
static void lend(Return *r) {
    u32 x = nav_entered(&r->v), q = r->v.entry[2];
    if (x != NAV_NONE && r->full[q]) r->full[q] = 0, r->lent = x, r->lentat = q;
    u64 all = r->lent != NAV_NONE;
    for (u32 j = 0; j < r->d; j++) all += r->full[j];
    for (u32 j = 0; j <= NAV_TURN; j++) all += r->lying[j];
    if (all != r->heard) { fputs("experiments: a count lost or made\n", stderr); exit(1); }
}

static void arrive(Return *r, u32 x, u32 learn) {
    Net *n = &r->k.n;
    u32 before = n->ring[r->k.C].brush;   /* at a turn: the place the next symbol will take */
    if (x != NAV_TURN) {
        if (learn) {
            net_world_sets(n, r->k.W, x);
            if (r->navigators) nav_judge(&r->v, x);
        }
        clear(&r->k);
        before = n->ring[r->k.C].brush;
        if (kept) keep(r, x, before, learn);
        r->left[before] = x;
        if (learn) strike(&r->k);
        else n->ring[r->k.C].brush = before + 1 == r->d ? 0 : before + 1;
    }
    else if (kept) keep(r, x, before, learn);
    if (!r->navigators) return;
    units(r);
    nav_arrive(&r->v, x, before, learn);
    if (kept) lend(r);
}

static void navigate(Return *r, char *wrote, const Script *s, u32 navigators, u32 meet, u32 d, u32 reach, u32 most) {
    r->d = d, r->navigators = navigators, r->reach = reach;
    for (u32 q = 0; q < d; q++) r->left[q] = NAV_NONE, r->full[q] = 0;
    memset(r->lying, 0, sizeof r->lying), r->heard = 0, r->lent = NAV_NONE;
    net_init(&r->k.n, 1);
    r->k.C = net_ring(&r->k.n, d, 0, 0);
    r->k.W = net_ring(&r->k.n, 256, 0, 1);
    r->k.drive = net_contact(&r->k.n, NONE, 0);
    for (u32 j = 0; j < d; j++) net_reach(&r->k.n, r->k.drive, r->k.C, (j + 1) % d, 1);
    nav_init(&r->v, 32, 128, d, meet, net_card);   /* room for 32 symbols and 128 roads: these lines meet 27 and 100 */
    for (u32 i = 0; i < s->n; i++) arrive(r, s->s[i], 1);
    u32 o = 0, x;
    while (o < most && (!o || wrote[o - 1] != '\n') && navigators && (x = nav_entered(&r->v)) != NAV_NONE)
        if (kept && r->lent == NAV_NONE) break;   /* the place it read held no count */
        else wrote[o++] = (char)x, arrive(r, x, 0);
    wrote[o] = 0;
    nav_home(&r->v);
}

static void returned(Return *r) {
    nav_free(&r->v);
    gone(&r->k.n);
}

static void said(char *s) {             /* a line's end shown as / */
    for (; *s; s++) *s = *s == '\n' ? '/' : *s;
}

static const char *shown(u32 x, char *one) {   /* a symbol as the reference prints it */
    if (x == NAV_TURN) return "turn";
    one[0] = x == '\n' ? '/' : (char)x, one[1] = 0;
    return one;
}

static void reversed(char *to, const char *w, u32 back) {
    u32 L = (u32)strlen(w);
    for (u32 j = 0; j < L; j++) to[j] = back ? w[L - 1 - j] : w[j];
    to[L] = 0;
}

static const char *const items[12] = {"cat", "dog", "sun", "map", "hen", "rib", "fox", "jug", "kelp", "wand", "bird", "plum"};
static const char *const unseen[10] = {"vex", "quiz", "yak", "zeb", "glow", "nib", "tusk", "drop", "whisk", "q"};

/* The ten unseen items after `lines` heard `times` times, each with `head` before it, then the world letting go: how many are
 * written whole, forward or reversed, and what she wrote. */
static u32 tens(char *wrote, size_t room, const Script *lines, u32 times, const char *head, u32 back, u32 navs, u32 meet, u32 d,
                u32 reach) {
    static Script s;
    char one[64], want[64];
    u32 whole = 0, at = 0;
    Return r;
    for (u32 i = 0; i < 10; i++) {
        s.n = 0;
        for (u32 t = 0; t < times; t++)
            for (u32 j = 0; j < lines->n; j++) put(&s, lines->s[j]);
        say(&s, head), say(&s, unseen[i]), put(&s, NAV_TURN);
        navigate(&r, one, &s, navs, meet, d, reach, 12), returned(&r);
        reversed(want, unseen[i], back), strcat(want, "\n");
        whole += !strcmp(one, want);
        at += (u32)snprintf(wrote + at, room - at, i ? " %s" : "%s", one);
    }
    said(wrote);
    return whole;
}

static void returns(void) {
    static Script lines, unbroken, s;
    char wrote[2048], one[64], want[64], a[8], b[8];
    Return r;
    for (u32 back = 0; back < 2; back++) {
        const char *kind = back ? "reverse" : "copy";
        lines.n = unbroken.n = 0;
        for (u32 i = 0; i < 12; i++) {
            reversed(want, items[i], back);
            say(&lines, items[i]), put(&lines, NAV_TURN), say(&lines, want), say(&lines, "\n");
            say(&unbroken, items[i]), say(&unbroken, want), say(&unbroken, "\n");
        }
        static const char *const label[4] = {"navigators", "clock_alone", "unbroken", "no_meeting"};
        for (u32 m = 0; m < 4; m++) {
            u32 whole = tens(wrote, sizeof wrote, m == 2 ? &unbroken : &lines, 1, "", back, m != 1, m != 3, 64, 0);
            fprintf(out, "return %s %s whole=%u/10 wrote=%s\n", kind, label[m], whole, wrote);
        }
        s = lines, say(&s, unseen[0]), put(&s, NAV_TURN);
        navigate(&r, one, &s, 1, 1, 64, 0, 12);
        Navs *v = &r.v;
        u32 best = NAV_NONE, next = 0;
        for (u32 j = 0; j < v->lanes; j++)
            if (v->depth[j] > 1 && (best == NAV_NONE || v->depth[j] > v->depth[best])) best = j;
        for (u32 j = 0; j < v->lanes; j++)
            if (j != best && v->depth[j] > 1 && v->depth[j] > next) next = v->depth[j];
        u32 l = (best >> 2) % v->nl;   /* a symbol, or a road shown as its two symbols in brackets */
        char mark[24];
        if (l < v->k) snprintf(mark, sizeof mark, "%s", shown(v->sym[l], b));
        else snprintf(mark, sizeof mark, "[%s%s]", shown(v->sym[v->roads[2 * (l - v->k)]], b), shown(v->sym[v->roads[2 * (l - v->k) + 1]], a));
        fprintf(out, "return %s deepest=(%s %s %s%s%s) depth=%u next_depth=%u moved=", kind, shown(v->sym[(best >> 2) / v->nl >> 1], a),
                mark, best & 1 ? "back" : "on", best >> 1 & 1 ? " inner" : "", nav_moved(best, v->nl) ? " moved" : "", v->depth[best],
                next);
        u32 moves = 0;
        for (u32 u = 0; u <= v->k; u++) {   /* the symbols in the order met, then the meeting */
            if (u < v->k && u >= v->nseen) continue;
            u32 to = v->to[(u64)best * (v->k + 1) + u];
            if (to == NAV_NONE || to == u) continue;
            fprintf(out, moves++ ? " (%s,%s)" : "(%s,%s)", u == v->k ? "meet" : shown(v->sym[u], a), shown(v->sym[to], b));
        }
        fprintf(out, moves ? "\n" : "-\n");
        returned(&r);
        u32 whole = 0, at = 0;
        for (u32 i = 0; i < 10; i++) {   /* the boundary hears no turn: nothing is set there */
            Net n;
            net_init(&n, 1);
            u32 W = net_ring(&n, 256, 0, 1), got[64], L = (u32)strlen(unseen[i]);
            for (u32 j = 0; j < lines.n; j++)
                if (lines.s[j] != NAV_TURN) net_hear(&n, W, lines.s[j]);
            for (const char *ch = unseen[i]; *ch; ch++) net_hear(&n, W, (unsigned char)*ch);
            u32 w = net_write(&n, W, got, L + 1);
            for (u32 j = 0; j < w; j++) one[j] = (char)got[j];
            one[w] = 0;
            gone(&n);
            reversed(want, unseen[i], back), strcat(want, "\n");
            whole += !strcmp(one, want);
            at += (u32)snprintf(wrote + at, sizeof wrote - at, i ? " %s" : "%s", one);
        }
        said(wrote);
        fprintf(out, "return %s boundary_alone whole=%u/10 wrote=%s\n", kind, whole, wrote);
        static const u32 clocks[2] = {64, 97};
        for (u32 reach = 0; reach < 2; reach++)   /* heard again, on a clock sharing a factor with the lines' 92 symbols and on */
            for (u32 c = 0; c < 2; c++)           /* one coprime to them; reading what lies, then the place's reach (set aside) */
                for (u32 times = 2; times <= (reach ? 4u : 8u); times *= 2) {
                    whole = tens(wrote, sizeof wrote, &lines, times, "", back, 1, 1, clocks[c], reach);
                    fprintf(out, "return %s heard_%u_times clock=%u%s whole=%u/10 wrote=%s\n", kind, times, clocks[c],
                            reach ? " reach" : "", whole, wrote);
                }
    }
    lines.n = 0;
    for (u32 i = 0; i < 12; i++) {
        reversed(want, items[i], i % 2);
        say(&lines, i % 2 ? "r:" : "c:"), say(&lines, items[i]), put(&lines, NAV_TURN), say(&lines, want), say(&lines, "\n");
    }
    for (u32 back = 0; back < 2; back++) {
        u32 whole = tens(wrote, sizeof wrote, &lines, 1, back ? "r:" : "c:", back, 1, 1, 64, 0);
        fprintf(out, "return mixed_%s whole=%u/10 wrote=%s\n", back ? "r" : "c", whole, wrote);
    }
}

static u32 split(char *s, char **part) {   /* the pieces of s between spaces, empty ones too, at most 32 */
    u32 n = 0;
    for (part[n++] = s; *s && n < 32; s++)
        if (*s == ' ') *s = 0, part[n++] = s + 1;
    return n;
}

/* Experiment 11 on the older engine's lowercase moves (reference/MOVES.tsv; reference/derive.py, moves): twenty-four lines of copies
 * and reversals on digits, alternating, their items two to seven digits of pi taken in turn, each a move's name and its item, the
 * world letting go, and the item moved after a space; then a row's prompt and the world letting go. Walks read what lies on the
 * clock's places, then their reach (set aside). */
static void moves(void) {
    static const char pi[] = "314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651";
    static char row[64][3][64];
    static Script lines, s;
    char line[256], wrote[64][24], all[2048], item[8];
    u32 at = 0, rows = 0;
    for (u32 i = 0; i < 24; i++) {
        u32 L = 2 + i % 6;
        say(&lines, i % 2 ? "reverse" : "copy");
        for (u32 j = 0; j < L; j++) snprintf(item, sizeof item, " %c", pi[at + j]), say(&lines, item);
        put(&lines, NAV_TURN);
        for (u32 j = 0; j < L; j++) snprintf(item, sizeof item, " %c", pi[at + (i % 2 ? L - 1 - j : j)]), say(&lines, item);
        say(&lines, "\n"), at += L;
    }
    FILE *f = fopen("reference/MOVES.tsv", "r");
    if (!f) { fputs("experiments: no reference/MOVES.tsv (run from the repository's root)\n", stderr); exit(1); }
    while (rows < 64 && fgets(line, sizeof line, f)) {
        char *tab = strchr(line, '\t'), *tab2 = tab ? strchr(tab + 1, '\t') : NULL;
        if (!tab2) continue;
        *tab = *tab2 = 0, tab2[1 + strcspn(tab2 + 1, "\n")] = 0;
        snprintf(row[rows][0], 64, "%s", line), snprintf(row[rows][1], 64, "%s", tab + 1), snprintf(row[rows][2], 64, "%s", tab2 + 1);
        rows++;
    }
    fclose(f);
    Return r;
    for (u32 reach = 0; reach < 2 - kept; reach++)
        for (u32 back = 0; back < 2; back++) {
            const char *kind = back ? ":reverse-" : ":copy-";
            u32 whole = 0, right = 0, total = 0, n = 0, o = 0;
            for (u32 i = 0; i < rows; i++) {
                if (!strstr(row[i][0], kind)) continue;
                s = lines, say(&s, row[i][1]), put(&s, NAV_TURN);
                navigate(&r, wrote[n], &s, 1, 1, 64, reach, 16), returned(&r);
                char want[80], mine[24], ref[64], *p[32], *q[32];
                snprintf(want, sizeof want, " %s\n", row[i][2]);
                whole += !strcmp(wrote[n], want);
                snprintf(mine, sizeof mine, "%s", wrote[n][0] ? wrote[n] + 1 : ""), mine[strcspn(mine, "\n")] = 0;
                if (wrote[n][0] == '\n') mine[0] = 0;
                snprintf(ref, sizeof ref, "%s", row[i][2]);
                u32 a = split(mine, p), b = split(ref, q);
                for (u32 j = 0; j < a && j < b; j++) right += !strcmp(p[j], q[j]);
                total += b;
                o += (u32)snprintf(all + o, sizeof all - o, n ? "|%s" : "%s", wrote[n]);
                n++;
            }
            said(all);
            fprintf(out, "return moves %s%s whole=%u/%u items=%u/%u wrote=%s\n", back ? "reverse" : "copy",
                    reach ? " reach" : kept ? " kept=back" : "", whole, n, right, total, all);
        }
}

/* Experiment 11 with every count kept (reference/KEPT.txt, the lines kept=back): the lines of `returns` heard once, twice, four and
 * eight times, heard mixed, and the panel of `moves`. */
static void keeps(void) {
    static Script lines;
    char wrote[2048], want[64];
    kept = 1;
    for (u32 back = 0; back < 2; back++) {
        lines.n = 0;
        for (u32 i = 0; i < 12; i++)
            reversed(want, items[i], back), say(&lines, items[i]), put(&lines, NAV_TURN), say(&lines, want), say(&lines, "\n");
        for (u32 times = 1; times <= 8; times *= 2) {
            u32 whole = tens(wrote, sizeof wrote, &lines, times, "", back, 1, 1, 64, 0);
            fprintf(out, "return %s kept=back heard_%u whole=%u/10 wrote=%s\n", back ? "reverse" : "copy", times, whole, wrote);
        }
    }
    lines.n = 0;
    for (u32 i = 0; i < 12; i++) {
        reversed(want, items[i], i % 2);
        say(&lines, i % 2 ? "r:" : "c:"), say(&lines, items[i]), put(&lines, NAV_TURN), say(&lines, want), say(&lines, "\n");
    }
    for (u32 back = 0; back < 2; back++) {
        u32 whole = tens(wrote, sizeof wrote, &lines, 1, back ? "r:" : "c:", back, 1, 1, 64, 0);
        fprintf(out, "return mixed_%s kept=back whole=%u/10 wrote=%s\n", back ? "r" : "c", whole, wrote);
    }
    moves();
    kept = 0;
}

/* Experiment 5. Rings in a loop, each moved one place a tick, each with one way out (its place 0) whose contact starts on the next
 * ring's place 0. One count is put on the first ring's place 0. Returned: the counts passed by each way out in the last half. */
static void loop(const u32 *ds, u32 nr, const u32 *offs, u32 learn, u32 *got) {
    const u32 ticks = 2000;
    Net n;
    net_init(&n, learn);
    n.counting = 1;
    u32 half[8] = {0};
    for (u32 i = 0; i < nr; i++) net_ring(&n, ds[i], offs[i], 0);
    for (u32 i = 0; i < nr; i++) net_reach(&n, net_contact(&n, i, 0), (i + 1) % nr, 0, 1);
    n.place[n.ring[0].base].lying += 1;
    for (u32 t = 0; t < ticks; t++) {
        if (t == ticks / 2)
            for (u32 i = 0; i < nr; i++) half[i] = (u32)n.passed[i];
        for (u32 i = 0; i < nr; i++) tick(&n, i);
    }
    for (u32 i = 0; i < nr; i++) got[i] = (u32)n.passed[i] - half[i];
    gone(&n);
}

static void loops(const u32 *ds, u32 nr) {
    u32 offs[8] = {0}, got[8], laps[512], nlaps = 0, starts = 0, holds = 0;
    for (;;) {
        starts++;
        loop(ds, nr, offs, 1, got);
        u32 lo = got[0], hi = got[0];
        for (u32 i = 1; i < nr; i++) lo = got[i] < lo ? got[i] : lo, hi = got[i] > hi ? got[i] : hi;
        if (lo > 0) {
            holds++;
            u32 j = 0;
            while (j < nlaps && laps[j] < hi) j++;
            if (j == nlaps || laps[j] != hi) { memmove(&laps[j + 1], &laps[j], (nlaps - j) * sizeof *laps); laps[j] = hi; nlaps++; }
        }
        u32 i = nr;                     /* the next start: the later rings' offsets, the last turning fastest */
        while (--i > 0 && ++offs[i] == ds[i]) offs[i] = 0;
        if (i == 0) break;
    }
    u32 zero[8] = {0};
    loop(ds, nr, zero, 0, got);
    fprintf(out, "loop ");
    for (u32 i = 0; i < nr; i++) fprintf(out, i ? ",%u" : "%u", ds[i]);
    fprintf(out, " starts=%u holds=%u passes_in_1000_ticks=", starts, holds);
    for (u32 j = 0; j < nlaps; j++) fprintf(out, j ? ",%u" : "%u", laps[j]);
    fprintf(out, "%s learning_off=%u\n", nlaps ? "" : "-", got[0]);
}

/* Experiment 6. One contact and the boundary alone. The contact starts reaching "a", which the world never says, at depth one.
 * Each turn the experimenter sends a pile through it; its counts land on the boundary and the world sets the brush on the
 * script's next symbol, which judges them. The boundary's places are rests here. Reported: her counts met at once (landed on the
 * symbol the world came to) of those sent, the places the contact reaches with their depths in its order, and the symbol her
 * first count would set if the world let the brush go. */
static void boundary(const char *script, u32 pile) {
    Net n;
    net_init(&n, 1);
    u32 W = net_ring(&n, 256, 0, 1), c = net_contact(&n, NONE, 0), met = 0, sent = 0;
    net_reach(&n, c, W, 'a', 1);
    for (const char *ch = script; *ch; ch++, sent += pile) {
        net_send(&n, c, pile);
        const Pending *p = n.npend ? &n.pend[n.npend - 1] : NULL;
        for (u32 e = 0; p && e < p->n; e++)
            if (n.pool[p->from + e].at == (unsigned char)*ch) met += n.pool[p->from + e].count;
        net_world_sets(&n, W, (unsigned char)*ch);
    }
    Wiring k = net_wiring(&n, c);
    fprintf(out, "boundary script=%s pile=%u met=%u sent=%u reach=", script, pile, met, sent);
    for (u32 j = 0; j < k.n; j++) fprintf(out, j ? ",%c:%u" : "%c:%u", (char)net_reached(&n, c, j).at, net_reached(&n, c, j).depth);
    fprintf(out, "%s writes=%c\n", k.n ? "" : "-", k.n ? (char)net_reached(&n, c, net_next(&n, c)).at : '_');
    gone(&n);
}

/* Experiment 7. A ring of d places and one contact that reaches each of them at depth one, in the order the brush comes to them. A
 * pile of one count goes through it each turn, and nothing else moves the ring. Reported: the places it still reaches, their least
 * and greatest depth, and the counts that landed where the brush did not come. */
static void in_step(u32 d) {
    const u32 laps = 50;
    Net n;
    net_init(&n, 1);
    u32 R = net_ring(&n, d, 0, 0), c = net_contact(&n, NONE, 0), off = 0, lo = UINT32_MAX, hi = 0;
    for (u32 j = 0; j < d; j++) net_reach(&n, c, R, (j + 1) % d, 1);
    for (u32 s = 0; s < d * laps; s++) {
        u32 at = net_reached(&n, c, net_next(&n, c)).at;
        net_send(&n, c, 1);
        off += at != n.ring[R].brush;
    }
    Wiring k = net_wiring(&n, c);
    for (u32 j = 0; j < k.n; j++) {
        u32 d = net_reached(&n, c, j).depth;
        lo = d < lo ? d : lo, hi = d > hi ? d : hi;
    }
    char line[128];
    snprintf(line, sizeof line, "in_step ring=%u sends=%u places=%u depths=%u..%u off_step=%u", d, d * laps, k.n, lo, hi, off);
    report(&n, line, "R");
    gone(&n);
}

/* Experiment 8. The boundary alone, with listening and writing as the page states them. She hears a string some times, then a
 * prompt, then writes. Reported: the symbols on which her counts were waiting when the world came (expected), the largest pile that
 * went on, the symbols holding a road and the deepest, the counts kept on places (one entered per symbol heard), and what she
 * writes. */
static void listen(const char *text, u32 times, const char *prompt, u32 most) {
    Net n;
    net_init(&n, 1);
    u32 W = net_ring(&n, 256, 0, 1), expected = 0, largest = 0, kept = 0, roads = 0, deepest = 0, wrote[64];
    for (u32 t = 0; t <= times; t++)
        for (const char *ch = t < times ? text : prompt; *ch; ch++) {
            u32 lying = n.place[n.ring[W].base + (unsigned char)*ch].lying, waiting = net_waiting(&n, W, (unsigned char)*ch);
            expected += waiting > 0;
            largest = lying + waiting + 1 > largest ? lying + waiting + 1 : largest;
            net_hear(&n, W, (unsigned char)*ch);
        }
    for (u32 j = 0; j < 256; j++) kept += n.place[n.ring[W].base + j].lying + net_waiting(&n, W, j);
    for (u32 c = 0; c < n.ncontacts; c++) {
        roads += net_wiring(&n, c).n > 0;
        for (u32 j = 0; j < net_wiring(&n, c).n; j++) deepest = net_reached(&n, c, j).depth > deepest ? net_reached(&n, c, j).depth : deepest;
    }
    u32 w = net_write(&n, W, wrote, most);
    char line[256];
    int at = snprintf(line, sizeof line, "listen heard='%s'x%u prompt='%s' expected=%u largest=%u roads=%u deepest=%u kept=%u wrote='",
                      text, times, prompt, expected, largest, roads, deepest, kept);
    for (u32 j = 0; j < w; j++) line[at++] = (char)wrote[j];
    line[at++] = '\'', line[at] = 0;
    report(&n, line, "W");
    gone(&n);
}

/* Experiment 9. The boundary alone hears "abcdbe" four times, then a prompt, then writes: whether a symbol two back changes what
 * follows the last one. */
static void two_back(const char *prompt) {
    Net n;
    net_init(&n, 1);
    u32 W = net_ring(&n, 256, 0, 1), wrote[12];
    for (u32 t = 0; t < 4; t++)
        for (const char *ch = "abcdbe"; *ch; ch++) net_hear(&n, W, (unsigned char)*ch);
    for (const char *ch = prompt; *ch; ch++) net_hear(&n, W, (unsigned char)*ch);
    u32 w = net_write(&n, W, wrote, 12);
    fprintf(out, "two_back heard='abcdbe'x4 prompt='%s' wrote='", prompt);
    for (u32 j = 0; j < w; j++) fputc((int)wrote[j], out);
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

static void spread(Net *n, u32 c, const u32 *r, const u32 *at, u32 w) {
    u32 i = n->contact[c].ring, lo = 0, hi = w, rr[WIDEST], aa[WIDEST];
    if (i != NONE && scope[0] == 'o') lo = i, hi = i + 1;
    if (i != NONE && scope[0] == 'n') lo = i ? i - 1 : 0, hi = i + 2 < w ? i + 2 : w;
    for (u32 d = 0; d < w; d++) {               /* d receptors away; listed: every one alone, in order */
        u32 m = 0;
        for (u32 y = lo; y < hi; y++)
            if (i == NONE || !together ? d == 0 : y + d == i || y == i + d) rr[m] = r[y], aa[m++] = at[y];
        for (u32 j = 0; j < m && !together; j++) net_take(n, c, rr + j, aa + j, 1);
        if (m && together) net_take(n, c, rr, aa, m);
        if (i == NONE || !together) break;      /* listed: every place was taken at distance nought */
    }
}

static char frames[4][8][9];                    /* right, left, mirror, cross */

static void wide(u32 s, const char *name, u32 laps, const char *kind, const char *writing) {
    Net n;
    net_init(&n, 1);
    scope = kind;
    u32 r[8], at[8], heard = laps * 8 + 1, nf, wrote[64], size[8], fig = 0, on = 0, ahead = 0, held = 0;
    for (u32 i = 0; i < 8; i++) r[i] = net_ring(&n, 256, 0, 1);
    for (u32 t = 0; t < heard; t++) {
        for (u32 i = 0; i < 8; i++) at[i] = (unsigned char)frames[s][t % 8][i];
        net_frame(&n, r, at, 8, spread);
    }
    u64 piles = n.piles;
    if (writing[0] == 's') {
        Landing *f = malloc(8 * 8 * 256 * sizeof *f), *l = f;
        nf = net_write_superposed(&n, 8, f, size);
        for (u32 t = 0; t < nf; l += size[t++])
            for (u32 e = 0; e < size[t]; e++) {
                if (l[e].at != '#') continue;
                fig += l[e].count;
                on += frames[s][(t + 1) % 8][l[e].ring] == '#' ? l[e].count : 0;
                ahead += frames[s][(t + 2) % 8][l[e].ring] == '#' ? l[e].count : 0;
            }
        net_home(&n);
        for (u32 c = 0; c < n.ncontacts; c++) held += net_wiring(&n, c).held;
        fprintf(out, "wide %s laps=%u reach=%s dealt=%s writing=superposed figure_on_truth=%u/%u figure_a_frame_early=%u/%u frames=%u "
               "piles/frame=%llu/%u waiting=%u\n", name, laps, kind, together ? "together" : "listed", on, fig, ahead, fig, nf,
               (unsigned long long)piles, heard, held);
        free(f);
    } else {
        nf = net_write_frames(&n, r, 8, 8, writing[0] == 'm', wrote);
        u32 right = 0, whole = 0, roads = 0, places = 0;
        for (u32 t = 0; t < nf; t++) {
            u32 same = 0;
            for (u32 i = 0; i < 8; i++) same += wrote[t * 8 + i] == (unsigned char)frames[s][(t + 1) % 8][i];
            right += same, whole += same == 8;
        }
        for (u32 c = 0; c < n.ncontacts; c++) roads += net_wiring(&n, c).n > 0, places += net_wiring(&n, c).n;
        fprintf(out, "wide %s laps=%u reach=%s writing=%s right=%u/64 whole=%u/8 roads=%u places=%u piles/frame=%llu/%u wrote=", name, laps,
               kind, writing, right, whole, roads, places, (unsigned long long)piles, heard);
        for (u32 t = 0; t < nf && t < 3; t++)
            for (u32 i = 0; i < 8; i++) fprintf(out, "%s%c", t && !i ? "|" : "", wrote[t * 8 + i] == NONE ? '_' : (char)wrote[t * 8 + i]);
        fputc('\n', out);
    }
    gone(&n);
}

static void wides(void) {
    for (u32 t = 0; t < 8; t++)
        for (u32 j = 0; j < 8; j++) {
            frames[0][t][j] = j == t ? '#' : '.';
            frames[1][t][j] = j == (8 - t) % 8 ? '#' : '.';
            frames[2][t][j] = j == 7 - t ? '#' : '.';
            frames[3][t][j] = j == t || j == (8 - t) % 8 ? '#' : '.';
        }
    static const char *kinds[3] = {"own", "near", "all"}, *names[4] = {"right", "left", "mirror", "cross"};
    static const u32 first[3] = {0, 1, 3}, then[3] = {0, 2, 3};
    for (u32 s = 0; s < 3; s++)
        for (u32 k = 0; k < 3; k++) wide(first[s], names[first[s]], 4, kinds[k], "first"), wide(first[s], names[first[s]], 4, kinds[k], "most");
    for (together = 0; together < 2; together++)
        for (u32 s = 0; s < 3; s++)
            for (u32 k = 0; k < 3; k++) wide(then[s], names[then[s]], 8, kinds[k], "superposed");
}

/* How wide the step gets as the boundary widens (reference/SCALE.txt): a bar crossing w receptors, a grating moving over them. With a
 * width named (`scale W`, at most WIDEST), that width alone, and the time its frames took and its writing took, which no file holds. */
static void scale(u32 from, u32 to, int timed) {
    scope = "near", together = 0;
    static u32 r[WIDEST], at[WIDEST];
    for (u32 w = from; w <= to; w *= 2)
        for (u32 g = 0; g < 2; g++) {
            Net n;
            net_init(&n, 1);
            n.regions = 1;
            u32 period = g ? 8 : w, laps = g ? 4 : 2, size[8];
            for (u32 i = 0; i < w; i++) r[i] = net_ring(&n, 256, 0, 1);
            u64 t0 = now_ns();
            for (u32 t = 0; t < period * laps + 1; t++) {
                for (u32 j = 0; j < w; j++) at[j] = (g ? (j + t) % 4 < 2 : j == t % period) ? '#' : '.';
                net_frame(&n, r, at, w, spread);
            }
            u64 t1 = now_ns();
            Landing *f = malloc((size_t)8 * w * 256 * sizeof *f);
            net_write_superposed(&n, 8, f, size);
            u64 t2 = now_ns();
            fprintf(out, "scale %s receptors=%u laps=%u piles=%llu segments=%llu mean=%llu widest=%llu", g ? "grating" : "bar", w, laps,
                    (unsigned long long)n.piles, (unsigned long long)n.segments, (unsigned long long)(n.piles / n.segments),
                    (unsigned long long)n.widest);
            if (timed) {
                fprintf(out, " hear_ns=%llu write_ns=%llu ms:", (unsigned long long)(t1 - t0), (unsigned long long)(t2 - t1));
                for (u32 p = 0; p < NET_PHASES; p++) fprintf(out, "%s%s=%llu", p ? "," : "", net_phase[p], (unsigned long long)(n.spent[p] / 1000000));
            }
            fputc('\n', out);
            free(f);
            net_free(&n);
        }
}

/* Her state after the bar has crossed w receptors twice, to a store in `dir` and back (src/store): the octets it takes packed at
 * its widths against the words it is kept in, the time to write and read it, and whether the network read back writes the same
 * frames as the one that never stopped. Times are the drive's and no file holds them. */
static int stored(u32 w, const char *dir) {
    scope = "near", together = 0;
    static u32 r[WIDEST], at[WIDEST];
    char path[4096];
    snprintf(path, sizeof path, "%s/bar-%u.store", dir, w);
    Net n, back;
    net_init(&n, 1);
    n.regions = 1;
    for (u32 i = 0; i < w; i++) r[i] = net_ring(&n, 256, 0, 1);
    for (u32 t = 0; t < 2 * w + 1; t++) {
        for (u32 j = 0; j < w; j++) at[j] = j == t % w ? '#' : '.';
        net_frame(&n, r, at, w, spread);
    }
    u64 t0 = now_ns(), octets = net_store(&n, path), t1 = now_ns();
    net_load(&back, path);
    u64 t2 = now_ns(), words = 0, packed = 0;
    const char *why;
    Store *s = store_open(path, NULL, &why);
    if (!s) return fprintf(stderr, "store: %s: %s\n", path, why), 1;
    for (u32 j = 0, width, word; j < store_tensors(s); j++) {
        u64 k;
        store_tensor(s, j, &k, &width, &word);
        words += k * word / 8, packed += (k * width + 63) / 64 * 8;
    }
    store_end(s);
    Landing *f = malloc((size_t)16 * w * 256 * sizeof *f);
    u32 size[16], m = net_write_superposed(&n, 8, f, size), mb = net_write_superposed(&back, 8, f + (size_t)8 * w * 256, size + 8);
    u32 same = m == mb;
    for (u32 t = 0, e = 0; same && t < m; e += size[t], t++) {
        same = size[t] == size[8 + t];
        for (u32 i = 0; same && i < size[t]; i++) {
            const Landing *a = f + e + i, *b = f + (size_t)8 * w * 256 + e + i;
            same = a->ring == b->ring && a->at == b->at && a->count == b->count;
        }
    }
    fprintf(out, "store bar receptors=%u contacts=%u reaches=%u octets=%llu values=%llu words=%llu write_ns=%llu read_ns=%llu same=%u\n", w,
            n.ncontacts, n.nreach, (unsigned long long)octets, (unsigned long long)packed, (unsigned long long)words,
            (unsigned long long)(t1 - t0), (unsigned long long)(t2 - t1), same);
    free(f);
    net_free(&n), net_free(&back);
    return !same;
}

/* Experiment 12 (reference/PLACES.txt): a number's places on a ring located from what she heard, in radix seven written in letters. */
static const char seven[] = "qbwejoh";
static const char *const ways_named[PL_RW] = {"turn",       "back",       "scale",       "swept",       "last",
                                              "heads_turn", "heads_back", "heads_scale", "heads_swept", "heads_last",
                                              "encloses_arrivals", "encloses_meets", "follows_met_at"};

static void radix7(char *to, u32 v) {           /* v in the ring of seven's letters, the top place first */
    char d[16];
    u32 n = 0;
    do d[n++] = seven[v % 7], v /= 7;
    while (v);
    for (u32 i = 0; i < n; i++) to[i] = d[n - 1 - i];
    to[n] = 0;
}

static u32 apply(char o, u32 a, u32 b, u32 *v) { /* the world's answer, or nought where a difference would fall below nought */
    if (o == '-' && a < b) return 0;
    *v = o == '+' ? a + b : o == '-' ? a - b : a * b;
    return 1;
}

static void landmark_name(Places *s, u32 l, char *to) {   /* a symbol, or a road in brackets; a line's end shown as / */
    char one[4];
    if (l < s->k) {
        snprintf(to, 8, "%s", shown(s->sym[l], one));
        return;
    }
    char a[4], b[4];
    snprintf(a, sizeof a, "%s", shown(s->sym[s->roads[2 * (l - s->k)]], one));
    snprintf(b, sizeof b, "%s", shown(s->sym[s->roads[2 * (l - s->k) + 1]], one));
    snprintf(to, 16, "[%s%s]", a, b);
}

typedef struct { u32 agree, tried, way; char name[16]; } Heldway;

static int by_heldway(const void *x, const void *y) {
    const Heldway *a = x, *b = y;
    if (a->agree != b->agree) return a->agree > b->agree ? -1 : 1;
    int c = strcmp(a->name, b->name);
    if (c) return c;
    c = strcmp(ways_named[a->way], ways_named[b->way]);
    return c ? c : (a->tried > b->tried) - (a->tried < b->tried);
}

static int by_text(const void *x, const void *y) { return strcmp((const char *)x, (const char *)y); }

static int by_char(const void *x, const void *y) { return (int)*(const unsigned char *)x - (int)*(const unsigned char *)y; }

static u32 heldways(Places *s, Heldway *h) {      /* the landmarks tried under the step that hold a way */
    u32 n = 0;
    for (u32 l = 0; l < s->nl; l++) {
        u32 tried = 0;
        for (u32 rd = 0; s->step != PL_NONE && rd < PL_READS; rd++) tried += pl_tried(s, s->step, l, rd);
        if (!tried) continue;
        u32 w = pl_way_of(s, l);
        if (w == PL_NONE) continue;
        h[n].agree = pl_agreed(s, s->step, l, w), h[n].tried = pl_tried(s, s->step, l, pl_rw_reading(w)), h[n].way = w;
        landmark_name(s, l, h[n].name), n++;
    }
    qsort(h, n, sizeof *h, by_heldway);
    return n;
}

static const char *const kinds[6] = {"sum", "max", "asc", "span", "tally", "find"};
static const char letters[] = "acdfgiklmnprstuvxyz";   /* none of them the ring's */

static u32 spanned(char *to, u32 i, u32 a, u32 b, u32 n) {   /* "span('...')": n letters, the j-th letters[(a i + b j) mod 19] */
    u32 at = (u32)sprintf(to, "span('");
    for (u32 j = 0; j < n; j++) to[at++] = letters[(a * i + b * j) % 19];
    sprintf(to + at, "')");
    return n;
}

/* "sum(...)", "max(...)" or "asc(...)" in the ring of seven into `to`, the world's answer into `answer` ("[...]" in order for asc). */
static void listed_as(char *to, char *answer, u32 o, const u32 *xs, u32 n) {
    u32 at = (u32)sprintf(to, "%s(", kinds[o]), v = 0, s[4];
    char x[16];
    for (u32 j = 0; j < n; j++) {
        radix7(x, xs[j]);
        at += (u32)sprintf(to + at, "%s%s", j ? ", " : "", x);
        v = o ? (xs[j] > v ? xs[j] : v) : v + xs[j];
        u32 i = j;
        for (; i > 0 && s[i - 1] > xs[j]; i--) s[i] = s[i - 1];
        s[i] = xs[j];
    }
    sprintf(to + at, ")");
    if (o < 2) {
        radix7(answer, v);
        return;
    }
    at = (u32)sprintf(answer, "[");
    for (u32 j = 0; j < n; j++) radix7(x, s[j]), at += (u32)sprintf(answer + at, "%s%s", j ? ", " : "", x);
    sprintf(answer + at, "]");
}

/* "'...'.tally('x')": n letters of "acd", the j-th by (a + b j + j j mod m) mod 3, x the c-th; the count of x, into `answer`. */
static void tallied(char *to, char *answer, u32 a, u32 b, u32 m, u32 n, u32 c) {
    u32 at = (u32)sprintf(to, "'"), v = 0;
    for (u32 j = 0; j < n; j++) to[at] = "acd"[(a + b * j + j * j % m) % 3], v += to[at++] == "acd"[c];
    sprintf(to + at, "'.tally('%c')", "acd"[c]);
    radix7(answer, v);
}

/* "[...].find(x)" in the ring of seven: the n numbers xs, x the k-th; the first place x lies at, into `answer`. */
static void found(char *to, char *answer, const u32 *xs, u32 n, u32 k) {
    u32 at = (u32)sprintf(to, "["), i = 0;
    char x[16];
    for (u32 j = 0; j < n; j++) radix7(x, xs[j]), at += (u32)sprintf(to + at, "%s%s", j ? ", " : "", x);
    radix7(x, xs[k]), sprintf(to + at, "].find(%s)", x);
    while (xs[i] != xs[k]) i++;
    radix7(answer, i);
}

static void placed(Places *s, const u32 *script, u32 ns, const char *label, u32 writes, u32 (*held)[8][2], u32 (*lists)[4]) {
    static const char ops[3] = {'+', '-', '*'};
    char counts[9][24];
    for (u32 i = 0; i < ns; i++) pl_hear(s, script[i]);
    for (u32 o = 0; o < 9; o++) {
        char wrote[1024] = "", an[48], bn[16], want[56];
        u32 whole = 0, at = 0;
        for (u32 i = 0; i < 8; i++) {
            u32 v = 0, pr[96], n = 0, got[64];
            char text[96];
            if (o < 3) {
                u32 a = held[o][i][0], b = held[o][i][1];
                apply(ops[o], a, b, &v);
                radix7(an, a), radix7(bn, b);
                snprintf(text, sizeof text, "%s %c %s", an, ops[o], bn);
                radix7(an, v);
            } else if (o < 6)
                listed_as(text, an, o - 3, lists[i], 4);
            else if (o == 6)
                radix7(an, spanned(text, i, 7, 2, 21 + i));
            else if (o == 7)
                tallied(text, an, 2 * i, 1, 5, 15 + i, (i + 1) % 3);
            else {
                u32 xs[12], m = 8 + i % 5;
                for (u32 j = 0; j < m; j++) xs[j] = (5 + 13 * i + 17 * j) % 49;
                found(text, an, xs, m, 7 + i % (m - 7));
            }
            for (u32 j = 0; text[j]; j++) pr[n++] = (unsigned char)text[j];
            u32 m = pl_write(s, pr, n, got, 64);
            char w[72] = "";
            u32 wl = 0;
            if (m != PL_NONE)
                for (u32 j = 0; j < m; j++) w[wl++] = (char)got[j];
            w[wl] = 0;
            u32 lo = 0;
            while (w[lo] == '\n') lo++;
            while (wl > lo && w[wl - 1] == '\n') w[--wl] = 0;
            if (!w[lo]) snprintf(w, sizeof w, "-"), lo = 0;
            snprintf(want, sizeof want, " %s", an);
            whole += !strcmp(w + lo, want);
            at += (u32)snprintf(wrote + at, sizeof wrote - at, "%s%s", i ? "|" : "", w + lo);
        }
        snprintf(counts[o], sizeof counts[o], "%s%u/8", o < 3 ? (char[2]){ops[o], 0} : kinds[o - 3], whole);
        if (writes) fprintf(out, "places %s %s whole=%u/8 wrote=%s\n", label, o < 3 ? (char[2]){ops[o], 0} : kinds[o - 3], whole, wrote);
    }
    if (writes) return;
    Heldway h[64];
    u32 n = heldways(s, h);
    char names[64][24], list[512] = "";
    for (u32 i = 0; i < n; i++) snprintf(names[i], sizeof names[i], "%s=%s", h[i].name, ways_named[h[i].way]);
    qsort(names, n, sizeof *names, by_text);
    for (u32 i = 0, at = 0; i < n; i++) at += (u32)snprintf(list + at, sizeof list - at, "%s%s", i ? "," : "", names[i]);
    fprintf(out, "places %s ways=%s whole %s %s %s %s %s %s %s %s %s\n", label, n ? list : "-", counts[0], counts[1], counts[2],
            counts[3], counts[4], counts[5], counts[6], counts[7], counts[8]);
}

static void places_lines(void) {
    static const char ops[3] = {'+', '-', '*'};
    u32 lines[200][3], nlines = 0, held[3][8][2];
    for (u32 a = 0; a < 7; a++)
        for (u32 b = 0; b < 7; b++)
            for (u32 o = 0; o < 3; o++) {
                u32 v;
                if (apply(ops[o], a, b, &v)) lines[nlines][0] = a, lines[nlines][1] = o, lines[nlines][2] = b, nlines++;
            }
    for (u32 i = 0; i < 21; i++) {
        u32 a = 7 + (i * 17) % 42, b = 7 + (i * 23 + 5) % 42;
        for (u32 o = 0; o < 3; o++) {
            u32 v, fits = apply(ops[o], a, b, &v);
            lines[nlines][0] = fits ? a : b, lines[nlines][1] = o, lines[nlines][2] = fits ? b : a, nlines++;
        }
    }
    u32 lists[24][4], nlist[24], held_lists[8][4];
    for (u32 i = 0; i < 24; i++) {
        nlist[i] = 2 + i % 3;
        for (u32 j = 0; j < nlist[i]; j++) lists[i][j] = (5 + 11 * i + 19 * j) % 49;
    }
    for (u32 i = 0; i < 8; i++)
        for (u32 j = 0; j < 4; j++) held_lists[i][j] = 7 + (3 + 13 * i + 29 * j) % 42;
    u32 *script = malloc(2 * (nlines + 144) * 48 * sizeof *script), ns = 0;
    for (u32 t = 0; t < 2; t++) {
        for (u32 i = 0; i < nlines; i++) {
            char an[16], bn[16], vn[16], line[64];
            u32 v = 0;
            apply(ops[lines[i][1]], lines[i][0], lines[i][2], &v);
            radix7(an, lines[i][0]), radix7(bn, lines[i][2]), radix7(vn, v);
            snprintf(line, sizeof line, "%s %c %s", an, ops[lines[i][1]], bn);
            for (u32 j = 0; line[j]; j++) script[ns++] = (unsigned char)line[j];
            script[ns++] = PL_TURN;
            snprintf(line, sizeof line, " %s\n", vn);
            for (u32 j = 0; line[j]; j++) script[ns++] = (unsigned char)line[j];
        }
        for (u32 i = 0; i < 24; i++)
            for (u32 o = 0; o < 3; o++) {
                char line[64], vn[48];
                listed_as(line, vn, o, lists[i], nlist[i]);
                for (u32 j = 0; line[j]; j++) script[ns++] = (unsigned char)line[j];
                script[ns++] = PL_TURN;
                snprintf(line, sizeof line, " %s\n", vn);
                for (u32 j = 0; line[j]; j++) script[ns++] = (unsigned char)line[j];
            }
        for (u32 i = 0; i < 24; i++) {
            char line[64], vn[16];
            radix7(vn, spanned(line, i, 3, 5, 1 + i % 20));
            for (u32 j = 0; line[j]; j++) script[ns++] = (unsigned char)line[j];
            script[ns++] = PL_TURN;
            snprintf(line, sizeof line, " %s\n", vn);
            for (u32 j = 0; line[j]; j++) script[ns++] = (unsigned char)line[j];
        }
        for (u32 o = 0; o < 2; o++)
            for (u32 i = 0; i < 24; i++) {
                char line[64], vn[16];
                if (o == 0) tallied(line, vn, i, 1 + i % 2, 3, 3 + i % 10, i % 3);
                else {
                    u32 xs[6], m = 2 + i % 5;
                    for (u32 j = 0; j < m; j++) xs[j] = (3 + 7 * i + 11 * j) % 49;
                    found(line, vn, xs, m, (i * 5) % m);
                }
                for (u32 j = 0; line[j]; j++) script[ns++] = (unsigned char)line[j];
                script[ns++] = PL_TURN;
                snprintf(line, sizeof line, " %s\n", vn);
                for (u32 j = 0; line[j]; j++) script[ns++] = (unsigned char)line[j];
            }
    }
    for (u32 i = 0; i < 8; i++) {
        u32 a = 50 + 37 * i, b = 9 + 61 * i;
        held[0][i][0] = a, held[0][i][1] = b;
        held[1][i][0] = a >= b ? a : b, held[1][i][1] = a >= b ? b : a;
        held[2][i][0] = a, held[2][i][1] = 1 + i % 6;
    }
    Places P;
    pl_init(&P, 48, 640, PL_NONE, NULL, 0, net_card);
    char *body = NULL;
    size_t bsize = 0;
    FILE *keep = out;
    out = open_memstream(&body, &bsize);
    placed(&P, script, ns, "located", 1, held, held_lists);
    fclose(out), out = keep;
    char family[16], ring[260] = "", one[4], unit[4], stepname[4];
    u32 r[256];
    landmark_name(&P, P.cls, family);
    u32 n = pl_candidate(&P, P.step, r);
    for (u32 j = 0; j < n; j++) strcat(ring, shown(r[j], one));
    snprintf(unit, sizeof unit, "%s", shown(P.sym[P.unit], one)), snprintf(stepname, sizeof stepname, "%s", shown(P.sym[P.step], one));
    fprintf(out, "places ring=%s unit=%s step=%s family=%s class_at=%u ring_at=%u records=%u missed_by_candidate", ring, unit,
            stepname, family, P.at_class, P.at_ring, P.records);
    u32 cands[256], nc = 0;
    for (u32 g = 0; g < P.k; g++)
        if (pl_candidate(&P, g, r)) {
            u32 t = pl_tried(&P, g, P.cls, PL_SEPARATES), best = 0;
            for (u32 w = 0; w < PL_MOVES; w++)
                if (pl_agreed(&P, g, P.cls, w) > best) best = pl_agreed(&P, g, P.cls, w);
            fprintf(out, " %s=%u/%u", shown(P.sym[g], one), t - best, t), cands[nc++] = P.sym[g];
        }
    fputc('\n', out);
    Heldway h[64];
    u32 nh = heldways(&P, h);
    fputs("places ways", out);
    for (u32 i = 0; i < nh; i++) fprintf(out, " %s=%s %u/%u", h[i].name, ways_named[h[i].way], h[i].agree, h[i].tried);
    fputc('\n', out);
    fputs(body, out), free(body);
    u32 step = P.sym[P.step];
    pl_free(&P);
    for (u32 c = 0; c < nc; c++) {
        if (cands[c] == step) continue;
        char label[16];
        snprintf(label, sizeof label, "step=%s", shown(cands[c], one));
        pl_init(&P, 48, 640, cands[c], NULL, 0, net_card);
        placed(&P, script, ns, label, 0, held, held_lists);
        pl_free(&P);
    }
    u32 given[7];
    char sorted_[8];
    memcpy(sorted_, seven, 8);
    qsort(sorted_, 7, 1, by_char);
    for (u32 j = 0; j < 7; j++) given[j] = (unsigned char)sorted_[j];
    char label[24];
    snprintf(label, sizeof label, "given=%s", sorted_);
    pl_init(&P, 48, 640, PL_NONE, given, 7, net_card);
    placed(&P, script, ns, label, 0, held, held_lists);
    pl_free(&P);
    free(script);
}

/* Experiment 13 (reference/PIECES.txt): a line's pieces, keyed by the piece that starts their clause, in a made-up language. */
static const char *const pc_nouns[6][2] = {{"bim", "bima"}, {"dak", "daku"}, {"fep", "fepi"}, {"gol", "golo"}, {"hun", "huna"},
                                           {"jat", "jati"}};
static const char *const pc_own[6][3] = {{"ravi", "rav", "ravo"}, {"seli", "sel", "selo"}, {"tumi", "tum", "tumo"},
                                         {"ravi", "rav", "ravo"}, {"wexi", "wex", "wexo"}, {"seli", "sel", "selo"}};
static const char *const pc_on[6][2] = {{"kepi", "kep"}, {"lomi", "lom"}, {"kepi", "kep"}, {"nuri", "nur"}, {"lomi", "lom"},
                                        {"pazi", "paz"}};
static const char *const pc_dets[2][2] = {{"ko", "ta"}, {"mu", "ri"}}, *const pc_adjs[3] = {"vel", "zor", "quim"};
static const char *const pc_preps[2] = {"ad", "ib"};

typedef struct { char w[160], a[64]; } PcLine;

static void word(char *to, const char *x) { strcat(to, *to ? " " : ""), strcat(to, x); }

static void pc_phrase(char *to, u32 i, u32 n, u32 num) {   /* a determiner, an adjective on two of three pairs of lines, the noun */
    word(to, pc_dets[num][i % 2]);
    if ((i / 2) % 3) word(to, pc_adjs[(i / 6) % 3]);
    word(to, pc_nouns[n][num]);
}

static PcLine pc_agree(u32 i, u32 k) {
    PcLine L = {"", ""};
    u32 n = (5 * i) % 6, num = (i / 6) % 2;
    pc_phrase(L.w, i, n, num);
    for (u32 j = 0; j < k; j++) word(L.w, pc_preps[(i + j) % 2]), pc_phrase(L.w, i + 2 * j + 1, (n + 1 + 2 * j + i) % 6, (num + j + 1) % 2);
    word(L.a, pc_own[n][num]);
    return L;
}

static PcLine pc_tense(u32 i, u32 k) {
    PcLine A = pc_agree(i + 7, k), L = {"", ""};
    u32 n = (5 * (i + 7)) % 6, num = ((i + 7) / 6) % 2, t = i % 2;
    word(L.w, t ? "nu" : "pa"), word(L.w, A.w), word(L.a, t ? pc_own[n][num] : pc_own[n][2]);
    return L;
}

static PcLine pc_nest(u32 i, u32 k) {
    PcLine L = {"", ""};
    u32 ns[8][2];
    for (u32 j = 0; j <= k; j++) ns[j][0] = (5 * i + 3 * j) % 6, ns[j][1] = (i + j) % 2;
    pc_phrase(L.w, i, ns[0][0], ns[0][1]);
    for (u32 j = 1; j <= k; j++) word(L.w, "xe"), pc_phrase(L.w, i + j, ns[j][0], ns[j][1]);
    for (u32 j = k; j >= 1; j--) word(L.a, pc_on[ns[j][0]][ns[j][1]]);
    word(L.a, pc_own[ns[0][0]][ns[0][1]]);
    return L;
}

static PcLine pc_plural(u32 i, u32 n, u32 m) {   /* "plo", a singular phrase, its noun's verb on another, a singular phrase */
    PcLine L = {"", ""};
    word(L.w, "plo"), word(L.w, pc_dets[0][i % 2]), word(L.w, pc_nouns[n][0]), word(L.w, pc_on[n][0]);
    word(L.w, pc_dets[0][(i + 1) % 2]), word(L.w, pc_nouns[m][0]);
    word(L.a, pc_dets[1][i % 2]), word(L.a, pc_nouns[n][1]), word(L.a, pc_on[n][1]), word(L.a, pc_dets[1][(i + 1) % 2]);
    word(L.a, pc_nouns[m][1]);
    return L;
}

static int by_string(const void *x, const void *y) { return strcmp(*(char *const *)x, *(char *const *)y); }

static void pieced(const u32 *script, u32 ns, const char *label, u32 worn, u32 splitting, u32 cut, u32 writes, PcLine (*prompts)[8],
                   Pieces *keep) {
    static const char *const kinds[4] = {"agree", "tense", "nest", "plural"};
    Pieces P;
    pc_init(&P, 48, 4096, 1024, worn, splitting, cut, net_card);
    for (u32 i = 0; i < ns; i++) pc_hear(&P, script[i]);
    char counts[4][24];
    for (u32 o = 0; o < 4; o++) {
        char wrote[1024] = "";
        u32 whole = 0, at = 0;
        for (u32 i = 0; i < 8; i++) {
            u32 pr[160], n = 0, got[96];
            for (u32 j = 0; prompts[o][i].w[j]; j++) pr[n++] = (unsigned char)prompts[o][i].w[j];
            u32 m = pc_write(&P, pr, n, got, 96);
            char w[100] = "", want[72];
            u32 wl = 0;
            if (m != PC_NONE)
                for (u32 j = 0; j < m; j++) w[wl++] = (char)got[j];
            w[wl] = 0;
            u32 lo = 0;
            while (w[lo] == '\n') lo++;
            while (wl > lo && w[wl - 1] == '\n') w[--wl] = 0;
            if (!w[lo]) snprintf(w, sizeof w, "-"), lo = 0;
            snprintf(want, sizeof want, " %s", prompts[o][i].a);
            whole += !strcmp(w + lo, want);
            at += (u32)snprintf(wrote + at, sizeof wrote - at, "%s%s", i ? "|" : "", w + lo);
        }
        snprintf(counts[o], sizeof counts[o], "%s%u/8", kinds[o], whole);
        if (writes) fprintf(out, "pieces %s %s whole=%u/8 wrote=%s\n", label, kinds[o], whole, wrote);
    }
    if (!writes) fprintf(out, "pieces %s whole %s %s %s %s\n", label, counts[0], counts[1], counts[2], counts[3]);
    if (keep) *keep = P;
    else pc_free(&P);
}

static void pieces_lines(void) {
    PcLine lines[144], prompts[4][8];
    u32 nl = 0;
    for (u32 i = 0; i < 36; i++) {
        lines[nl++] = pc_agree(i, i % 3), lines[nl++] = pc_tense(i, i % 2), lines[nl++] = pc_nest(i, 1 + i % 2);
        lines[nl++] = pc_plural(i, i % 6, (i % 6 + 1 + (i / 6) % 3) % 6);
    }
    u32 *script = malloc(2 * 144 * 256 * sizeof *script), ns = 0;
    for (u32 t = 0; t < 2; t++)
        for (u32 i = 0; i < nl; i++) {
            for (u32 j = 0; lines[i].w[j]; j++) script[ns++] = (unsigned char)lines[i].w[j];
            script[ns++] = PC_TURN, script[ns++] = ' ';
            for (u32 j = 0; lines[i].a[j]; j++) script[ns++] = (unsigned char)lines[i].a[j];
            script[ns++] = '\n';
        }
    for (u32 i = 0; i < 8; i++) prompts[0][i] = pc_agree(40 + i, 3), prompts[1][i] = pc_tense(41 + i, 2), prompts[2][i] = pc_nest(43 + i, 3);
    u32 np = 0;
    for (u32 n = 0; n < 6; n++)
        for (u32 m = 0; m < 6 && np < 8; m++) {
            u32 heard = 0;
            for (u32 i = 0; i < 36; i++) heard |= i % 6 == n && (i % 6 + 1 + (i / 6) % 3) % 6 == m;
            if (!heard) prompts[3][np] = pc_plural(np, n, m), np++;
        }
    char *body = NULL;
    size_t bsize = 0;
    FILE *keep = out;
    out = open_memstream(&body, &bsize);
    Pieces P;
    pieced(script, ns, "heard", 0, 1, 0, 1, prompts, &P);
    fclose(out), out = keep;
    char text[64], *names[1024], one[4];
    u32 nn = 0, kept, contradicted;
    for (u32 x = 1; x < P.npieces; x++)
        if (pc_count(&P, x, 0) && pc_count(&P, x, 0) == pc_count(&P, x, 1)) {
            u32 t = pc_text(&P, x, text, 63);
            text[t] = 0, names[nn++] = strdup(text);
        }
    qsort(names, nn, sizeof *names, by_string);
    pc_keys(&P, &kept, &contradicted);
    fprintf(out, "pieces separator='%s' splitters=", shown(pc_separator(&P), one));
    for (u32 i = 0; i < nn; i++) fprintf(out, "%s%s", i ? "," : "", names[i]), free(names[i]);
    fprintf(out, " keys kept=%u contradicted=%u lines=%u\n", kept, contradicted, 2 * nl);
    nn = 0;
    for (u32 f = 1; f < P.npieces; f++) {
        u32 way = pc_way_of(&P, f);
        if (way == PC_NONE) continue;
        u32 t = pc_text(&P, f, text, 63);
        text[t] = 0;
        char row[128];
        snprintf(row, sizeof row, "%s=%s %u/%u", text, way == PC_EACH ? "each" : "slot", pc_count(&P, f, 3 + 2 * way),
                 pc_count(&P, f, 2 + 2 * way));
        names[nn++] = strdup(row);
    }
    qsort(names, nn, sizeof *names, by_string);
    fputs("pieces ways", out);
    for (u32 i = 0; i < nn; i++) fprintf(out, " %s", names[i]), free(names[i]);
    fputc('\n', out);
    fputs(body, out), free(body);
    pc_free(&P);
    pieced(script, ns, "worn", 1, 1, 0, 0, prompts, NULL);
    pieced(script, ns, "one_clause", 0, 0, 0, 0, prompts, NULL);
    pieced(script, ns, "second_symbol", 0, 1, 1, 0, prompts, NULL);
    free(script);
}

int main(int argc, char **argv) {
    out = stdout;
    if (argc > 1 && !strcmp(argv[1], "regions")) net_regions = 1, argc--, argv++;
    if (argc > 1 && !strncmp(argv[1], "cores", 5)) {      /* cores, or cores=N: the regions schedule split over the cores */
        net_regions = 1, net_crew = crew_open(argv[1][5] == '=' ? (u32)atoi(argv[1] + 6) : 0), argc--, argv++;
        fprintf(stderr, "cores=%u\n", crew_size(net_crew));
    }
    if (argc > 1 && !strncmp(argv[1], "card", 4)) {       /* card: the wiring on the card; card=here: on the processor standing in */
        const char *why = NULL;
        net_card = !strcmp(argv[1], "card=here") ? card_here() : card_open(&why);
        if (!net_card) return fprintf(stderr, "experiments: no card: %s\n", why), 2;
        card_load(net_card, "step", step_lanes), card_load(net_card, "navigator", navigator_lanes);
        card_load(net_card, "places", places_lanes), card_load(net_card, "pieces", pieces_lanes), argc--, argv++;
        fprintf(stderr, "card=%s\n", card_name(net_card));
    }
    if (argc > 1 && !strncmp(argv[1], "trip=", 5)) net_trip = argv[1] + 5, argc--, argv++; /* every network to a store and back */
    if (argc == 4 && !strcmp(argv[1], "store")) {
        u32 w = (u32)atoi(argv[2]);
        if (w < 1 || w > WIDEST) return fprintf(stderr, "store: a width from 1 to %u\n", WIDEST), 2;
        return stored(w, argv[3]);
    }
    if (argc == 2 && !strcmp(argv[1], "time")) { deposit_time(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "wide")) { wides(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "return")) { returns(), moves(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "kept")) { keeps(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "places")) { places_lines(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "pieces")) { pieces_lines(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "scale")) { scale(8, 32, 0); return 0; }
    if (argc == 3 && !strcmp(argv[1], "scale")) {
        u32 w = (u32)atoi(argv[2]);
        if (w < 1 || w > WIDEST) return fprintf(stderr, "scale: a width from 1 to %u\n", WIDEST), 2;
        scale(w, w, 1);
        return 0;
    }
    carriers_only = argc == 2 && !strcmp(argv[1], "carriers");
    widths = argc == 2 && !strcmp(argv[1], "widths");
    if (widths) net_regions = 1;
    static const u32 pairs[7][2] = {{6, 7}, {13, 7}, {9, 5}, {5, 5}, {5, 7}, {4, 6}, {7, 5}};
    for (u32 i = 0; i < 7; i++) EACH(two_rings(pairs[i][0], pairs[i][1]));
    static const u32 ns[6] = {7, 10, 99, 100, 347, 999};
    for (u32 i = 0; i < 6; i++) EACH(carry(ns[i]));
    for (u32 K = 10; K <= 1000; K *= 10) EACH(deposit(K));
    const char *text = "copy this string whole, please.", *other = "A SECOND STRING, AS LONG AS IT.";
    if (!carriers_only) {
        char got[256];
        EACH(address(got, text, 0, 0, ""), fprintf(out, "address whole='%s'\n", got));
        EACH(address(got, text, 1, 0, ""), fprintf(out, "address reversed='%s'\n", got));
        EACH(address(got, "0123456789012345678901234567890123456789", 0, 0, ""), fprintf(out, "address forty_on_35='%s'\n", got));
        EACH(address(got, text, 0, 0, other), fprintf(out, "address once_then_another='%s'\n", got));
        EACH(address(got, text, 0, 1, other), fprintf(out, "address twice_then_another='%s'\n", got));
        static const u32 l1[] = {7, 7, 7}, l2[] = {5, 5, 5}, l3[] = {10, 10}, l4[] = {6, 6, 6, 6}, l5[] = {5, 7, 9}, l6[] = {4, 6};
        EACH(loops(l1, 3)), EACH(loops(l2, 3)), EACH(loops(l3, 2)), EACH(loops(l4, 4)), EACH(loops(l5, 3)), EACH(loops(l6, 2));
        EACH(boundary("bbbbcccccccc", 1)), EACH(boundary("bbbbbbcccccc", 1)), EACH(boundary("bbbcbcbcbcbc", 2));
        EACH(boundary("bbcbbcbbcbbcbbcbbc", 1));
    }
    EACH(in_step(2)), EACH(in_step(7)), EACH(in_step(35));
    EACH(listen("ab", 4, "a", 24)), EACH(listen("abc", 3, "a", 24)), EACH(listen("abcb", 3, "a", 24));
    EACH(listen(text, 1, "c", 24)), EACH(listen(text, 2, "c", 24)), EACH(listen(text, 8, "c", (u32)strlen(text)));
    if (!carriers_only) EACH(two_back("ab")), EACH(two_back("db"));
    return 0;
}
