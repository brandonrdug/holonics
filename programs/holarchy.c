/* holarchy.c: the holarchy's lines (reference/HOLARCHY.txt, derived by reference/holarchy.py), and `holarchy books FILE N LEVELS
 * [kinds][-ahead]` (level 1's units in kinds, lent to its wave; level 1 lending down what it expects; one place on the cores):
 * the holarchy hears the first N symbols of FILE, shows where its bottom level cuts the
 * next stretch it has not heard, then writes after five prompts, from its top level and from its bottom level alone, each write
 * shown whole with its longest piece found anywhere in what she heard. */
#include "holarchy/holarchy.h"
#include "ring/ring.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static Crew *crew; /* the cores the hold tries its spans on: every core, or as many as `cores=K` names (1, the caller alone) */
static Card *card; /* or the card, asked for by `card` (`card=here`: the processor standing in for it) */
static bool hers;  /* `hers`: the counters' and the steps' states are hers to fix as she says, told whole then (src/simplex) */
static bool voiced; /* `voiced`: the class held tells the letters as she says from the bottom's wave (holarchy_voice) */
static bool unschooled; /* `unschooled`: the panel without the counters and the steps as knowers */
static bool sight;  /* `sight`: the rings and their forbidding saying are knowers of the letters too (rings_knower, rings_gate) */
static bool taught; /* `taught`: the panel's questions teach her as they are heard, as the world does (else holarchy_ask) */
static bool kept; /* `passage`: what a passage keeps told the letters by class, in place of the lendings (holarchy.h, Kept) */
static size_t stops[256], n_stops; /* `stops=32,46,10`: a trial, letters that close level 0's unit before and after them */
static bool wired; /* `wired`: wires between places in kinds, lent with the kinds (holarchy.h, Wires; with `kinded`, one place) */
static bool kinded, ahead; /* `kinded`: level 1's units in kinds, lent to its wave; `ahead`: level 1 lends down what it expects (one
                            * place, on the cores) */
static size_t asks, shown_n;                  /* `asks=N`: each name heard before a raster asked for N times after the panel */
static const char *asked_out, *shown_path;    /* `asked=OUT.pgm`; `shown=FILE:M`: M lines of FILE kept back, shown for a name */
static size_t tail;       /* `tail=N`: of a world heard as many places, the last N octets (from a line's start) are heard at one
                           * place after the rest, the knowers telling: there their junctions learn their trust */
static size_t places = 1; /* `places=P`: the world heard as P places at once, each its own stretch of it, the bottom level on the
                           * card when there is one */

static size_t now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

static size_t longest_heard(const unsigned char *corpus, size_t clen, const char *said, size_t n) {
    size_t best = 0;
    for (size_t i = 0; i < n; i++) {
        size_t k = best + 1;
        while (i + k <= n) {
            bool found = false;
            for (size_t j = 0; j + k <= clen && !found; j++)
                found = corpus[j] == (unsigned char)said[i] && memcmp(corpus + j, said + i, k) == 0;
            if (!found) break;
            best = k, k++;
        }
    }
    return best;
}

static char shown(size_t sym) { return sym == '\n' ? '/' : (sym >= 32 && sym < 127) ? (char)sym : ' '; }

/* log2(x) in parts of 2^16, x above nought: its places, then the fraction by squaring. */
static size_t log2_parts(size_t x) {
    size_t ip = 0;
    while (x >> (ip + 1)) ip++;
    size_t y = ip >= 31 ? x >> (ip - 31) : x << (31 - ip), frac = 0;
    for (size_t b = 0; b < 16; b++) {
        y = (y * y) >> 31;
        frac <<= 1;
        if (y >> 32) y >>= 1, frac |= 1;
    }
    return (ip << 16) | frac;
}

static void run_books(const char *path, size_t n, size_t levels, bool kinded, bool expects) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n + 400);
    size_t got = buf ? fread(buf, 1, n + 400, f) : 0;
    fclose(f);
    if (got < n) fprintf(stderr, "holarchy: short read of %s\n", path), exit(1);
    size_t ahead = got - n;

    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card), h.kinded = kinded && levels > 1, h.expects = expects && levels > 1;
    size_t t0 = now_ms(), tenth = n >= 10 ? n / 10 : n, wl = log2_parts((size_t)1 << 31) + ((size_t)1 << 16);
    size_t code0 = 0, heard0 = 0; /* level 0's bits, in parts of 2^16 */
    size_t code = 0, known = 0, fresh = 0; /* level 1's bits on the units it had heard before, in parts of 2^16; and the new ones */
    printf("holarchy books file=%s bytes=%zu levels=%zu\n", path, n, levels);
    for (size_t i = 0; i < n; i++) {
        size_t steps = h.n > 1 ? h.lv[1].m.steps : 0, s0 = h.lv[0].m.steps;
        holarchy_hear(&h, buf[i]);
        if (s0) {
            size_t f0 = h.lv[0].m.heard_flow;
            code0 += f0 ? wl - log2_parts(f0) : wl + ((size_t)8 << 16), heard0++;
        }
        if (h.n > 1 && h.lv[1].m.steps > steps && steps) {
            size_t fy = h.lv[1].m.heard_flow;
            if (fy) code += wl - log2_parts(fy), known++;
            else fresh++;
        }
        if ((i + 1) % tenth == 0 || i + 1 == n) {
            printf("  heard %zu:", i + 1);
            for (size_t k = 0; k < h.n; k++)
                printf(" L%zu(symbols=%zu units=%zu cuts=%zu)", k, h.lv[k].m.n_ports, h.lv[k].n_units, h.lv[k].cuts);
            printf(" L1 millibits a known unit=%zu known=%zu new=%zu", known ? ((code / known) * 1000u) >> 16 : 0, known, fresh);
            printf(" L0 millibits=%zu", heard0 ? ((code0 / heard0) * 1000u) >> 16 : 0);
            code = known = fresh = code0 = heard0 = 0;
            printf(" (%zu ms)\n", now_ms() - t0);
            fflush(stdout);
        }
    }

    if (h.kinded) { /* the kinds she found over level 1's units: how many, and the first members of the largest */
        const Kinds *k = &h.kinds;
        size_t *held = calloc(k->n + 1, sizeof *held), carried = 0, missed = 0;
        bool *seen = calloc(k->n + 1, sizeof *seen);
        for (size_t u = 0; u < k->n_units; u++) held[kinds_of(k, u)]++;
        for (size_t c = 0; c <= SPAN_PLACES && h.lv[1].m.n_lent_tubes >= SIMPLEX_TOLD; c++)
            carried += h.lv[1].m.lent_tubes[SIMPLEX_TOLD - 1][c].carried >> 16, missed += h.lv[1].m.lent_tubes[SIMPLEX_TOLD - 1][c].missed >> 16;
        printf("  kinds=%zu over %zu units, their ring %zu places; the second path's tube: carried %zu, missed %zu\n", k->n, k->n_units, k->reach, carried, missed);
        for (size_t r = 0; r < 24 && r < k->n; r++) {
            size_t best = k->n, part[64], in = 0;
            for (size_t c = 0; c < k->n; c++)
                if (!seen[c] && held[c] && (best == k->n || held[c] > held[best])) best = c;
            if (best == k->n) break;
            seen[best] = true;
            printf("    kind %zu (%zu units):", best, held[best]);
            for (size_t u = 0; u < k->n_units && in < 14; u++) {
                if (kinds_of(k, u) != best) continue;
                size_t m = holarchy_spell(&h, 0, u, part, 64);
                printf(" '");
                for (size_t i = 0; i < m && i < 64; i++) putchar(shown(part[i]));
                printf("'"), in++;
            }
            printf("\n");
        }
        free(held), free(seen);
    }

    /* Where the bottom level cuts a stretch it has not heard, learning it as it goes. */
    if (ahead) {
        char line[1024];
        size_t w = 0;
        for (size_t i = n; i < n + ahead && w + 2 < sizeof line; i++) {
            size_t before = h.lv[0].cuts;
            holarchy_hear(&h, buf[i]);
            if (h.lv[0].cuts > before) line[w++] = '|';
            line[w++] = shown(buf[i]);
        }
        line[w] = 0;
        printf("  cuts on unheard text:\n    %s\n", line);
    }

    const char *prompts[5] = {" said ", "I was ", " the ", "He ", "It was a "};
    bool lower = false;
    for (size_t i = 0; i < n && !lower; i++) lower = buf[i] >= 'a' && buf[i] <= 'z';
    enum { WRITE = 300 };
    for (size_t k = 0; k < 5; k++) {
        char pr[32] = {0};
        for (size_t i = 0; prompts[k][i]; i++) {
            char c = prompts[k][i];
            pr[i] = !lower && c >= 'a' && c <= 'z' ? (char)(c - 'a' + 'A') : c;
        }
        for (size_t way = 0; way < 2; way++) {
            holarchy_reset(&h); /* a new prompt: every wave, run and lent stretch begins again, and the hold scores only the prompt */
            for (const char *p = pr; *p; p++) holarchy_hear(&h, (unsigned char)*p);
            holarchy_close(&h);
            char out[WRITE + 1];
            size_t w = 0, sym[WRITE];
            while (w < WRITE) {
                size_t m = way ? 1 : holarchy_write(&h, sym, WRITE - w);
                if (way) sym[0] = simplex_step(&h.lv[0].m, NONE);
                if (!m || sym[0] == NONE) break;
                for (size_t i = 0; i < m; i++) out[w++] = shown(sym[i]);
            }
            out[w] = 0;
            printf("  prompt '%s' %s (longest heard=%zu):\n    %s\n", pr, way ? "bottom level alone" : "holarchy", longest_heard(buf, n, out, w), out);
        }
    }
    holarchy_free(&h);
    free(buf);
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
    printf("units heard=%zu L0_units=%zu L1_symbols=%zu L1_units=%zu cuts='%s' '%s'\n", len, h.lv[0].n_units, h.lv[1].m.n_ports,
           h.lv[1].n_units, shown[0], shown[1]);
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
    /* The same two voices heard with level 1 lending down what it expects, and what she says from the bottom's wave. */
    holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card), h.expects = true;
    size_t code = 0, heard = 0;
    for (size_t i = 0; i < len; i++) {
        size_t steps = h.lv[0].m.steps;
        holarchy_hear(&h, (unsigned char)text[i]);
        if (steps && h.lv[0].m.heard_flow) code += SPAN_PLACES / 2 + 1 - hold_places(h.lv[0].m.heard_flow), heard++;
    }
    printf("ahead heard=%zu places a letter=%zu in 1000 tube=", len, code * 1000 / heard);
    for (size_t c = 0, any = 0; c <= SPAN_PLACES && h.lv[0].m.n_lent_tubes >= SIMPLEX_TOLD; c++) {
        const Tube *tb = &h.lv[0].m.lent_tubes[SIMPLEX_TOLD - 1][c];
        if (tb->carried + tb->missed) printf("%s%zu:%zu-%zu", any++ ? "," : "", c, tb->carried >> 16, tb->missed >> 16);
    }
    printf("\n");
    for (size_t k = 0; k < 2; k++) {
        char out[201];
        size_t w = 0;
        holarchy_reset(&h);
        for (const char *c = prompt[k]; *c; c++) holarchy_hear(&h, (unsigned char)*c);
        for (; w < 200; w++) {
            size_t sym = holarchy_say(&h);
            if (sym == NONE) break;
            out[w] = (char)sym;
        }
        out[w] = 0;
        printf("ahead prompt='%s' said='%s'\n", prompt[k], out);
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
    printf("places heard=%zu L0_units=%zu L1_symbols=%zu L1_units=%zu wrote='%s'\n", heard, h.lv[0].n_units, h.lv[1].m.n_ports,
           h.lv[1].n_units, out);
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

/* `holarchy panel WORLD N LEVELS PANEL.tsv`: she hears the first N octets of WORLD and writes after each prompt of a panel
 * (tools/logic_panel.py): a line `label<TAB>prompt<TAB>reference` in, `label<TAB>prompt<TAB>written<TAB>reference` out, with as many
 * symbols written as the reference holds, half as many again, and eight more. The counters and the steps (src/ring) are
 * knowers of the bottom level: they hear the world as she does, their sayings are told to her wave as she hears and as she
 * writes (src/simplex, simplex_tell), and she writes one symbol a moment from the bottom's wave at any number of levels
 * (holarchy_say), from where the prompt stopped. Where the world is heard as many places at once the steps have a place each:
 * each place's tell its wave there, on the card where the medium is laid, and hear its symbol, and their tubes learn as she
 * hears. The counters and the rings hear the world from here, in its order (the rings unsaid, their figures scoring each whole
 * turn on the card), and tell nothing of the many places: a share is held at what its masses give it; with `tail=N` the
 * world's last N octets are heard at one place after the rest, the knowers telling, and their tubes learn there. With `top` she writes
 * from the top level down instead (holarchy_write), and nothing is told. With `sight` the rings and their forbidding saying
 * are knowers too, for a world with rasters in it (octets 0 and 1 the pixels): after the panel each name a raster began after
 * is asked for `asks=N` times (the drawings to `asked=OUT.pgm`), and `shown=FILE:M` shows M kept-back lines for a name. With
 * `voiced` the class she holds tells her letters as she says; `unschooled` leaves the counters and the steps out. Heard as one
 * place, it prints what a pixel and another symbol cost her over the second half of each. Every question is asked without
 * teaching her (holarchy_ask): the shown rasters are named so and then again taught as each is shown, as they were before;
 * with `taught` every question teaches her as she hears it. */
static void run_panel(const char *path, size_t n, size_t levels, const char *panel, bool top) {
    FILE *f = fopen(path, "rb"), *p = fopen(panel, "r");
    if (!f || !p) fprintf(stderr, "holarchy: cannot open %s or %s\n", path, panel), exit(1);
    unsigned char *buf = malloc(n);
    size_t got = buf ? fread(buf, 1, n, f) : 0;
    fclose(f);
    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card), h.kinded = kinded && levels > 1, h.expects = ahead && levels > 1;
    h.wired = wired && h.kinded;
    h.stops = stops, h.n_stops = n_stops;
    h.passage = kept && places == 1;
    Counters cs;
    Steps st;
    counters_init(&cs, 256), steps_init(&st, 256);
    Knower opens = counters_knower(&cs), adds = steps_knower(&st);
    opens.enter = NULL; /* the counters have one place, hers (above) */
    opens.hers = adds.hers = hers;
    Simplex mouth;
    Rings rings;
    simplex_init(&mouth, NULL), rings_init(&rings, 2, &mouth, card); /* with a card, every figure scores a turn there at once */
    if (!top && voiced) h.voiced = true, holarchy_know(&h, holarchy_voice(&h)); /* told first, so met last: what forbids is met before it */
    if (!top && !unschooled) holarchy_know(&h, opens), holarchy_know(&h, adds);
    Knower sees = rings_knower(&rings);
    if (!top && sight) holarchy_know(&h, sees), holarchy_know(&h, rings_gate(&rings));
    if (places > 1) {
        size_t bulk = !top && tail && tail < got ? got - tail : got; /* the octets heard as many places */
        while (bulk < got && bulk && buf[bulk - 1] != '\n') bulk++;
        /* the steps have a place each: they hear the many places there, and tell each place's wave. The counters and the rings
         * hear the world here in order, beside the card: the counters' test of a pair's bounds is a test of one long stream (at
         * a place each, 4,096 places of an 83 MB world, it kept no pair) */
        for (size_t i = 0; i < bulk && !top && !unschooled; i++) counters_hear(&cs, buf[i]);
        size_t t0 = now_ms();
        rings.unsaid = true; /* nothing is told or said of what the many places hear: the figures learn the same without it */
        for (size_t i = 0; i < bulk && !top && sight; i++) sees.hear(sees.self, buf[i]);
        rings.unsaid = false;
        size_t t1 = now_ms();
        size_t *place = malloc(places * sizeof *place), *sym = malloc(places * sizeof *sym), most = 0;
        for (size_t k = 0; k < places; k++) most = (k + 1) * bulk / places - k * bulk / places > most ? (k + 1) * bulk / places - k * bulk / places : most;
        if (card) holarchy_lay(&h, card);
        for (size_t t = 0; t < most; t++) {
            size_t m = 0;
            for (size_t k = 0; k < places; k++)
                if (k * bulk / places + t < (k + 1) * bulk / places) place[m] = k, sym[m++] = buf[k * bulk / places + t];
            holarchy_moment(&h, m, place, sym);
        }
        holarchy_heard(&h);
        if (card) holarchy_lay(&h, NULL);
        free(place), free(sym);
        fprintf(stderr, "heard: the rings in order in %zu ms, %zu places in %zu ms\n", t1 - t0, places, now_ms() - t1);
        if (bulk < got) holarchy_reset(&h); /* the last stretch at one place: the knowers hear it there and are told */
        for (size_t i = bulk; i < got; i++) holarchy_hear(&h, buf[i]);
    } else { /* one place: and what a pixel and another symbol each cost her over the second half of its own kind */
        size_t all[2] = {0, 0}, met[2] = {0, 0}, spent[4] = {0, 0, 0, 0}, counted[4] = {0, 0, 0, 0}, right[4] = {0, 0, 0, 0}, was = 0, was_right = 0;
        for (size_t i = 0; i < got; i++) all[buf[i] >= 2]++;
        for (size_t i = 0; i < got; i++) { /* a pixel; another symbol; and of those, the one after a raster and the one before */
            holarchy_hear(&h, buf[i]);
            size_t flow = h.lv[0].m.heard_flow, k = buf[i] >= 2, is = flow == h.lv[0].m.most_flow;
            size_t cost = flow ? hold_lg((size_t)1 << (SPAN_PLACES >> 1)) - hold_lg(flow) : (size_t)((SPAN_PLACES >> 1) + 1) << HOLD_FRACTION;
            if (met[k]++ >= all[k] / 2) {
                spent[k] += cost, counted[k]++, right[k] += is;
                if (k && i && buf[i - 1] < 2) spent[2] += cost, counted[2]++, right[2] += is;
                if (!k && i && buf[i - 1] >= 2 && met[0] > all[0] / 2 + 1) spent[3] += was, counted[3]++, right[3] += was_right;
            }
            was = cost, was_right = is;
        }
        fprintf(stderr, "heard second half millibits:");
        for (size_t k = 0; k < 4; k++)
            fprintf(stderr, " %s=%zu right %zu of %zu", k == 0 ? "a pixel" : k == 1 ? "another symbol" : k == 2 ? "the symbol after a raster" : "the symbol before one",
                    counted[k] ? (spent[k] * 1000 / counted[k]) >> HOLD_FRACTION : 0, right[k], counted[k]);
        fprintf(stderr, "\n");
    }
    free(buf);
    holarchy_ask(&h, !taught); /* the questions teach nothing, unless asked to (`taught`) */
    size_t asked_from = now_ms();
    char line[4096], prompt[4096], out[4096];
    while (fgets(line, sizeof line, p)) {
        char *tab1 = strchr(line, '\t'), *tab2 = tab1 ? strchr(tab1 + 1, '\t') : NULL, *end = strchr(line, '\n');
        if (!tab2) continue;
        if (end) *end = 0;
        *tab1 = *tab2 = 0;
        size_t w = 0, ref = 0;
        for (const char *c = tab1 + 1; *c; c++) /* the prompt as she hears it: \n a line end, \t a tab */
            if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) prompt[w++] = c[1] == 'n' ? '\n' : '\t', c++;
            else prompt[w++] = *c;
        prompt[w] = 0;
        for (const char *c = tab2 + 1; *c; c++) ref += !(c[0] == '\\' && (c[1] == 'n' || c[1] == 't'));
        size_t most = ref + ref / 2 + 8;
        h.prompt_at = h.hold.n_seq;
        if (top) written(&h, prompt, most, out);
        else {
            holarchy_reset(&h);
            for (const char *c = prompt; *c; c++) holarchy_hear(&h, (unsigned char)*c);
            for (w = 0; w < most; w++) {
                size_t sym = holarchy_say(&h);
                if (sym == NONE) break;
                out[w] = sym < 2 ? (char)(sym + 1 + 1) : (char)sym; /* a pixel she says among letters: kept as octets 2 and 3 */
            }
            out[w] = 0;
        }
        printf("%s\t%s\t", line, tab1 + 1);
        for (const char *c = out; *c; c++)
            if (*c == '\n') printf("\\n");
            else if (*c == '\t') printf("\\t");
            else if (*c == 2 || *c == 3) printf(!top ? "\\%c" : "%c", !top ? '0' + *c - 2 : *c); /* written \0 and \1 */
            else putchar(*c);
        printf("\t%s\n", tab2 + 1);
        fflush(stdout);
    }
    fclose(p);
    fprintf(stderr, "asked: %s, units the questions named=%zu, the panel in %zu ms\n", taught ? "taught" : "nothing taught", h.asked_names, now_ms() - asked_from);
    size_t turn = rings_places(&rings), side = 1;
    while (side * side < turn) side++;
    if (!top && sight && asks && side * side == turn) { /* each name a raster began after, asked for: the line begun with the name
                                                         * and the dark corner every raster has, the turn she says and the
                                                         * symbol after it. A name may begin other lines too (a digit begins a
                                                         * sum), so last of all what she says after the name alone, a pixel or
                                                         * not: last, for a lone pixel and then a new line is a turn cut short,
                                                         * and she counts those */
        size_t names[256], n_names = 0, as_asked = 0, lit = 0, began = 0;
        for (size_t x = 2; x < 256 && x < rings.o_cap; x++)
            if (rings.o_began[x]) names[n_names++] = x;
        unsigned char *drawn = calloc(n_names * asks + 1, turn);
        for (size_t k = 0; k < n_names; k++)
            for (size_t a = 0; a < asks; a++) {
                holarchy_reset(&h), holarchy_hear(&h, '\n'), holarchy_hear(&h, names[k]), holarchy_hear(&h, 0);
                for (size_t i = 1; i < turn; i++) {
                    size_t y = holarchy_say(&h);
                    drawn[(k * asks + a) * turn + i] = y == 1 ? 255 : y ? 128 : 0, lit += y == 1;
                }
                as_asked += holarchy_say(&h) == names[k];
            }
        FILE *o = asked_out ? fopen(asked_out, "wb") : NULL;
        if (o) {
            fprintf(o, "P5\n%zu %zu\n255\n", asks * side, n_names * side);
            for (size_t y = 0; y < n_names * side; y++)
                for (size_t x = 0; x < asks * side; x++) fputc(drawn[(y / side * asks + x / side) * turn + y % side * side + x % side], o);
            fclose(o);
        }
        fprintf(stderr, "names=%zu asked=%zu of each: named as asked=%zu/%zu lit_permille=%zu\n", n_names, asks, as_asked, n_names * asks,
                n_names ? lit * 1000 / (n_names * asks * turn) : 0);
        free(drawn);
        FILE *sf = shown_path ? fopen(shown_path, "rb") : NULL;
        size_t line_n = turn + 3, right = 0, a_name = 0;
        unsigned char *shown = sf ? malloc(shown_n * line_n + 1) : NULL;
        if (sf && fread(shown, 1, shown_n * line_n, sf) == shown_n * line_n)
            for (size_t way = taught; way < 1 + 1; way++) { /* asked, then taught as she was before questions taught nothing */
                holarchy_ask(&h, !way), right = a_name = 0;
                for (size_t q = 0; q < shown_n; q++) { /* a raster she never heard, with no name before it */
                    holarchy_reset(&h), holarchy_hear(&h, '\n');
                    for (size_t i = 0; i < turn; i++) holarchy_hear(&h, shown[q * line_n + 1 + i]);
                    size_t said = holarchy_say(&h);
                    right += said == shown[q * line_n], a_name += said >= 2;
                }
                fprintf(stderr, "names shown %s=%zu right=%zu said a name=%zu\n", way ? "taught" : "asked", shown_n, right, a_name);
            }
        holarchy_ask(&h, !taught);
        if (sf) fclose(sf);
        free(shown);
        for (size_t k = 0; k < n_names; k++)
            for (size_t a = 0; a < asks; a++) {
                holarchy_reset(&h), holarchy_hear(&h, '\n'), holarchy_hear(&h, names[k]);
                began += holarchy_say(&h) < 2;
            }
        fprintf(stderr, "names began a raster on the name alone=%zu/%zu\n", began, n_names * asks);
    }
    if (!top) { /* what each knower's junctions have learned to hold, by the kind of its state and the binary places of the mass
                 * told; the pairs the counters keep in their word; the tries the steps keep and what each foretold */
        const Simplex *m = &h.lv[0].m;
        for (size_t j = SIMPLEX_TOLD; j < m->n_lent_tubes; j++)
            for (size_t c = 0; c <= SPAN_PLACES; c++) {
                const Tube *tb = &m->lent_tubes[j][c];
                if ((tb->carried + tb->missed) >> 16)
                    fprintf(stderr, "knower %zu state %zu places %zu: carried %zu missed %zu\n", (j - SIMPLEX_TOLD) % h.n_knowers,
                            (j - SIMPLEX_TOLD) / h.n_knowers, c, tb->carried >> 16, tb->missed >> 16);
            }
        fprintf(stderr, "counters letters=%zu\nsteps heard=%zu tried=%zu dead=%zu kept=", cs.n_letters, st.heard, st.n_tries, st.n_dead);
        for (size_t k = 0; k < st.n_kept; k++) {
            const Try *t = &st.tries[st.kept[k]];
            fprintf(stderr, "%s%zu-%zu", k ? "," : "", t->rest, t->reveal);
            if (t->mark < 256) fprintf(stderr, "-%zu", t->mark);
            if (t->read == READ_PLACED) fprintf(stderr, ":places");
            if (t->read == READ_PRODUCT) fprintf(stderr, ":product");
            if (t->read < READ_PRODUCT) fprintf(stderr, ":%s,first%s", t->read == READ_SUM_BEFORE || t->read == READ_SUM_AFTER ? "sum" : "product", t->read <= READ_SUM_AFTER ? ",after" : "");
            if (t->read >= READ_TURNED) fprintf(stderr, ":turn%zu", t->read - READ_TURNED);
            fprintf(stderr, "@%zu(labels=%zu equations=%zu foretold=%zu)", t->kept_at, t->n_labels, t->n_rows, t->foretold);
        }
        fprintf(stderr, "\n");
    }
    steps_free(&st), counters_free(&cs), holarchy_free(&h), rings_free(&rings), simplex_free(&mouth);
}

/* A long free write for the reads (tools/reads.py): she hears the first n bytes, then the prompt "I was " (in capitals if the world
 * has no lowercase), and writes `count` symbols from the top level of `levels`, raw, on standard output; with `hold` nought, writing
 * holds no class; with `noletters`, level 1's writing is not weighed by what the letters expect of each unit's first letter; with
 * `say`, she writes one symbol a moment from the bottom's wave (holarchy_say), from where the prompt stopped; with `ahead`,
 * level 1 lends down what it expects as she hears and as she says (one place, on the cores). Heard as one place, the bits a
 * letter of each tenth of the world are printed. */
static void run_free(const char *path, size_t n, size_t levels, size_t count, bool hold, bool learn, bool alone, bool letters, bool say, bool expects) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n);
    size_t got = buf ? fread(buf, 1, n, f) : 0;
    fclose(f);
    bool lower = false;
    for (size_t i = 0; i < got && !lower; i++) lower = buf[i] >= 'a' && buf[i] <= 'z';
    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card), h.expects = expects, h.passage = kept && places == 1;
    h.stops = stops, h.n_stops = n_stops;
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
        size_t code = 0, heard = 0, tenth = got >= 10 ? got / 10 : got, wl = log2_parts((size_t)1 << 31) + ((size_t)1 << 16);
        for (size_t i = 0; i < got; i++) { /* one place: the bits a letter of each tenth of the world, in thousandths */
            size_t s0 = h.lv[0].m.steps;
            holarchy_hear(&h, buf[i]);
            if (s0) code += h.lv[0].m.heard_flow ? wl - log2_parts(h.lv[0].m.heard_flow) : wl + ((size_t)8 << 16), heard++;
            if ((i + 1) % tenth == 0 && heard) fprintf(stderr, "heard %zu: millibits a letter=%zu\n", i + 1, ((code / heard) * 1000u) >> 16), code = heard = 0;
        }
        if (expects && h.lv[0].m.n_lent_tubes >= SIMPLEX_TOLD) { /* what the tube of what level 1 expects has learned to hold */
            size_t carried = 0, missed = 0;
            for (size_t c = 0; c <= SPAN_PLACES; c++)
                carried += h.lv[0].m.lent_tubes[SIMPLEX_TOLD - 1][c].carried >> 16, missed += h.lv[0].m.lent_tubes[SIMPLEX_TOLD - 1][c].missed >> 16;
            fprintf(stderr, "ahead tube: carried %zu, missed %zu\n", carried, missed);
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
    if (h.passage && h.kept.pop) /* what a passage keeps: each class's rate a million, and its form (S a share, F a tilt) */
        for (size_t b = 0; b < h.kept.spans; b++) {
            fprintf(stderr, "kept stretch=%zu:", (size_t)1 << (b << 1));
            for (size_t r = 1; r <= SPAN_PLACES; r++) {
                size_t c = b * (SPAN_PLACES + 1) + r;
                if (!h.kept.stood[c]) continue;
                fprintf(stderr, " %zu:%zu/%zu%s", r, h.kept.came[c], h.kept.stood[c], h.kept.below[c] > h.kept.above[c] ? "S" : "F");
            }
            fprintf(stderr, "\n");
        }
    if (!hold) h.hold.n_cls = 0;
    h.prompt_at = h.hold.n_seq;
    if (say) holarchy_reset(&h); /* a new prompt: her lendings begin with it */
    for (const char *p = "I was "; *p; p++) holarchy_hear(&h, (unsigned char)(!lower && *p >= 'a' && *p <= 'z' ? *p - 'a' + 'A' : *p));
    if (!say) holarchy_close(&h);
    for (size_t k = 0; k < h.n; k++) h.lv[k].m.learns = learn, h.lv[k].m.alone = alone;
    h.letters = letters;
    size_t sym[4096], w = 0;
    while (w < count) {
        size_t m = say ? (sym[0] = holarchy_say(&h)) != NONE : holarchy_write(&h, sym, sizeof sym / sizeof *sym);
        if (!m) break;
        for (size_t i = 0; i < m && w < count; i++, w++) putchar((int)sym[i]);
    }
    fprintf(stderr, "heard %zu in %zu ms, wrote %zu in %zu ms\n", got, t1 - t0, w, now_ms() - t1);
    if (h.passage) fprintf(stderr, "kept said: sides standing=%zu fresh=%zu, standing units drawn=%zu, standing at the end=%zu\n", h.kept.dealt[0], h.kept.dealt[1], h.kept.drawn, h.kept.stand.all[SAY_COUNT]);
    if (!hold) h.hold.n_cls = classes;
    holarchy_free(&h);
    free(buf);
}

/* The two voices heard at two levels with level 1's units in kinds: the kinds she finds over her own units, what level 1 spends
 * on the units it knew with and without them, and what she says from the bottom's wave with both lendings. */
/* The two voices heard at two levels, with the lendings and with what a passage keeps in their place: the places a letter over
 * the second half, each class a unit came back in (stretch, places of her count: came over stood, S a share and F a tilt), and
 * what she says after each voice's sentence, the sides she dealt. */
static void run_passage(void) {
    size_t len, spent[2] = {0, 0};
    char *text = two_voices(&len);
    Holarchy h;
    for (size_t on = 0; on < 2; on++) {
        if (on) holarchy_free(&h);
        holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card), h.passage = on;
        size_t code = 0, heard = 0;
        for (size_t i = 0; i < len; i++) {
            size_t steps = h.lv[0].m.steps;
            holarchy_hear(&h, (unsigned char)text[i]);
            if (i >= len / 2 && steps && h.lv[0].m.heard_flow) code += SPAN_PLACES / 2 + 1 - hold_places(h.lv[0].m.heard_flow), heard++;
        }
        spent[on] = code * 1000 / heard;
    }
    const Kept *k = &h.kept;
    printf("passage heard=%zu places a letter in 1000, second half: lendings=%zu passage=%zu classes=", len, spent[0], spent[1]);
    for (size_t b = 0, any = 0; k->pop && b < k->spans; b++)
        for (size_t r = 1; r <= SPAN_PLACES; r++) {
            size_t c = b * (SPAN_PLACES + 1) + r;
            if (k->came[c]) printf("%s%zu.%zu:%zu/%zu%s", any++ ? " " : "", (size_t)1 << (b << 1), r, k->came[c], k->stood[c], k->below[c] > k->above[c] ? "S" : "F");
        }
    printf("\n");
    const char *prompt[2] = {"i fed my cat. ", "she fed her cat. "};
    for (size_t q = 0; q < 2; q++) {
        char out[201];
        size_t w = 0;
        holarchy_reset(&h);
        h.kept.dealt[0] = h.kept.dealt[1] = 0;
        for (const char *c = prompt[q]; *c; c++) holarchy_hear(&h, (unsigned char)*c);
        for (; w < 200; w++) {
            size_t sym = holarchy_say(&h);
            if (sym == NONE) break;
            out[w] = (char)sym;
        }
        out[w] = 0;
        printf("passage prompt='%s' sides=%zu/%zu said='%s'\n", prompt[q], h.kept.dealt[0], h.kept.dealt[1], out);
    }
    holarchy_free(&h);
    free(text);
}

/* Two sentences a time, someone handing something to someone and the second answering the first, then a sentence both voices say
 * (reference/holarchy.py, gifts). */
static char *gifts(size_t *len_out) {
    const char *name[24] = {"anna", "ben", "cara", "dan", "eve", "finn", "gina", "hugo", "ida", "jon", "kim", "leo", "mia", "ned",
                            "ola", "pip", "rosa", "sam", "tia", "uma", "vic", "wes", "yan", "zoe"};
    const char *verb[6] = {"gave", "sent", "showed", "sold", "lent", "threw"}, *answer[4] = {"thanked", "paid", "called", "kissed"};
    const char *thing[8] = {"book", "cup", "pen", "hat", "ball", "kite", "lamp", "coat"};
    const char *both[8] = {"the cow ran.", "a bird sang.", "the sun set.", "it was late.", "rain fell.", "we sat down.",
                           "the bell rang.", "it grew cold."};
    size_t lo = 1, hi = 1, len = 0, cap = 720 * 96;
    while (hi < 4000) {
        size_t c = lo + hi;
        lo = hi, hi = c;
    }
    char *text = calloc(cap, 1);
    for (size_t i = 0; i < 720; i++) {
        size_t g = i * lo / hi;
        const char *a = name[g % 24], *b = name[(g + 1 + i % 23) % 24];
        len += (size_t)snprintf(text + len, cap - len, "%s %s the %s to %s. %s %s %s. %s ", a, verb[(g + i) % 6], thing[(g + 2 * i) % 8], b, b,
                                answer[(g + 3 * i) % 4], a, both[(g + i) % 8]);
    }
    *len_out = len;
    return text;
}

/* The gifts heard at two levels with level 1's units in kinds, without wires and with: the rest chosen and the wires kept, the
 * places a unit level 1 spent on the units it knew, and what she says after a giving. */
static void run_wires(void) {
    size_t len, spent[2] = {0, 0};
    char *text = gifts(&len);
    Holarchy h;
    for (size_t on = 0; on < 2; on++) {
        if (on) holarchy_free(&h);
        holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card), h.kinded = h.expects = true, h.wired = on;
        size_t code = 0, known = 0;
        for (size_t i = 0; i < len; i++) {
            size_t steps = h.lv[1].m.steps;
            holarchy_hear(&h, (unsigned char)text[i]);
            if (h.lv[1].m.steps > steps && steps && h.lv[1].m.heard_flow) code += SPAN_PLACES / 2 + 1 - hold_places(h.lv[1].m.heard_flow), known++;
        }
        spent[on] = code * 1000 / known;
    }
    const Wires *w = &h.wires;
    size_t kept = 0, shown = 0;
    printf("wires heard=%zu rests=", len);
    for (size_t r = 0; r < w->n_rests; r++) printf("%s%zu", r ? "," : "", w->rests[r].rest), kept += w->rests[r].n_kept;
    printf(" kept=%zu:", kept);
    for (size_t r = 0; r < w->n_rests; r++)
        for (size_t e = 0; e < w->rests[r].n_kept && shown < 12; e++, shown++) {
            const size_t *x = w->rests[r].kept + e * 5;
            printf(" %zu:%zu:%zu>%zu %zu/%zu", w->rests[r].rest, x[0], x[1 + 1], x[1], x[1 + 1 + 1], x[1 + 1 + 1 + 1]);
        }
    printf("\nwires places a unit in 1000: without=%zu with=%zu\n", spent[0], spent[1]);
    const char *prompt[2] = {"gina gave the cup to dan. dan thanked ", "eve sold the hat to wes. wes paid "};
    for (size_t q = 0; q < 2; q++) {
        char out[41];
        size_t n = 0;
        holarchy_reset(&h);
        for (const char *c = prompt[q]; *c; c++) holarchy_hear(&h, (unsigned char)*c);
        holarchy_close(&h);
        for (; n < 40; n++) {
            size_t sym = holarchy_say(&h);
            if (sym == NONE) break;
            out[n] = (char)sym;
        }
        out[n] = 0;
        printf("wires prompt='%s' said='%s'\n", prompt[q], out);
    }
    holarchy_free(&h);
    free(text);
}

static void run_kinded(void) {
    size_t len, spent[2] = {0, 0};
    char *text = two_voices(&len);
    Holarchy h;
    for (size_t on = 0; on < 2; on++) {
        if (on) holarchy_free(&h);
        holarchy_init(&h, 2), holarchy_surfaces(&h, crew, card), h.kinded = h.expects = on;
        size_t code = 0, known = 0;
        for (size_t i = 0; i < len; i++) {
            size_t steps = h.lv[1].m.steps;
            holarchy_hear(&h, (unsigned char)text[i]);
            if (h.lv[1].m.steps > steps && steps && h.lv[1].m.heard_flow) code += SPAN_PLACES / 2 + 1 - hold_places(h.lv[1].m.heard_flow), known++;
        }
        spent[on] = code * 1000 / known;
    }
    const Kinds *k = &h.kinds;
    printf("kinded heard=%zu units=%zu kinds=%zu:", len, k->n_units, k->n);
    for (size_t c = 0, any = 0; c < k->n; c++) {
        size_t in = 0, part[256];
        for (size_t u = 0; u < k->n_units; u++) {
            if (kinds_of(k, u) != c) continue;
            size_t m = holarchy_spell(&h, 0, u, part, 256);
            printf("%s", in++ ? "," : any ? " | " : " ");
            for (size_t i = 0; i < m; i++) putchar((int)part[i]);
        }
        any += in != 0;
    }
    printf("\nkinded places a unit in 1000: without=%zu with=%zu tube=", spent[0], spent[1]);
    for (size_t c = 0, any = 0; c <= SPAN_PLACES && h.lv[1].m.n_lent_tubes >= SIMPLEX_TOLD; c++) {
        const Tube *tb = &h.lv[1].m.lent_tubes[SIMPLEX_TOLD - 1][c];
        if (tb->carried + tb->missed) printf("%s%zu:%zu-%zu", any++ ? "," : "", c, tb->carried >> 16, tb->missed >> 16);
    }
    printf("\n");
    const char *prompt[2] = {"i fed my cat. ", "she fed her cat. "};
    for (size_t q = 0; q < 2; q++) {
        char out[201];
        size_t w = 0;
        holarchy_reset(&h);
        for (const char *c = prompt[q]; *c; c++) holarchy_hear(&h, (unsigned char)*c);
        for (; w < 200; w++) {
            size_t sym = holarchy_say(&h);
            if (sym == NONE) break;
            out[w] = (char)sym;
        }
        out[w] = 0;
        printf("kinded prompt='%s' said='%s'\n", prompt[q], out);
    }
    holarchy_free(&h);
    free(text);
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

int main(int argc, char **argv) {
    size_t cores = 0;
    for (int i = 1; i < argc; i++)
        if (!strncmp(argv[i], "cores=", 6)) cores = strtoull(argv[i] + 6, NULL, 10);
        else if (!strncmp(argv[i], "places=", 7)) places = strtoull(argv[i] + 7, NULL, 10);
        else if (!strncmp(argv[i], "tail=", 5)) tail = strtoull(argv[i] + 5, NULL, 10);
        else if (!strcmp(argv[i], "hers")) hers = true;
        else if (!strcmp(argv[i], "voiced")) voiced = true;
        else if (!strcmp(argv[i], "sight")) sight = true;
        else if (!strcmp(argv[i], "unschooled")) unschooled = true;
        else if (!strcmp(argv[i], "taught")) taught = true;
        else if (!strcmp(argv[i], "kinded")) kinded = true;
        else if (!strcmp(argv[i], "wired")) wired = true;
        else if (!strncmp(argv[i], "stops=", 6))
            for (char *e = argv[i] + 6; *e && n_stops < sizeof stops / sizeof *stops; e += *e == ',') stops[n_stops++] = strtoull(e, &e, 10);
        else if (!strcmp(argv[i], "ahead")) ahead = true;
        else if (!strcmp(argv[i], "passage")) kept = true;
        else if (!strncmp(argv[i], "asks=", 5)) asks = strtoull(argv[i] + 5, NULL, 10);
        else if (!strncmp(argv[i], "asked=", 6)) asked_out = argv[i] + 6;
        else if (!strncmp(argv[i], "shown=", 6) && strrchr(argv[i], ':')) shown_path = argv[i] + 6, shown_n = strtoull(strrchr(argv[i], ':') + 1, NULL, 10), *strrchr(argv[i], ':') = 0;
        else if (!strcmp(argv[i], "card=here")) card = card_here();
        else if (!strcmp(argv[i], "card")) {
            const char *why = "";
            if (!(card = card_open(&why))) fprintf(stderr, "holarchy: no card: %s\n", why), exit(1);
        }
    if (cores != 1) crew = crew_open(cores);
    if (argc >= 6 && !strcmp(argv[1], "panel")) {
        run_panel(argv[2], strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10), argv[5], argc >= 7 && !strcmp(argv[6], "top"));
        crew_close(crew), card_close(card);
        return 0;
    }
    if (argc >= 6 && !strcmp(argv[1], "free")) {
        run_free(argv[2], strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10), strtoull(argv[5], NULL, 10),
                 argc < 7 || !strstr(argv[6], "nohold"), argc >= 7 && strstr(argv[6], "learn"), argc >= 7 && strstr(argv[6], "alone"),
                 argc < 7 || !strstr(argv[6], "noletters"), argc >= 7 && strstr(argv[6], "say"), argc >= 7 && strstr(argv[6], "ahead"));
        crew_close(crew), card_close(card);
        return 0;
    }
    if (argc >= 4 && !strcmp(argv[1], "books")) {
        run_books(argv[2], strtoull(argv[3], NULL, 10), argc >= 5 && argv[4][0] >= '0' && argv[4][0] <= '9' ? strtoull(argv[4], NULL, 10) : 2,
                  argc >= 6 && strstr(argv[5], "kinds"), argc >= 6 && strstr(argv[5], "ahead"));
        crew_close(crew), card_close(card);
        return 0;
    }
    run_world();
    run_voices();
    run_places();
    run_kinded();
    run_voiced();
    run_passage();
    run_wires();
    crew_close(crew), card_close(card);
    return 0;
}
