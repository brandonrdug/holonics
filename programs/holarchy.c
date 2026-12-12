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
 * (holarchy_say), from where the prompt stopped. Where the world is heard as many places at once the knowers hear it from here,
 * in its order, and their tubes have learned nothing: a saying is then held at what its masses give it. With `top` she writes
 * from the top level down instead (holarchy_write), and nothing is told. */
static void run_panel(const char *path, size_t n, size_t levels, const char *panel, bool top) {
    FILE *f = fopen(path, "rb"), *p = fopen(panel, "r");
    if (!f || !p) fprintf(stderr, "holarchy: cannot open %s or %s\n", path, panel), exit(1);
    unsigned char *buf = malloc(n);
    size_t got = buf ? fread(buf, 1, n, f) : 0;
    fclose(f);
    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card);
    Counters cs;
    Steps st;
    counters_init(&cs, 256), steps_init(&st, 256);
    Knower opens = counters_knower(&cs), adds = steps_knower(&st);
    opens.hers = adds.hers = hers;
    if (!top) holarchy_know(&h, opens), holarchy_know(&h, adds);
    if (places > 1) {
        for (size_t i = 0; i < got && !top; i++) counters_hear(&cs, buf[i]), steps_hear(&st, buf[i]);
        size_t *place = malloc(places * sizeof *place), *sym = malloc(places * sizeof *sym), most = 0;
        for (size_t k = 0; k < places; k++) most = (k + 1) * got / places - k * got / places > most ? (k + 1) * got / places - k * got / places : most;
        if (card) holarchy_lay(&h, card);
        for (size_t t = 0; t < most; t++) {
            size_t m = 0;
            for (size_t k = 0; k < places; k++)
                if (k * got / places + t < (k + 1) * got / places) place[m] = k, sym[m++] = buf[k * got / places + t];
            holarchy_moment(&h, m, place, sym);
        }
        holarchy_heard(&h);
        if (card) holarchy_lay(&h, NULL);
        free(place), free(sym);
    } else
        for (size_t i = 0; i < got; i++) holarchy_hear(&h, buf[i]);
    free(buf);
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
                out[w] = (char)sym;
            }
            out[w] = 0;
        }
        printf("%s\t%s\t", line, tab1 + 1);
        for (const char *c = out; *c; c++)
            if (*c == '\n') printf("\\n");
            else if (*c == '\t') printf("\\t");
            else putchar(*c);
        printf("\t%s\n", tab2 + 1);
        fflush(stdout);
    }
    fclose(p);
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
            if (t->read >= READ_TURNED) fprintf(stderr, ":turn%zu", t->read - READ_TURNED);
            fprintf(stderr, "@%zu(labels=%zu equations=%zu foretold=%zu)", t->kept_at, t->n_labels, t->n_rows, t->foretold);
        }
        fprintf(stderr, "\n");
    }
    steps_free(&st), counters_free(&cs), holarchy_free(&h);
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
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card), h.expects = expects;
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
    if (!hold) h.hold.n_cls = classes;
    holarchy_free(&h);
    free(buf);
}

/* The two voices heard at two levels with level 1's units in kinds: the kinds she finds over her own units, what level 1 spends
 * on the units it knew with and without them, and what she says from the bottom's wave with both lendings. */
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
        else if (!strcmp(argv[i], "hers")) hers = true;
        else if (!strcmp(argv[i], "voiced")) voiced = true;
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
    crew_close(crew), card_close(card);
    return 0;
}
