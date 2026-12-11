/* holarchy.c: the holarchy's lines (reference/HOLARCHY.txt, derived by reference/holarchy.py), and `holarchy books FILE N LEVELS`:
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

static void run_books(const char *path, size_t n, size_t levels) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n + 400);
    size_t got = buf ? fread(buf, 1, n + 400, f) : 0;
    fclose(f);
    if (got < n) fprintf(stderr, "holarchy: short read of %s\n", path), exit(1);
    size_t ahead = got - n;

    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card);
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

/* A panel (tools/logic_panel.py): she hears the first n bytes of a world, over places and on the card where given, and then, for
 * each row of a table (label, prompt and reference between tabs, a line end written \n), what she writes after the prompt, as long
 * as the reference and half as long again and eight more. Each row is printed with what she wrote before its reference. With
 * `counters` after the table and one level, the pairs of octets she keeps as counters (src/ring) tilt each letter by its share
 * after the innermost letter of their word, nothing open at each prompt's start. With `wave` instead, the word is in her wave:
 * every octet is heard as itself under the innermost letter open after it, so what follows is counted there, and her mouth is
 * held to the word. With `steps`, what the tries she has kept (src/ring) say comes next is written as it stands, and where they
 * say nothing her letters write. */
static void run_panel(const char *path, size_t n, size_t levels, const char *panel, bool counted, bool waved, bool stepped) {
    FILE *f = fopen(path, "rb"), *p = fopen(panel, "r");
    if (!f || !p) fprintf(stderr, "holarchy: cannot open %s or %s\n", path, panel), exit(1);
    unsigned char *buf = malloc(n);
    size_t got = buf ? fread(buf, 1, n, f) : 0;
    fclose(f);
    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card);
    Counters cs; /* with `counters` and one level: the pairs she keeps as counters tilt what the letters write */
    counters_init(&cs, 256);
    Steps st; /* with `steps` and one level: the kinds whose steps she has solved tilt what the letters write */
    steps_init(&st, 256);
    size_t *heard = malloc((got ? got : 1) * sizeof *heard);
    for (size_t i = 0; i < got; i++) { /* with `wave`: each octet is heard as itself under the innermost letter open after it */
        if (stepped) steps_hear(&st, buf[i]);
        if (counted || waved) counters_hear(&cs, buf[i]);
        heard[i] = waved ? buf[i] | counters_innermost(&cs) << 8 : buf[i];
    }
    if (places > 1) {
        size_t *place = malloc(places * sizeof *place), *sym = malloc(places * sizeof *sym), most = 0;
        for (size_t k = 0; k < places; k++) most = (k + 1) * got / places - k * got / places > most ? (k + 1) * got / places - k * got / places : most;
        if (card) holarchy_lay(&h, card);
        for (size_t t = 0; t < most; t++) {
            size_t m = 0;
            for (size_t k = 0; k < places; k++)
                if (k * got / places + t < (k + 1) * got / places) place[m] = k, sym[m++] = heard[k * got / places + t];
            holarchy_moment(&h, m, place, sym);
        }
        holarchy_heard(&h);
        if (card) holarchy_lay(&h, NULL);
        free(place), free(sym);
    } else
        for (size_t i = 0; i < got; i++) holarchy_hear(&h, heard[i]);
    free(buf), free(heard);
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
        h.prompt_at = h.hold.n_seq;
        if (waved && levels == 1) { /* the same, and her mouth held to the word: a port whose letter is not the one its octet
                                     * leaves innermost has no share, for what is open is the counters' to say and not hers */
            Simplex *m = &h.lv[0].m;
            size_t most = ref + ref / 2 + 8, after[256], *tilt = NULL, cap = 0;
            holarchy_reset(&h), counters_rest(&cs);
            for (const char *c = prompt; *c; c++)
                counters_follow(&cs, (unsigned char)*c), holarchy_hear(&h, (unsigned char)*c | counters_innermost(&cs) << 8);
            holarchy_close(&h);
            for (w = 0; w < most && m->n_ports; w++) {
                size_t fit = 0;
                for (size_t x = 0; x < 256; x++) after[x] = counters_innermost_after(&cs, x);
                if (cap < m->n_ports) tilt = realloc(tilt, (cap = m->n_ports) * sizeof *tilt);
                for (size_t q = 0; q < m->n_ports; q++)
                    tilt[q] = m->port_sym[q] >> 8 == after[m->port_sym[q] & 255] ? (size_t)1 << 16 : 0, fit += tilt[q] != 0;
                size_t y = simplex_write(m, fit ? tilt : NULL, 0, m->n_ports), sym = m->port_sym[y];
                simplex_spend(m, y), simplex_follow(m, sym), counters_follow(&cs, sym & 255);
                out[w] = (char)sym;
            }
            out[w] = 0, free(tilt);
        } else if (waved) { /* the prompt and her write, each octet under the innermost letter after it; nothing open before */
            size_t most = ref + ref / 2 + 8, sym = 0;
            holarchy_reset(&h), counters_rest(&cs);
            for (const char *c = prompt; *c; c++)
                counters_follow(&cs, (unsigned char)*c), holarchy_hear(&h, (unsigned char)*c | counters_innermost(&cs) << 8);
            holarchy_close(&h);
            for (w = 0; w < most; w++) {
                size_t part[512], got_parts = holarchy_write(&h, part, 512);
                if (!got_parts) break;
                for (size_t i = 0; i < got_parts && w < most; i++) sym = part[i] & 255, counters_follow(&cs, sym), out[w++] = (char)sym;
                w--;
            }
            out[w < most ? w : most] = 0;
        } else if (stepped && levels == 1) {
            Simplex *m = &h.lv[0].m;
            size_t most = ref + ref / 2 + 8;
            holarchy_reset(&h), steps_rest(&st);
            for (const char *c = prompt; *c; c++) holarchy_hear(&h, (unsigned char)*c), steps_follow(&st, (unsigned char)*c);
            holarchy_close(&h);
            for (w = 0; w < most && m->n_ports; w++) {
                /* What a kept try says comes next is written as it stands: the boundary is its to clamp, as the world's is
                 * when she hears, and her mouth spends nothing on it. (As a tilt it was lost where her own flow for the kind
                 * was nought: after `2 + 99 = 10` she was sure of a 0 and wrote 100.) Where no try says, her letters write. */
                size_t said = steps_said(&st), y = simplex_write(m, NULL, 0, m->n_ports), sym = said != NONE ? said : m->port_sym[y];
                if (said == NONE) simplex_spend(m, y);
                simplex_follow(m, sym), steps_follow(&st, sym & 255);
                out[w] = (char)sym;
            }
            out[w] = 0;
        } else if (counted && levels == 1) {
            Simplex *m = &h.lv[0].m;
            size_t most = ref + ref / 2 + 8, by_kind[256], *tilt = NULL, cap = 0;
            holarchy_reset(&h), counters_rest(&cs);
            for (const char *c = prompt; *c; c++) holarchy_hear(&h, (unsigned char)*c), counters_follow(&cs, (unsigned char)*c);
            holarchy_close(&h);
            for (w = 0; w < most && m->n_ports; w++) {
                counters_tilts(&cs, by_kind);
                if (cap < m->n_ports) tilt = realloc(tilt, (cap = m->n_ports) * sizeof *tilt);
                for (size_t q = 0; q < m->n_ports; q++) tilt[q] = by_kind[m->port_sym[q] & 255];
                size_t y = simplex_write(m, tilt, 0, m->n_ports), sym = m->port_sym[y];
                simplex_spend(m, y), simplex_follow(m, sym), counters_follow(&cs, sym & 255);
                out[w] = (char)sym;
            }
            out[w] = 0, free(tilt);
        } else written(&h, prompt, ref + ref / 2 + 8, out);
        printf("%s\t%s\t", line, tab1 + 1);
        for (const char *c = out; *c; c++)
            if (*c == '\n') printf("\\n");
            else if (*c == '\t') printf("\\t");
            else putchar(*c);
        printf("\t%s\n", tab2 + 1);
        fflush(stdout);
    }
    fclose(p);
    if (stepped) { /* the tries she kept: the rest, the reveal, and what each foretold */
        fprintf(stderr, "steps heard=%zu tried=%zu dead=%zu kept=", st.heard, st.n_tries, st.n_dead);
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
 * holds no class; with `noletters`, level 1's writing is not weighed by what the letters expect of each unit's first letter. */
static void run_free(const char *path, size_t n, size_t levels, size_t count, bool hold, bool learn, bool alone, bool letters) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n);
    size_t got = buf ? fread(buf, 1, n, f) : 0;
    fclose(f);
    bool lower = false;
    for (size_t i = 0; i < got && !lower; i++) lower = buf[i] >= 'a' && buf[i] <= 'z';
    Holarchy h;
    holarchy_init(&h, levels), holarchy_surfaces(&h, crew, card);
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
    } else
        for (size_t i = 0; i < got; i++) holarchy_hear(&h, buf[i]);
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
    for (const char *p = "I was "; *p; p++) holarchy_hear(&h, (unsigned char)(!lower && *p >= 'a' && *p <= 'z' ? *p - 'a' + 'A' : *p));
    holarchy_close(&h);
    for (size_t k = 0; k < h.n; k++) h.lv[k].m.learns = learn, h.lv[k].m.alone = alone;
    h.letters = letters;
    size_t sym[4096], w = 0;
    while (w < count) {
        size_t m = holarchy_write(&h, sym, sizeof sym / sizeof *sym);
        if (!m) break;
        for (size_t i = 0; i < m && w < count; i++, w++) putchar((int)sym[i]);
    }
    fprintf(stderr, "heard %zu in %zu ms, wrote %zu in %zu ms\n", got, t1 - t0, w, now_ms() - t1);
    if (!hold) h.hold.n_cls = classes;
    holarchy_free(&h);
    free(buf);
}

int main(int argc, char **argv) {
    size_t cores = 0;
    for (int i = 1; i < argc; i++)
        if (!strncmp(argv[i], "cores=", 6)) cores = strtoull(argv[i] + 6, NULL, 10);
        else if (!strncmp(argv[i], "places=", 7)) places = strtoull(argv[i] + 7, NULL, 10);
        else if (!strcmp(argv[i], "card=here")) card = card_here();
        else if (!strcmp(argv[i], "card")) {
            const char *why = "";
            if (!(card = card_open(&why))) fprintf(stderr, "holarchy: no card: %s\n", why), exit(1);
        }
    if (cores != 1) crew = crew_open(cores);
    if (argc >= 6 && !strcmp(argv[1], "panel")) {
        run_panel(argv[2], strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10), argv[5], argc >= 7 && !strcmp(argv[6], "counters"),
                  argc >= 7 && !strcmp(argv[6], "wave"), argc >= 7 && !strcmp(argv[6], "steps"));
        crew_close(crew), card_close(card);
        return 0;
    }
    if (argc >= 6 && !strcmp(argv[1], "free")) {
        run_free(argv[2], strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10), strtoull(argv[5], NULL, 10),
                 argc < 7 || !strstr(argv[6], "nohold"), argc >= 7 && strstr(argv[6], "learn"), argc >= 7 && strstr(argv[6], "alone"),
                 argc < 7 || !strstr(argv[6], "noletters"));
        crew_close(crew), card_close(card);
        return 0;
    }
    if (argc >= 4 && !strcmp(argv[1], "books")) {
        run_books(argv[2], strtoull(argv[3], NULL, 10), argc >= 5 && argv[4][0] >= '0' && argv[4][0] <= '9' ? strtoull(argv[4], NULL, 10) : 2);
        crew_close(crew), card_close(card);
        return 0;
    }
    run_world();
    run_voices();
    run_places();
    crew_close(crew), card_close(card);
    return 0;
}
