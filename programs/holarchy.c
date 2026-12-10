/* holarchy.c: the holarchy's lines (reference/HOLARCHY.txt, derived by reference/holarchy.py), and `holarchy books FILE N LEVELS`:
 * the holarchy hears the first N symbols of FILE, shows where its bottom level cuts the
 * next stretch it has not heard, then writes after five prompts, from its top level and from its bottom level alone, each write
 * shown whole with its longest piece found anywhere in what she heard. */
#include "holarchy/holarchy.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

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

static void run_books(const char *path, size_t n, size_t levels) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n + 400);
    size_t got = buf ? fread(buf, 1, n + 400, f) : 0;
    fclose(f);
    if (got < n) fprintf(stderr, "holarchy: short read of %s\n", path), exit(1);
    size_t ahead = got - n;

    Holarchy h;
    holarchy_init(&h, levels);
    size_t t0 = now_ms(), tenth = n >= 10 ? n / 10 : n;
    printf("holarchy books file=%s bytes=%zu levels=%zu\n", path, n, levels);
    for (size_t i = 0; i < n; i++) {
        holarchy_hear(&h, buf[i]);
        if ((i + 1) % tenth == 0 || i + 1 == n) {
            printf("  heard %zu:", i + 1);
            for (size_t k = 0; k < h.n; k++)
                printf(" L%zu(symbols=%zu units=%zu cuts=%zu)", k, h.lv[k].m.n_ports, h.lv[k].n_units, h.lv[k].cuts);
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
            for (size_t l = 0; l < h.n; l++) simplex_reset_wave(&h.lv[l].m), h.lv[l].at = 0, h.lv[l].held = 0;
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

/* A small world: 64 sentences of a subject, a verb and an object, heard in three orders (the j-th of a lap at j = i m modulo 64);
 * then where the bottom level cuts two sentences it has not heard, and what she writes after a prompt. */
static void run_world(void) {
    const char *subject[4] = {"the cat", "the dog", "a bird", "my aunt"}, *verb[4] = {"saw", "fed", "met", "heard"};
    const char *object[4] = {"the fox.", "a cow.", "her son.", "the king."};
    const size_t laps[3] = {37, 21, 13};
    char text[8192] = {0};
    size_t len = 0;
    for (size_t l = 0; l < 3; l++)
        for (size_t i = 0; i < 64; i++) {
            size_t j = i * laps[l] % 64;
            len += (size_t)snprintf(text + len, sizeof text - len, "%s %s %s ", subject[j % 4], verb[j / 4 % 4], object[j / 16 % 4]);
        }
    Holarchy h;
    holarchy_init(&h, 2);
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
    for (size_t l = 0; l < h.n; l++) simplex_reset_wave(&h.lv[l].m), h.lv[l].at = 0, h.lv[l].held = 0;
    for (const char *c = "the dog "; *c; c++) holarchy_hear(&h, (unsigned char)*c);
    holarchy_close(&h);
    size_t sym[256], w = 0;
    while (w < 120) {
        size_t m = holarchy_write(&h, sym + w, 256 - w);
        if (!m) break;
        w += m;
    }
    char out[121] = {0};
    for (size_t i = 0; i < w && i < 120; i++) out[i] = (char)sym[i];
    printf("write prompt='the dog ' wrote='%s'\n", out);
    holarchy_free(&h);
}

/* A long free write for the reads (tools/reads.py): she hears the first n bytes, then the prompt "I was " (in capitals if the world
 * has no lowercase), and writes `count` symbols from the top level of `levels`, raw, on standard output. */
static void run_free(const char *path, size_t n, size_t levels, size_t count) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holarchy: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n);
    size_t got = buf ? fread(buf, 1, n, f) : 0;
    fclose(f);
    bool lower = false;
    for (size_t i = 0; i < got && !lower; i++) lower = buf[i] >= 'a' && buf[i] <= 'z';
    Holarchy h;
    holarchy_init(&h, levels);
    for (size_t i = 0; i < got; i++) holarchy_hear(&h, buf[i]);
    for (const char *p = "I was "; *p; p++) holarchy_hear(&h, (unsigned char)(!lower && *p >= 'a' && *p <= 'z' ? *p - 'a' + 'A' : *p));
    holarchy_close(&h);
    size_t sym[4096], w = 0;
    while (w < count) {
        size_t m = holarchy_write(&h, sym, sizeof sym / sizeof *sym);
        if (!m) break;
        for (size_t i = 0; i < m && w < count; i++, w++) putchar((int)sym[i]);
    }
    holarchy_free(&h);
    free(buf);
}

int main(int argc, char **argv) {
    if (argc >= 6 && !strcmp(argv[1], "free")) {
        run_free(argv[2], strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10), strtoull(argv[5], NULL, 10));
        return 0;
    }
    if (argc >= 4 && !strcmp(argv[1], "books")) {
        run_books(argv[2], strtoull(argv[3], NULL, 10), argc >= 5 ? strtoull(argv[4], NULL, 10) : 2);
        return 0;
    }
    run_world();
    return 0;
}
