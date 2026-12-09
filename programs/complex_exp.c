/* complex_exp.c: isolated mechanism derivations and real-prose evaluation for src/complex (docs/COMPLETE_ARCHITECTURE.md).
 *
 * Modes:
 *   complex_exp [cores[=N]] [card|card=here] [trip=DIR]     run all 7 isolated mechanism derivations
 *   complex_exp books FILE N [cores[=N]] [card|card=here]   hear N bytes of prose and write whole from the 5 fixed prompts
 *
 * Zero floats, zero random draws, zero task routines: every test runs through the exact same `complex_step`.
 */
#include "complex/complex.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static ComplexCfg default_cfg(const size_t *adims, size_t na, const size_t *cdims, size_t nc) {
    return (ComplexCfg){
        .port_flow = 1024,
        .lag_depth = 6,
        .work_div = 2,
        .w_cap = 8192,
        .m_cap = 2048,
        .fast_gain = 128,
        .fast_leak_den = 32,
        .trace_leak_den = 24,
        .birth_defect = 256,
        .fission_thresh = 4096,
        .max_cells = 0,
        .fatigue_div = 16,
        .latch_count = 4,
        .arrival_dims = adims,
        .n_arrival_rings = na,
        .coarse_dims = cdims,
        .n_coarse_rings = nc,
    };
}

static size_t now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (size_t)ts.tv_sec * 1000u + (size_t)ts.tv_nsec / 1000000u;
}

/* 1. Nonlinear XOR: triples (0,0->0), (0,1->1), (1,0->1), (1,1->0) repeated with separator '|'. */
static void exp_xor(Crew *crew, Card *card) {
    const size_t adims[] = {4, 3};
    ComplexCfg cfg = default_cfg(adims, 2, NULL, 0);
    cfg.lag_depth = 4;
    cfg.fast_gain = 0;
    cfg.fatigue_div = 0;
    cfg.latch_count = 0;
    Complex c;
    complex_init(&c, &cfg, crew, card);

    const char *pat = "|000|011|101|110";
    size_t plen = strlen(pat);
    size_t last_hits = 0, last_total = 0;
    for (size_t lap = 0; lap < 20; lap++) {
        size_t hits = 0, total = 0;
        for (size_t i = 0; i < plen; i++) {
            size_t sym = (unsigned char)pat[i];
            size_t pred = complex_hear(&c, sym);
            if (i % 4 == 3) {
                total++;
                if (pred == sym) hits++;
            }
        }
        last_hits = hits, last_total = total;
    }
    printf("xor laps=20 bit_hits=%zu/%zu cells=%zu births=%zu fissions=%zu\n",
           last_hits, last_total, c.n_cells, c.stats.births, c.stats.fissions);
    complex_free(&c);
}

/* 2. Context disambiguation ("abcdbe"): after "ab" predicts c, after "db" predicts e, and writes whole via complex_write. */
static void exp_two_back(Crew *crew, Card *card) {
    const size_t adims[] = {3, 5};
    ComplexCfg cfg = default_cfg(adims, 2, NULL, 0);
    cfg.lag_depth = 4;
    cfg.fast_gain = 0;
    cfg.fatigue_div = 0;
    cfg.latch_count = 0;
    Complex c;
    complex_init(&c, &cfg, crew, card);

    const char *s = "abcdbe";
    size_t slen = strlen(s);
    for (size_t lap = 0; lap < 16; lap++)
        for (size_t i = 0; i < slen; i++) (void)complex_hear(&c, (unsigned char)s[i]);

    /* Test prompt "ab" then "db" via free writing (restarting medium between prompts). */
    char w_ab[13] = {0}, w_db[13] = {0};
    complex_reset_medium(&c);
    (void)complex_hear(&c, 'a');
    (void)complex_hear(&c, 'b');
    for (size_t i = 0; i < 12; i++) w_ab[i] = (char)complex_write(&c);

    complex_reset_medium(&c);
    (void)complex_hear(&c, 'd');
    (void)complex_hear(&c, 'b');
    for (size_t i = 0; i < 12; i++) w_db[i] = (char)complex_write(&c);

    printf("two_back ab->'%s' db->'%s' cells=%zu births=%zu\n", w_ab, w_db, c.n_cells, c.stats.births);
    complex_free(&c);
}

/* 3. Copy string: hears "copy this string whole, please." repeated, writes freely from "c". */
static void exp_copy_string(Crew *crew, Card *card) {
    const size_t adims[] = {3, 5, 7};
    ComplexCfg cfg = default_cfg(adims, 3, NULL, 0);
    cfg.lag_depth = 5;
    cfg.fast_gain = 0;
    cfg.fatigue_div = 0;
    cfg.latch_count = 0;
    Complex c;
    complex_init(&c, &cfg, crew, card);

    const char *s = "copy this string whole, please.";
    size_t slen = strlen(s);
    for (size_t lap = 0; lap < 16; lap++)
        for (size_t i = 0; i < slen; i++) (void)complex_hear(&c, (unsigned char)s[i]);

    complex_reset_medium(&c);
    char out[32] = {0};
    out[0] = 'c';
    (void)complex_hear(&c, 'c');
    for (size_t i = 1; i < slen; i++) out[i] = (char)complex_write(&c);
    size_t exact = strcmp(out, s) == 0 ? 1 : 0;
    printf("copy_string exact=%zu wrote='%s' cells=%zu births=%zu\n", exact, out, c.n_cells, c.stats.births);
    complex_free(&c);
}

/* 4. Modality-blind 28-wide periodic raster: coprime rings (4, 7) intersect at Z/28 with zero image-specific code. */
static void exp_raster28(Crew *crew, Card *card) {
    const size_t adims[] = {4, 7};
    ComplexCfg cfg = default_cfg(adims, 2, NULL, 0);
    cfg.lag_depth = 2;
    cfg.fast_gain = 0;
    cfg.trace_leak_den = 0;
    cfg.birth_defect = 1;        /* allow CRT pair intersections to birth even when majority '.' has low defect */
    cfg.fatigue_div = 0;
    cfg.latch_count = 0;
    Complex c;
    complex_init(&c, &cfg, crew, card);

    /* A 28-pixel row with a distinct multi-pixel bar & asymmetric landmark: period 28! */
    const char *row = "....###.....#.......##......";
    size_t w = strlen(row);
    size_t last_hits = 0;
    for (size_t lap = 0; lap < 20; lap++) {
        size_t hits = 0;
        for (size_t i = 0; i < w; i++) {
            size_t sym = (unsigned char)row[i];
            if (complex_hear(&c, sym) == sym) hits++;
        }
        last_hits = hits;
    }
    printf("raster28 width=%zu laps=20 hits=%zu/%zu cells=%zu births=%zu\n",
           w, last_hits, w, c.n_cells, c.stats.births);
    complex_free(&c);
}

/* 5. Fast Physarum associative binding + dihedral reflection on an UNSEEN string (zero slow training, zero navigator!). */
static void exp_fast_bind(Crew *crew, Card *card) {
    const size_t adims[] = {11};
    ComplexCfg cfg = default_cfg(adims, 1, NULL, 0);
    cfg.lag_depth = 0;           /* isolate pure ring-phase <-> boundary fast Physarum M binding! */
    cfg.work_div = 1000000;      /* keep slow W essentially zero so recall is purely fast M! */
    cfg.fast_gain = 1024;
    cfg.fast_leak_den = 256;
    cfg.trace_leak_den = 0;      /* disable Scale-1 traces to isolate pure ring-phase M */
    cfg.birth_defect = 2048;     /* no births needed */
    cfg.fatigue_div = 0;
    cfg.latch_count = 0;
    Complex c;
    complex_init(&c, &cfg, crew, card);

    const char *unseen = "holonics!";
    size_t len = strlen(unseen);
    for (size_t i = 0; i < len; i++) (void)complex_hear(&c, (unsigned char)unseen[i]);

    /* Reset ONLY the ring brush to 0 (keeping dilated fast Physarum conductances M!) and read freely forward! */
    c.arrival_torus.ring[0].at = 0;
    c.arrival_torus.ring[0].reversed = false;
    for (size_t p = 0; p < c.n_ports; p++) c.port_race[p] = 0;
    char fwd[16] = {0};
    for (size_t i = 0; i < len; i++) fwd[i] = (char)complex_write(&c);

    /* Now reflect the arrival ring (dihedral inversion!) starting at len - 1 and read freely backward! */
    c.arrival_torus.ring[0].at = len - 1;
    c.arrival_torus.ring[0].reversed = true;
    for (size_t p = 0; p < c.n_ports; p++) c.port_race[p] = 0;
    char rev[16] = {0};
    for (size_t i = 0; i < len; i++) rev[i] = (char)complex_write(&c);

    printf("fast_bind unseen='%s' fwd='%s' rev='%s'\n", unseen, fwd, rev);
    complex_free(&c);
}

/* 6. Long-distance Krohn-Rhodes latch: mode symbol ('S' or 'P') persists across variable neutral fillers 'x' until query '?'. */
static void exp_latch(Crew *crew, Card *card) {
    const size_t adims[] = {2, 3};
    ComplexCfg cfg = default_cfg(adims, 2, NULL, 0);
    cfg.lag_depth = 2;           /* shorter than the filler gap! Pure lags CANNOT bridge the gap! */
    cfg.fast_gain = 0;
    cfg.fatigue_div = 0;
    cfg.latch_count = 2;
    Complex c;
    complex_init(&c, &cfg, crew, card);

    /* Two sequences whose filler lengths exceed lag_depth=2: 'Axxxx?a' vs 'Bxxxxx?b' */
    const char *seq = "Axxxx?aBxxxxx?bAxxxxx?aBxxxx?b";
    size_t slen = strlen(seq);
    size_t last_hits = 0, last_tot = 0;
    for (size_t lap = 0; lap < 20; lap++) {
        size_t hits = 0, tot = 0;
        for (size_t i = 0; i < slen; i++) {
            size_t sym = (unsigned char)seq[i];
            size_t pred = complex_hear(&c, sym);
            if (i > 0 && seq[i - 1] == '?') {
                tot++;
                if (pred == sym) hits++;
            }
        }
        last_hits = hits, last_tot = tot;
    }
    printf("latch gap_gt_lag hits=%zu/%zu cells=%zu births=%zu\n", last_hits, last_tot, c.n_cells, c.stats.births);
    complex_free(&c);
}

/* 7. Bit-packed lossless checkpoint round-trip via src/store. */
static void exp_store(Crew *crew, Card *card, const char *dir) {
    const size_t adims[] = {3, 5};
    const size_t cdims[] = {3};
    ComplexCfg cfg = default_cfg(adims, 2, cdims, 1);
    cfg.lag_depth = 4;
    Complex a, b;
    complex_init(&a, &cfg, crew, card);

    const char *txt = "the quick brown fox jumps over the lazy dog. the quick brown fox ";
    size_t len = strlen(txt);
    for (size_t i = 0; i < len; i++) (void)complex_hear(&a, (unsigned char)txt[i]);

    char path[512];
    snprintf(path, sizeof path, "%s/complex_trip.store", dir);
    (void)remove(path);
    size_t octets = complex_store(&a, path);
    size_t read_octets = complex_load(&b, path, crew, card);

    char wa[25] = {0}, wb[25] = {0};
    for (size_t i = 0; i < 24; i++) wa[i] = (char)complex_write(&a), wb[i] = (char)complex_write(&b);
    size_t match = (octets == read_octets && strcmp(wa, wb) == 0) ? 1 : 0;
    printf("store_trip octets=%zu match=%zu wrote='%s'\n", octets, match, wa);
    (void)remove(path);
    complex_free(&a);
    complex_free(&b);
}

/* Longest substring of `said[0..n)` present in `corpus[0..clen)`. */
static size_t longest_verbatim(const unsigned char *corpus, size_t clen, const char *said, size_t n) {
    size_t best = 0;
    for (size_t i = 0; i < n; i++) {
        size_t k = best + 1;
        while (i + k <= n) {
            bool found = false;
            for (size_t j = 0; j + k <= clen; j++) {
                if (corpus[j] == (unsigned char)said[i] && memcmp(corpus + j, said + i, k) == 0) {
                    found = true;
                    break;
                }
            }
            if (!found) break;
            best = k, k++;
        }
    }
    return best;
}

/* Real-prose evaluation: hears N bytes from FILE, prints tenths and whole 200-char writes from the 5 fixed prompts. */
static void run_books(const char *path, size_t n, Crew *crew, Card *card) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "complex_exp: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n);
    if (!buf || fread(buf, 1, n, f) != n) fprintf(stderr, "complex_exp: short read of %s\n", path), exit(1);
    fclose(f);

    const size_t adims[] = {3, 4, 5, 7};
    const size_t cdims[] = {3, 5};
    ComplexCfg cfg = default_cfg(adims, 4, cdims, 2);
    cfg.lag_depth = 6;
    cfg.work_div = 3;
    cfg.fast_gain = 96;
    cfg.fast_leak_den = 48;
    cfg.trace_leak_den = 32;
    cfg.birth_defect = 320;
    cfg.fission_thresh = 3072;
    cfg.fatigue_div = 128;
    cfg.latch_count = 4;

    Complex c;
    complex_init(&c, &cfg, crew, card);

    size_t t0 = now_ms();
    size_t tenth = n >= 10 ? n / 10 : n;
    size_t prev_heard = 0, prev_hits = 0, prev_cap = 0;
    printf("complex books file=%s bytes=%zu cores=%zu card=%s\n",
           path, n, crew_size(crew), card ? card_name(card) : "none");

    for (size_t i = 0; i < n; i++) {
        (void)complex_hear(&c, buf[i]);
        if ((i + 1) % tenth == 0 || i + 1 == n) {
            size_t dh = c.stats.heard - prev_heard;
            size_t dhit = c.stats.hits - prev_hits;
            size_t dcap = c.stats.captured_flow - prev_cap;
            size_t pct = dh ? (dhit * 100u) / dh : 0;
            size_t cap_pm = dh ? (dcap * 1000u) / (dh * cfg.port_flow) : 0;
            printf("  heard %zu/%zu: hit=%zu%% capture=%zu/1000 ports=%zu cells=%zu edges=%zu births=%zu fissions=%zu peaks=%zu (%zu ms)\n",
                   i + 1, n, pct, cap_pm, c.n_ports, c.n_cells, c.n_edges,
                   c.stats.births, c.stats.fissions, c.stats.defect_peaks, now_ms() - t0);
            fflush(stdout);
            prev_heard = c.stats.heard, prev_hits = c.stats.hits, prev_cap = c.stats.captured_flow;
        }
    }

    /* Checkpoint trained complex so every one of the 5 prompts starts from the exact same crystallized state! */
    const char *snap = "/tmp/holonics_complex_books_snap.store";
    (void)remove(snap);
    size_t store_bytes = complex_store(&c, snap);
    printf("  checkpoint_store=%zu bytes (%zu edges, %zu cells)\n", store_bytes, c.n_edges, c.n_cells);

    const char *prompts[5] = {" said ", "I was ", " the ", "He ", "It was a "};
    char writes[5][201];
    for (size_t k = 0; k < 5; k++) {
        Complex p;
        (void)complex_load(&p, snap, crew, card);
        complex_reset_medium(&p);
        for (const char *s = prompts[k]; *s; s++) {
            size_t sym = (unsigned char)*s;
            if (p.n_ports) (void)complex_hear(&p, sym);
        }
        memset(writes[k], 0, sizeof writes[k]);
        for (size_t t = 0; t < 200; t++) {
            size_t sym = complex_write(&p);
            char ch = (sym >= 32 && sym < 127) ? (char)sym : (sym == '\n' ? '/' : ' ');
            writes[k][t] = ch;
        }
        size_t verb = longest_verbatim(buf, n < 200000 ? n : 200000, writes[k], 200);
        printf("  prompt '%s' (longest_verbatim=%zu):\n    %s\n", prompts[k], verb, writes[k]);
        complex_free(&p);
    }

    /* Measure pairwise prompt divergence (percentage of positions differing across all 10 prompt pairs). */
    size_t diff_pos = 0, tot_pos = 0;
    for (size_t a = 0; a < 5; a++)
        for (size_t b = a + 1; b < 5; b++)
            for (size_t t = 0; t < 200; t++) {
                tot_pos++;
                if (writes[a][t] != writes[b][t]) diff_pos++;
            }
    printf("  prompt_divergence=%zu%% (%zu/%zu positions differ across 10 pairs)\n",
           tot_pos ? (diff_pos * 100u) / tot_pos : 0, diff_pos, tot_pos);

    (void)remove(snap);
    complex_free(&c);
    free(buf);
}

int main(int argc, char **argv) {
    Crew *crew = NULL;
    Card *card = NULL;
    const char *trip_dir = "/tmp";
    bool books_mode = false;
    const char *books_path = NULL;
    size_t books_n = 0;

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "books") && i + 2 < argc) {
            books_mode = true;
            books_path = argv[++i];
            books_n = strtoull(argv[++i], NULL, 10);
        } else if (!strcmp(argv[i], "cores")) {
            crew = crew_open(0);
        } else if (!strncmp(argv[i], "cores=", 6)) {
            crew = crew_open(strtoull(argv[i] + 6, NULL, 10));
        } else if (!strcmp(argv[i], "card=here")) {
            card = card_here();
        } else if (!strcmp(argv[i], "card")) {
            const char *why = "";
            card = card_open(&why);
            if (!card) fprintf(stderr, "complex_exp: no card: %s\n", why), exit(1);
        } else if (!strncmp(argv[i], "trip=", 5)) {
            trip_dir = argv[i] + 5;
        }
    }

    if (books_mode) {
        run_books(books_path, books_n, crew, card);
    } else {
        exp_xor(crew, card);
        exp_two_back(crew, card);
        exp_copy_string(crew, card);
        exp_raster28(crew, card);
        exp_fast_bind(crew, card);
        exp_latch(crew, card);
        exp_store(crew, card, trip_dir);
    }

    if (card) card_close(card);
    if (crew) crew_close(crew);
    return 0;
}
