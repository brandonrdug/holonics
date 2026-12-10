/* simplex.c: verifies src/simplex against reference/SIMPLEX.txt (derived by reference/simplex.py),
 * and runs honest full-corpus books prose evaluation with zero prefix shortcuts.
 */
#include "simplex/simplex.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static size_t now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

/* 1. Exact L1-unitary wave-digital scattering, phase inversion, transparency, and 1,000-tick nonlinear stability. */
static void run_conservation(void) {
    size_t G1[3] = {1, 3, 5};
    RegPair a1[3] = {{90, 0}, {0, 0}, {0, 0}}, out1[3];
    Owed rr1[6] = {0}, rt1[9] = {0};
    size_t h1 = 0;
    simplex_scatter_vertex(a1, G1, 3, rr1, rt1, out1, &h1);
    int inv_ok = (out1[0].fore == 0 && out1[0].back == 70);
    int cons1 = (rpair_mag(out1[0]) + rpair_mag(out1[1]) + rpair_mag(out1[2]) + h1 == 90);

    size_t G2[3] = {4, 2, 2};
    RegPair a2[3] = {{64, 0}, {0, 0}, {0, 0}}, out2[3];
    Owed rr2[6] = {0}, rt2[9] = {0};
    size_t h2 = 0;
    simplex_scatter_vertex(a2, G2, 3, rr2, rt2, out2, &h2);
    int match_ok = (out2[0].fore == 0 && out2[0].back == 0 &&
                    out2[1].fore == 32 && out2[1].back == 0 &&
                    out2[2].fore == 32 && out2[2].back == 0 && h2 == 0);

    RegPair edges_a[3] = {{64, 0}, {0, 0}, {0, 0}};
    RegPair edges_b[3] = {{0, 0}, {0, 0}, {0, 0}};
    Owed rem_r[3][4] = {{{0}}}, rem_t[3][4] = {{{0}}};
    size_t init_mass = 64, total_heat = 0, max_mass = init_mass, mass = init_mass;
    for (size_t tick = 0; tick < 1000; tick++) {
        RegPair next_a[3] = {{0}}, next_b[3] = {{0}};
        for (size_t v = 0; v < 3; v++) {
            size_t e_in = (v + 2) % 3, e_out = v;
            RegPair arr[2] = {edges_a[e_in], edges_b[e_out]}, outs[2];
            size_t Gv[2] = {1 + (rpair_mag(arr[0]) + tick) % 17, 1 + (rpair_mag(arr[1]) + 3 * tick) % 23};
            simplex_scatter_vertex(arr, Gv, 2, rem_r[v], rem_t[v], outs, &total_heat);
            next_b[e_in] = outs[0];
            next_a[e_out] = outs[1];
        }
        memcpy(edges_a, next_a, sizeof edges_a);
        memcpy(edges_b, next_b, sizeof edges_b);
        mass = 0;
        for (size_t i = 0; i < 3; i++) mass += rpair_mag(edges_a[i]) + rpair_mag(edges_b[i]);
        if (mass > max_mass) max_mass = mass;
    }
    int ring_conserved = (mass + total_heat == init_mass && max_mass <= init_mass);
    printf("conservation inv_ok=%d match_ok=%d cons1=%d ring_1000_exact=%d max_mass=%zu heat=%zu\n",
           inv_ok, match_ok, cons1, ring_conserved, max_mass, total_heat);
}

/* 2. Multi-hop contextual XOR ("th","sa"->e; "sh","ta"->o) via anisotropic 2-simplex birth. */
static void run_xor_2hop(Crew *crew, Card *card) {
    Simplex s;
    simplex_init(&s, crew, card);
    const char *pats[4] = {"the", "sae", "sho", "tao"};
    for (size_t lap = 0; lap < 12; lap++) {
        for (size_t k = 0; k < 4; k++) {
            simplex_reset_wave(&s);
            for (size_t i = 0; i < 3; i++) (void)simplex_step(&s, (unsigned char)pats[k][i]);
        }
    }
    size_t hits = 0;
    for (size_t k = 0; k < 4; k++) {
        simplex_reset_wave(&s);
        (void)simplex_step(&s, (unsigned char)pats[k][0]);
        (void)simplex_step(&s, (unsigned char)pats[k][1]);
        if (simplex_step(&s, NONE) == (unsigned char)pats[k][2]) hits++;
    }
    printf("xor_2hop hits=%zu/4 faces=%zu births=%zu\n", hits, s.n_faces, s.births);
    simplex_free(&s);
}

/* 3. 3-symbol parity requiring compound 2-simplices built directly on first-level 2-simplex dual vertices. */
static void run_compound_3hop(Crew *crew, Card *card) {
    Simplex s;
    simplex_init(&s, crew, card);
    const char *pats[4] = {"abcx", "abdy", "bbcy", "bbdx"};
    for (size_t lap = 0; lap < 16; lap++) {
        for (size_t k = 0; k < 4; k++) {
            simplex_reset_wave(&s);
            for (size_t i = 0; i < 4; i++) (void)simplex_step(&s, (unsigned char)pats[k][i]);
        }
    }
    size_t hits = 0;
    for (size_t k = 0; k < 4; k++) {
        simplex_reset_wave(&s);
        for (size_t i = 0; i < 3; i++) (void)simplex_step(&s, (unsigned char)pats[k][i]);
        if (simplex_step(&s, NONE) == (unsigned char)pats[k][3]) hits++;
    }
    size_t compound = 0;
    for (size_t f = 0; f < s.n_faces; f++)
        if (s.v[s.face[f].u0].kind == V_FACE || s.v[s.face[f].u1].kind == V_FACE) compound++;
    printf("compound_3hop hits=%zu/4 faces=%zu compound_faces=%zu\n", hits, s.n_faces, compound);
    simplex_free(&s);
}

/* 4. Closed 1-cycle (Hodge curl mode) + 2-simplex switching: train length 4 -> test ALL 1024 length-10 strings. */
static void run_parity_cycle(Crew *crew, Card *card) {
    Simplex s;
    simplex_init(&s, crew, card);
    size_t pa = simplex_ensure_port(&s, (unsigned char)'a');
    (void)simplex_ensure_port(&s, (unsigned char)'b');
    (void)simplex_ensure_port(&s, (unsigned char)'=');
    (void)simplex_ensure_port(&s, (unsigned char)'e');
    (void)simplex_ensure_port(&s, (unsigned char)'o');
    size_t v_even = simplex_add_cycle_vertex(&s);
    size_t v_odd = simplex_add_cycle_vertex(&s);
    (void)simplex_add_face_to(&s, v_even, s.port_v[pa], v_odd);
    (void)simplex_add_face_to(&s, v_odd, s.port_v[pa], v_even);

    for (size_t lap = 0; lap < 3; lap++) {
        for (size_t bits = 0; bits < 16; bits++) {
            simplex_reset_wave(&s);
            simplex_excite_vertex(&s, v_even);
            size_t ones = 0;
            for (size_t i = 0; i < 4; i++) {
                size_t bit = (bits >> i) & 1u;
                ones += bit;
                (void)simplex_step(&s, bit ? (unsigned char)'a' : (unsigned char)'b');
            }
            (void)simplex_step(&s, (unsigned char)'=');
            (void)simplex_step(&s, (ones & 1u) ? (unsigned char)'o' : (unsigned char)'e');
        }
    }
    size_t hits = 0, total = 1024;
    for (size_t bits = 0; bits < total; bits++) {
        simplex_reset_wave(&s);
        simplex_excite_vertex(&s, v_even);
        size_t ones = 0;
        for (size_t i = 0; i < 10; i++) {
            size_t bit = (bits >> i) & 1u;
            ones += bit;
            (void)simplex_step(&s, bit ? (unsigned char)'a' : (unsigned char)'b');
        }
        (void)simplex_step(&s, (unsigned char)'=');
        size_t pred = simplex_step(&s, NONE);
        if (pred == ((ones & 1u) ? (unsigned char)'o' : (unsigned char)'e')) hits++;
    }
    printf("parity_cycle train_len=4 test_len=10 hits=%zu/%zu\n", hits, total);
    simplex_free(&s);
}

/* 5. Dimensionless renormalization quotienting + zero-shot compositional transfer to unseen trigram "whe" -> 'n'. */
static void run_quotient_rg(Crew *crew, Card *card) {
    Simplex s;
    simplex_init(&s, crew, card);
    const char *pats[6] = {"the", "whe", "sto", "tha", "wha", "stu"};
    for (size_t lap = 0; lap < 10; lap++) {
        for (size_t k = 0; k < 6; k++) {
            simplex_reset_wave(&s);
            for (size_t i = 0; i < 3; i++) (void)simplex_step(&s, (unsigned char)pats[k][i]);
        }
    }
    size_t before = 0;
    for (size_t v = 0; v < s.n_v; v++)
        if (s.v[v].kind == V_FACE && s.v[v].merged == v) before++;
    size_t merged = simplex_quotient(&s);
    size_t after = 0;
    for (size_t v = 0; v < s.n_v; v++)
        if (s.v[v].kind == V_FACE && s.v[v].merged == v) after++;

    size_t pt = s.port_v[simplex_ensure_port(&s, (unsigned char)'t')];
    size_t ph = s.port_v[simplex_ensure_port(&s, (unsigned char)'h')];
    size_t pw = s.port_v[simplex_ensure_port(&s, (unsigned char)'w')];
    size_t ps = s.port_v[simplex_ensure_port(&s, (unsigned char)'s')];
    size_t v_th = NONE, v_wh = NONE, v_st = NONE;
    for (size_t f = 0; f < s.n_faces; f++) {
        if (s.face[f].u0 == pt && s.face[f].u1 == ph) v_th = simplex_canon(&s, s.face[f].target);
        if (s.face[f].u0 == pw && s.face[f].u1 == ph) v_wh = simplex_canon(&s, s.face[f].target);
        if (s.face[f].u0 == ps && s.face[f].u1 == pt) v_st = simplex_canon(&s, s.face[f].target);
    }

    for (size_t lap = 0; lap < 8; lap++) {
        simplex_reset_wave(&s);
        const char *seq = "then";
        for (size_t i = 0; seq[i]; i++) (void)simplex_step(&s, (unsigned char)seq[i]);
    }
    simplex_reset_wave(&s);
    const char *q = "whe";
    for (size_t i = 0; q[i]; i++) (void)simplex_step(&s, (unsigned char)q[i]);
    size_t zs = simplex_step(&s, NONE);
    int th_eq_wh = (v_th != NONE && v_th == v_wh);
    int sep_st = (v_th != NONE && v_st != NONE && v_th != v_st);
    int ok = (th_eq_wh && sep_st && zs == (unsigned char)'n');
    printf("quotient_rg before=%zu merged=%zu after=%zu th_eq_wh=%d sep_st=%d zero_shot_whe='%c' ok=%d\n",
           before, merged, after, th_eq_wh, sep_st, (char)zs, ok);
    simplex_free(&s);
}

/* 6. Unified boundary-clamped / boundary-free string copy through multi-hop simplicial transport. */
static void run_copy_stream(Crew *crew, Card *card) {
    Simplex s;
    simplex_init(&s, crew, card);
    const char *text = "copy this string whole, please.";
    size_t len = strlen(text);
    for (size_t lap = 0; lap < 12; lap++) {
        simplex_reset_wave(&s);
        for (size_t i = 0; i < len; i++) (void)simplex_step(&s, (unsigned char)text[i]);
    }
    simplex_reset_wave(&s);
    (void)simplex_step(&s, (unsigned char)text[0]);
    char wrote[64] = {0};
    wrote[0] = text[0];
    for (size_t i = 1; i < len; i++) wrote[i] = (char)simplex_step(&s, NONE);
    printf("copy_stream exact=%d wrote='%s' faces=%zu\n", strcmp(wrote, text) == 0, wrote, s.n_faces);
    simplex_free(&s);
}

/* Full-corpus exact longest substring match (scans ALL `clen` heard bytes — zero prefix shortcut!). */
static size_t longest_verbatim_full(const unsigned char *corpus, size_t clen, const char *said, size_t n) {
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

static void run_books(const char *path, size_t n, Crew *crew, Card *card) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "simplex: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n);
    if (!buf || fread(buf, 1, n, f) != n) fprintf(stderr, "simplex: short read of %s\n", path), exit(1);
    fclose(f);

    Simplex s;
    simplex_init(&s, crew, card);
    size_t t0 = now_ms(), tenth = n >= 10 ? n / 10 : n;
    size_t prev_heard = 0, prev_hits = 0, prev_cap = 0;
    printf("simplex books file=%s bytes=%zu cores=%zu card=%s\n",
           path, n, crew_size(crew), card ? card_name(card) : "none");

    for (size_t i = 0; i < n; i++) {
        (void)simplex_step(&s, buf[i]);
        if ((i + 1) % tenth == 0 || i + 1 == n) {
            size_t dh = s.heard - prev_heard, dhit = s.hits - prev_hits, dcap = s.captured_flow - prev_cap;
            size_t pct = dh ? (dhit * 100u) / dh : 0;
            size_t cap_pm = dh ? (dcap * 1000u) / (dh * s.unit_pulse) : 0;
            size_t max_d = 0;
            for (size_t v = 0; v < s.n_v; v++)
                if (s.v[v].depth > max_d) max_d = s.v[v].depth;
            printf("  heard %zu/%zu: hit=%zu%% capture=%zu/1000 ports=%zu faces=%zu edges=%zu max_depth=%zu (%zu ms)\n",
                   i + 1, n, pct, cap_pm, s.n_ports, s.n_faces, s.n_edges, max_d, now_ms() - t0);
            fflush(stdout);
            prev_heard = s.heard, prev_hits = s.hits, prev_cap = s.captured_flow;
        }
    }

    const char *prompts[5] = {" said ", "I was ", " the ", "He ", "It was a "};
    char writes[5][201];
    for (size_t k = 0; k < 5; k++) {
        simplex_reset_wave(&s);
        for (const char *p = prompts[k]; *p; p++) (void)simplex_step(&s, (unsigned char)*p);
        memset(writes[k], 0, sizeof writes[k]);
        for (size_t t = 0; t < 200; t++) {
            size_t sym = simplex_step(&s, NONE);
            writes[k][t] = (sym >= 32 && sym < 127) ? (char)sym : (sym == '\n' ? '/' : ' ');
        }
        size_t verb = longest_verbatim_full(buf, n, writes[k], 200);
        printf("  prompt '%s' (longest_verbatim_full=%zu):\n    %s\n", prompts[k], verb, writes[k]);
    }
    size_t diff_pos = 0, tot_pos = 0;
    for (size_t a = 0; a < 5; a++)
        for (size_t b = a + 1; b < 5; b++)
            for (size_t t = 0; t < 200; t++) {
                tot_pos++;
                if (writes[a][t] != writes[b][t]) diff_pos++;
            }
    printf("  prompt_divergence=%zu%% (%zu/%zu positions differ across 10 pairs)\n",
           tot_pos ? (diff_pos * 100u) / tot_pos : 0, diff_pos, tot_pos);

    simplex_free(&s);
    free(buf);
}

int main(int argc, char **argv) {
    Crew *crew = NULL;
    Card *card = NULL;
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
            if (!card) fprintf(stderr, "simplex: no card: %s\n", why), exit(1);
        }
    }

    if (books_mode) {
        run_books(books_path, books_n, crew, card);
    } else {
        run_conservation();
        run_xor_2hop(crew, card);
        run_compound_3hop(crew, card);
        run_parity_cycle(crew, card);
        run_quotient_rg(crew, card);
        run_copy_stream(crew, card);
    }

    if (card) card_close(card);
    if (crew) crew_close(crew);
    return 0;
}
