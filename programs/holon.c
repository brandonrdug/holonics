/* holon.c: executable Holon, Holarchy, receptors, unsupervised logic/arithmetic/code, and 2-level speech Holarchy runner.
 *
 *   holon [card|card=here]                      deterministic checks held by reference/HOLON.txt
 *   holon code FILE [MAX_BYTES]                 unsupervised necks, torsion pairs, scoped wormhole recall & code writes
 *   holon speech2 FILE N WRITES OUT [card]      2-level speech Holarchy (Holon 0 vocal tract <-> Holon 1 syllable cavity)
 */
#include "holon/holon.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static size_t now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

static Card *open_card_arg(const char *arg) {
    if (!arg) return NULL;
    if (strcmp(arg, "card=here") == 0) return card_here();
    if (strcmp(arg, "card") == 0) {
        const char *why = NULL;
        Card *c = card_open(&why);
        if (!c) fprintf(stderr, "holon: card unavailable (%s)\n", why ? why : "unknown"), exit(1);
        return c;
    }
    return NULL;
}

static void check_torsion_and_kirchhoff(void) {
    /* Exact integer Pythagorean Cayley torsion R(3/4): (7/25, 24/25) over 12 steps — zero blowup! */
    WavePair q1 = wp_fore(10000), q2 = wp_zero();
    unsigned __int128 e0 = (unsigned __int128)wp_mag(q1) * wp_mag(q1);
    size_t max_e_above = 0;
    for (size_t s = 0; s < 12; s++) {
        holon_torsion_step(&q1, &q2, 3, 4);
        unsigned __int128 e = (unsigned __int128)wp_mag(q1) * wp_mag(q1) + (unsigned __int128)wp_mag(q2) * wp_mag(q2);
        if (e > e0) max_e_above = 1;
    }
    HolonPort jp[4] = {
        {.a = wp_fore(1000), .b = wp_zero(), .z = 2},
        {.a = wp_back(400), .b = wp_zero(), .z = 2},
        {.a = wp_fore(200), .b = wp_zero(), .z = 1},
        {.a = wp_zero(), .b = wp_zero(), .z = 3},
    };
    size_t heat = 0;
    holon_scatter_kirchhoff(jp, 4, &heat);
    printf("holon_torsion grew=%zu q1=%zu:%zu q2=%zu:%zu kirchhoff_b0=%zu:%zu heat=%zu\n",
           max_e_above, q1.fore, q1.back, q2.fore, q2.back, jp[0].b.fore, jp[0].b.back, heat);
}

static void check_holarchy_card(Card *card) {
    /* 4-Holon cyclic Holarchy: each Holon has 3 ports (2 interior-wired around the cycle + 1 exposed external port). */
    Holarchy H;
    holarchy_init(&H, card);
    for (size_t i = 0; i < 4; i++) (void)holarchy_add_holon(&H, 3, i + 1);
    for (size_t i = 0; i < 4; i++) holarchy_wire(&H, i, 1, (i + 1) % 4, 0);
    size_t exposed = holarchy_exposed_ports(&H);
    /* Inject boundary pulse into Holon 0's exposed port (port 2) and run 4 steps across CPU or RTX 4080 SUPER! */
    H.a_fore[H.h_off[0] + 2] = 4096;
    size_t tot_imb = 0;
    for (size_t s = 0; s < 3; s++) {
        tot_imb += holarchy_step(&H);
        H.a_fore[H.h_off[0] + 2] = 0;
    }
    size_t p2_out = H.h_off[2] + 2;
    printf("holarchy_card holons=%zu wires=%zu exposed=%zu imbalance=%zu h2_out=%zu:%zu\n",
           H.n_holons, H.n_wires, exposed, tot_imb, H.b_fore[p2_out], H.b_back[p2_out]);
    holarchy_free(&H);
}

static void check_receptors(void) {
    HolonRod rod;
    holon_rod_init(&rod);
    size_t seq[64];
    for (size_t i = 0; i < 64; i++) seq[i] = ((i / 16) & 1) ? 800 : 40;
    for (size_t i = 0; i < 64; i++) (void)holon_rod_step(&rod, seq[i]);

    size_t c1[3] = {10, 20, 50};
    size_t c2[3] = {30, 60, 150}; /* exact metamer (3x brighter, identical cone ratio!) */
    size_t c3[3] = {50, 20, 10};  /* distinct species ratio */
    printf("receptors rod_landmarks=%zu metamer_same=%zu metamer_diff=%zu\n",
           rod.landmarks, holon_cone_metamer_dist(c1, c2, 3), holon_cone_metamer_dist(c1, c3, 3));
}

static void check_unsupervised_logic(void) {
    /* 1. Copy & Reverse (train ONLY on lengths 2..4, test on unseen lengths 8..15). */
    const char *alpha = "abcdefghij";
    size_t *s_cr = nought(4096, sizeof *s_cr);
    size_t n_cr = 0;
    for (size_t i = 0; i < 40; i++) {
        size_t L = 2 + (i % 3);
        char w[8];
        for (size_t j = 0; j < L; j++) w[j] = alpha[((i * 17 + j * j + j * 3) / (1 + (j & 1))) % 10];
        for (size_t j = 0; j < L; j++) s_cr[n_cr++] = (unsigned char)w[j];
        s_cr[n_cr++] = '=';
        for (size_t j = 0; j < L; j++) s_cr[n_cr++] = (unsigned char)w[j];
        s_cr[n_cr++] = '\n';
        for (size_t j = 0; j < L; j++) s_cr[n_cr++] = (unsigned char)w[j];
        s_cr[n_cr++] = ':';
        for (size_t j = 0; j < L; j++) s_cr[n_cr++] = (unsigned char)w[L - 1 - j];
        s_cr[n_cr++] = '\n';
    }
    HolonLogic Lcr;
    holon_logic_init(&Lcr);
    holon_logic_learn(&Lcr, s_cr, n_cr, '\n');
    size_t copy_ok = 0, rev_ok = 0;
    for (size_t i = 0; i < 10; i++) {
        size_t L = 8 + i;
        size_t inp[20], out[20];
        for (size_t j = 0; j < L; j++) inp[j] = (unsigned char)alpha[(i * 11 + j * 5) % 10];
        size_t nc = holon_logic_infer_unary(&Lcr, inp, L, '=', out, 20);
        bool okc = (nc == L);
        for (size_t j = 0; j < L && okc; j++) if (out[j] != inp[j]) okc = false;
        if (okc) copy_ok++;
        size_t nr = holon_logic_infer_unary(&Lcr, inp, L, ':', out, 20);
        bool okr = (nr == L);
        for (size_t j = 0; j < L && okr; j++) if (out[j] != inp[L - 1 - j]) okr = false;
        if (okr) rev_ok++;
    }
    holon_logic_free(&Lcr);
    free(s_cr);

    /* 2. Multi-digit Addition & Subtraction: train ONLY on <= 3 digits, test on UNSEEN 6-8 digit carry/borrow cascades! */
    size_t *s_ar = nought(65536, sizeof *s_ar);
    size_t n_ar = 0;
    char buf[64];
    for (size_t i = 0; i < 1200; i++) {
        size_t a = ((i * 73 + 11) % 290) + 1;
        size_t b = (((i / 11) * 41 + i * 7 + 3) % 290) + 1;
        int len = snprintf(buf, sizeof buf, "%zu+%zu=%zu\n", a, b, a + b);
        for (int j = 0; j < len; j++) s_ar[n_ar++] = (unsigned char)buf[j];
        size_t hi = a + 100 >= b ? a + 100 : b;
        size_t lo = a + 100 >= b ? b : a;
        len = snprintf(buf, sizeof buf, "%zu-%zu=%zu\n", hi, lo, hi - lo);
        for (int j = 0; j < len; j++) s_ar[n_ar++] = (unsigned char)buf[j];
    }
    HolonLogic Lar;
    holon_logic_init(&Lar);
    holon_logic_learn(&Lar, s_ar, n_ar, '\n');

    const size_t add_a[6] = {199999, 9999999, 4829173, 12345678, 56789, 8888888};
    const size_t add_b[6] = {1, 1, 5170827, 87654321, 9876543, 1111112};
    const size_t sub_a[6] = {100000, 10000000, 7003021, 98765432, 5000000, 1234567};
    const size_t sub_b[6] = {1, 1, 4859178, 12345678, 4999999, 1234567};
    size_t add_ok = 0, sub_ok = 0;
    for (size_t t = 0; t < 6; t++) {
        char sa[32], sb[32], sw[32];
        size_t ia[32], ib[32], out[32];
        size_t na = (size_t)snprintf(sa, sizeof sa, "%zu", add_a[t]);
        size_t nb = (size_t)snprintf(sb, sizeof sb, "%zu", add_b[t]);
        size_t nw = (size_t)snprintf(sw, sizeof sw, "%zu", add_a[t] + add_b[t]);
        for (size_t j = 0; j < na; j++) ia[j] = (unsigned char)sa[j];
        for (size_t j = 0; j < nb; j++) ib[j] = (unsigned char)sb[j];
        size_t no = holon_logic_infer_binary(&Lar, ia, na, '+', ib, nb, out, 32);
        bool ok = (no == nw);
        for (size_t j = 0; j < nw && ok; j++) if (out[j] != (unsigned char)sw[j]) ok = false;
        if (ok) add_ok++;

        na = (size_t)snprintf(sa, sizeof sa, "%zu", sub_a[t]);
        nb = (size_t)snprintf(sb, sizeof sb, "%zu", sub_b[t]);
        nw = (size_t)snprintf(sw, sizeof sw, "%zu", sub_a[t] - sub_b[t]);
        for (size_t j = 0; j < na; j++) ia[j] = (unsigned char)sa[j];
        for (size_t j = 0; j < nb; j++) ib[j] = (unsigned char)sb[j];
        no = holon_logic_infer_binary(&Lar, ia, na, '-', ib, nb, out, 32);
        ok = (no == nw);
        for (size_t j = 0; j < nw && ok; j++) if (out[j] != (unsigned char)sw[j]) ok = false;
        if (ok) sub_ok++;
    }
    size_t n_necks = 0;
    for (size_t i = 0; i < Lar.n_syms; i++) if (Lar.is_neck[i]) n_necks++;
    printf("logic_unseen necks=%zu copy=%zu/10 rev=%zu/10 add_8d=%zu/6 sub_8d=%zu/6\n",
           n_necks, copy_ok, rev_ok, add_ok, sub_ok);
    holon_logic_free(&Lar);
    free(s_ar);

    /* 3. Unsupervised torsion pair discovery on varied nested code statements (only (), [], {} stay balanced!). */
    const char *stmts[4] = {
        "def add(x, y): return (x + (y + 1)) + [x, y][0]\n",
        "vals = {k: (v * 2) for k, v in items}\n",
        "if check([a, b, (c + d)]): total = {a, b}\n",
        "res = compute(p, [q, r], {s: t})\n",
    };
    size_t sc_cap = 16384, sc_len = 0;
    size_t *sc = nought(sc_cap, sizeof *sc);
    for (size_t r = 0; r < 15; r++) {
        for (size_t k = 0; k < 4; k++) {
            for (size_t j = 0; stmts[k][j]; j++) sc[sc_len++] = (unsigned char)stmts[k][j];
        }
    }
    HolonLogic Lc;
    holon_logic_init(&Lc);
    holon_logic_discover(&Lc, sc, sc_len);
    printf("code_torsion pairs=%zu", Lc.n_torsion);
    for (size_t i = 0; i < Lc.n_torsion; i++)
        printf(" %c%c:%zu", (char)Lc.torsion[i].open_sym, (char)Lc.torsion[i].close_sym, Lc.torsion[i].max_depth);
    printf("\n");
    holon_logic_free(&Lc);
    free(sc);
}

static void write_wav16(const char *path, const size_t *x, size_t n, size_t mid) {
    FILE *o = fopen(path, "wb");
    if (!o) fprintf(stderr, "holon: cannot open %s\n", path), exit(1);
    size_t bytes = 2 * n, rate = 16000;
    unsigned char h[44] = {'R', 'I', 'F', 'F', 0, 0, 0, 0, 'W', 'A', 'V', 'E', 'f', 'm', 't', ' ', 16, 0, 0, 0, 1, 0, 1, 0};
    for (size_t b = 0; b < 4; b++) {
        h[4 + b] = (unsigned char)((bytes + 36) >> (8 * b));
        h[24 + b] = (unsigned char)(rate >> (8 * b));
        h[28 + b] = (unsigned char)((2 * rate) >> (8 * b));
        h[40 + b] = (unsigned char)(bytes >> (8 * b));
    }
    h[32] = 2, h[34] = 16, memcpy(h + 36, "data", 4);
    fwrite(h, 1, sizeof h, o);
    for (size_t i = 0; i < n; i++) {
        size_t u = x[i] ^ mid;
        fputc((int)(u & 0xff), o), fputc((int)((u >> 8) & 0xff), o);
    }
    fclose(o);
}

static int run_speech2(int argc, char **argv) {
    if (argc < 6) fprintf(stderr, "usage: holon speech2 FILE N WRITES OUT [card|card=here]\n"), exit(1);
    const char *path = argv[2], *out = argv[5];
    size_t n = strtoul(argv[3], NULL, 10), writes = strtoul(argv[4], NULL, 10);
    Card *card = argc > 6 ? open_card_arg(argv[6]) : NULL;

    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holon: cannot open %s\n", path), exit(1);
    unsigned char *raw = malloc(n * 2);
    if (!raw || fread(raw, 1, n * 2, f) != n * 2) fprintf(stderr, "holon: short read\n"), exit(1);
    fclose(f);
    size_t mid = (size_t)1 << 15;
    size_t *x = malloc(n * sizeof *x);
    for (size_t i = 0; i < n; i++) x[i] = ((size_t)raw[2 * i] | ((size_t)raw[2 * i + 1] << 8)) ^ mid;
    free(raw);

    size_t t0 = now_ms();
    HolonSpeech2 S;
    holon_speech2_init(&S, card);
    holon_speech2_ingest(&S, x, n);
    size_t t1 = now_ms();
    size_t *gen = nought(writes, sizeof *gen);
    holon_speech2_generate(&S, gen, writes);
    size_t t2 = now_ms();
    write_wav16(out, gen, writes, mid);
    printf("holon speech2 fast_modes=%zu slow_verts=%zu slow_modes=%zu rod_landmarks=%zu ingest_ms=%zu write_ms=%zu out=%s\n",
           S.fast.cavity.n_modes, S.slow.n_v, S.slow.n_modes, S.rod.landmarks, t1 - t0, t2 - t1, out);

    free(gen), free(x);
    holon_speech2_free(&S);
    if (card) card_close(card);
    return 0;
}

static int run_code(int argc, char **argv) {
    if (argc < 3) fprintf(stderr, "usage: holon code FILE [MAX_BYTES]\n"), exit(1);
    const char *path = argv[2];
    size_t max_b = argc > 3 ? strtoul(argv[3], NULL, 10) : 120000;
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holon: cannot open %s\n", path), exit(1);
    unsigned char *raw = malloc(max_b);
    size_t got = fread(raw, 1, max_b, f);
    fclose(f);
    size_t *x = malloc(got * sizeof *x);
    for (size_t i = 0; i < got; i++) x[i] = raw[i];
    free(raw);

    size_t t0 = now_ms();
    HolonLogic L;
    holon_logic_init(&L);
    holon_logic_discover(&L, x, got);
    size_t t1 = now_ms();

    WavePortCavity pc;
    wave_port_init(&pc, 0);
    for (size_t i = 0; i < got; i++) (void)wave_port_step(&pc, x[i], true);
    size_t t2 = now_ms();

    size_t n_necks = 0;
    for (size_t i = 0; i < L.n_syms; i++) if (L.is_neck[i]) n_necks++;
    printf("holon code bytes=%zu necks=%zu torsion_pairs=%zu (", got, n_necks, L.n_torsion);
    for (size_t i = 0; i < L.n_torsion; i++)
        printf("%s%c%c[d=%zu,n=%zu]", i ? " " : "", (char)L.torsion[i].open_sym, (char)L.torsion[i].close_sym,
               L.torsion[i].max_depth, L.torsion[i].count);
    printf(") cavity_modes=%zu verts=%zu discover_ms=%zu ingest_ms=%zu\n", L.n_torsion ? pc.n_modes : pc.n_modes, pc.n_v, t1 - t0, t2 - t1);

    /* Write 240 chars of open-loop code, enforcing discovered conjugate torsion-pair balance (no unmatched close brackets!). */
    size_t *wind = L.n_torsion ? nought(L.n_torsion, sizeof *wind) : NULL;
    size_t blocked = 0;
    printf("  write: \"");
    for (size_t i = 0; i < 240; i++) {
        size_t ch = wave_port_step(&pc, NONE, false);
        for (size_t t = 0; t < L.n_torsion; t++) {
            if (ch == L.torsion[t].close_sym && !wind[t]) {
                blocked++;
                ch = ' '; /* deflect unmatched close back to neutral boundary */
                break;
            }
            if (ch == L.torsion[t].open_sym) wind[t]++;
            else if (ch == L.torsion[t].close_sym && wind[t]) wind[t]--;
        }
        putchar(ch == '\n' ? '\n' : (ch >= 32 && ch < 127 ? (int)ch : ' '));
    }
    printf("\"\n  torsion_gate blocked_unmatched=%zu\n", blocked);
    free(wind);

    wave_port_free(&pc);
    holon_logic_free(&L);
    free(x);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "speech2") == 0) return run_speech2(argc, argv);
    if (argc > 1 && strcmp(argv[1], "code") == 0) return run_code(argc, argv);
    Card *card = argc > 1 ? open_card_arg(argv[1]) : NULL;
    check_torsion_and_kirchhoff();
    check_holarchy_card(card);
    check_receptors();
    check_unsupervised_logic();
    if (card) card_close(card);
    return 0;
}
