/* holon.c: executable Holon, Holarchy, receptors, unsupervised logic/arithmetic/code, scoped wormholes, 2-level speech,
 * and 3-Holon cross-modal Audio <-> Text proper-time Holarchy runner.
 *
 *   holon [card|card=here]                                       deterministic checks held by reference/HOLON.txt
 *   holon code FILE [MAX_BYTES]                                  unsupervised necks, torsion pairs, live HolonScope writes
 *   holon speech2 FILE N WRITES OUT [card|card=here]             2-level speech Holarchy (vocal tract <-> syllable cavity)
 *   holon cross INDEX_TSV N_TR N_TE WRITES OUT [card|card=here]  3-Holon Audio <-> Text proper-time Holarchy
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

static void check_scope_wormhole(void) {
    const char *corpus =
        "def add(item, gain):\n    out = item + gain\n    return out\n"
        "def mul(val, step):\n    res = val * step\n    return res\n"
        "def mix(left, right):\n    sum = left - right\n    return sum\n"
        "def shift(offset, scale):\n    grid = offset + scale\n    return grid\n";
    size_t clen = strlen(corpus), n = clen * 12;
    size_t *st = nought(n, sizeof *st);
    for (size_t r = 0; r < 12; r++)
        for (size_t i = 0; i < clen; i++) st[r * clen + i] = (unsigned char)corpus[i];

    HolonLogic L;
    holon_logic_init(&L);
    holon_logic_discover(&L, st, n);
    WavePortCavity pc;
    wave_port_init(&pc, 0);
    for (size_t i = 0; i < n; i++) (void)wave_port_step(&pc, st[i], true);

    /* Ensure all lowercase alphabet ports exist in cavity so unseen variable letters can be emitted. */
    for (size_t c = 'a'; c <= 'z'; c++) (void)wave_port_ensure(&pc, c);
    (void)wave_port_ensure(&pc, '_');

    HolonScope sc;
    holon_scope_init(&sc, &L, '\n');
    const char *fn = "def run(items, scale):\n    zq_grid = items\n    return zq";
    wave_port_reset(&pc);
    for (size_t i = 0; fn[i]; i++) {
        size_t ch = (unsigned char)fn[i];
        (void)wave_port_step(&pc, ch, false);
        holon_scope_step(&sc, ch);
    }
    size_t bound_in = sc.n_entries;
    char comp[16] = {0};
    for (size_t i = 0; i < 5; i++) comp[i] = (char)holon_scope_write_step(&pc, &sc);
    /* Drop back to indent 0 -> local zq_grid must unwind! */
    const char *outer = "\npass\n";
    for (size_t i = 0; outer[i]; i++) holon_scope_step(&sc, (unsigned char)outer[i]);
    size_t bound_after = sc.n_entries;

    printf("scope_wormhole bound_in=%zu recalled=zq%s hits=%zu bound_after_unwind=%zu\n",
           bound_in, comp, sc.wormhole_hits, bound_after);
    holon_scope_free(&sc);
    wave_port_free(&pc);
    holon_logic_free(&L);
    free(st);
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

    /* Live HolonScope: boundary-reflected torsion gate + scoped wormhole variable binding during open-loop writing! */
    HolonScope sc;
    holon_scope_init(&sc, &L, '\n');
    /* Prime live scope from a clean function header so we can observe both open-loop writing AND live wormhole recall. */
    const char *seed = "def compute(items, factor):\n    total_sum = 0\n    for val in items:\n        total_sum = ";
    wave_port_reset(&pc);
    for (size_t i = 0; seed[i]; i++) {
        size_t ch = (unsigned char)seed[i];
        (void)wave_port_step(&pc, ch, false);
        holon_scope_step(&sc, ch);
    }
    printf("  seeded_scope entries=%zu\n  write: \"%s", sc.n_entries, seed);
    for (size_t i = 0; i < 320; i++) {
        size_t ch = holon_scope_write_step(&pc, &sc);
        putchar(ch == '\n' ? '\n' : (ch >= 32 && ch < 127 ? (int)ch : ' '));
    }
    printf("\"\n  scope_gate blocked_unmatched=%zu wormhole_hits=%zu\n", sc.blocked_closers, sc.wormhole_hits);

    /* Unseen-variable wormhole test: bind a brand-new identifier "zq_flux" never seen in training & test completion! */
    holon_scope_reset(&sc);
    wave_port_reset(&pc);
    const char *novel = "def transform(items, gain):\n    zq_flux = items\n    return zq";
    for (size_t i = 0; novel[i]; i++) {
        size_t ch = (unsigned char)novel[i];
        (void)wave_port_step(&pc, ch, false);
        holon_scope_step(&sc, ch);
    }
    char rec[16] = {0};
    for (size_t i = 0; i < 5; i++) rec[i] = (char)holon_scope_write_step(&pc, &sc);
    printf("  novel_wormhole prompt=\"...return zq\" -> \"zq%s\" (exact=%s)\n",
           rec, strcmp(rec, "_flux") == 0 ? "YES" : "NO");

    holon_scope_free(&sc);
    wave_port_free(&pc);
    holon_logic_free(&L);
    free(x);
    return 0;
}

typedef struct {
    char *pcm_path;
    char *transcript;
    size_t *pcm;
    size_t n_pcm;
    size_t *txt;
    size_t n_txt;
} CrossPairItem;

static size_t *read_pcm16_unsigned(const char *path, size_t *out_n) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "holon cross: cannot open %s\n", path), exit(1);
    fseek(f, 0, SEEK_END);
    size_t sz = (size_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t n = sz / 2;
    unsigned char *raw = malloc(n * 2);
    if (!raw || fread(raw, 1, n * 2, f) != n * 2) fprintf(stderr, "holon cross: short read on %s\n", path), exit(1);
    fclose(f);
    size_t mid = (size_t)1 << 15;
    size_t *x = malloc(n * sizeof *x);
    for (size_t i = 0; i < n; i++) x[i] = ((size_t)raw[2 * i] | ((size_t)raw[2 * i + 1] << 8)) ^ mid;
    free(raw);
    *out_n = n;
    return x;
}

static int run_cross(int argc, char **argv) {
    if (argc < 7)
        fprintf(stderr, "usage: holon cross INDEX_TSV N_TRAIN N_TEST WRITES OUT_WAV [card|card=here] [PROMPT]\n"), exit(1);
    const char *idx_path = argv[2], *out_wav = argv[6];
    size_t n_tr = strtoul(argv[3], NULL, 10), n_te = strtoul(argv[4], NULL, 10), writes = strtoul(argv[5], NULL, 10);
    Card *card = argc > 7 ? open_card_arg(argv[7]) : NULL;
    const char *prompt_s = argc > 8 ? argv[8] : NULL;
    if (argc > 7 && !card && strcmp(argv[7], "cpu") != 0) prompt_s = argv[7];

    FILE *f = fopen(idx_path, "rb");
    if (!f) fprintf(stderr, "holon cross: cannot open %s\n", idx_path), exit(1);
    size_t need = n_tr + n_te, n_items = 0;
    CrossPairItem *items = nought(need, sizeof *items);
    char line[4096];
    while (n_items < need && fgets(line, (int)sizeof line, f)) {
        char *tab = strchr(line, '\t');
        if (!tab) continue;
        *tab = 0;
        char *tr = tab + 1;
        size_t tlen = strlen(tr);
        while (tlen && (tr[tlen - 1] == '\n' || tr[tlen - 1] == '\r')) tr[--tlen] = 0;
        if (!tlen) continue;
        items[n_items].pcm_path = strdup(line);
        items[n_items].transcript = strdup(tr);
        items[n_items].pcm = read_pcm16_unsigned(line, &items[n_items].n_pcm);
        items[n_items].n_txt = tlen;
        items[n_items].txt = nought(tlen, sizeof(size_t));
        for (size_t i = 0; i < tlen; i++) items[n_items].txt[i] = (unsigned char)tr[i];
        n_items++;
    }
    fclose(f);
    if (n_items < n_tr) n_tr = n_items;
    if (n_items - n_tr < n_te) n_te = n_items - n_tr;

    size_t tot_samples = 0, tot_chars = 0;
    for (size_t i = 0; i < n_tr; i++) tot_samples += items[i].n_pcm, tot_chars += items[i].n_txt;

    size_t t0 = now_ms();
    HolonCrossModal C;
    holon_cross_init(&C, card);
    /* Pass 1: settle single-speaker vocal-tract cavity across all training utterances (on card if attached). */
    for (size_t i = 0; i < n_tr; i++) holon_cross_feed_audio(&C, items[i].pcm, items[i].n_pcm);
    size_t t1 = now_ms();
    /* Pass 2: couple paired (audio, transcript) utterances through cumulative active energy proper-time clock. */
    for (size_t i = 0; i < n_tr; i++) holon_cross_pair(&C, items[i].pcm, items[i].n_pcm, items[i].txt, items[i].n_txt);
    size_t t2 = now_ms();

    printf("holon cross train_utts=%zu audio_s=%zu.%zu text_chars=%zu plen=%zu kl_ord=%zu aud_modes=%zu txt_modes=%zu slow_modes=%zu pass1_ms=%zu pass2_ms=%zu\n",
           n_tr, tot_samples / 16000, (tot_samples % 16000) / 1600, tot_chars,
           C.audio.fast.packet_len, C.audio.fast.kl_order, C.audio.fast.cavity.n_modes,
           C.text.n_modes, C.audio.slow.n_modes, t1 - t0, t2 - t1);

    /* Held-out Audio <-> Text Cross-Modal Resonance Retrieval (zero learning!). */
    if (n_te > 1) {
        size_t top1 = 0;
        unsigned __int128 sum_true = 0, sum_wrong = 0;
        size_t n_wrong = 0;
        for (size_t i = 0; i < n_te; i++) {
            size_t best_j = 0, best_sc = 0, true_sc = 0;
            for (size_t j = 0; j < n_te; j++) {
                size_t sc = holon_cross_resonance_score(&C, items[n_tr + i].pcm, items[n_tr + i].n_pcm,
                                                        items[n_tr + j].txt, items[n_tr + j].n_txt);
                if (j == i) true_sc = sc;
                else sum_wrong += sc, n_wrong++;
                if (sc > best_sc) best_sc = sc, best_j = j;
            }
            sum_true += true_sc;
            if (best_j == i) top1++;
        }
        printf("  held_out_retrieval top1=%zu/%zu mean_true_res=%zu mean_wrong_res=%zu\n",
               top1, n_te, (size_t)(sum_true / n_te), n_wrong ? (size_t)(sum_wrong / n_wrong) : 0);
    }

    /* Open-loop text-steered speech generation! */
    size_t *gen_pcm = nought(writes, sizeof *gen_pcm);
    size_t *gen_txt = nought(1024, sizeof *gen_txt);
    size_t *pr_arr = NULL, pr_len = 0;
    if (prompt_s && prompt_s[0]) {
        pr_len = strlen(prompt_s);
        pr_arr = nought(pr_len, sizeof *pr_arr);
        for (size_t i = 0; i < pr_len; i++) pr_arr[i] = (unsigned char)prompt_s[i];
    }
    size_t t3 = now_ms();
    size_t n_ch = holon_cross_generate(&C, pr_arr, pr_len, gen_txt, 1024, gen_pcm, writes);
    size_t t4 = now_ms();
    size_t mid = (size_t)1 << 15;
    write_wav16(out_wav, gen_pcm, writes, mid);

    unsigned __int128 smag = 0, sdx = 0;
    for (size_t i = 0; i < writes; i++) {
        size_t a = gen_pcm[i] >= mid ? gen_pcm[i] - mid : mid - gen_pcm[i];
        smag += a;
        if (i) sdx += gen_pcm[i] >= gen_pcm[i - 1] ? gen_pcm[i] - gen_pcm[i - 1] : gen_pcm[i - 1] - gen_pcm[i];
    }
    size_t mmag = (size_t)(smag / writes);
    size_t mdx = (size_t)(sdx / (writes > 1 ? writes - 1 : 1));
    printf("  cross_gen samples=%zu mean_mag=%zu roughness_x100=%zu write_ms=%zu out=%s\n  steered_text: \"",
           writes, mmag, mmag ? (mdx * 100) / mmag : 0, t4 - t3, out_wav);
    for (size_t i = 0; i < n_ch; i++) putchar((gen_txt[i] >= 32 && gen_txt[i] < 127) ? (int)gen_txt[i] : ' ');
    printf("\"\n");

    free(pr_arr), free(gen_txt), free(gen_pcm);
    for (size_t i = 0; i < n_items; i++)
        free(items[i].pcm_path), free(items[i].transcript), free(items[i].pcm), free(items[i].txt);
    free(items);
    holon_cross_free(&C);
    if (card) card_close(card);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "speech2") == 0) return run_speech2(argc, argv);
    if (argc > 1 && strcmp(argv[1], "code") == 0) return run_code(argc, argv);
    if (argc > 1 && strcmp(argv[1], "cross") == 0) return run_cross(argc, argv);
    Card *card = argc > 1 ? open_card_arg(argv[1]) : NULL;
    check_torsion_and_kirchhoff();
    check_holarchy_card(card);
    check_receptors();
    check_unsupervised_logic();
    check_scope_wormhole();
    if (card) card_close(card);
    return 0;
}
