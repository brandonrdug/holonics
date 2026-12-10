/* wave.c: unified wave-digital medium verification & multimodal runner (src/wave/wave.h).
 *
 *   wave [card|card=here]                      deterministic physical invariants (checked against reference/WAVE.txt)
 *   wave stream FILE N OCTETS WRITES OUT [card] ingest any raw stream (zero modality flag!), self-discover manifold, write open-loop
 *   wave repair FILE N_TRAIN N_TEST OUT [card] held-out two-sided center-hole repair on any framed stream
 */
#include "wave/wave.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static size_t now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

static Card *open_requested_card(const char *arg) {
    if (!arg) return NULL;
    if (strcmp(arg, "card=here") == 0) return card_here();
    if (strcmp(arg, "card") == 0) {
        const char *why = NULL;
        Card *c = card_open(&why);
        if (!c) fprintf(stderr, "wave: card unavailable (%s)\n", why ? why : "unknown"), exit(1);
        return c;
    }
    return NULL;
}

static void check_kl_and_glottal(void) {
    size_t unit = (size_t)1 << (CHAR_BIT + (CHAR_BIT >> 1)); /* 4096 */
    size_t n = 128, order = 6;
    WavePair seg[128];
    /* Smooth resonant damped wave: zero-DC glottal pulse filtered through a passive 2-pole recurrence. */
    WavePair prev1 = wp_zero(), prev2 = wp_zero();
    for (size_t t = 0; t < n; t++) {
        WavePair g = wave_glottal_pulse(t, 32, unit);
        WavePair y = wp_add(g, wp_scale_div(prev1, 5, 8), NULL);
        y = wp_sub(y, wp_scale_div(prev2, 1, 4), NULL);
        seg[t] = y;
        prev2 = prev1, prev1 = y;
    }
    WavePair k[6];
    wave_schur_parcor(seg, n, order, unit, k);
    size_t passive = 1;
    for (size_t m = 0; m < order; m++)
        if (wp_mag(k[m]) >= unit) passive = 0;

    WavePair b_an[6] = {0}, b_sy[6] = {0};
    size_t max_err = 0;
    for (size_t t = 0; t < n; t++) {
        WavePair res = wave_kl_analyze_one(seg[t], k, order, unit, b_an);
        WavePair rec = wave_kl_synth_one(res, k, order, unit, b_sy);
        size_t d = wp_dist(seg[t], rec);
        if (d > max_err) max_err = d;
    }
    /* Verify glottal pulse is exact zero DC over one full period (period = 48). */
    WavePair dc = wp_zero();
    for (size_t p = 0; p < 48; p++) dc = wp_add(dc, wave_glottal_pulse(p, 48, unit), NULL);
    printf("kl_passive passive=%zu max_roundtrip_err=%zu glottal_dc=%zu k0=%zu:%zu\n",
           passive, max_err, wp_mag(dc), k[0].fore, k[0].back);
}

static void check_discover_and_cavity(Card *card) {
    size_t unit = (size_t)1 << (CHAR_BIT + (CHAR_BIT >> 1));
    /* Build 24 synthetic 8x8 frames (3 distinct shapes with shared 1px border margin, NO dimensions passed to wave!). */
    size_t W = 8, H = 8, F = 64, NF = 24;
    size_t *frames = nought(NF * F, sizeof *frames);
    for (size_t f = 0; f < NF; f++) {
        size_t shape = (f + (f >> 2) + (f >> 3)) % 3;
        for (size_t r = 1; r < H - 1; r++) {
            for (size_t c = 1; c < W - 1; c++) {
                bool on = shape == 0 ? (r == 3 || r == 4 || c == 3 || c == 4)
                        : shape == 1 ? ((r >= 2 && r <= 5) && (c >= 2 && c <= 5))
                                     : ((r >= 2 && r <= 5) && (c == 3 || c == 4));
                frames[f * F + r * W + c] = on ? 240 : 0;
            }
        }
    }
    WaveMedium m;
    wave_init(&m, card);
    wave_ingest(&m, frames, NF * F);

    /* Repair a 4x4 center hole on a cross frame (f=0 pattern, center 2..5 erased). */
    size_t df = m.manifold.p_frame ? m.manifold.p_frame : F;
    size_t *hole_in = nought(df, sizeof *hole_in);
    size_t *hole_out = nought(df, sizeof *hole_out);
    memcpy(hole_in, frames, (df < F ? df : F) * sizeof *hole_in);
    for (size_t r = 2; r < 6; r++)
        for (size_t c = 2; c < 6; c++) hole_in[r * W + c] = 0;
    wave_repair_frame_hole(&m, hole_in, 2, 6, 2, 6, hole_out);
    size_t err_rep = 0, err_blank = 0;
    for (size_t r = 2; r < 6; r++) {
        for (size_t c = 2; c < 6; c++) {
            size_t p = r * W + c;
            err_rep += hole_out[p] >= frames[p] ? hole_out[p] - frames[p] : frames[p] - hole_out[p];
            err_blank += frames[p];
        }
    }
    printf("framed_discover kind=%zu p_row=%zu p_frame=%zu modes=%zu repair_err=%zu blank_err=%zu\n",
           (size_t)m.manifold.kind, m.manifold.p_row, m.manifold.p_frame, m.cavity.n_modes, err_rep, err_blank);
    free(hole_in), free(hole_out);
    wave_free(&m);

    /* Confirm discrete ASCII bytes self-discover as WAVE_MANIFOLD_PORT (kind=0). */
    const char *txt = "the cat sat. the dog sat. the fox ran. the owl ran. the cat jumps. the fox sleeps. ";
    size_t tn = strlen(txt);
    size_t *tarr = nought(tn * 8, sizeof *tarr);
    for (size_t rep = 0; rep < 8; rep++)
        for (size_t i = 0; i < tn; i++) tarr[rep * tn + i] = (unsigned char)txt[i];
    WaveManifold tmf = wave_discover_manifold(tarr, tn * 8, unit, card);
    printf("port_discover kind=%zu corr1=%zu\n", (size_t)tmf.kind, tmf.corr1_unit);
    free(tarr), free(frames);
}

static size_t query_cavity_share(WavePortCavity *p, const char *prompt, char target) {
    wave_port_reset(p);
    for (size_t i = 0; prompt[i]; i++) (void)wave_port_step(p, (unsigned char)prompt[i], false);
    wave_port_cavity_flow(p);
    size_t tot = 0, hit = 0;
    for (size_t i = 0; i < p->n_ports; i++) {
        tot += p->flow_cav[i];
        if (p->port_sym[i] == (unsigned char)target) hit = p->flow_cav[i];
    }
    return tot ? (hit * 1000) / tot : 0;
}

static void check_text_transfer_and_repair(void) {
    WavePortCavity p;
    wave_port_init(&p, 0);
    const char *clauses[] = {
        "the cat sat. ", "the dog sat. ", "the fox ran. ", "the owl ran. ",
        "the cat jumps. ", "the fox sleeps. "
    };
    const size_t reps[] = {15, 15, 15, 15, 8, 8};
    for (size_t c = 0; c < 6; c++) {
        for (size_t r = 0; r < reps[c]; r++)
            for (size_t i = 0; clauses[c][i]; i++) (void)wave_port_step(&p, (unsigned char)clauses[c][i], true);
    }
    size_t dog_j = query_cavity_share(&p, "the dog ", 'j');
    size_t dog_r = query_cavity_share(&p, "the dog ", 'r');
    size_t owl_s = query_cavity_share(&p, "the owl ", 's');
    size_t owl_j = query_cavity_share(&p, "the owl ", 'j');

    /* Two-sided single-port gap repair: "the ca_ sat." -> 't' and "the do_ sat." -> 'g'. */
    const char *l1 = "the ca", *r1 = " sat.";
    size_t la1[16], ra1[16];
    for (size_t i = 0; l1[i]; i++) la1[i] = (unsigned char)l1[i];
    for (size_t i = 0; r1[i]; i++) ra1[i] = (unsigned char)r1[i];
    size_t rep1 = wave_port_repair_one(&p, la1, strlen(l1), ra1, strlen(r1));

    const char *l2 = "the do", *r2 = " sat.";
    size_t la2[16], ra2[16];
    for (size_t i = 0; l2[i]; i++) la2[i] = (unsigned char)l2[i];
    for (size_t i = 0; r2[i]; i++) ra2[i] = (unsigned char)r2[i];
    size_t rep2 = wave_port_repair_one(&p, la2, strlen(l2), ra2, strlen(r2));

    printf("zero_suffix_transfer modes=%zu dog_j=%zu dog_r=%zu owl_s=%zu owl_j=%zu repair=%c%c\n",
           p.n_modes, dog_j, dog_r, owl_s, owl_j, (char)rep1, (char)rep2);
    wave_port_free(&p);
}

static void write_pgm(const char *path, const size_t *px, size_t n_frames, size_t w, size_t h, size_t cols) {
    if (!cols) cols = n_frames;
    size_t rows_g = (n_frames + cols - 1) / cols;
    FILE *o = fopen(path, "wb");
    if (!o) fprintf(stderr, "wave: cannot open %s\n", path), exit(1);
    fprintf(o, "P5\n%zu %zu\n255\n", cols * w, rows_g * h);
    for (size_t gr = 0; gr < rows_g; gr++) {
        for (size_t r = 0; r < h; r++) {
            for (size_t gc = 0; gc < cols; gc++) {
                size_t idx = gr * cols + gc;
                for (size_t c = 0; c < w; c++) {
                    size_t v = idx < n_frames ? px[idx * w * h + r * w + c] : 0;
                    fputc((int)(v > 255 ? 255 : v), o);
                }
            }
        }
    }
    fclose(o);
}

static void write_wav16(const char *path, const size_t *x, size_t n, size_t mid) {
    FILE *o = fopen(path, "wb");
    if (!o) fprintf(stderr, "wave: cannot open %s\n", path), exit(1);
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
        fputc((int)(u & 0xff), o);
        fputc((int)((u >> 8) & 0xff), o);
    }
    fclose(o);
}

static size_t *read_stream_file(const char *path, size_t n, size_t oct) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "wave: cannot open %s\n", path), exit(1);
    unsigned char *raw = malloc(n * oct);
    if (!raw || fread(raw, 1, n * oct, f) != n * oct) fprintf(stderr, "wave: short read on %s\n", path), exit(1);
    fclose(f);
    size_t mid = oct > 1 ? ((size_t)1 << (8 * oct - 1)) : 0;
    size_t *x = malloc(n * sizeof *x);
    for (size_t i = 0; i < n; i++) {
        size_t v = 0;
        for (size_t o = 0; o < oct; o++) v |= (size_t)raw[i * oct + o] << (8 * o);
        x[i] = oct > 1 ? (v ^ mid) : v;
    }
    free(raw);
    return x;
}

static int run_stream(int argc, char **argv) {
    if (argc < 7) fprintf(stderr, "usage: wave stream FILE N OCTETS WRITES OUT [card|card=here]\n"), exit(1);
    const char *path = argv[2], *out_path = argv[6];
    size_t n = strtoul(argv[3], NULL, 10), oct = strtoul(argv[4], NULL, 10), writes = strtoul(argv[5], NULL, 10);
    Card *card = argc > 7 ? open_requested_card(argv[7]) : NULL;
    size_t t0 = now_ms();
    size_t *x = read_stream_file(path, n, oct);

    WaveMedium m;
    wave_init(&m, card);
    wave_ingest(&m, x, n);
    size_t t_ing = now_ms();

    const char *kname = m.manifold.kind == WAVE_MANIFOLD_PORT ? "PORT" :
                        m.manifold.kind == WAVE_MANIFOLD_FRAMED ? "FRAMED" : "CONTINUOUS";
    printf("wave stream file=%s n=%zu oct=%zu manifold=%s corr1=%zu p_row=%zu p_frame=%zu modes=%zu ingest_ms=%zu\n",
           path, n, oct, kname, m.manifold.corr1_unit, m.manifold.p_row, m.manifold.p_frame,
           m.manifold.kind == WAVE_MANIFOLD_PORT ? m.ports.n_modes : m.cavity.n_modes, t_ing - t0);

    size_t *gen = nought(writes, sizeof *gen);
    wave_generate(&m, gen, writes);
    size_t t_gen = now_ms();

    if (m.manifold.kind == WAVE_MANIFOLD_FRAMED) {
        size_t W = m.manifold.p_row, F = m.manifold.p_frame, H = F / W;
        size_t nf = writes / F, n_tr = n / F;
        write_pgm(out_path, gen, nf, W, H, nf >= 8 ? 8 : nf);
        /* Physical invariant: minimum L1 distance per pixel to ALL training frames (non-memorization!). */
        size_t sum_nn = 0, sum_lit = 0;
        for (size_t i = 0; i < nf; i++) {
            size_t min_d = NONE, lit = 0;
            for (size_t p = 0; p < F; p++) if (gen[i * F + p] > 16) lit++;
            for (size_t tr = 0; tr < n_tr; tr++) {
                size_t d = 0;
                for (size_t p = 0; p < F; p++) {
                    size_t a = gen[i * F + p], b = x[tr * F + p];
                    d += a >= b ? a - b : b - a;
                }
                if (d < min_d) min_d = d;
            }
            sum_nn += min_d / F;
            sum_lit += lit * 100 / F;
        }
        printf("  framed_gen frames=%zu mean_lit=%zu%% mean_min_L1_to_train=%zu/px write_ms=%zu out=%s\n",
               nf, nf ? sum_lit / nf : 0, nf ? sum_nn / nf : 0, t_gen - t_ing, out_path);
    } else if (m.manifold.kind == WAVE_MANIFOLD_CONTINUOUS) {
        size_t mid = oct > 1 ? ((size_t)1 << (8 * oct - 1)) : m.manifold.mid;
        write_wav16(out_path, gen, writes, mid);
        /* Physical invariants: mean magnitude, smoothness ratio (dx/x), syllable envelope modulation. */
        unsigned __int128 smag = 0, sdx = 0;
        for (size_t i = 0; i < writes; i++) {
            size_t a = gen[i] >= mid ? gen[i] - mid : mid - gen[i];
            smag += a;
            if (i) sdx += gen[i] >= gen[i - 1] ? gen[i] - gen[i - 1] : gen[i - 1] - gen[i];
        }
        size_t mmag = (size_t)(smag / writes);
        size_t mdx = (size_t)(sdx / (writes > 1 ? writes - 1 : 1));
        printf("  continuous_gen samples=%zu mean_mag=%zu roughness_x100=%zu write_ms=%zu out=%s\n",
               writes, mmag, mmag ? (mdx * 100) / mmag : 0, t_gen - t_ing, out_path);
    } else {
        FILE *o = fopen(out_path, "wb");
        if (!o) fprintf(stderr, "wave: cannot open %s\n", out_path), exit(1);
        for (size_t i = 0; i < writes; i++) fputc((int)(gen[i] & 0xff), o);
        fclose(o);
        printf("  port_gen written=%zu write_ms=%zu out=%s\n  sample: \"", writes, t_gen - t_ing, out_path);
        for (size_t i = 0; i < writes && i < 200; i++) {
            unsigned char ch = (unsigned char)(gen[i] & 0xff);
            putchar(ch >= 32 && ch < 127 ? ch : ' ');
        }
        printf("\"\n");
    }

    free(gen), free(x);
    wave_free(&m);
    if (card) card_close(card);
    return 0;
}

static int run_repair(int argc, char **argv) {
    if (argc < 6) fprintf(stderr, "usage: wave repair FILE N_TRAIN N_TEST OUT [card|card=here]\n"), exit(1);
    const char *path = argv[2], *out_path = argv[5];
    size_t n_tr = strtoul(argv[3], NULL, 10), n_te = strtoul(argv[4], NULL, 10);
    Card *card = argc > 6 ? open_requested_card(argv[6]) : NULL;

    /* Read first (n_tr + n_te) * 784? No: read file size dynamically so we NEVER hardcode 784! */
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "wave: cannot open %s\n", path), exit(1);
    fseek(f, 0, SEEK_END);
    size_t fsz = (size_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    unsigned char *raw = malloc(fsz);
    if (!raw || fread(raw, 1, fsz, f) != fsz) fprintf(stderr, "wave: short read\n"), exit(1);
    fclose(f);
    size_t *x = malloc(fsz * sizeof *x);
    for (size_t i = 0; i < fsz; i++) x[i] = raw[i];
    free(raw);

    WaveMedium m;
    wave_init(&m, card);
    /* Self-discover frame size first on initial prefix, then ingest strictly n_tr training frames! */
    m.manifold = wave_discover_manifold(x, fsz, m.unit, card);
    m.discovered = true;
    if (m.manifold.kind != WAVE_MANIFOLD_FRAMED) fprintf(stderr, "wave repair: stream is not framed\n"), exit(1);
    size_t W = m.manifold.p_row, F = m.manifold.p_frame, H = F / W;
    if ((n_tr + n_te) * F > fsz) fprintf(stderr, "wave repair: file shorter than requested frames\n"), exit(1);

    wave_ingest(&m, x, n_tr * F);
    /* Center hole spanning middle ~30% of each dimension, aligned to coarse stride. */
    size_t r0 = (H / 3) & ~(m.coarse_stride - 1), r1 = H - r0;
    size_t c0 = (W / 3) & ~(m.coarse_stride - 1), c1 = W - c0;
    size_t hole_n = (r1 - r0) * (c1 - c0);

    size_t *panel = nought(3 * n_te * F, sizeof *panel);
    size_t *rep = nought(F, sizeof *rep);
    size_t *lap = nought(F, sizeof *lap);
    size_t *nxt = nought(F, sizeof *nxt);
    size_t tot_rep = 0, tot_lap = 0, tot_blank = 0;

    for (size_t i = 0; i < n_te; i++) {
        const size_t *fr = x + (n_tr + i) * F;
        size_t *masked = panel + (n_te + i) * F;
        memcpy(panel + i * F, fr, F * sizeof *fr);
        memcpy(masked, fr, F * sizeof *fr);
        for (size_t r = r0; r < r1; r++)
            for (size_t c = c0; c < c1; c++) masked[r * W + c] = 0;

        wave_repair_frame_hole(&m, masked, r0, r1, c0, c1, rep);
        memcpy(panel + (2 * n_te + i) * F, rep, F * sizeof *rep);
        /* Show gray mask visibly in row 1 after repair call. */
        for (size_t r = r0; r < r1; r++)
            for (size_t c = c0; c < c1; c++) masked[r * W + c] = 80;

        /* Local-only Laplace/TLM baseline (no interior cavity). */
        memcpy(lap, fr, F * sizeof *fr);
        for (size_t r = r0; r < r1; r++)
            for (size_t c = c0; c < c1; c++) lap[r * W + c] = 0;
        for (size_t it = 0; it < 20; it++) {
            memcpy(nxt, lap, F * sizeof *lap);
            for (size_t r = r0; r < r1; r++)
                for (size_t c = c0; c < c1; c++) {
                    size_t p = r * W + c;
                    nxt[p] = (lap[p - 1] + lap[p + 1] + lap[p - W] + lap[p + W]) >> 2;
                }
            memcpy(lap, nxt, F * sizeof *lap);
        }
        for (size_t r = r0; r < r1; r++) {
            for (size_t c = c0; c < c1; c++) {
                size_t p = r * W + c;
                tot_rep += rep[p] >= fr[p] ? rep[p] - fr[p] : fr[p] - rep[p];
                tot_lap += lap[p] >= fr[p] ? lap[p] - fr[p] : fr[p] - lap[p];
                tot_blank += fr[p];
            }
        }
    }
    write_pgm(out_path, panel, 3 * n_te, W, H, n_te);
    size_t den = n_te * hole_n;
    printf("wave repair held_out=%zu hole=%zux%zu modes=%zu cavity_TLM=%zu/px TLM_only=%zu/px blank=%zu/px err_drop=%zu%% out=%s\n",
           n_te, r1 - r0, c1 - c0, m.cavity.n_modes, tot_rep / den, tot_lap / den, tot_blank / den,
           tot_blank ? ((tot_blank > tot_rep ? tot_blank - tot_rep : 0) * 100) / tot_blank : 0, out_path);

    free(nxt), free(lap), free(rep), free(panel), free(x);
    wave_free(&m);
    if (card) card_close(card);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "stream") == 0) return run_stream(argc, argv);
    if (argc > 1 && strcmp(argv[1], "repair") == 0) return run_repair(argc, argv);
    Card *card = argc > 1 ? open_requested_card(argv[1]) : NULL;
    check_kl_and_glottal();
    check_discover_and_cavity(card);
    check_text_transfer_and_repair();
    if (card) card_close(card);
    return 0;
}
