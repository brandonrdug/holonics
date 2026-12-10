/* tower.c: unified multi-scale Renormalization Tower verification & scaled multimodal benchmark runner (src/tower/tower.h).
 *
 *   tower [card|card=here]                                             deterministic checks held by reference/TOWER.txt
 *   tower text FILE [MAX_BYTES] [PROMPT]                               scaling curve (10KB..MAX) & coherent multi-scale writes
 *   tower vision-scene OUT_PREFIX [card|card=here]                     2.5D T-junction occlusion depth & stereo disparity panels
 *   tower vision-mnist TR_I TR_L TE_I TE_L N_TR N_TE OUT [card]        MNIST Scale-1 parts, shift & occlusion invariance, scaling
 *   tower vision-rgb RAW_RGB W H N OUT_PREFIX [card|card=here]         natural RGB (CIFAR-10) oriented edges, junctions & parts
 *   tower speech INDEX_TSV N_TR N_TE WRITES OUT_WAV [card] [PROMPT]    CrossBridge Pass-2 vs Pass-3 monotonic DP proper-time speech
 */
#include "tower/tower.h"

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
        if (!c) fprintf(stderr, "tower: card unavailable (%s)\n", why ? why : "unknown"), exit(1);
        return c;
    }
    return NULL;
}

static void build_occlusion_scene(size_t *px, size_t W, size_t H) {
    /* 3 overlapping surfaces at explicit depth order: Back vertical bar (90), Mid diagonal-offset square (160),
     * Front horizontal bar (235) occluding both! Every overlap creates clear T-junctions. */
    memset(px, 0, W * H * sizeof *px);
    /* Back layer (depth 2): tall vertical slab cols 22..38, rows 6..58 */
    for (size_t r = 6; r < 58; r++)
        for (size_t c = 22; c < 38; c++) px[r * W + c] = 90;
    /* Middle layer (depth 1): large box cols 14..48, rows 24..50 (occludes back slab!) */
    for (size_t r = 24; r < 50; r++)
        for (size_t c = 14; c < 48; c++) px[r * W + c] = 160;
    /* Front layer (depth 0): wide horizontal bar cols 6..58, rows 16..32 (occludes BOTH back slab & mid box!) */
    for (size_t r = 16; r < 32; r++)
        for (size_t c = 6; c < 58; c++) px[r * W + c] = 235;
}

static void check_vision_occlusion(Card *card) {
    size_t W = 64, H = 64;
    size_t *px = nought(W * H, sizeof *px);
    build_occlusion_scene(px, W, H);
    EdgeField ef;
    edge_field_init(&ef, W, H, 1);
    vision_extract_edges(px, W, H, 1, card, &ef);

    size_t *reg = nought(W * H, sizeof *reg);
    size_t *dep = nought(W * H, sizeof *dep);
    size_t votes = 0;
    size_t n_fg = vision_occlusion_depth(px, &ef, reg, dep, &votes);

    /* Sample interior centers of Front (24, 30), Middle (40, 30), Back-occluded-by-Mid (54, 30), Canvas (2, 2). */
    size_t d_front = dep[24 * W + 30];
    size_t d_mid = dep[40 * W + 30];
    size_t d_back = dep[54 * W + 30];
    size_t d_bg = dep[2 * W + 2];
    size_t ordered = (d_front < d_mid && d_mid < d_back && d_back < d_bg) ? 1 : 0;
    printf("vision_occlusion fg=%zu t_juncs=%zu votes=%zu depths=%zu:%zu:%zu:%zu ordered=%zu\n",
           n_fg, ef.n_t, votes, d_front, d_mid, d_back, d_bg, ordered);

    free(dep), free(reg), free(px);
    edge_field_free(&ef);
}

static void check_vision_stereo(Card *card) {
    /* Deterministic textured binocular scene: background at disparity 1, back square at d=2, front square at d=5! */
    size_t W = 64, H = 48;
    size_t *L = nought(W * H, sizeof *L);
    size_t *R = nought(W * H, sizeof *R);
    for (size_t r = 0; r < H; r++) {
        for (size_t c = 0; c < W; c++) {
            size_t bg = ((r * 19 + c * 37 + (r ^ c) * 11) % 70) + 15;
            L[r * W + c] = bg;
            if (c >= 1) R[r * W + (c - 1)] = bg;
        }
    }
    /* Back textured patch (d=2): rows 8..24, cols 14..34 */
    for (size_t r = 8; r < 24; r++) {
        for (size_t c = 14; c < 34; c++) {
            size_t tex = ((r * 29 + c * 53 + (r * c) * 7) % 120) + 80;
            L[r * W + c] = tex;
            R[r * W + (c - 2)] = tex;
        }
    }
    /* Front textured patch (d=5): rows 22..40, cols 26..50 */
    for (size_t r = 22; r < 40; r++) {
        for (size_t c = 26; c < 50; c++) {
            size_t tex = ((r * 41 + c * 17 + (r + c) * 23) % 140) + 110;
            L[r * W + c] = tex;
            R[r * W + (c - 5)] = tex;
        }
    }
    size_t *disp = nought(W * H, sizeof *disp);
    vision_stereo_depth(L, R, W, H, 8, card, disp);
    size_t bg_d = disp[4 * W + 10];
    size_t back_d = disp[15 * W + 22];
    size_t front_d = disp[31 * W + 38];
    printf("vision_stereo bg_d=%zu back_d=%zu front_d=%zu exact=%zu\n",
           bg_d, back_d, front_d, (bg_d == 1 && back_d == 2 && front_d == 5) ? (size_t)1 : (size_t)0);
    free(disp), free(R), free(L);
}

static void draw_synth_shape(size_t *fr, size_t W, size_t H, size_t shape, size_t dr, size_t dc) {
    memset(fr, 0, W * H * sizeof *fr);
    for (size_t r = 2; r + 2 < H; r++) {
        for (size_t c = 2; c + 2 < W; c++) {
            size_t rr = r + dr, cc = c + dc;
            if (rr >= H || cc >= W) continue;
            bool on = false;
            if (shape == 0) on = (r >= 8 && r <= 11) || (c >= 8 && c <= 11); /* cross */
            else if (shape == 1) on = (r >= 4 && r <= 15 && c >= 4 && c <= 15) && (r <= 6 || r >= 13 || c <= 6 || c >= 13); /* hollow box */
            else on = (c >= 8 && c <= 11 && r >= 3 && r <= 16) || (r >= 14 && r <= 16 && c >= 4 && c <= 15); /* inverted T */
            if (on) fr[rr * W + cc] = 240;
        }
    }
}

static void check_vision_parts(Card *card) {
    size_t W = 20, H = 20, F = W * H;
    size_t *train = nought(3 * F, sizeof *train);
    for (size_t s = 0; s < 3; s++) draw_synth_shape(train + s * F, W, H, s, 0, 0);

    VisionField vf;
    vision_field_init(&vf, W, H, 1, card);
    vision_field_learn_parts(&vf, train, 3);
    PartConstellation protos[3];
    for (size_t s = 0; s < 3; s++) vision_field_encode(&vf, train + s * F, &protos[s]);

    size_t shift_ok = 0, occl_ok = 0;
    size_t *probe = nought(F, sizeof *probe);
    for (size_t s = 0; s < 3; s++) {
        /* Test +2px translation */
        draw_synth_shape(probe, W, H, s, 2, 2);
        PartConstellation pc;
        vision_field_encode(&vf, probe, &pc);
        size_t best_s = 0, best_m = 0;
        for (size_t k = 0; k < 3; k++) {
            size_t m = vision_constellation_match(&pc, &protos[k]);
            if (m > best_m) best_m = m, best_s = k;
        }
        if (best_s == s) shift_ok++;
        part_constellation_free(&pc);

        /* Test 30% occlusion (erase bottom-right quadrant rows 11..19, cols 11..19) */
        draw_synth_shape(probe, W, H, s, 0, 0);
        for (size_t r = 11; r < H; r++)
            for (size_t c = 11; c < W; c++) probe[r * W + c] = 0;
        vision_field_encode(&vf, probe, &pc);
        best_s = 0, best_m = 0;
        for (size_t k = 0; k < 3; k++) {
            size_t m = vision_constellation_match(&pc, &protos[k]);
            if (m > best_m) best_m = m, best_s = k;
        }
        if (best_s == s) occl_ok++;
        part_constellation_free(&pc);
    }
    printf("vision_parts discovered=%zu shift_ok=%zu/3 occl_ok=%zu/3\n", vf.part_cav.n_modes, shift_ok, occl_ok);
    for (size_t s = 0; s < 3; s++) part_constellation_free(&protos[s]);
    free(probe), free(train);
    vision_field_free(&vf);
}

static void check_seq_tower_inline(void) {
    /* Train SeqTower on <= 3-digit arithmetic with inline logic enabled, then prompt with unseen 7-digit cascade! */
    size_t *s_ar = nought(65536, sizeof *s_ar);
    size_t n_ar = 0;
    char buf[64];
    for (size_t i = 0; i < 600; i++) {
        size_t a = ((i * 73 + 11) % 290) + 1;
        size_t b = (((i / 11) * 41 + i * 7 + 3) % 290) + 1;
        int len = snprintf(buf, sizeof buf, "%zu+%zu=%zu\n", a, b, a + b);
        for (int j = 0; j < len; j++) s_ar[n_ar++] = (unsigned char)buf[j];
    }
    SeqTower T;
    seq_tower_init(&T, '\n');
    seq_tower_ingest(&T, s_ar, n_ar, true);

    const char *pr = "4829173+5170827=";
    size_t pr_u[32], out_u[64];
    size_t pr_n = strlen(pr);
    for (size_t i = 0; i < pr_n; i++) pr_u[i] = (unsigned char)pr[i];
    size_t wn = seq_tower_generate(&T, pr_u, pr_n, out_u, 64);
    char res[64] = {0};
    for (size_t i = 0; i < wn && i < 63; i++) res[i] = (char)out_u[i];
    printf("seq_tower_inline units=%zu s1_modes=%zu expr=%s\n", T.n_units, T.s1.n_modes, res);
    seq_tower_free(&T);
    free(s_ar);
}

/* ---- Visual PPM/PGM exporters for qualitative inspection ---- */

static void write_ppm(const char *path, const unsigned char *rgb, size_t W, size_t H) {
    FILE *o = fopen(path, "wb");
    if (!o) fprintf(stderr, "tower: cannot open %s\n", path), exit(1);
    fprintf(o, "P6\n%zu %zu\n255\n", W, H);
    fwrite(rgb, 1, W * H * 3, o);
    fclose(o);
}

static int run_vision_scene(int argc, char **argv) {
    if (argc < 3) fprintf(stderr, "usage: tower vision-scene OUT_PREFIX [card|card=here]\n"), exit(1);
    const char *prefix = argv[2];
    Card *card = argc > 3 ? open_card_arg(argv[3]) : NULL;

    size_t W = 64, H = 64;
    size_t *px = nought(W * H, sizeof *px);
    build_occlusion_scene(px, W, H);
    EdgeField ef;
    edge_field_init(&ef, W, H, 1);
    vision_extract_edges(px, W, H, 1, card, &ef);
    size_t *reg = nought(W * H, sizeof *reg);
    size_t *dep = nought(W * H, sizeof *dep);
    size_t votes = 0;
    size_t n_fg = vision_occlusion_depth(px, &ef, reg, dep, &votes);

    /* Render 4-panel horizontal strip (Raw | Oriented Edges | Junctions [Green=Corner, Yellow=T, Red=End/X] | Occlusion Depth) */
    size_t PW = W * 4;
    unsigned char *rgb = nought(PW * H * 3, 1);
    for (size_t r = 0; r < H; r++) {
        for (size_t c = 0; c < W; c++) {
            size_t i = r * W + c;
            /* Panel 0: Raw grayscale */
            unsigned char v = (unsigned char)(px[i] > 255 ? 255 : px[i]);
            size_t p0 = (r * PW + c) * 3;
            rgb[p0] = v, rgb[p0 + 1] = v, rgb[p0 + 2] = v;

            /* Panel 1: Oriented opposing-flux edge field (Vert=Red, Horiz=Cyan, Diag1=Green, Diag2=Magenta) */
            size_t p1 = (r * PW + W + c) * 3;
            if (ef.mag[i] >= ef.edge_thresh) {
                size_t o = ef.ori[i];
                if (o == 0) rgb[p1] = 255, rgb[p1 + 1] = 60, rgb[p1 + 2] = 60;
                else if (o == 1) rgb[p1] = 60, rgb[p1 + 1] = 230, rgb[p1 + 2] = 255;
                else if (o == 2) rgb[p1] = 80, rgb[p1 + 1] = 255, rgb[p1 + 2] = 80;
                else rgb[p1] = 255, rgb[p1 + 1] = 80, rgb[p1 + 2] = 255;
            }

            /* Panel 2: Junctions overlaid on dim scene (T-junction = Bright Yellow, Corner = Bright Green, Edge = Dim Blue) */
            size_t p2 = (r * PW + 2 * W + c) * 3;
            rgb[p2] = v / 3, rgb[p2 + 1] = v / 3, rgb[p2 + 2] = v / 3;
            if (ef.junc[i] == JUNC_EDGE) rgb[p2] = 60, rgb[p2 + 1] = 90, rgb[p2 + 2] = 180;
            else if (ef.junc[i] == JUNC_CORNER) rgb[p2] = 40, rgb[p2 + 1] = 255, rgb[p2 + 2] = 60;
            else if (ef.junc[i] == JUNC_T) rgb[p2] = 255, rgb[p2 + 1] = 230, rgb[p2 + 2] = 20;
            else if (ef.junc[i] == JUNC_END || ef.junc[i] == JUNC_X) rgb[p2] = 255, rgb[p2 + 1] = 50, rgb[p2 + 2] = 50;

            /* Panel 3: Recovered Monocular Occlusion Depth (Bright White = Front/0, Mid = Teal, Back = Dark Blue, BG = Black) */
            size_t p3 = (r * PW + 3 * W + c) * 3;
            size_t d = dep[i];
            if (d == 0) rgb[p3] = 255, rgb[p3 + 1] = 245, rgb[p3 + 2] = 220;
            else if (d == 1) rgb[p3] = 80, rgb[p3 + 1] = 180, rgb[p3 + 2] = 220;
            else if (d == 2) rgb[p3] = 40, rgb[p3 + 1] = 80, rgb[p3 + 2] = 150;
            else rgb[p3] = 10, rgb[p3 + 1] = 10, rgb[p3 + 2] = 20;
        }
    }
    char out_p[512];
    snprintf(out_p, sizeof out_p, "%s_occlusion.ppm", prefix);
    write_ppm(out_p, rgb, PW, H);
    printf("tower vision-scene fg=%zu corners=%zu t_juncs=%zu votes=%zu depths=%zu:%zu:%zu:%zu out=%s\n",
           n_fg, ef.n_corner, ef.n_t, votes, dep[24 * W + 30], dep[40 * W + 30], dep[54 * W + 30], dep[2 * W + 2], out_p);
    free(rgb), free(dep), free(reg), free(px);
    edge_field_free(&ef);
    if (card) card_close(card);
    return 0;
}

static int run_text_scaling(int argc, char **argv) {
    if (argc < 3) fprintf(stderr, "usage: tower text FILE [MAX_BYTES] [PROMPT]\n"), exit(1);
    const char *path = argv[2];
    size_t max_b = argc > 3 ? strtoul(argv[3], NULL, 10) : 5000000;
    const char *prompt = argc > 4 ? argv[4] : "THE ";

    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "tower text: cannot open %s\n", path), exit(1);
    fseek(f, 0, SEEK_END);
    size_t fsz = (size_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t eval_n = 20000;
    if (max_b + eval_n > fsz) max_b = fsz > eval_n ? fsz - eval_n : fsz;
    size_t tot_read = max_b + (fsz > max_b + eval_n ? eval_n : fsz - max_b);
    unsigned char *raw = malloc(tot_read);
    if (!raw || fread(raw, 1, tot_read, f) != tot_read) fprintf(stderr, "tower text: short read\n"), exit(1);
    fclose(f);

    size_t *x = malloc(tot_read * sizeof *x);
    for (size_t i = 0; i < tot_read; i++) x[i] = raw[i];
    free(raw);
    const size_t *eval_x = x + max_b;
    size_t actual_eval = tot_read - max_b;

    const size_t stops[] = {10000, 50000, 250000, 1000000, 5000000};
    size_t pr_u[128], pr_n = strlen(prompt);
    for (size_t i = 0; i < pr_n && i < 128; i++) pr_u[i] = (unsigned char)prompt[i];

    for (size_t si = 0; si < 5; si++) {
        size_t nb = stops[si];
        if (nb > max_b && si > 0 && stops[si - 1] >= max_b) break;
        if (nb > max_b) nb = max_b;
        SeqTower T;
        seq_tower_init(&T, '\n');
        size_t t0 = now_ms();
        seq_tower_ingest(&T, x, nb, false);
        size_t t1 = now_ms();
        size_t h0 = 0, tot0 = 0, h1 = 0, tot1 = 0;
        if (actual_eval > 100) seq_tower_eval_heldout(&T, eval_x, actual_eval, &h0, &tot0, &h1, &tot1);
        size_t out_u[420];
        size_t t2 = now_ms();
        size_t wn = seq_tower_generate(&T, pr_u, pr_n, out_u, 400);
        size_t t3 = now_ms();
        /* Measure longest verbatim copied substring against the nb-byte training prefix (anti-plagiarism check!). */
        size_t max_copy = 0;
        for (size_t i = 0; i < wn; i++) {
            if (i + max_copy >= wn) break;
            for (size_t p = 0; p + max_copy < nb; p++) {
                if (x[p] != out_u[i]) continue;
                size_t k = 1;
                while (i + k < wn && p + k < nb && x[p + k] == out_u[i + k]) k++;
                if (k > max_copy) max_copy = k;
            }
        }
        printf("scale=%zu ingest_ms=%zu units=%zu s0_modes=%zu s1_modes=%zu held_s0=%zu%% held_s1=%zu%% max_copy=%zu/%zu write_ms=%zu\n  write: \"",
               nb, t1 - t0, T.n_units, T.s0.n_modes, T.s1.n_modes,
               tot0 ? (h0 * 100) / tot0 : 0, tot1 ? (h1 * 100) / tot1 : 0, max_copy, wn, t3 - t2);
        for (size_t i = 0; i < wn; i++) {
            unsigned char c = (unsigned char)(out_u[i] & 0xff);
            putchar(c == '\n' ? '\n' : (c >= 32 && c < 127 ? c : ' '));
        }
        printf("\"\n");
        if (nb == max_b) {
            /* Also test continuation from a brand-new UNSEEN prompt never in transcripts.txt! */
            const char *np = "THE SHIP CROSSED THE DARK RIVER AND ";
            size_t np_u[64], np_n = strlen(np);
            for (size_t i = 0; i < np_n; i++) np_u[i] = (unsigned char)np[i];
            size_t wn2 = seq_tower_generate(&T, np_u, np_n, out_u, 360);
            size_t mc2 = 0;
            for (size_t i = np_n; i < wn2; i++) {
                if (i + mc2 >= wn2) break;
                for (size_t p = 0; p + mc2 < nb; p++) {
                    if (x[p] != out_u[i]) continue;
                    size_t k = 1;
                    while (i + k < wn2 && p + k < nb && x[p + k] == out_u[i + k]) k++;
                    if (k > mc2) mc2 = k;
                }
            }
            printf("  unseen_prompt max_copy=%zu/%zu: \"", mc2, wn2 > np_n ? wn2 - np_n : 0);
            for (size_t i = 0; i < wn2; i++) {
                unsigned char c = (unsigned char)(out_u[i] & 0xff);
                putchar(c == '\n' ? '\n' : (c >= 32 && c < 127 ? c : ' '));
            }
            printf("\"\n");
        }
        seq_tower_free(&T);
    }
    free(x);
    return 0;
}

static int run_vision_mnist(int argc, char **argv) {
    if (argc < 9)
        fprintf(stderr, "usage: tower vision-mnist TR_RAW TR_LBL TE_RAW TE_LBL N_TR N_TE OUT_PREFIX [card|card=here]\n"), exit(1);
    const char *tr_ip = argv[2], *tr_lp = argv[3], *te_ip = argv[4], *te_lp = argv[5], *prefix = argv[8];
    size_t n_tr = strtoul(argv[6], NULL, 10), n_te = strtoul(argv[7], NULL, 10);
    Card *card = argc > 9 ? open_card_arg(argv[9]) : NULL;
    size_t W = 28, H = 28, F = W * H;

    FILE *f1 = fopen(tr_ip, "rb"), *f2 = fopen(tr_lp, "rb"), *f3 = fopen(te_ip, "rb"), *f4 = fopen(te_lp, "rb");
    if (!f1 || !f2 || !f3 || !f4) fprintf(stderr, "tower vision-mnist: cannot open raw files\n"), exit(1);
    unsigned char *tr_b = malloc(n_tr * F), *tr_l = malloc(n_tr), *te_b = malloc(n_te * F), *te_l = malloc(n_te);
    if (fread(tr_b, 1, n_tr * F, f1) != n_tr * F || fread(tr_l, 1, n_tr, f2) != n_tr ||
        fread(te_b, 1, n_te * F, f3) != n_te * F || fread(te_l, 1, n_te, f4) != n_te)
        fprintf(stderr, "tower vision-mnist: short read\n"), exit(1);
    fclose(f1), fclose(f2), fclose(f3), fclose(f4);

    size_t *tr_x = malloc(n_tr * F * sizeof *tr_x), *te_x = malloc(n_te * F * sizeof *te_x);
    for (size_t i = 0; i < n_tr * F; i++) tr_x[i] = tr_b[i];
    for (size_t i = 0; i < n_te * F; i++) te_x[i] = te_b[i];
    free(tr_b), free(te_b);

    size_t t0 = now_ms();
    VisionField vf;
    vision_field_init(&vf, W, H, 1, card);
    /* Unsupervised Scale-1 visual part discovery (ZERO labels used!) on first min(n_tr, 600) digits -> universal strokes! */
    size_t part_tr = n_tr < 600 ? n_tr : 600;
    vision_field_learn_parts(&vf, tr_x, part_tr);
    size_t t1 = now_ms();

    /* Encode training library into Scale-2 spatial part constellations. */
    PartConstellation *lib = nought(n_tr, sizeof *lib);
    for (size_t i = 0; i < n_tr; i++) {
        vision_field_encode(&vf, tr_x + i * F, &lib[i]);
        lib[i].label = tr_l[i];
    }
    size_t t2 = now_ms();

    /* Evaluate held-out t10k under 3 regimes: Clean, +3px Shifted, and 30% Occluded — comparing Scale-2 Parts vs Holistic L1! */
    size_t p_clean = 0, p_shift = 0, p_occl = 0;
    size_t h_clean = 0, h_shift = 0, h_occl = 0;
    size_t *mod = nought(F, sizeof *mod);

    for (size_t i = 0; i < n_te; i++) {
        size_t y = te_l[i];
        const size_t *img = te_x + i * F;
        for (size_t mode = 0; mode < 3; mode++) {
            const size_t *cur = img;
            if (mode == 1) {
                memset(mod, 0, F * sizeof *mod);
                for (size_t r = 0; r + 3 < H; r++)
                    for (size_t c = 0; c + 3 < W; c++) mod[(r + 3) * W + (c + 3)] = img[r * W + c];
                cur = mod;
            } else if (mode == 2) {
                memcpy(mod, img, F * sizeof *mod);
                for (size_t r = 14; r < H; r++)
                    for (size_t c = 14; c < W; c++) mod[r * W + c] = 0;
                cur = mod;
            }
            /* Scale-2 Part Constellation match */
            PartConstellation pc;
            vision_field_encode(&vf, cur, &pc);
            size_t best_lbl = 0, best_sc = 0;
            for (size_t j = 0; j < n_tr; j++) {
                size_t sc = vision_constellation_match(&pc, &lib[j]);
                if (sc > best_sc) best_sc = sc, best_lbl = lib[j].label;
            }
            part_constellation_free(&pc);
            if (best_lbl == y) {
                if (mode == 0) p_clean++;
                else if (mode == 1) p_shift++;
                else p_occl++;
            }
            /* Holistic whole-frame L1 pixel baseline */
            size_t best_hl = 0, best_hd = NONE;
            for (size_t j = 0; j < n_tr; j++) {
                size_t d = 0;
                const size_t *tj = tr_x + j * F;
                for (size_t p = 0; p < F; p++) d += cur[p] >= tj[p] ? cur[p] - tj[p] : tj[p] - cur[p];
                if (d < best_hd) best_hd = d, best_hl = tr_l[j];
            }
            if (best_hl == y) {
                if (mode == 0) h_clean++;
                else if (mode == 1) h_shift++;
                else h_occl++;
            }
        }
    }
    size_t t3 = now_ms();
    printf("mnist_parts n_tr=%zu n_te=%zu parts=%zu learn_ms=%zu enc_ms=%zu eval_ms=%zu\n",
           n_tr, n_te, vf.part_cav.n_modes, t1 - t0, t2 - t1, t3 - t2);
    printf("  PART_CONSTELLATION  clean=%zu/%zu (%zu%%)  shift3px=%zu/%zu (%zu%%)  occl25pct=%zu/%zu (%zu%%)\n",
           p_clean, n_te, (p_clean * 100) / n_te, p_shift, n_te, (p_shift * 100) / n_te, p_occl, n_te, (p_occl * 100) / n_te);
    printf("  HOLISTIC_TEMPLATE   clean=%zu/%zu (%zu%%)  shift3px=%zu/%zu (%zu%%)  occl25pct=%zu/%zu (%zu%%)\n",
           h_clean, n_te, (h_clean * 100) / n_te, h_shift, n_te, (h_shift * 100) / n_te, h_occl, n_te, (h_occl * 100) / n_te);

    /* Export visual panel of 10 held-out MNIST digits: Row 0 = Raw, Row 1 = Oriented Edges, Row 2 = Junctions (End/Corner/T/X)! */
    size_t show = 10;
    size_t PW = show * W, PH = 3 * H;
    unsigned char *rgb = nought(PW * PH * 3, 1);
    EdgeField ef;
    edge_field_init(&ef, W, H, 1);
    for (size_t k = 0; k < show && k < n_te; k++) {
        const size_t *im = te_x + k * F;
        vision_extract_edges(im, W, H, 1, card, &ef);
        for (size_t r = 0; r < H; r++) {
            for (size_t c = 0; c < W; c++) {
                size_t i = r * W + c;
                unsigned char v = (unsigned char)(im[i] > 255 ? 255 : im[i]);
                size_t p0 = (r * PW + k * W + c) * 3;
                rgb[p0] = v, rgb[p0 + 1] = v, rgb[p0 + 2] = v;

                size_t p1 = ((H + r) * PW + k * W + c) * 3;
                if (ef.mag[i] >= ef.edge_thresh) {
                    size_t o = ef.ori[i];
                    if (o == 0) rgb[p1] = 255, rgb[p1 + 1] = 60, rgb[p1 + 2] = 60;
                    else if (o == 1) rgb[p1] = 60, rgb[p1 + 1] = 230, rgb[p1 + 2] = 255;
                    else if (o == 2) rgb[p1] = 80, rgb[p1 + 1] = 255, rgb[p1 + 2] = 80;
                    else rgb[p1] = 255, rgb[p1 + 1] = 80, rgb[p1 + 2] = 255;
                }
                size_t p2 = ((2 * H + r) * PW + k * W + c) * 3;
                rgb[p2] = v / 3, rgb[p2 + 1] = v / 3, rgb[p2 + 2] = v / 3;
                if (ef.junc[i] == JUNC_EDGE) rgb[p2] = 70, rgb[p2 + 1] = 100, rgb[p2 + 2] = 200;
                else if (ef.junc[i] == JUNC_CORNER) rgb[p2] = 40, rgb[p2 + 1] = 255, rgb[p2 + 2] = 60;
                else if (ef.junc[i] == JUNC_T) rgb[p2] = 255, rgb[p2 + 1] = 230, rgb[p2 + 2] = 20;
                else if (ef.junc[i] == JUNC_END) rgb[p2] = 255, rgb[p2 + 1] = 60, rgb[p2 + 2] = 60;
                else if (ef.junc[i] == JUNC_X) rgb[p2] = 255, rgb[p2 + 1] = 80, rgb[p2 + 2] = 255;
            }
        }
    }
    char out_p[512];
    snprintf(out_p, sizeof out_p, "%s_mnist_edges.ppm", prefix);
    write_ppm(out_p, rgb, PW, PH);
    printf("  panel=%s\n", out_p);
    free(rgb), edge_field_free(&ef);

    for (size_t i = 0; i < n_tr; i++) part_constellation_free(&lib[i]);
    free(lib), free(mod), free(tr_x), free(te_x), free(tr_l), free(te_l);
    vision_field_free(&vf);
    if (card) card_close(card);
    return 0;
}

static int run_vision_rgb(int argc, char **argv) {
    if (argc < 7) fprintf(stderr, "usage: tower vision-rgb RAW_RGB W H N OUT_PREFIX [card|card=here]\n"), exit(1);
    const char *path = argv[2], *prefix = argv[6];
    size_t W = strtoul(argv[3], NULL, 10), H = strtoul(argv[4], NULL, 10), N = strtoul(argv[5], NULL, 10);
    Card *card = argc > 7 ? open_card_arg(argv[7]) : NULL;
    size_t F = W * H * 3;
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "tower vision-rgb: cannot open %s\n", path), exit(1);
    unsigned char *raw = malloc(N * F);
    if (!raw || fread(raw, 1, N * F, f) != N * F) fprintf(stderr, "tower vision-rgb: short read\n"), exit(1);
    fclose(f);
    size_t *x = malloc(N * F * sizeof *x);
    for (size_t i = 0; i < N * F; i++) x[i] = raw[i];
    free(raw);

    size_t t0 = now_ms();
    VisionField vf;
    vision_field_init(&vf, W, H, 3, card);
    vision_field_learn_parts(&vf, x, N);
    size_t t1 = now_ms();

    size_t show = N < 10 ? N : 10;
    size_t PW = show * W, PH = 3 * H;
    unsigned char *rgb = nought(PW * PH * 3, 1);
    EdgeField ef;
    edge_field_init(&ef, W, H, 3);
    size_t tot_c = 0, tot_t = 0, tot_e = 0;
    for (size_t k = 0; k < show; k++) {
        const size_t *im = x + k * F;
        vision_extract_edges(im, W, H, 3, card, &ef);
        tot_c += ef.n_corner, tot_t += ef.n_t, tot_e += ef.n_edge;
        for (size_t r = 0; r < H; r++) {
            for (size_t c = 0; c < W; c++) {
                size_t i = r * W + c;
                size_t p0 = (r * PW + k * W + c) * 3;
                rgb[p0] = (unsigned char)im[i * 3], rgb[p0 + 1] = (unsigned char)im[i * 3 + 1], rgb[p0 + 2] = (unsigned char)im[i * 3 + 2];

                size_t p1 = ((H + r) * PW + k * W + c) * 3;
                if (ef.mag[i] >= ef.edge_thresh) {
                    size_t o = ef.ori[i];
                    if (o == 0) rgb[p1] = 255, rgb[p1 + 1] = 60, rgb[p1 + 2] = 60;
                    else if (o == 1) rgb[p1] = 60, rgb[p1 + 1] = 230, rgb[p1 + 2] = 255;
                    else if (o == 2) rgb[p1] = 80, rgb[p1 + 1] = 255, rgb[p1 + 2] = 80;
                    else rgb[p1] = 255, rgb[p1 + 1] = 80, rgb[p1 + 2] = 255;
                }
                size_t p2 = ((2 * H + r) * PW + k * W + c) * 3;
                rgb[p2] = (unsigned char)(im[i * 3] / 3), rgb[p2 + 1] = (unsigned char)(im[i * 3 + 1] / 3), rgb[p2 + 2] = (unsigned char)(im[i * 3 + 2] / 3);
                if (ef.junc[i] == JUNC_EDGE) rgb[p2] = 70, rgb[p2 + 1] = 100, rgb[p2 + 2] = 200;
                else if (ef.junc[i] == JUNC_CORNER) rgb[p2] = 40, rgb[p2 + 1] = 255, rgb[p2 + 2] = 60;
                else if (ef.junc[i] == JUNC_T) rgb[p2] = 255, rgb[p2 + 1] = 230, rgb[p2 + 2] = 20;
                else if (ef.junc[i] == JUNC_END) rgb[p2] = 255, rgb[p2 + 1] = 60, rgb[p2 + 2] = 60;
            }
        }
    }
    char out_p[512];
    snprintf(out_p, sizeof out_p, "%s_rgb_edges.ppm", prefix);
    write_ppm(out_p, rgb, PW, PH);
    printf("vision_rgb frames=%zu parts=%zu edges=%zu corners=%zu t_juncs=%zu ms=%zu panel=%s\n",
           N, vf.part_cav.n_modes, tot_e, tot_c, tot_t, t1 - t0, out_p);
    free(rgb), edge_field_free(&ef), vision_field_free(&vf), free(x);
    if (card) card_close(card);
    return 0;
}

static size_t *read_pcm16_u(const char *path, size_t *out_n) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "tower speech: cannot open %s\n", path), exit(1);
    fseek(f, 0, SEEK_END);
    size_t sz = (size_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t n = sz / 2;
    unsigned char *raw = malloc(n * 2);
    if (!raw || fread(raw, 1, n * 2, f) != n * 2) fprintf(stderr, "tower speech: short read\n"), exit(1);
    fclose(f);
    size_t mid = (size_t)1 << 15;
    size_t *x = malloc(n * sizeof *x);
    for (size_t i = 0; i < n; i++) x[i] = ((size_t)raw[2 * i] | ((size_t)raw[2 * i + 1] << 8)) ^ mid;
    free(raw);
    *out_n = n;
    return x;
}

static void write_wav16_u(const char *path, const size_t *x, size_t n, size_t mid) {
    FILE *o = fopen(path, "wb");
    if (!o) fprintf(stderr, "tower speech: cannot open %s\n", path), exit(1);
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

static int run_speech_bridge(int argc, char **argv) {
    if (argc < 7)
        fprintf(stderr, "usage: tower speech INDEX_TSV N_TRAIN N_TEST WRITES OUT_WAV [card|card=here] [PROMPT]\n"), exit(1);
    const char *idx_p = argv[2], *out_wav = argv[6];
    size_t n_tr = strtoul(argv[3], NULL, 10), n_te = strtoul(argv[4], NULL, 10), writes = strtoul(argv[5], NULL, 10);
    Card *card = argc > 7 ? open_card_arg(argv[7]) : NULL;
    const char *prompt_s = argc > 8 ? argv[8] : NULL;
    if (argc > 7 && !card && strcmp(argv[7], "cpu") != 0) prompt_s = argv[7];

    FILE *f = fopen(idx_p, "rb");
    if (!f) fprintf(stderr, "tower speech: cannot open %s\n", idx_p), exit(1);
    size_t need = n_tr + n_te, n_it = 0;
    size_t **pcms = nought(need, sizeof *pcms), *npcms = nought(need, sizeof *npcms);
    size_t **txts = nought(need, sizeof *txts), *ntxts = nought(need, sizeof *ntxts);
    char line[4096];
    while (n_it < need && fgets(line, (int)sizeof line, f)) {
        char *tab = strchr(line, '\t');
        if (!tab) continue;
        *tab = 0;
        char *tr = tab + 1;
        size_t tl = strlen(tr);
        while (tl && (tr[tl - 1] == '\n' || tr[tl - 1] == '\r')) tr[--tl] = 0;
        if (!tl) continue;
        pcms[n_it] = read_pcm16_u(line, &npcms[n_it]);
        ntxts[n_it] = tl;
        txts[n_it] = nought(tl, sizeof(size_t));
        for (size_t i = 0; i < tl; i++) txts[n_it][i] = (unsigned char)tr[i];
        n_it++;
    }
    fclose(f);
    if (n_it < n_tr) n_tr = n_it;
    if (n_it - n_tr < n_te) n_te = n_it - n_tr;

    CrossBridge B;
    cross_bridge_init(&B, card);
    size_t t0 = now_ms();
    for (size_t i = 0; i < n_tr; i++) cross_bridge_feed_audio(&B, pcms[i], npcms[i]);
    size_t t1 = now_ms();
    for (size_t i = 0; i < n_tr; i++) cross_bridge_pair_energy(&B, pcms[i], npcms[i], txts[i], ntxts[i]);
    size_t t2 = now_ms();

    /* Measure held-out retrieval AFTER Pass 2 (energy clock), then run Pass 3 (monotonic DP warping) & re-measure! */
    for (size_t pass = 2; pass <= 3; pass++) {
        size_t tp_start = now_ms();
        if (pass == 3) {
            cross_bridge_refine_monotonic(&B, (const size_t *const *)pcms, npcms,
                                          (const size_t *const *)txts, ntxts, n_tr);
        }
        size_t tp_end = now_ms();
        size_t top1 = 0, n_wr = 0;
        unsigned __int128 st = 0, sw = 0;
        if (n_te > 1) {
            for (size_t i = 0; i < n_te; i++) {
                size_t bj = 0, bs = 0, ts = 0;
                for (size_t j = 0; j < n_te; j++) {
                    size_t sc = cross_bridge_score(&B, pcms[n_tr + i], npcms[n_tr + i], txts[n_tr + j], ntxts[n_tr + j]);
                    if (j == i) ts = sc;
                    else sw += sc, n_wr++;
                    if (sc > bs) bs = sc, bj = j;
                }
                st += ts;
                if (bj == i) top1++;
            }
        }
        printf("bridge_pass=%zu utts=%zu aud_modes=%zu s1_words=%zu slow_modes=%zu p1_ms=%zu ms=%zu top1=%zu/%zu true_res=%zu wrong_res=%zu\n",
               pass, n_tr, B.audio.fast.cavity.n_modes, B.text.n_units, B.audio.slow.n_modes,
               t1 - t0, pass == 3 ? (tp_end - tp_start) : (t2 - t1), top1, n_te,
               n_te ? (size_t)(st / n_te) : 0, n_wr ? (size_t)(sw / n_wr) : 0);
    }

    size_t *gen_pcm = nought(writes, sizeof *gen_pcm), *gen_txt = nought(1024, sizeof *gen_txt);
    size_t *pr_u = NULL, pr_n = 0;
    if (prompt_s && prompt_s[0]) {
        pr_n = strlen(prompt_s);
        pr_u = nought(pr_n, sizeof *pr_u);
        for (size_t i = 0; i < pr_n; i++) pr_u[i] = (unsigned char)prompt_s[i];
    }
    size_t t3 = now_ms();
    size_t nc = cross_bridge_generate(&B, pr_u, pr_n, gen_txt, 1024, gen_pcm, writes);
    size_t t4 = now_ms();
    write_wav16_u(out_wav, gen_pcm, writes, (size_t)1 << 15);
    printf("  bridge_gen write_ms=%zu out=%s\n  steered_text: \"", t4 - t3, out_wav);
    for (size_t i = 0; i < nc; i++) putchar((gen_txt[i] >= 32 && gen_txt[i] < 127) ? (int)gen_txt[i] : ' ');
    printf("\"\n");

    free(pr_u), free(gen_txt), free(gen_pcm);
    for (size_t i = 0; i < n_it; i++) free(pcms[i]), free(txts[i]);
    free(pcms), free(npcms), free(txts), free(ntxts);
    cross_bridge_free(&B);
    if (card) card_close(card);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "text") == 0) return run_text_scaling(argc, argv);
    if (argc > 1 && strcmp(argv[1], "vision-scene") == 0) return run_vision_scene(argc, argv);
    if (argc > 1 && strcmp(argv[1], "vision-mnist") == 0) return run_vision_mnist(argc, argv);
    if (argc > 1 && strcmp(argv[1], "vision-rgb") == 0) return run_vision_rgb(argc, argv);
    if (argc > 1 && strcmp(argv[1], "speech") == 0) return run_speech_bridge(argc, argv);
    Card *card = argc > 1 ? open_card_arg(argv[1]) : NULL;
    check_vision_occlusion(card);
    check_vision_stereo(card);
    check_vision_parts(card);
    check_seq_tower_inline();
    if (card) card_close(card);
    return 0;
}
