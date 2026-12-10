/* senses.c: the medium hears sound and sight. `senses sound FILE N` reads N samples of 16-bit little-endian PCM, each a place on
 * [0, 2^16); `senses sight FILE N WIDTH` reads N pixels of one octet, in rows of WIDTH, each a place on [0, 2^8).
 *
 * A tower of shears. Each level guesses the place from what came before by a shear and hears what is left, the residual: sound's
 * levels are the k-th differences (x^_0 the interval's middle, x^_1 = x', x^_2 = 2x' - x'', up to the fourth) and a learned shear on
 * the last first differences; sight's are nought, the left neighbour W, the one above N, the plane W + N - NW, the median of those
 * three, and a learned shear W + sum_j w_j (n_j - W) over N, NW, NE, WW, NN. A learned shear's weights are pairs of counts (fore,
 * back), each moved one count the way the returning residual and the input it met cross together (sign-sign LMS, the twin).
 *
 * A residual is a place too: its magnitude's binary places and which way it crosses. Each level's medium hears that coarse place as
 * its symbol, so near values share a symbol; the places inside it are spread evenly. The levels' guesses are mixed by their tubes:
 * when the place comes, each level is credited with the part of its flow it gave, and every tube narrows by 2^-FADE a moment.
 * Read: bits a sample, -log2 p(x), beside a classical coder's on the same material. */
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

static size_t places_of(size_t n) {
    size_t w = 0;
    while (n) n >>= 1, w++;
    return w;
}

/* log2(x) in parts of 2^16, x above nought. */
static size_t log2_parts(unsigned __int128 x) {
    size_t ip = 0;
    while (x >> (ip + 1)) ip++;
    unsigned __int128 y = ip >= 31 ? x >> (ip - 31) : x << (31 - ip);
    size_t frac = 0;
    for (size_t b = 0; b < 16; b++) {
        y = (y * y) >> 31;
        frac <<= 1;
        if (y >> 32) y >>= 1, frac |= 1;
    }
    return (ip << 16) | frac;
}

#define FIXED 5
#define LEVELS (FIXED + 1)
static size_t FADE = 6, RES = 7, TAPS = 16, CUE = 1, EXACT = 1;

/* The coarse place of a residual: its binary places and its direction; the places below the leading one are spread evenly. */
static size_t symbol_of(size_t mag, bool up, size_t *spread) {
    size_t p = places_of(mag);
    *spread = p ? p - 1 : 0;
    return (p << 1) | (mag && up ? 1 : 0);
}

typedef struct { size_t *wf, *wb, *hm; bool *hu; size_t taps; } Shear; /* a learned shear's weights and the inputs they meet */

static void shear_guess(const Shear *sh, size_t *F, size_t *B) {
    *F = 0, *B = 0;
    for (size_t j = 0; j < sh->taps; j++) {
        bool wup = sh->wf[j] >= sh->wb[j];
        size_t term = (wup ? sh->wf[j] - sh->wb[j] : sh->wb[j] - sh->wf[j]) * sh->hm[j];
        if (wup == sh->hu[j]) *F += term;
        else *B += term;
    }
    *F >>= RES, *B >>= RES;
}

static void shear_learn(Shear *sh, size_t emag, bool eup) {
    if (!emag) return;
    for (size_t j = 0; j < sh->taps; j++)
        if (sh->hm[j]) {
            if (eup == sh->hu[j]) sh->wf[j]++;
            else sh->wb[j]++;
        }
}

static void crossing(size_t a, size_t b, size_t *mag, bool *up) { /* a - b as a magnitude and a direction */
    *up = a >= b, *mag = *up ? a - b : b - a;
}

int main(int argc, char **argv) {
    if (argc < 4) fprintf(stderr, "usage: senses sound FILE N [WRITES OUT] | senses sight FILE N WIDTH [WRITES OUT]\n"), exit(1);
    bool sight = !strcmp(argv[1], "sight");
    size_t n = strtoul(argv[3], NULL, 10), width = sight && argc > 4 ? strtoul(argv[4], NULL, 10) : 0, oct = sight ? 1 : 2;
    size_t wa = sight ? 5 : 4, writes = (size_t)argc > wa + 1 ? strtoul(argv[wa], NULL, 10) : 0, top_place = sight ? 255 : 65535;
    const char *out = writes ? argv[wa + 1] : NULL;
    if (getenv("FADE")) FADE = strtoul(getenv("FADE"), NULL, 10);
    if (getenv("RES")) RES = strtoul(getenv("RES"), NULL, 10);
    if (getenv("TAPS")) TAPS = strtoul(getenv("TAPS"), NULL, 10);
    if (getenv("CUE")) CUE = strtoul(getenv("CUE"), NULL, 10);
    if (getenv("EXACT")) EXACT = strtoul(getenv("EXACT"), NULL, 10);
    FILE *f = fopen(argv[2], "rb");
    if (!f) fprintf(stderr, "senses: cannot open %s\n", argv[2]), exit(1);
    unsigned char *raw = malloc(oct * n);
    if (!raw || fread(raw, 1, oct * n, f) != oct * n) fprintf(stderr, "senses: short read\n"), exit(1);
    fclose(f);
    size_t *x = malloc((n + writes) * sizeof *x), mid = sight ? 0 : 0x8000u;
    for (size_t t = 0; t < n; t++) x[t] = sight ? raw[t] : ((size_t)raw[2 * t] | (size_t)raw[2 * t + 1] << 8) ^ 0x8000u;
    free(raw);

    size_t taps = sight ? 5 : TAPS;
    size_t (*row)[LEVELS] = sight ? calloc(width, sizeof *row) : NULL; /* what each level heard one row up, at each column */
    Shear sh = {calloc(taps, sizeof(size_t)), calloc(taps, sizeof(size_t)), calloc(taps, sizeof(size_t)), calloc(taps, sizeof(bool)), taps};
    Simplex lv[LEVELS];
    for (size_t k = 0; k < LEVELS; k++) simplex_init(&lv[k], NULL);
    size_t K = (size_t)1 << 16, credit[LEVELS], code = 0, prev_code = 0, t0 = now_ms(), tenth = n / 10, best[LEVELS] = {0};
    for (size_t k = 0; k < LEVELS; k++) credit[k] = K;
    size_t wl = log2_parts(lv[0].wave);
    printf("senses %s file=%s samples=%zu levels=%d fade=%zu\n", argv[1], argv[2], n, LEVELS, FADE);

    Owed lvl_owed[LEVELS] = {0};
    for (size_t t = 0; t < n + writes; t++) {
        size_t fore[LEVELS] = {0}, back[LEVELS] = {0};
        if (sight) {
            size_t r = t / width, c = t % width, z = 0;
            size_t W = c ? x[t - 1] : z, N = r ? x[t - width] : z, NW = r && c ? x[t - width - 1] : z;
            size_t NE = r && c + 1 < width ? x[t - width + 1] : z, WW = c > 1 ? x[t - 2] : z, NN = r > 1 ? x[t - 2 * width] : z;
            size_t lo = W < N ? W : N, hi = W < N ? N : W;
            fore[1] = W, fore[2] = N, fore[3] = W + N, back[3] = NW;
            fore[4] = NW >= hi ? lo : NW <= lo ? hi : W + N, back[4] = NW >= hi || NW <= lo ? 0 : NW;
            size_t nb[5] = {N, NW, NE, WW, NN};
            for (size_t j = 0; j < taps; j++) crossing(nb[j], W, &sh.hm[j], &sh.hu[j]);
            size_t F, B;
            shear_guess(&sh, &F, &B);
            fore[FIXED] = W + F, back[FIXED] = B;
        } else {
            static const size_t binom[FIXED][FIXED] = {{0}, {1}, {2, 1}, {3, 3, 1}, {4, 6, 4, 1}};
            fore[0] = mid;
            for (size_t k = 1; k < FIXED; k++) {
                if (k > t) {
                    fore[k] = t ? x[t - 1] : mid;
                    continue;
                }
                for (size_t j = 1; j <= k; j++) {
                    if (j & 1) fore[k] += binom[k][j - 1] * x[t - j];
                    else back[k] += binom[k][j - 1] * x[t - j];
                }
            }
            size_t F, B;
            shear_guess(&sh, &F, &B);
            fore[FIXED] = (t ? x[t - 1] : mid) + F, back[FIXED] = B;
        }

        if (t >= n) {
            /* Writing: nothing clamps her. A level is dealt by its tube's width, its medium deals a coarse place from its squared
             * flow, the place is taken at its floor, and every other level follows the place that comes of it without learning. */
            size_t c = sight ? t % width : 0, got[LEVELS] = {0}, ks = 0;
            if (sight && CUE)
                for (size_t k = 0; k < LEVELS; k++) simplex_follow(&lv[k], ((size_t)1 << 20) | (t >= width ? row[c][k] : 0));
            simplex_deal(got, 1, credit, lvl_owed, LEVELS);
            while (!got[ks]) ks++;
            size_t said = simplex_step(&lv[ks], NONE), v = fore[1] >= back[1] ? fore[1] - back[1] : 0;
            if (said != NONE && sight && EXACT && !ks) v = said;
            else if (said != NONE) {
                size_t p = said >> 1, mag = p ? (size_t)1 << (p - 1) : 0;
                size_t hi = fore[ks] + (said & 1 ? mag : 0), lo = back[ks] + (said & 1 ? 0 : mag);
                v = hi >= lo ? hi - lo : 0;
            }
            x[t] = v > top_place ? top_place : v;
            for (size_t k = 0; k < LEVELS; k++) {
                size_t mag, spr, sk;
                bool up;
                crossing(x[t] + back[k], fore[k], &mag, &up);
                sk = sight && EXACT && !k ? x[t] : symbol_of(mag, up, &spr);
                if (k != ks) simplex_follow(&lv[k], sk);
                if (sight) row[c][k] = sk;
            }
            if (!sight) {
                for (size_t j = taps - 1; j; j--) sh.hm[j] = sh.hm[j - 1], sh.hu[j] = sh.hu[j - 1];
                crossing(x[t], x[t - 1], &sh.hm[0], &sh.hu[0]);
            }
            continue;
        }
        size_t sym[LEVELS], spread[LEVELS], fy[LEVELS], emag = 0;
        bool eup = false;
        for (size_t k = 0; k < LEVELS; k++) {
            size_t mag;
            bool up;
            crossing(x[t] + back[k], fore[k], &mag, &up);
            if (k == FIXED) emag = mag, eup = up;
            sym[k] = symbol_of(mag, up, &spread[k]);
            if (sight && EXACT && !k) sym[k] = x[t], spread[k] = 0;
            if (sight && CUE) {
                /* The level hears what it heard one row up before it hears this place: sight's neighbourhood in the stream. */
                size_t c = t % width;
                (void)simplex_step(&lv[k], ((size_t)1 << 20) | (t >= width ? row[c][k] : 0));
                row[c][k] = sym[k];
            }
            size_t heard0 = lv[k].heard;
            (void)simplex_step(&lv[k], sym[k]);
            fy[k] = lv[k].heard > heard0 ? lv[k].flow[simplex_ensure_port(&lv[k], sym[k])] : 0;
        }
        shear_learn(&sh, emag, eup);
        if (!sight) {
            for (size_t j = taps - 1; j; j--) sh.hm[j] = sh.hm[j - 1], sh.hu[j] = sh.hu[j - 1];
            if (t) crossing(x[t], x[t - 1], &sh.hm[0], &sh.hu[0]);
        }

        /* The mixture: p(x) = sum_k c_k f_k 2^-s_k / (W sum_k c_k), its code length, and each level's credit. */
        size_t S = 0, csum = 0;
        for (size_t k = 0; k < LEVELS; k++) S = spread[k] > S ? spread[k] : S, csum += credit[k];
        unsigned __int128 num = 0, part[LEVELS];
        for (size_t k = 0; k < LEVELS; k++) part[k] = ((unsigned __int128)credit[k] * fy[k]) << (S - spread[k]), num += part[k];
        if (t) code += num ? wl + log2_parts((unsigned __int128)csum << S) - log2_parts(num) : (size_t)24 << 16;
        if (num) {
            size_t top = 0;
            for (size_t k = 0; k < LEVELS; k++) {
                credit[k] -= credit[k] >> FADE;
                credit[k] += (size_t)(part[k] * K / num);
                if (part[k] > part[top]) top = k;
            }
            best[top]++;
        }
        if ((t + 1) % tenth == 0) {
            printf("  heard %zu/%zu: millibits=%zu credit=", t + 1, n, ((code - prev_code) * 1000u / tenth) >> 16);
            for (size_t k = 0; k < LEVELS; k++) printf("%zu%s", credit[k] * 100 / (csum ? csum : 1), k + 1 < LEVELS ? "/" : "");
            printf(" (%zu ms)\n", now_ms() - t0);
            fflush(stdout), prev_code = code;
        }
    }
    printf("  mean millibits=%zu best=", ((code * 1000u) / (n - 1)) >> 16);
    for (size_t k = 0; k < LEVELS; k++) printf("%zu%s", best[k], k + 1 < LEVELS ? "/" : "\n");
    if (writes) {
        FILE *o = fopen(out, "wb");
        if (!o) fprintf(stderr, "senses: cannot write %s\n", out), exit(1);
        if (sight) { /* her pictures side by side, a row of width-wide squares */
            size_t pics = writes / (width * width);
            fprintf(o, "P5\n%zu %zu\n255\n", width * pics, width);
            for (size_t r = 0; r < width; r++)
                for (size_t q = 0; q < pics; q++)
                    for (size_t c = 0; c < width; c++) fputc((int)x[n + q * width * width + r * width + c], o);
        } else { /* a WAV of 16-bit PCM at 16 kHz */
            size_t bytes = 2 * writes, rate = 16000;
            unsigned char h[44] = {'R', 'I', 'F', 'F', 0, 0, 0, 0, 'W', 'A', 'V', 'E', 'f', 'm', 't', ' ', 16, 0, 0, 0, 1, 0, 1, 0};
            for (size_t b = 0; b < 4; b++) {
                h[4 + b] = (unsigned char)((bytes + 36) >> (8 * b)), h[24 + b] = (unsigned char)(rate >> (8 * b));
                h[28 + b] = (unsigned char)((2 * rate) >> (8 * b)), h[40 + b] = (unsigned char)(bytes >> (8 * b));
            }
            h[32] = 2, h[34] = 16, memcpy(h + 36, "data", 4);
            fwrite(h, 1, sizeof h, o);
            for (size_t t = n; t < n + writes; t++) fputc((int)(x[t] & 0xff), o), fputc((int)((x[t] ^ 0x8000u) >> 8), o);
        }
        fclose(o);
        size_t moved = 0;
        for (size_t t = n + 1; t < n + writes; t++) moved += x[t] >= x[t - 1] ? x[t] - x[t - 1] : x[t - 1] - x[t];
        printf("  wrote %zu to %s: mean step %zu\n", writes, out, moved / (writes - 1));
    }
    for (size_t k = 0; k < LEVELS; k++) simplex_free(&lv[k]);
    free(row), free(x), free(sh.wf), free(sh.wb), free(sh.hm), free(sh.hu);
    return 0;
}
