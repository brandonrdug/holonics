/* waves.c: one passive line hears any stream of places. `waves FILE N OCTETS [WRITES OUT [WIDTH]] [card]` reads N places of OCTETS
 * octets (little-endian; two octets are sound, offset by half their interval), hears them, and then writes WRITES places of her own:
 * a WAV for two octets, a picture of WIDTH-wide squares for one. With `card` the holds grow on the card's lanes.
 *
 * The line is a chain of two-port scattering junctions. Junction m holds 2^J counts split between its two impedances, a on the fore
 * side and 2^J - a on the back; its reflection is k = (a - (2^J - a)) / 2^J, so |k| < 1 for as long as both sides hold a count, and
 * the line is passive whatever it learns. The place's displacement from its interval's middle enters as the forward wave f_0 = b_0;
 * at each junction the forward wave meets the backward wave that left the junction before it one moment ago:
 *     f_{m+1}(t) = f_m(t) - k_m b_m(t-1),        b_{m+1}(t) = b_m(t-1) - k_m f_m(t).
 * The forward wave that leaves the last junction is what the line did not foresee. Learning is where the waves meet: when f_{m+1}(t)
 * crosses the way b_m(t-1) does, or b_{m+1}(t) the way f_m(t) does, one count moves from the back impedance to the fore, and the
 * other way when they cross apart. Twin: the gradient adaptive lattice (Griffiths 1977) with sign-sign updates, its reflections the
 * PARCOR coefficients MPEG-4 ALS sends; the analysis line is Kelly-Lochbaum's tube read backward.
 *
 * Two media hear the stream: one the place itself (its top eight binary places, the rest spread evenly), one the coarse place of what
 * the line did not foresee (its binary places and direction). They are mixed by their tubes, credited with the flow each gave the
 * place and narrowing by 2^-FADE a moment. Writing, the boundary is free: a medium is dealt by its tube's width, it deals a symbol
 * from its flow (not its square: the flow itself, so a rare onset keeps its share), the place is taken at the floor of that
 * symbol's interval, and the line runs on it as on a heard one without learning; the rings hear her as they heard the world. The
 * line's poles stay inside the circle, so what she writes cannot run away.
 *
 * Holds. What the line did not foresee is loud for a while and quiet for a while, and neither the line nor a medium's nearest past
 * holds that. A hold (src/hold, as on text) keeps a class across a stretch of the coarse places, and a hold above it keeps a class
 * across a stretch of those classes, and so on up: a tower, each level hearing the class of each stretch below as its symbol, for as
 * long as a level finds classes and has heard as many stretches as its classes' followings have cells. Writing, the first hold's
 * class tilts each coarse place by its share over the ground's; at a stretch's end the next class is dealt as a junction deals,
 * tilted by the class held above; the top is dealt by its own followings. */
#include "hold/hold.h"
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

static size_t J = 12, FADE = 6, DEPTH = 32, RINGS = 320, RFADE = 9;

typedef struct { size_t m; bool up; } Wave; /* a magnitude and which way it goes */

static Wave wave_add(Wave x, Wave y) { /* the two meet: the same way they sum, apart the lesser annihilates */
    if (x.up == y.up) return (Wave){x.m + y.m, x.up};
    return x.m >= y.m ? (Wave){x.m - y.m, x.up} : (Wave){y.m - x.m, y.up};
}

static Wave wave_less(Wave x, Wave y) { return wave_add(x, (Wave){y.m, !y.up}); }

typedef struct {
    size_t depth, *a, *rem; /* junction m: its fore impedance's counts, and the remainders it carries, two directions a product */
    Wave *b, *f, *kb;       /* b_m(t-1), f_m(t), and k_m b_m(t-1) as it was foreseen */
} Line;

static void line_init(Line *L, size_t depth) {
    L->depth = depth;
    L->a = malloc(depth * sizeof *L->a), L->rem = calloc(4 * depth, sizeof *L->rem);
    L->b = calloc(depth + 1, sizeof *L->b), L->f = calloc(depth + 1, sizeof *L->f), L->kb = calloc(depth, sizeof *L->kb);
    for (size_t m = 0; m < depth; m++) L->a[m] = (size_t)1 << (J - 1);
}

static void line_free(Line *L) { free(L->a), free(L->rem), free(L->b), free(L->f), free(L->kb); }

/* k_m v, its remainder carried for the direction it goes. */
static Wave reflect(Line *L, size_t m, Wave v, size_t *rem) {
    size_t two_a = L->a[m] << 1, whole = (size_t)1 << J;
    bool kup = two_a >= whole;
    size_t km = kup ? two_a - whole : whole - two_a, prod = km * v.m;
    bool up = kup == v.up;
    size_t *r = &rem[up ? 1 : 0];
    *r += prod & (whole - 1);
    size_t out = (prod >> J) + (*r >> J);
    *r &= whole - 1;
    return (Wave){out, up};
}

/* What the line foresees of the next displacement: the sum of k_m b_m(t-1), as fore and back. */
static void line_foresee(Line *L, size_t *fore, size_t *back) {
    *fore = 0, *back = 0;
    for (size_t m = 0; m < L->depth; m++) {
        L->kb[m] = reflect(L, m, L->b[m], L->rem + 4 * m);
        if (L->kb[m].up) *fore += L->kb[m].m;
        else *back += L->kb[m].m;
    }
}

/* The displacement u arrives: the waves run on, and where they meet the junctions learn (unless the boundary is free). */
static void line_hear(Line *L, Wave u, bool learn) {
    size_t top = ((size_t)1 << J) - 1;
    Wave carry = u;
    L->f[0] = u;
    for (size_t m = 0; m < L->depth; m++) {
        Wave old = L->b[m];
        L->f[m + 1] = wave_less(L->f[m], L->kb[m]);
        Wave next = wave_less(old, reflect(L, m, L->f[m], L->rem + 4 * m + 2));
        if (learn) {
            int vote = 0;
            if (L->f[m + 1].m && old.m) vote += L->f[m + 1].up == old.up ? 1 : -1;
            if (next.m && L->f[m].m) vote += next.up == L->f[m].up ? 1 : -1;
            if (vote > 0 && L->a[m] < top) L->a[m]++;
            if (vote < 0 && L->a[m] > 1) L->a[m]--;
        }
        L->b[m] = carry, carry = next;
    }
}

/* The coarse place of a magnitude and direction: its binary places, and which way; the places below the leading one are spread. */
static size_t symbol_of(Wave e, size_t *spread) {
    size_t p = places_of(e.m);
    *spread = p ? p - 1 : 0;
    return (p << 1) | (e.m && e.up ? 1 : 0);
}

#define LEVELS 2

/* The next class of a hold at its stretch's end, as a junction deals (Witten and Bell), tilted by the class held above it. */
static size_t next_class(const Hold *h, const Hold *above, size_t held, size_t held_above, Simplex *mouth) {
    size_t *drive = calloc(h->n_cls, sizeof *drive), all = 0, kinds = 0;
    const size_t *row = h->trans + held * h->n_cls;
    for (size_t c = 0; c < h->n_cls; c++) all += h->cls[c].held, kinds += row[c] != 0;
    for (size_t c = 0; c < h->n_cls; c++) {
        size_t num = 1, den = 1, d = kinds ? row[c] * all + kinds * h->cls[c].held : h->cls[c].held;
        if (above) hold_ratio(above, held_above, c, &num, &den);
        drive[c] = (size_t)((unsigned __int128)d * num / den);
    }
    size_t y = simplex_pick_of(mouth, drive, h->n_cls);
    free(drive);
    return y;
}

int main(int argc, char **argv) {
    Card *card = NULL;
    if (argc > 1 && !strcmp(argv[argc - 1], "card")) {
        const char *why = "";
        if (!(card = card_open(&why))) fprintf(stderr, "waves: no card: %s\n", why), exit(1);
        argc--;
    }
    if (argc < 4) fprintf(stderr, "usage: waves FILE N OCTETS [WRITES OUT [WIDTH]] [card]\n"), exit(1);
    size_t n = strtoul(argv[2], NULL, 10), oct = strtoul(argv[3], NULL, 10);
    size_t writes = argc > 5 ? strtoul(argv[4], NULL, 10) : 0, width = argc > 6 ? strtoul(argv[6], NULL, 10) : 0;
    const char *out = writes ? argv[5] : NULL;
    if (getenv("J")) J = strtoul(getenv("J"), NULL, 10);
    if (getenv("FADE")) FADE = strtoul(getenv("FADE"), NULL, 10);
    if (getenv("DEPTH")) DEPTH = strtoul(getenv("DEPTH"), NULL, 10);
    if (getenv("RINGS")) RINGS = strtoul(getenv("RINGS"), NULL, 10);
    if (getenv("RFADE")) RFADE = strtoul(getenv("RFADE"), NULL, 10);
    FILE *fi = fopen(argv[1], "rb");
    if (!fi) fprintf(stderr, "waves: cannot open %s\n", argv[1]), exit(1);
    unsigned char *raw = malloc(oct * n);
    if (!raw || fread(raw, 1, oct * n, fi) != oct * n) fprintf(stderr, "waves: short read\n"), exit(1);
    fclose(fi);
    size_t bits = 8 * oct, mid = (size_t)1 << (bits - 1), top_place = ((size_t)1 << bits) - 1, coarse = bits - 8;
    size_t *x = malloc((n + writes) * sizeof *x);
    for (size_t t = 0; t < n; t++) {
        size_t v = 0;
        for (size_t o = 0; o < oct; o++) v |= (size_t)raw[oct * t + o] << (8 * o);
        x[t] = oct > 1 ? v ^ mid : v;
    }
    free(raw);

    Line L;
    line_init(&L, DEPTH);
    Simplex lv[LEVELS];
    for (size_t k = 0; k < LEVELS; k++) simplex_init(&lv[k], NULL);
    size_t K = (size_t)1 << 16, credit[LEVELS], code = 0, prev_code = 0, t0 = now_ms(), tenth = n / 10, best[LEVELS] = {0};
    for (size_t k = 0; k < LEVELS; k++) credit[k] = K;
    size_t wl = log2_parts(lv[0].wave);
    Owed lvl_owed[LEVELS] = {0};
    Hold *tower = malloc(sizeof *tower); /* the holds, the first over the coarse places and each next over the classes below */
    size_t n_tower = 0, *held = NULL, *written = NULL;
    Crew *crew = crew_open(0);
    hold_init(&tower[0]), tower[0].crew = crew, hold_card(&tower[0], card);
    /* The rings: the line's open end closed into a ring of every length P past its depth. What the line did not foresee goes round
     * each ring and comes back P moments later; a ring keeps, fading by 2^-RFADE a moment, how its return met what came (fore when they
     * went the same way, back when apart) and the energy it returned. The ring that rings most, (fore - back)^2 / energy, gives back
     * its return, held by (fore - back) / energy and never by a whole one. Twin: the long-term (pitch) predictor of CELP. */
    Wave *eh = calloc(n + writes, sizeof *eh);
    size_t *rf = calloc(RINGS + 1, sizeof *rf), *rb = calloc(RINGS + 1, sizeof *rb), *re = calloc(RINGS + 1, sizeof *re);
    size_t rings_lo = DEPTH + 1, *rung = calloc(RINGS + 1, sizeof *rung);
    printf("waves file=%s places=%zu octets=%zu depth=%zu J=%zu fade=%zu\n", argv[1], n, oct, DEPTH, J, FADE);

    for (size_t t = 0; t < n + writes; t++) {
        size_t pf, pb;
        line_foresee(&L, &pf, &pb);
        Wave pp = {0, true};
        if (RINGS) {
            size_t ring = 0;
            unsigned __int128 bn = 0, bd = 1;
            for (size_t P = rings_lo; P <= RINGS && P <= t; P++) {
                if (rf[P] <= rb[P] || !re[P]) continue;
                unsigned __int128 c = rf[P] - rb[P];
                if (c * c * bd > bn * re[P]) bn = c * c, bd = re[P], ring = P;
            }
            if (ring) {
                size_t num = rf[ring] - rb[ring], den = re[ring] > num ? re[ring] : num;
                den += den >> 4;
                pp = (Wave){(size_t)((unsigned __int128)eh[t - ring].m * num / den), eh[t - ring].up};
                rung[ring]++;
            }
        }
        if (t >= n) {
            size_t got[LEVELS] = {0}, ks = 0;
            simplex_deal(got, 1, credit, lvl_owed, LEVELS);
            while (!got[ks]) ks++;
            Simplex *s = &lv[ks];
            simplex_flow(s);
            size_t *drive = calloc(s->n_ports, sizeof *drive);
            for (size_t p = 0; p < s->n_ports; p++) drive[p] = s->flow[p] >> 16;
            if (n_tower && ks == 1) /* the held class tilts each coarse place by its share over the ground's */
                for (size_t p = 0; p < s->n_ports; p++) {
                    size_t num, den;
                    hold_ratio(&tower[0], held[0], s->port_sym[p], &num, &den);
                    drive[p] = (size_t)((unsigned __int128)drive[p] * num / den);
                }
            size_t said = s->port_sym[simplex_pick(s, drive)];
            free(drive);
            size_t hi = mid + pf, lo = pb;
            if (ks == 0) hi = said << coarse, lo = 0;
            else {
                size_t p = said >> 1, mag = p ? (size_t)1 << (p - 1) : 0;
                Wave w = wave_add((Wave){mag, (said & 1) != 0}, pp);
                if (w.up) hi += w.m;
                else lo += w.m;
            }
            x[t] = hi >= lo ? hi - lo : 0;
            if (x[t] > top_place) x[t] = top_place;
        }
        Wave u = x[t] >= mid ? (Wave){x[t] - mid, true} : (Wave){mid - x[t], false};
        bool eup = x[t] + pb >= mid + pf;
        Wave e = {eup ? x[t] + pb - mid - pf : mid + pf - x[t] - pb, eup};
        eh[t] = e;
        Wave e2 = wave_less(e, pp);
        for (size_t P = rings_lo; P <= RINGS && P <= t; P++) {
            size_t prod = e.m * eh[t - P].m;
            rf[P] -= rf[P] >> RFADE, rb[P] -= rb[P] >> RFADE, re[P] -= re[P] >> RFADE;
            if (e.up == eh[t - P].up) rf[P] += prod;
            else rb[P] += prod;
            re[P] += eh[t - P].m * eh[t - P].m;
        }
        size_t sym[LEVELS], spread[LEVELS], fy[LEVELS];
        sym[0] = x[t] >> coarse, spread[0] = coarse;
        sym[1] = symbol_of(e2, &spread[1]);
        line_hear(&L, u, t < n);
        if (t < n) hold_hear(&tower[0], sym[1]);
        if (t + 1 == n) { /* the world heard: the class of each stretch a hold heard, in order, is what the hold above hears */
            printf("  holds (stretch x classes):");
            for (;; n_tower++) {
                Hold *h = &tower[n_tower];
                if (!h->n_cls || h->n_seq / h->span < h->n_cls * h->n_cls) break;
                printf(" %zux%zu", h->span, h->n_cls);
                tower = realloc(tower, (n_tower + 2) * sizeof *tower), h = &tower[n_tower];
                hold_init(&tower[n_tower + 1]), tower[n_tower + 1].crew = crew, hold_card(&tower[n_tower + 1], card);
                for (size_t k = 0; (k + 1) * h->span <= h->n_seq; k++) hold_hear(&tower[n_tower + 1], hold_begin(h, h->seq + k * h->span, h->span));
            }
            printf("\n");
            held = calloc(n_tower + 1, sizeof *held), written = calloc(n_tower + 1, sizeof *written);
            for (size_t k = 0; k < n_tower; k++) {
                const Hold *h = &tower[k];
                size_t from = h->n_seq > h->span ? h->n_seq - h->span : 0;
                held[k] = hold_begin(h, h->seq + from, h->n_seq - from);
            }
        }
        if (t >= n) {
            for (size_t k = 0; k < LEVELS; k++) simplex_follow(&lv[k], sym[k]);
            if (n_tower && ++written[0] == tower[0].span) { /* a stretch ends, and with it every stretch above that it fills */
                size_t top = 0;
                written[0] = 0;
                while (top + 1 < n_tower && ++written[top + 1] == tower[top + 1].span) written[++top] = 0;
                for (size_t k = top + 1; k-- > 0;) held[k] = next_class(&tower[k], k + 1 < n_tower ? &tower[k + 1] : NULL, held[k], held[k + 1], &lv[1]);
            }
            continue;
        }
        for (size_t k = 0; k < LEVELS; k++) {
            size_t heard0 = lv[k].heard;
            (void)simplex_step(&lv[k], sym[k]);
            fy[k] = lv[k].heard > heard0 ? lv[k].heard_flow : 0;
        }

        /* The mixture: p(x) = sum_k c_k f_k 2^-s_k / (W sum_k c_k), its code length, and each level's credit. */
        size_t S = 0, csum = 0;
        for (size_t k = 0; k < LEVELS; k++) S = spread[k] > S ? spread[k] : S, csum += credit[k];
        unsigned __int128 num = 0, part[LEVELS];
        for (size_t k = 0; k < LEVELS; k++) part[k] = ((unsigned __int128)credit[k] * fy[k]) << (S - spread[k]), num += part[k];
        if (t) code += num ? wl + log2_parts((unsigned __int128)csum << S) - log2_parts(num) : (size_t)(bits + 8) << 16;
        if (num) {
            size_t topk = 0;
            for (size_t k = 0; k < LEVELS; k++) {
                credit[k] -= credit[k] >> FADE;
                credit[k] += (size_t)(part[k] * K / num);
                if (part[k] > part[topk]) topk = k;
            }
            best[topk]++;
        }
        if (tenth && (t + 1) % tenth == 0) {
            printf("  heard %zu/%zu: millibits=%zu credit=", t + 1, n, ((code - prev_code) * 1000u / tenth) >> 16);
            for (size_t k = 0; k < LEVELS; k++) printf("%zu%s", credit[k] * 100 / (csum ? csum : 1), k + 1 < LEVELS ? "/" : "");
            printf(" (%zu ms)\n", now_ms() - t0);
            fflush(stdout), prev_code = code;
        }
    }
    printf("  mean millibits=%zu best=%zu/%zu\n", ((code * 1000u) / (n - 1)) >> 16, best[0], best[1]);
    if (RINGS) {
        printf("  rings that rang most:");
        for (size_t r = 0; r < 8; r++) {
            size_t most = 0;
            for (size_t P = rings_lo; P <= RINGS; P++)
                if (rung[P] > rung[most]) most = P;
            if (!rung[most]) break;
            printf(" %zu(%zu)", most, rung[most]), rung[most] = 0;
        }
        printf("\n");
    }
    printf("  reflections x1000:");
    for (size_t m = 0; m < L.depth; m++) {
        size_t two_a = L.a[m] << 1, whole = (size_t)1 << J;
        printf(" %s%zu", two_a >= whole ? "" : "-", (two_a >= whole ? two_a - whole : whole - two_a) * 1000 / whole);
    }
    printf("\n");
    if (writes) {
        FILE *o = fopen(out, "wb");
        if (!o) fprintf(stderr, "waves: cannot write %s\n", out), exit(1);
        if (oct == 1 && width) {
            size_t pics = writes / (width * width);
            fprintf(o, "P5\n%zu %zu\n255\n", width * pics, width);
            for (size_t r = 0; r < width; r++)
                for (size_t q = 0; q < pics; q++)
                    for (size_t c = 0; c < width; c++) fputc((int)x[n + q * width * width + r * width + c], o);
        } else {
            size_t bytes = 2 * writes, rate = 16000;
            unsigned char h[44] = {'R', 'I', 'F', 'F', 0, 0, 0, 0, 'W', 'A', 'V', 'E', 'f', 'm', 't', ' ', 16, 0, 0, 0, 1, 0, 1, 0};
            for (size_t b = 0; b < 4; b++) {
                h[4 + b] = (unsigned char)((bytes + 36) >> (8 * b)), h[24 + b] = (unsigned char)(rate >> (8 * b));
                h[28 + b] = (unsigned char)((2 * rate) >> (8 * b)), h[40 + b] = (unsigned char)(bytes >> (8 * b));
            }
            h[32] = 2, h[34] = 16, memcpy(h + 36, "data", 4);
            fwrite(h, 1, sizeof h, o);
            for (size_t t = n; t < n + writes; t++) fputc((int)(x[t] & 0xff), o), fputc((int)((x[t] ^ mid) >> 8), o);
        }
        fclose(o);
        printf("  wrote %zu to %s\n", writes, out);
    }
    for (size_t k = 0; k < LEVELS; k++) simplex_free(&lv[k]);
    for (size_t k = 0; k <= n_tower; k++) hold_free(&tower[k]);
    free(tower), free(held), free(written), crew_close(crew), card_close(card);
    line_free(&L), free(x), free(eh), free(rf), free(rb), free(re), free(rung);
    return 0;
}
