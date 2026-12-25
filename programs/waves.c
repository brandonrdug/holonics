/* waves.c: one passive line hears any stream of places. `waves FILE N OCTETS [WRITES OUT [WIDTH]] [card]` reads N places of OCTETS
 * octets (little-endian; two octets are sound, offset by half their interval), hears them, and then writes WRITES places of her own:
 * a WAV for two octets, a picture of WIDTH-wide squares for one. With `card` the holds grow on the card's lanes. With KINDS=FILE in
 * its environment, the kind of each of the world's stretches is written to FILE as it is classed, a line each.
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
 * tilted by the class held above; the top is dealt by its own followings.
 *
 * Bores. One line has one shape, and a voice is a shape that changes: the tube of the mouth, a pitch, and how far the pitch
 * carries. Once the holds stand, the world is heard again a stretch of the second hold at a time. A bore is a class of those
 * stretches by the line's own impedances: each bore's line runs the stretch from rest, and the stretch joins the bore that leaves
 * the least unforeseen, or founds one on its own reflections (where the waves met over the stretch, summed) when the best leaves
 * more than its own by more than a bore's reflections take to say. A bore is the mean of its stretches' own reflections, and
 * what it leaves of a stretch is read off its form (what its line weighs each moment of a wave's past by) laid over how the
 * stretch met itself, with no line run.
 * With each stretch go its level (the places of its energy), the ring on which the low end of what its reflections left best met
 * itself a turn before, and how much of the wave returned on that ring. Writing, a bore is held a stretch: the line's impedances
 * glide to the bore's, the line loses a share a place, and the line is given a source at what a wave of the stretch's level would
 * leave unforeseen under that bore, scaled by what that bore has been found to give. The share that returned is a pulse a turn of
 * the ring, the low end's places wide; the rest is a direction the mouth deals evenly at every place. Every part of the source is
 * brought back, a pulse over its own turn and the rest over the longest ring's, so the source has no mean.
 *
 * Two tiers and the path. A voice is a class the hold keeps over the bores of the second hold's stretches (fine, and most are one
 * speaker's); a kind is a bore of a shorter stretch (few, often heard, no one speaker's), with a shape for each voice. Each
 * stretch then has a kind, a pitch and a level, each a stream of its own that the levels that hear text hear (src/holarchy)
 * and say, a symbol a moment from its bottom's wave. What goes with what across the streams is a knower's, told to the
 * stream's wave through the one door (src/simplex, simplex_tell): a kind with the voice held, a pitch with its kind and with
 * the voice, a level with its kind. Nothing in the path is the sound's own.
 * Twin: a linear-predictive vocoder with a codebook of reflections (Itakura's distance), mixed excitation, and a context model
 * over the codes with a speaker state. */
#include "holarchy/holarchy.h"
#include "hold/hold.h"
#include "simplex/simplex.h"

#include <dirent.h>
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

static size_t J = 12, FADE = 6, DEPTH = 32, RINGS = 320, RFADE = 9, LOSS = 8;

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

/* ---- bores: classes of stretches by the line's impedances ------------------------------------------------------------------- */

typedef struct { size_t *a, *sum, held; long long *form; __int128 *meets; } Bore; /* its impedances: the mean of its stretches'
                                                                 * own, whose sums it keeps; its form, what it weighs a wave's past
                                                                 * by; and the form met with itself at each distance */
typedef struct { const Bore *bore; const long long *met; size_t depth; unsigned long long *left; } BoreRun;

enum { FORM = 16 }; /* the binary places of a form below the point */

/* A bore's form from its impedances: junction by junction, what the line weighs each moment of a wave's past by to foresee it.
 * What the bore leaves of a stretch is then the form laid over how the stretch met itself, with no line run. */
static void bore_form(const size_t *a, size_t depth, long long *form) {
    long long whole = 1LL << J, *was = malloc((depth + 1) * sizeof *was);
    memset(form, 0, (depth + 1) * sizeof *form), form[0] = 1LL << FORM;
    for (size_t m = 0; m < depth; m++) {
        long long k = 2 * (long long)a[m] - whole;
        memcpy(was, form, (depth + 1) * sizeof *was);
        for (size_t i = 1; i <= m + 1; i++) form[i] = was[i] - k * was[m + 1 - i] / whole;
    }
    free(was);
}

/* What a form leaves of a stretch, squared and summed, and one: the form met with itself at each distance, times how the stretch
 * met itself at that distance (met: a stretch's meetings with itself 0 to depth moments apart, brought within 24 places). */
static void form_meets(const long long *form, size_t depth, __int128 *meets) { /* the form met with itself at each distance */
    for (size_t d = 0; d <= depth; d++) {
        meets[d] = 0;
        for (size_t i = 0; i + d <= depth; i++) meets[d] += (__int128)form[i] * form[i + d];
    }
}

static unsigned long long meets_leave(const __int128 *meets, const long long *met, size_t depth) {
    __int128 left = 0;
    for (size_t d = 0; d <= depth; d++) left += meets[d] * met[d] * (d ? 2 : 1);
    left >>= FORM;
    return left < 1 ? 1 : (unsigned long long)left + 1;
}

/* What a bore's form leaves of a stretch is its meetings with itself laid over the stretch's: kept with the bore as its form
 * changes, each stretch costs a bore depth places where it cost the depth's square (the whole sound world has some 18,000 kinds
 * and 16,000 fine bores, each read against every stretch). */
static unsigned long long form_leaves(const long long *form, const long long *met, size_t depth) {
    __int128 meets[depth + 1];
    form_meets(form, depth, meets);
    return meets_leave(meets, met, depth);
}

/* What a bore leaves unforeseen of a wave of its own shape, out of 2^16: the product of 1 - k^2 over its junctions. A wave of
 * energy E written through the bore from an even source needs the source at E times this. */
static size_t bore_leaves(const size_t *a, size_t depth) {
    unsigned long long left = 1ULL << 32, whole = 1ULL << J;
    for (size_t m = 0; m < depth; m++) {
        unsigned long long k = 2 * a[m] > whole ? 2 * a[m] - whole : whole - 2 * a[m];
        left = left * (whole * whole - k * k) >> (2 * J);
    }
    return (size_t)(left >> 16) + 1;
}

/* How a stretch met itself 0 to depth moments apart, brought within 24 places. */
static void met_of(const long long *us, size_t stretch, size_t depth, long long *met) {
    size_t over = 0;
    for (size_t d = 0; d <= depth; d++) {
        met[d] = 0;
        for (size_t i = d; i < stretch; i++) met[d] += us[i] * us[i - d];
    }
    while (met[0] >> over >> 24) over++;
    for (size_t d = 0; d <= depth; d++) met[d] = met[d] >= 0 ? met[d] >> over : -(-met[d] >> over);
}

static void bore_part(void *ctx, size_t core, size_t from, size_t to);

/* A stretch joins the bore that leaves least of it, or founds one where the best leaves more than the stretch's own reflections
 * by more than they take to say. A bore is the mean of its stretches' own reflections. Returns its bore. */
static size_t bore_joined(Bore **bores, size_t *n_bore, const size_t *own, const long long *met, size_t M, size_t stretch, long long *form,
                          unsigned long long **left, Crew *crew) {
    bore_form(own, M, form);
    unsigned long long mine = form_leaves(form, met, M);
    *left = realloc(*left, (*n_bore + 1) * sizeof **left);
    BoreRun run = {*bores, met, M, *left};
    crew_run(crew, *n_bore, bore_part, &run);
    size_t best = *n_bore;
    for (size_t c = 0; c < *n_bore; c++)
        if (best == *n_bore || (*left)[c] < (*left)[best]) best = c;
    if (best == *n_bore || ((*left)[best] > mine && stretch * (log2_parts((*left)[best]) - log2_parts(mine)) / 2 > (M * J) << 16)) {
        *bores = realloc(*bores, (*n_bore + 1) * sizeof **bores);
        (*bores)[*n_bore] = (Bore){malloc(M * sizeof(size_t)), calloc(M, sizeof(size_t)), 0, malloc((M + 1) * sizeof(long long)), malloc((M + 1) * sizeof(__int128))};
        best = (*n_bore)++;
    }
    Bore *b = &(*bores)[best];
    b->held++;
    for (size_t m = 0; m < M; m++) b->sum[m] += own[m], b->a[m] = b->sum[m] / b->held;
    bore_form(b->a, M, b->form), form_meets(b->form, M, b->meets);
    return best;
}

static void bore_part(void *ctx, size_t core, size_t from, size_t to) { /* each bore's form over the stretch, a core a run of bores */
    BoreRun *r = ctx;
    (void)core;
    for (size_t c = from; c < to; c++) r->left[c] = meets_leave(r->bore[c].meets, r->met, r->depth);
}

/* The class each stretch of a hold begins, a core a run of stretches: what the hold above hears, in order (the classes are read
 * off the hold as heard, so any stretch's at any time; one at a time this was half of what came after the world was heard). */
typedef struct { const Hold *h; size_t *up; } Begins;

static void begins_part(void *ctx, size_t core, size_t from, size_t to) {
    Begins *b = ctx;
    (void)core;
    for (size_t k = from; k < to; k++) b->up[k] = hold_begin(b->h, b->h->seq + k * b->h->span, b->h->span);
}

/* The mixture of the levels: p(x) = sum_k c_k f_k 2^-s_k / (W sum_k c_k), its code length, and each level's credit. */
typedef struct {
    size_t credit[LEVELS], code, prev_code, best[LEVELS], K, wl, bits, tenth, n, t0;
} Mix;

static void mix_one(Mix *m, size_t t, const size_t fy[LEVELS], const size_t spread[LEVELS]) {
    size_t S = 0, csum = 0;
    for (size_t k = 0; k < LEVELS; k++) S = spread[k] > S ? spread[k] : S, csum += m->credit[k];
    unsigned __int128 num = 0, part[LEVELS];
    for (size_t k = 0; k < LEVELS; k++) part[k] = ((unsigned __int128)m->credit[k] * fy[k]) << (S - spread[k]), num += part[k];
    if (t) m->code += num ? m->wl + log2_parts((unsigned __int128)csum << S) - log2_parts(num) : (size_t)(m->bits + 8) << 16;
    if (num) {
        size_t topk = 0;
        for (size_t k = 0; k < LEVELS; k++) {
            m->credit[k] -= m->credit[k] >> FADE;
            m->credit[k] += (size_t)(part[k] * m->K / num);
            if (part[k] > part[topk]) topk = k;
        }
        m->best[topk]++;
    }
    if (m->tenth && (t + 1) % m->tenth == 0) {
        printf("  heard %zu/%zu: millibits=%zu credit=", t + 1, m->n, ((m->code - m->prev_code) * 1000u / m->tenth) >> 16);
        for (size_t k = 0; k < LEVELS; k++) printf("%zu%s", m->credit[k] * 100 / (csum ? csum : 1), k + 1 < LEVELS ? "/" : "");
        printf(" (%zu ms)\n", now_ms() - m->t0);
        fflush(stdout), m->prev_code = m->code;
    }
}

/* The levels hear beside the line. While the world is heard nothing a level holds goes back to the line, the holds or the kinds:
 * each level's symbols are the line's, so a run of them is laid down and each level steps through it on a thread of its own while
 * the line hears the next run (the levels were 59 of 100 parts of the hearing, on the line's one core). With a card the coarse
 * level is heard there instead, the world laid out as places (coarse_heard). What each gave the world's symbol is kept for every
 * place, and the mixture read in order once the world is heard, the same numbers as one step a place. */
typedef struct { Simplex *s; const size_t *sym; size_t *fy, n; } LevelRun;

static void level_hears(void *ctx) {
    LevelRun *r = ctx;
    for (size_t i = 0; i < r->n; i++) {
        size_t heard0 = r->s->heard;
        (void)simplex_step(r->s, r->sym[i]);
        r->fy[i] = r->s->heard > heard0 ? r->s->heard_flow : 0;
    }
}

typedef struct {
    Simplex *lv;
    const Crew *crew;
    Mix *mix;
    size_t run, *sym[2][LEVELS], *spread[LEVELS], *fy[LEVELS]; /* two runs' symbols, one laid and one heard; each place's spread
                                                                * and what each level gave its symbol */
    size_t laying, from, mixed;                                /* the run being laid and its first place; the places mixed */
    bool apart[LEVELS];                                        /* a level heard elsewhere (the coarse one, on the card) */
    LevelRun lr[LEVELS];
    Aside *as[LEVELS];
} Levels;

static void levels_mix(Levels *v, size_t upto) { /* the mixture, in order, up to place `upto` */
    size_t fy[LEVELS], spread[LEVELS];
    for (; v->mixed < upto; v->mixed++) {
        for (size_t k = 0; k < LEVELS; k++) fy[k] = v->fy[k][v->mixed], spread[k] = v->spread[k][v->mixed];
        mix_one(v->mix, v->mixed, fy, spread);
    }
}

static void levels_wait(Levels *v) {
    for (size_t k = 0; k < LEVELS; k++)
        if (v->as[k]) aside_end(v->as[k]), v->as[k] = NULL;
}

/* Place t's symbols laid; at a run's end the levels hear it beside, the run before done. */
static void levels_lay(Levels *v, size_t t, size_t n, const size_t sym[LEVELS], const size_t spread[LEVELS]) {
    size_t i = t - v->from;
    for (size_t k = 0; k < LEVELS; k++) v->sym[v->laying][k][i] = sym[k], v->spread[k][t] = spread[k];
    if (i + 1 < v->run && t + 1 < n) return;
    levels_wait(v);
    for (size_t k = 0; k < LEVELS; k++)
        if (!v->apart[k]) v->lr[k] = (LevelRun){&v->lv[k], v->sym[v->laying][k], v->fy[k] + v->from, i + 1}, v->as[k] = aside_begin(v->crew, level_hears, &v->lr[k]);
    v->laying ^= 1, v->from = t + 1;
    if (t + 1 == n) levels_wait(v);
}

/* The coarse level on the card: the world's coarse places laid out as `places` places of one stretch each, heard a moment at a time,
 * a lane a place (simplex_moment), on a context of its own beside the line. A place's first symbols have no past, as at the
 * world's start: of 50.6 million samples at 16,384 places, one in some three thousand. */
typedef struct { Simplex *s; Card *card; const size_t *x; size_t n, coarse, places, *fy; } Coarse;

static void coarse_heard(void *ctx) {
    Coarse *c = ctx;
    size_t len = (c->n + c->places - 1) / c->places, *place = malloc(c->places * sizeof *place), *sym = malloc(c->places * sizeof *sym);
    Heard *out = malloc(c->places * sizeof *out);
    simplex_lay(c->s, c->card);
    for (size_t m = 0; m < len; m++) {
        size_t k = 0;
        for (size_t p = 0; p < c->places && p * len + m < c->n; p++) place[k] = p, sym[k++] = c->x[p * len + m] >> c->coarse;
        simplex_moment(c->s, k, place, sym, out);
        for (size_t i = 0; i < k; i++) c->fy[place[i] * len + m] = m ? out[i].flow : 0;
    }
    simplex_lay(c->s, NULL), simplex_enter(c->s, (c->n - 1) / len); /* she writes on from where the world ended */
    free(place), free(sym), free(out);
}

/* A stretch's own reflections, stage by stage: where the forward wave met the backward one of a moment before, summed, over
 * both their energies (Burg). Returns what they leave unforeseen. */
static unsigned long long bore_own(const long long *u, size_t len, size_t depth, size_t *a, long long *leaves) {
    long long *f = malloc(len * sizeof *f), *b = malloc(len * sizeof *b), whole = 1LL << J;
    unsigned long long left = 1;
    memcpy(f, u, len * sizeof *f), memcpy(b, u, len * sizeof *b);
    for (size_t m = 0; m < depth; m++) {
        long long met = 0, both = 0;
        for (size_t t = 1; t < len; t++) met += f[t] * b[t - 1], both += f[t] * f[t] + b[t - 1] * b[t - 1];
        long long k = both ? 2 * met * whole / both : 0;
        if (k > whole - 2) k = whole - 2;
        if (k < 2 - whole) k = 2 - whole;
        a[m] = (size_t)((whole + k) / 2);
        k = 2 * (long long)a[m] - whole;
        for (size_t t = len; t-- > 0;) {
            long long old = t ? b[t - 1] : 0, f1 = f[t] - k * old / whole;
            b[t] = old - k * f[t] / whole, f[t] = f1;
        }
    }
    for (size_t t = 0; t < len; t++) left += (unsigned long long)(f[t] * f[t]);
    if (leaves) memcpy(leaves, f, len * sizeof *f); /* what the stretch's own reflections did not foresee, place by place */
    free(f), free(b);
    return left;
}

static size_t root_of(size_t n) { /* the whole square root */
    size_t r = 0;
    for (size_t bit = (size_t)1 << 31; bit; bit >>= 1)
        if ((r | bit) * (r | bit) <= n) r |= bit;
    return r;
}

/* The streams her levels hear of sound (src/holarchy, the levels that hear text): a stretch's kind, its pitch and its level, each
 * a stream of its own with its own past. (As one stream of the three in turn, a level's last level stood three symbols back
 * behind a kind and a pitch, and its contexts lost it: her loudness knew the next frame's by 679 millibits where the world's
 * knows it by 1,430.) */
enum { SAID_KIND, SAID_PITCH, SAID_LEVEL, SAID_PARTS };

/* What goes with what, across the streams, is a knower's (src/simplex, simplex_tell): a state the stream's own past cannot hold,
 * set from outside as it is (the voice held, the stretch's kind). A symbol's tilt is its share with that state over its share
 * with any, the share a junction's: the symbols the state has gone with share its rest by how often each was heard at all.
 * `own`: each state a tube of its own; else one tube for all. */
typedef struct {
    size_t state, n_state, n_sym;
    size_t *in;                 /* by (state, symbol): how often the symbol went with the state */
    size_t *all, *held, *kinds; /* by symbol: how often at all; by state: its symbols, and how many of them differ */
    size_t heard;
    bool own;
} With;

static With with_of(size_t n_state, size_t n_sym, bool own) {
    return (With){0, n_state, n_sym, calloc(n_state * n_sym, sizeof(size_t)), calloc(n_sym, sizeof(size_t)), calloc(n_state, sizeof(size_t)),
                  calloc(n_state, sizeof(size_t)), 0, own};
}

static void with_free(With *w) { free(w->in), free(w->all), free(w->held), free(w->kinds); }

static void with_hears(void *self, size_t sym) {
    With *w = self;
    if (sym >= w->n_sym || w->state >= w->n_state) return;
    w->kinds[w->state] += !w->in[w->state * w->n_sym + sym], w->in[w->state * w->n_sym + sym]++, w->all[sym]++, w->held[w->state]++, w->heard++;
}

static void with_follows(void *self, size_t sym) { (void)self, (void)sym; }

static void with_rests(void *self) { (void)self; }

static bool with_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    const With *w = self;
    if (w->state >= w->n_state || !w->held[w->state]) return false;
    size_t in_all = w->held[w->state] + w->kinds[w->state];
    for (size_t x = 0; x < n_sym; x++) {
        size_t all = x < w->n_sym ? w->all[x] : 0;
        if (!all) {
            tilt[x] = (size_t)1 << HOLD_FRACTION;
            continue;
        }
        unsigned __int128 share = (unsigned __int128)w->in[w->state * w->n_sym + x] * w->heard + (unsigned __int128)w->kinds[w->state] * all;
        tilt[x] = (size_t)((share << HOLD_FRACTION) / ((unsigned __int128)all * in_all));
    }
    *state = w->own ? w->state : 0;
    return true;
}

static Knower with_knower(With *w) { return (Knower){w, with_hears, with_follows, with_rests, with_says, false, false, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL}; }

/* The next class of a hold at its stretch's end, as a junction deals (Witten and Bell), tilted by the class held above it. */
static size_t next_class(const Hold *h, const Hold *above, size_t held, size_t held_above, Simplex *mouth) {
    size_t *drive = calloc(h->n_cls, sizeof *drive), all = 0, kinds = 0;
    class_unfold(&h->trans,held,drive);
    const size_t *row=drive;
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

/* ---- the ear: an utterance as a raster -------------------------------------------------------------------------------------
 *
 * `waves ear DIR [PARTS]` hears each recording of DIR (16-bit mono WAV at 8 kHz, named DIGIT_SPEAKER_TAKE.wav) and prints it as a
 * raster: PARTS (16) equal parts of the utterance down (or its parts told coarse first, several counts stacked: `1,2,4,8,13` is
 * the whole, its halves, quarters, eighths and thirteenths, 28 rows, a written digit's turn), 28 bands of its spectrum across, each cell how loud the band was there,
 * in quarter binary places above 2^-12 of the utterance's loudest moment (0 to 48). A line `0 SPEAKER DIGIT CELLS...` a recording,
 * the speakers numbered from one in the order of their names, the recordings in the order of take, speaker and digit; the first
 * line `PARTS 28`. Every number is whole: the transform's turns are found by halving a turn's arc (square roots of whole numbers),
 * kept to 2^-20, and every product is rounded half up to a whole number as it is taken.
 *
 * Windows of 256 samples, a quarter window apart, the recording padded by half a window of silence at each end; each weighed by
 * the raised cosine (Hann) and turned by a radix-two transform; its power in bins 1 to 127 summed into 28 bands, two bins a band
 * for the first eight and one bin wider every three bands after (roughly as a cochlea spreads them above 500 Hz). The moments
 * kept run from the first to the last whose power is at least a hundredth of the loudest's; they are dealt into the parts as two
 * partitions of one interval overlap, and a cell is its band's mean level over its part, its floor. The cells are the world's:
 * the raster the rings hear, as a written digit's 28 by 28 pixels are (Work 1 of the December 16 evening plan; the instrument of
 * the codex/transport branch, `tools/gesture_panel.py` there, the same numbers). Twin: a log-mel spectrogram, time-normalized. */

enum { EAR_WINDOW = 256, EAR_BANDS = 28, EAR_UNIT = 1 << 20, EAR_LEVELS = 48 };

static long long ear_floor(long long a, long long b) { return a >= 0 ? a / b : -((-a + b - 1) / b); } /* b above nought */

static unsigned long long ear_isqrt(unsigned long long n) {
    unsigned long long x = 0, bit = 1ULL << 62;
    while (bit > n) bit >>= 2;
    for (; bit; bit >>= 2)
        if (n >= x + bit) n -= x + bit, x = (x >> 1) + bit;
        else x >>= 1;
    return x;
}

typedef struct { long long cos[EAR_WINDOW / 2], sin[EAR_WINDOW / 2], hann[EAR_WINDOW]; size_t order[EAR_WINDOW], edge[EAR_BANDS + 1]; } Ear;

static void ear_init(Ear *e) {
    long long x = -EAR_UNIT, y = 0;
    for (size_t size = 2; size < EAR_WINDOW; size <<= 1) { /* the arc halved until it is a window's turn */
        long long nx = (long long)ear_isqrt((unsigned long long)((EAR_UNIT + x) * (long long)EAR_UNIT / 2));
        y = (long long)ear_isqrt((unsigned long long)((EAR_UNIT - x) * (long long)EAR_UNIT / 2)), x = nx;
    }
    long long c = EAR_UNIT, s = 0;
    for (size_t i = 0; i < EAR_WINDOW / 2; i++) {
        e->cos[i] = c, e->sin[i] = s;
        long long nc = ear_floor(x * c - y * s + EAR_UNIT / 2, EAR_UNIT), ns = ear_floor(x * s + y * c + EAR_UNIT / 2, EAR_UNIT);
        c = nc, s = ns;
    }
    for (size_t i = 0; i < EAR_WINDOW; i++) e->hann[i] = EAR_UNIT - (i < EAR_WINDOW / 2 ? e->cos[i] : -e->cos[i - EAR_WINDOW / 2]);
    size_t bits = 0;
    while (((size_t)1 << bits) < EAR_WINDOW) bits++;
    for (size_t i = 0; i < EAR_WINDOW; i++) {
        size_t r = 0;
        for (size_t b = 0; b < bits; b++) r |= (i >> b & 1) << (bits - 1 - b);
        e->order[i] = r;
    }
    size_t at = 0, width = 2, b = 0;
    e->edge[b++] = 0;
    for (size_t i = 0; i < 8; i++) e->edge[b++] = at += width;
    for (width = 3; b < EAR_BANDS; width++)
        for (size_t i = 0; i < 3 && b < EAR_BANDS; i++) e->edge[b++] = at += width;
    e->edge[EAR_BANDS] = EAR_WINDOW / 2 - 1; /* the last band runs to the last bin below the middle */
}

/* One window's power in each band (bins 1 to 127). */
static void ear_spectrum(const Ear *e, const long long *x, unsigned long long *band) {
    long long r[EAR_WINDOW], j[EAR_WINDOW] = {0};
    for (size_t i = 0; i < EAR_WINDOW; i++) r[i] = ear_floor(x[e->order[i]] * e->hann[e->order[i]] + EAR_UNIT, 2 * (long long)EAR_UNIT);
    for (size_t h = 1; h < EAR_WINDOW; h <<= 1)
        for (size_t blk = 0; blk < EAR_WINDOW; blk += h << 1)
            for (size_t k = 0; k < h; k++) {
                long long c = e->cos[k * (EAR_WINDOW / (h << 1))], s = e->sin[k * (EAR_WINDOW / (h << 1))];
                size_t lo = blk + k, hi = blk + h + k;
                long long u = ear_floor(r[hi] * c - j[hi] * s + EAR_UNIT / 2, EAR_UNIT), z = ear_floor(r[hi] * s + j[hi] * c + EAR_UNIT / 2, EAR_UNIT);
                r[hi] = r[lo] - u, j[hi] = j[lo] - z, r[lo] += u, j[lo] += z;
            }
    for (size_t b = 0; b < EAR_BANDS; b++) {
        band[b] = 0;
        for (size_t q = e->edge[b]; q < e->edge[b + 1]; q++) band[b] += (unsigned long long)(r[q + 1] * r[q + 1] + j[q + 1] * j[q + 1]);
    }
}

enum { EAR_LIMBS = 12 }; /* a number of up to 384 binary places, in limbs of 32 */

typedef struct { unsigned long long limb[EAR_LIMBS]; } Big;

static Big big_of(unsigned long long v) {
    Big b = {{0}};
    b.limb[0] = v & 0xFFFFFFFFULL, b.limb[1] = v >> 32;
    return b;
}

static Big big_times(Big a, Big b) {
    Big c = {{0}};
    for (size_t i = 0; i < EAR_LIMBS; i++) {
        unsigned long long carry = 0;
        for (size_t j = 0; i + j < EAR_LIMBS; j++) {
            unsigned long long t = c.limb[i + j] + a.limb[i] * b.limb[j] + carry; /* each limb below 2^32: no overflow */
            c.limb[i + j] = t & 0xFFFFFFFFULL, carry = t >> 32;
        }
    }
    return c;
}

static Big big_shifted(Big a, size_t k) { /* times 2^k */
    Big c = {{0}};
    size_t whole = k / 32, part = k % 32;
    for (size_t i = EAR_LIMBS; i-- > whole;) {
        unsigned long long v = a.limb[i - whole] << part;
        if (part && i - whole > 0) v |= a.limb[i - whole - 1] >> (32 - part);
        c.limb[i] = v & 0xFFFFFFFFULL;
    }
    return c;
}

static bool big_below(Big a, Big b) {
    for (size_t i = EAR_LIMBS; i--;)
        if (a.limb[i] != b.limb[i]) return a.limb[i] < b.limb[i];
    return false;
}

/* A band's level: how many of the 48 quarter places below the loudest moment it passes, power p over the peak's power peak:
 * the k with peak^4 2^k below p^4 2^48 (a quarter place is a fourth root of two). */
static size_t ear_level(unsigned long long p, unsigned long long peak) {
    Big a = big_of(peak), b = big_of(p);
    a = big_times(a, a), a = big_times(a, a), b = big_times(b, b), b = big_shifted(big_times(b, b), EAR_LEVELS);
    size_t k = 0;
    while (k < EAR_LEVELS && big_below(big_shifted(a, k), b)) k++;
    return k;
}

static long long *wav_read(const char *path, size_t *n) { /* a 16-bit mono 8 kHz WAV's samples */
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "waves: cannot open %s\n", path), exit(1);
    unsigned char head[12], ck[8];
    if (fread(head, 1, 12, f) != 12 || memcmp(head, "RIFF", 4) || memcmp(head + 8, "WAVE", 4)) fprintf(stderr, "waves: %s is not a WAV\n", path), exit(1);
    size_t channels = 0, rate = 0, width = 0;
    long long *x = NULL;
    while (fread(ck, 1, 8, f) == 8) {
        size_t len = ck[4] | (size_t)ck[5] << 8 | (size_t)ck[6] << 16 | (size_t)ck[7] << 24;
        unsigned char *body = malloc(len + 1);
        if (fread(body, 1, len, f) != len) fprintf(stderr, "waves: %s is cut short\n", path), exit(1);
        if (len & 1) (void)fgetc(f);
        if (!memcmp(ck, "fmt ", 4) && len >= 16)
            channels = body[2] | (size_t)body[3] << 8, rate = body[4] | (size_t)body[5] << 8 | (size_t)body[6] << 16 | (size_t)body[7] << 24,
            width = (body[14] | (size_t)body[15] << 8) / 8;
        if (!memcmp(ck, "data", 4)) {
            if (channels != 1 || width != 2 || rate != 8000) fprintf(stderr, "waves: expected mono 8 kHz 16-bit PCM in %s\n", path), exit(1);
            *n = len / 2, x = malloc((*n + 1) * sizeof *x);
            for (size_t i = 0; i < *n; i++) x[i] = (long long)(short)(body[2 * i] | body[2 * i + 1] << 8);
        }
        free(body);
        if (x) break;
    }
    fclose(f);
    if (!x) fprintf(stderr, "waves: no samples in %s\n", path), exit(1);
    return x;
}

/* A recording's raster: parts x 28 cells, levels 0 to 48. */
/* Each window's power in each band, the windows a quarter window apart over the recording padded by half a window at each end. */
static unsigned long long *ear_bands(const Ear *e, const long long *data, size_t n, size_t *frames) {
    *frames = n / (EAR_WINDOW / 4) + 1;
    unsigned long long *band = calloc(*frames * EAR_BANDS, sizeof *band);
    long long x[EAR_WINDOW];
    for (size_t f = 0; f < *frames; f++) {
        for (size_t i = 0; i < EAR_WINDOW; i++) {
            size_t at = f * (EAR_WINDOW / 4) + i; /* in the padded recording */
            x[i] = at >= EAR_WINDOW / 2 && at - EAR_WINDOW / 2 < n ? data[at - EAR_WINDOW / 2] : 0;
        }
        ear_spectrum(e, x, band + f * EAR_BANDS);
    }
    return band;
}

static unsigned long long ear_all(const unsigned long long *band, size_t f) { /* a moment's power, every band's */
    unsigned long long all = 0;
    for (size_t b = 0; b < EAR_BANDS; b++) all += band[f * EAR_BANDS + b];
    return all;
}

/* The moments first to last dealt into parts, each cell its band's mean level below peak over its part, its floor. */
static void ear_cells(const unsigned long long *band, size_t first, size_t last, unsigned long long peak, size_t parts, size_t *cell) {
    size_t m = last + 1 - first;
    for (size_t b = 0; b < EAR_BANDS; b++)
        for (size_t i = 0; i < parts; i++) { /* part i is [i m, (i+1) m) of m parts' measure, moment j is [j parts, (j+1) parts) */
            unsigned long long sum = 0;
            for (size_t j = 0; j < m; j++) {
                size_t lo = i * m > j * parts ? i * m : j * parts, hi = (i + 1) * m < (j + 1) * parts ? (i + 1) * m : (j + 1) * parts;
                if (hi > lo) sum += (hi - lo) * ear_level(band[(first + j) * EAR_BANDS + b], peak);
            }
            cell[i * EAR_BANDS + b] = (size_t)(sum / m);
        }
}

/* A recording's raster: parts x 28 cells, levels 0 to 48. */
static void ear_raster(const Ear *e, const long long *data, size_t n, size_t parts, size_t *cell) {
    size_t frames;
    unsigned long long *band = ear_bands(e, data, n, &frames), peak = 0;
    for (size_t f = 0; f < frames; f++) peak = ear_all(band, f) > peak ? ear_all(band, f) : peak;
    memset(cell, 0, parts * EAR_BANDS * sizeof *cell);
    size_t first = frames, last = 0;
    for (size_t f = 0; f < frames && peak; f++)
        if (ear_all(band, f) >= (peak + 99) / 100) last = f, first = first < f ? first : f;
    if (peak) ear_cells(band, first, last, peak, parts, cell);
    free(band);
}

typedef struct { size_t take, digit; char speaker[64], path[4096]; } Recording;

static int by_take(const void *a, const void *b) {
    const Recording *x = a, *y = b;
    if (x->take != y->take) return x->take < y->take ? -1 : 1;
    int c = strcmp(x->speaker, y->speaker);
    if (c) return c;
    if (x->digit != y->digit) return x->digit < y->digit ? -1 : 1;
    return strcmp(x->path, y->path);
}

static int by_name(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }

/* With no ends given: the recordings heard as one stream, a unit of it a run of moments of one kind, loud (a hundredth or more of
 * the loudest moment of the second before) or quiet, a loud run its own raster, its levels below its own loudest moment; each printed with
 * the speaker and digit of the recording that holds most of its moments, and how the units fall on the recordings told apart. */
static void ear_stream(const Ear *e, const Recording *rec, size_t n, const size_t *fold, const size_t *tell, size_t n_tell, size_t parts) {
    size_t total = 0, *start = malloc((n + 1) * sizeof *start);
    long long **x = malloc(n * sizeof *x);
    size_t *len = malloc(n * sizeof *len);
    for (size_t i = 0; i < n; i++) x[i] = wav_read(rec[i].path, &len[i]), start[i] = total, total += len[i];
    start[n] = total;
    long long *all = malloc((total + 1) * sizeof *all);
    for (size_t i = 0; i < n; i++) memcpy(all + start[i], x[i], len[i] * sizeof *all), free(x[i]);
    size_t frames;
    unsigned long long *band = ear_bands(e, all, total, &frames), loudest = 0;
    size_t *cell = malloc(parts * EAR_BANDS * sizeof *cell), *units_of = calloc(n, sizeof *units_of), units = 0, first = NONE;
    size_t second = 8000 / (EAR_WINDOW / 4); /* the moments of a second at the recordings' clock */
    for (size_t f = 0; f <= frames; f++) {
        unsigned long long p = f < frames ? ear_all(band, f) : 0;
        loudest = 0; /* the loudest moment of the second before, this one with it */
        for (size_t g = f >= second ? f - second : 0; g <= f && g < frames; g++) loudest = ear_all(band, g) > loudest ? ear_all(band, g) : loudest;
        bool loud = f < frames && loudest && p >= (loudest + 99) / 100;
        if (loud && first == NONE) first = f;
        if (loud || first == NONE) continue;
        size_t last = f - 1, peak = 0, *held = calloc(n, sizeof *held), most = 0, r = 0; /* a loud run ended: its kind changed */
        for (size_t g = first; g <= last; g++) {
            peak = ear_all(band, g) > peak ? ear_all(band, g) : peak;
            size_t at = g * (EAR_WINDOW / 4); /* the moment's middle, in the stream */
            while (r + 1 < n && start[r + 1] <= at) r++;
            held[r]++;
        }
        for (size_t i = 0; i < n; i++)
            if (held[i] > held[most]) most = i;
        units_of[most]++, units++;
        for (size_t k = 0, c = 0; k < n_tell; c += tell[k++] * EAR_BANDS) ear_cells(band, first, last, peak, tell[k], cell + c);
        printf("0 %zu %zu", fold[most] + 1, rec[most].digit);
        for (size_t c = 0; c < parts * EAR_BANDS; c++) printf(" %zu", cell[c]);
        putchar('\n'), free(held), first = NONE;
    }
    size_t none = 0, one = 0, more = 0;
    for (size_t i = 0; i < n; i++) none += !units_of[i], one += units_of[i] == 1, more += units_of[i] > 1;
    fprintf(stderr, "ear stream: %zu recordings, %zu moments, %zu units; recordings holding most of none %zu, of one %zu, of more %zu\n",
            n, frames, units, none, one, more);
    free(band), free(cell), free(units_of), free(all), free(x), free(len), free(start);
}

static int run_ear(const char *dir, const char *told, bool stream) { /* told: the parts, or several counts of parts stacked, "1,2,4,8,13" */
    size_t tell[64], n_tell = 0, parts = 0;
    for (const char *c = told; *c && n_tell < 64; c = strchr(c, ',') ? strchr(c, ',') + 1 : "") parts += tell[n_tell++] = strtoul(c, NULL, 10);
    DIR *d = opendir(dir);
    if (!d) fprintf(stderr, "waves: cannot open %s\n", dir), exit(1);
    Recording *rec = NULL;
    size_t n = 0, cap = 0;
    for (struct dirent *de; (de = readdir(d));) {
        size_t len = strlen(de->d_name), digit, take;
        char speaker[64];
        if (len < 4 || strcmp(de->d_name + len - 4, ".wav") || sscanf(de->d_name, "%zu_%63[^_]_%zu.wav", &digit, speaker, &take) != 3) continue;
        if (n == cap) rec = realloc(rec, (cap = cap ? cap << 1 : 64) * sizeof *rec);
        rec[n].take = take, rec[n].digit = digit, strcpy(rec[n].speaker, speaker);
        snprintf(rec[n].path, sizeof rec[n].path, "%s/%s", dir, de->d_name), n++;
    }
    closedir(d);
    qsort(rec, n, sizeof *rec, by_take);
    char **names = malloc((n + 1) * sizeof *names);
    size_t n_names = 0;
    for (size_t i = 0; i < n; i++) {
        bool seen = false;
        for (size_t k = 0; k < n_names && !seen; k++) seen = !strcmp(names[k], rec[i].speaker);
        if (!seen) names[n_names++] = rec[i].speaker;
    }
    qsort(names, n_names, sizeof *names, by_name);
    Ear e;
    ear_init(&e);
    size_t *cell = malloc(parts * EAR_BANDS * sizeof *cell), *fold = calloc(n + 1, sizeof *fold);
    printf("%zu %d\n", parts, EAR_BANDS);
    for (size_t i = 0; i < n; i++)
        while (strcmp(names[fold[i]], rec[i].speaker)) fold[i]++;
    if (stream) {
        ear_stream(&e, rec, n, fold, tell, n_tell, parts);
        free(cell), free(fold), free(names), free(rec);
        return 0;
    }
    for (size_t i = 0; i < n; i++) {
        size_t len, fold = 0;
        long long *x = wav_read(rec[i].path, &len);
        while (strcmp(names[fold], rec[i].speaker)) fold++;
        for (size_t k = 0, at = 0; k < n_tell; at += tell[k++] * EAR_BANDS) ear_raster(&e, x, len, tell[k], cell + at);
        printf("0 %zu %zu", fold + 1, rec[i].digit);
        for (size_t c = 0; c < parts * EAR_BANDS; c++) printf(" %zu", cell[c]);
        putchar('\n'), free(x);
    }
    free(cell), free(fold), free(names), free(rec);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 2 && !strcmp(argv[1], "ear")) return run_ear(argv[2], argc > 3 ? argv[3] : "16", argc > 4 && !strcmp(argv[4], "stream"));
    Card *card = NULL;
    if (argc > 1 && !strcmp(argv[argc - 1], "card")) {
        const char *why = "";
        if (!(card = card_open(&why))) fprintf(stderr, "waves: no card: %s\n", why), exit(1);
        argc--;
    }
    size_t places = getenv("PLACES") ? strtoul(getenv("PLACES"), NULL, 10) : (size_t)1 << 14; /* the coarse level's places */
    Card *coarse_card = NULL; /* the coarse level's, beside the holds' */
    if (card && places > 1) {
        const char *why = NULL;
        if (!(coarse_card = card_open(&why))) fprintf(stderr, "waves: no second card context: %s\n", why), exit(1);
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
    if (getenv("LOSS")) LOSS = strtoul(getenv("LOSS"), NULL, 10);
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
    Mix mx = {.K = (size_t)1 << 16, .wl = log2_parts(lv[0].wave), .bits = 8 * oct, .tenth = n / 10, .n = n, .t0 = now_ms()};
    for (size_t k = 0; k < LEVELS; k++) mx.credit[k] = mx.K;
    Owed lvl_owed[LEVELS] = {0};
    Hold *tower = malloc(sizeof *tower); /* the holds, the first over the coarse places and each next over the classes below */
    size_t n_tower = 0, *held = NULL, *written = NULL;
    Crew *crew = crew_open(0);
    hold_init(&tower[0]), tower[0].crew = crew, hold_card(&tower[0], card);
    Levels lvs = {.lv = lv, .crew = crew, .mix = &mx, .run = (size_t)1 << 16};
    for (size_t k = 0; k < LEVELS; k++) {
        lvs.spread[k] = malloc(n * sizeof(size_t)), lvs.fy[k] = malloc(n * sizeof(size_t));
        for (size_t b = 0; b < 2; b++) lvs.sym[b][k] = malloc(lvs.run * sizeof(size_t));
    }
    Coarse heard0 = {&lv[0], coarse_card, x, n, coarse, places, lvs.fy[0]};
    Aside *on_card = NULL;
    if (coarse_card) lvs.apart[0] = true, on_card = aside_begin(crew, coarse_heard, &heard0);
    Bore *bore = NULL; /* the bores, and with each stretch she heard its bore and its pitch (a ring's eighth and how fully it returned) */
    size_t n_bore = 0, stretch = 0, n_pitch = 32 * 5, n_level = 96, cur_bore = 0, cur_pitch = 0, cur_level = 0;
    size_t *lheld = NULL, *bheld = NULL; /* how often each level (the places of a stretch's energy) and each bore was heard */
    Holarchy said[SAID_PARTS]; /* the levels that hear text, over the stretches' kinds, pitches and levels: she says each from its
                                * bottom's wave */
    With kind_voice = {0}, pitch_kind = {0}, pitch_voice = {0}, level_kind = {0}; /* a kind with the voice held; a pitch with
                                * its stretch's kind and with the voice; a level with its stretch's kind */
    bool levels_heard = false;
    size_t *world3 = NULL, n_world3 = 0, *said3 = NULL, n_said3 = 0, said3_cap = 0; /* each stretch's three as heard, and as she said them */
    size_t phase = 0, turn = 0, owed = 0, amp_now = 0; /* writing: the places since the ring's last pulse, the ring's length as it
                                                        * glides, what of a pulse is still to come back, and the level as it glides */
    size_t ups = 0, evens = 0, looped = 0; /* of the places she wrote under a bore, how many the mouth dealt up, and how many
                                            * ended sixteen directions that repeat within eight */
    unsigned long long dirs = 0;           /* the last directions dealt */
    unsigned long long given = 0;          /* the energy she has written in this stretch */
    Hold voices; /* a hold over the fine bores: a class of long stretches of them is a voice, held across them */
    size_t since_dealt = 0;                       /* the places written since a kind was last dealt */
    size_t n_voice = 1, fine = 0;                 /* the voices; the fine bores' stretch, in places */
    size_t *shapes = NULL;                        /* each kind's reflections in each voice */
    size_t voice = 0, voiced = 0;
    hold_init(&voices), voices.crew = crew, hold_card(&voices, card);
    size_t *gives = NULL, gives_all = 16;  /* by bore, and for a bore not yet written: what her source is scaled by to bring what
                                            * she writes to the level, in sixteenths */
    size_t *ldealt = calloc(96, sizeof *ldealt), *bdealt = NULL, n_dealt = 0; /* how often she dealt each level and each bore */
    long long *run = calloc(writes + 2, sizeof *run); /* the running sum of the even part she gave the line */
    size_t low_end = getenv("LOW") ? strtoul(getenv("LOW"), NULL, 10) : DEPTH >> 3; /* a wave's low end: its sum over this many places */
    size_t pulse_left = 0, pulse_amp = 0;             /* the places of a pulse still to give, and what each gives */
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
        if (n_bore && t >= n) { /* a bore held: the line glides to its impedances, and the stretch's ring returns its share */
            for (size_t m = 0; m < L.depth; m++) {
                size_t to = shapes[(cur_bore * n_voice + voice) * L.depth + m], gap = to > L.a[m] ? to - L.a[m] : L.a[m] - to, step = gap >> 6 ? gap >> 6 : gap ? 1 : 0;
                L.a[m] = to > L.a[m] ? L.a[m] + step : L.a[m] - step;
            }
        } else if (RINGS) {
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
            simplex_deal(got, 1, mx.credit, lvl_owed, LEVELS);
            while (!got[ks]) ks++;
            if (n_bore) ks = 1; /* a bore held: the line writes */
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
                if (n_bore) { /* what the line is given under a bore: the stretch's level, the share its ring returned as one
                               * pulse a turn, and the rest at every place, its direction dealt evenly by the mouth */
                    size_t e = cur_pitch / 5 >> 3, P = ((8 + (cur_pitch / 5 & 7)) << (e + 2)) + ((size_t)1 << (e + 1)), share = cur_pitch % 5 << 2;
                    size_t amp = root_of((((size_t)1 << (cur_level >> 1)) * (cur_level & 1 ? 181 : 128) >> 7) * bore_leaves(shapes + (cur_bore * n_voice + voice) * L.depth, L.depth) >> 16);
                    /* The level is held, and what she writes is brought to it a bore at a time: a source through a bore gives
                     * the level only when the bore is smooth across the ring's harmonics. Each bore keeps what its source is
                     * scaled by, and at a stretch's end moves it half the way to what would have given the level; a bore not
                     * yet written takes what the bores written have needed (after thirty minutes of speech most of her bores
                     * are written once in a minute, and with no such share she was 7 to 10 dB loud). */
                    if (!gives) gives = calloc(n_bore * n_voice, sizeof *gives);
                    amp = amp * (gives[cur_bore * n_voice + voice] ? gives[cur_bore * n_voice + voice] : gives_all) >> 4;
                    size_t gap = amp > amp_now ? amp - amp_now : amp_now - amp, step = gap >> 6 ? gap >> 6 : gap ? 1 : 0;
                    amp_now = amp > amp_now ? amp_now + step : amp_now - step; /* the level glides as the impedances do */
                    if (!turn) turn = P;
                    /* The even part: a direction the mouth deals evenly, at the share of the level that did not return, given at
                     * this place and brought back over the turn of her longest ring that follows, a share a place (a pulse's
                     * own turn would take the even part's low end with it: a stretch with a short ring and a low bore fell
                     * silent). Nothing she gives the line is left standing: a bore has no nought at rest (a line of junctions
                     * cannot hold one), so a source with a mean lay two thirds below 60 Hz, where the world has a
                     * five-hundredth. The medium's own directions will not do for the even part: a tenth of them ended a run
                     * that repeats within eight places, a tone. */
                    const size_t evenly[2] = {1, 1};
                    bool up = simplex_pick_of(&lv[1], evenly, 2) != 0;
                    size_t i = t - n, span = RINGS < i ? RINGS : i;
                    long long even = (long long)(amp_now * root_of((16 - share) << 8) >> 6) * (up ? 1 : -1);
                    long long back = span ? (run[i] - run[i - span]) / (long long)span : 0, part = even - back;
                    run[i + 1] = run[i] + even;
                    w = (Wave){(size_t)(part < 0 ? -part : part), part >= 0};
                    ups += up, evens++, phase++;
                    dirs = dirs << 1 | up;
                    for (size_t q = 1; q <= 8; q++)
                        if (!((dirs ^ dirs >> q) & 0xffff)) {
                            looped++;
                            break;
                        }
                    /* A pulse carries the share that returned. It goes up over the low end's places and the rest of its turn
                     * brings it back, a share a place: a turn of the source sums to nought. It is the low end's places wide
                     * because in the world the low end of what a bore leaves returns at the pitch and the top does not
                     * (below 500 Hz 62% of it, 34% from 1 to 2 kHz, 3% above 4 kHz): one place wide it would return the top
                     * as well, and of her frames 340 in 1,000 had a pitch where the world's 619 do; four wide, 534. */
                    if (share && phase >= turn) {
                        turn = P > turn ? turn + ((P - turn + 1) >> 1) : turn - ((turn - P + 1) >> 1); /* the ring's length glides: half the way a turn */
                        pulse_amp = amp_now * root_of((share * turn << 8) / low_end) >> 6, pulse_left = low_end, owed = 0, phase = 0;
                    }
                    if (pulse_left) w = wave_add(w, (Wave){pulse_amp, true}), owed += pulse_amp, pulse_left--;
                    else if (owed && phase < turn) {
                        size_t some = owed / (turn - phase);
                        w = wave_add(w, (Wave){some, false}), owed -= some;
                    }
                }
                if (w.up) hi += w.m;
                else lo += w.m;
            }
            x[t] = hi >= lo ? hi - lo : 0;
            if (x[t] > top_place) x[t] = top_place;
            if (stretch) given += (unsigned long long)(((long long)x[t] - (long long)mid) * ((long long)x[t] - (long long)mid));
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
        size_t sym[LEVELS], spread[LEVELS];
        sym[0] = x[t] >> coarse, spread[0] = coarse;
        sym[1] = symbol_of(e2, &spread[1]);
        if (t < n) levels_lay(&lvs, t, n, sym, spread);
        if (t + 1 == n) { /* the world heard: the coarse level's too, and the mixture read in order but for the last place */
            if (on_card) aside_end(on_card), on_card = NULL;
            levels_mix(&lvs, n - 1);
        }
        line_hear(&L, u, t < n);
        /* Writing under a bore the line loses: each wave going back gives up a share (2^-LOSS) a place, so no resonance of hers
         * rings narrower than some 40 Hz. A mouth's resonances are wider than that; a narrower one in a bore is a harmonic of the
         * stretch's pitch that its reflections resolved, and an even source through it is a bare tone held for the stretch. */
        if (t >= n && n_bore && LOSS)
            for (size_t m = 0; m < L.depth; m++) L.b[m].m -= L.b[m].m >> LOSS;
        if (t < n) hold_hear(&tower[0], sym[1]);
        if (t + 1 == n) { /* the world heard: the class of each stretch a hold heard, in order, is what the hold above hears */
            printf("  holds (stretch x classes):");
            for (;; n_tower++) {
                Hold *h = &tower[n_tower];
                if (!h->n_cls || h->n_seq / h->span < h->n_cls * h->n_cls) break;
                printf(" %zux%zu", h->span, h->n_cls);
                tower = realloc(tower, (n_tower + 2) * sizeof *tower), h = &tower[n_tower];
                hold_init(&tower[n_tower + 1]), tower[n_tower + 1].crew = crew, hold_card(&tower[n_tower + 1], card);
                size_t n_up = h->n_seq / h->span, *up = malloc((n_up + 1) * sizeof *up);
                Begins bg = {h, up};
                crew_run(crew, n_up, begins_part, &bg);
                for (size_t k = 0; k < n_up; k++) hold_hear(&tower[n_tower + 1], up[k]);
                free(up);
            }
            printf("\n");
            held = calloc(n_tower + 1, sizeof *held), written = calloc(n_tower + 1, sizeof *written);
            for (size_t k = 0; k < n_tower; k++) {
                const Hold *h = &tower[k];
                size_t from = h->n_seq > h->span ? h->n_seq - h->span : 0;
                held[k] = hold_begin(h, h->seq + from, h->n_seq - from);
            }
            if (n_tower > 1 && oct > 1) { /* the world heard again: its voices, then its kinds of bore, their pitch and level */
                size_t M = L.depth, pitched = 0;
                long long *met = malloc((M + 1) * sizeof *met), *form = malloc((M + 1) * sizeof *form);
                size_t *own = malloc(M * sizeof *own);
                unsigned long long *left = NULL;
                /* Voices. A stretch of the second hold at a time, classed by all the line's junctions: with so much of the wave
                 * behind each, these bores are many and fine, and most are one speaker's (1,479 of 1,700 after thirty minutes
                 * of four speakers). The hold that gives text its passages hears them: a class of long stretches of fine bores
                 * is a voice. Dealt from one another these bores made no path, each follower heard once, and with no voice held
                 * she changed speaker every other stretch, "a radio turned rapidly through people speaking". */
                fine = tower[0].span * tower[1].span;
                size_t n_fine = n / fine, n_fbore = 0;
                Bore *fbore = NULL;
                long long *us = malloc(fine * sizeof *us);
                for (size_t k = 0; k < n_fine; k++) {
                    for (size_t i = 0; i < fine; i++) us[i] = (long long)x[k * fine + i] - (long long)mid;
                    (void)bore_own(us, fine, M, own, NULL);
                    met_of(us, fine, M, met);
                    hold_hear(&voices, bore_joined(&fbore, &n_fbore, own, met, M, fine, form, &left, crew));
                }
                n_voice = voices.n_cls ? voices.n_cls : 1;
                size_t n_spans = voices.n_cls ? (voices.n_seq + voices.span - 1) / voices.span : 1, *span_voice = calloc(n_spans + 1, sizeof *span_voice);
                for (size_t j = 0; voices.n_cls && j < n_spans; j++) {
                    size_t from = j * voices.span, len = voices.n_seq - from < voices.span ? voices.n_seq - from : voices.span;
                    span_voice[j] = hold_begin(&voices, voices.seq + from, len);
                }
                voice = span_voice[n_spans - 1];
                printf("  voices: stretch=%zu fine bores=%zu, held across %zu of them, voices=%zu\n", fine, n_fbore, voices.span, voices.n_cls);
                for (size_t c = 0; c < n_fbore; c++) free(fbore[c].a), free(fbore[c].sum), free(fbore[c].form), free(fbore[c].meets);
                free(fbore), free(us);
                /* Kinds. The same world a shorter stretch at a time: the least run of the first hold's stretches that holds her
                 * longest ring, the length of a part of a word. With half the wave behind each, a stretch founds a bore half as
                 * readily: the kinds are few (238 where the fine bores are 1,700), each is heard often, and their followings
                 * are counted many times (59 in 1,000 are of a pair heard once, where half were). They are no one speaker's, so
                 * a kind has a shape for each voice: the mean of its stretches' own reflections in that voice. */
                stretch = tower[0].span;
                while (stretch < RINGS) stretch += stretch;
                if (stretch > fine) stretch = fine;
                size_t n_st = n / stretch;
                us = malloc(stretch * sizeof *us);
                long long *un = calloc(stretch + stretch, sizeof *un), *ul = calloc(stretch + stretch, sizeof *ul); /* un: what the last
                                                                             * stretch's reflections left, then what this stretch's leave */
                size_t *fig = calloc(n_st + 1, sizeof *fig), *pit = calloc(n_st + 1, sizeof *pit), *lev = calloc(n_st + 1, sizeof *lev);
                size_t *in_voice = calloc(n_st + 1, sizeof *in_voice);
                unsigned short *owns = malloc((n_st + 1) * M * sizeof *owns); /* each stretch's own reflections */
                size_t *ground = calloc(M, sizeof *ground);                   /* and their sum */
                for (size_t k = 0; k < n_st; k++) {
                    for (size_t i = 0; i < stretch; i++) us[i] = (long long)x[k * stretch + i] - (long long)mid;
                    memcpy(un, un + stretch, stretch * sizeof *un);
                    (void)bore_own(us, stretch, M, own, un + stretch);
                    /* How the stretch met itself: each bore's line run over the stretch took every core 17 minutes for thirty
                     * minutes of speech; a bore's form over these meetings is the same number, short of the stretch's last
                     * moments, for a thirtieth of the work. */
                    met_of(us, stretch, M, met);
                    fig[k] = bore_joined(&bore, &n_bore, own, met, M, stretch, form, &left, crew);
                    size_t span = k * stretch / fine / (voices.span ? voices.span : 1);
                    in_voice[k] = span_voice[span < n_spans ? span : n_spans - 1];
                    for (size_t m = 0; m < M; m++) owns[k * M + m] = (unsigned short)own[m], ground[m] += own[m];
                    unsigned long long loud = 1; /* the stretch's own energy a place */
                    for (size_t i = 0; i < stretch; i++) loud += (unsigned long long)(us[i] * us[i]);
                    lev[k] = log2_parts(loud / stretch + 1) >> 15;
                    if (lev[k] >= n_level) lev[k] = n_level - 1;
                    size_t ring = 0, share = 0;
                    unsigned __int128 bn = 0, bd = 1;
                    /* The ring is the one on which what the reflections left best met itself P places before: on the wave itself the
                     * mouth's first resonance passes for a pitch (a stretch in nine, lags of 33 to 39), and she wrote it as a bare
                     * tone. The share is how much of the wave returned on that ring. */
                    for (size_t i = 0; i < stretch + stretch; i++) { /* its low end */
                        ul[i] = 0;
                        for (size_t q = 0; q < low_end && q <= i; q++) ul[i] += un[i - q];
                    }
                    for (size_t P = rings_lo; P <= RINGS && P <= stretch && k; P++) {
                        long long met_at = 0, energy = 0;
                        for (size_t i = stretch; i < stretch + stretch; i++) met_at += ul[i] * ul[i - P], energy += ul[i - P] * ul[i - P];
                        if (met_at <= 0 || !energy) continue;
                        unsigned __int128 c = (unsigned __int128)met_at, e = (unsigned __int128)energy;
                        if (c * c * bd > bn * e) bn = c * c, bd = e, ring = P;
                    }
                    if (ring) {
                        long long met_at = 0, energy = 0;
                        for (size_t i = k * stretch; i < (k + 1) * stretch; i++) {
                            long long was = (long long)x[i - ring] - (long long)mid;
                            met_at += us[i - k * stretch] * was, energy += was * was;
                        }
                        if (met_at > 0 && energy) share = (size_t)((unsigned __int128)met_at * 16 / (unsigned __int128)(energy > met_at ? energy : met_at));
                    }
                    size_t top = ring ? places_of(ring) - 1 : 0; /* a period by its top places, a share by its quarters */
                    pit[k] = ring ? (((top - 5) << 3) | (ring >> (top - 3) & 7)) * 5 + (share + 2) / 4 : 0, pitched += share >= 8;
                }
                bheld = calloc(n_bore, sizeof *bheld), lheld = calloc(n_level, sizeof *lheld);
                size_t *in_shape = calloc(n_bore * n_voice, sizeof *in_shape);
                shapes = calloc(n_bore * n_voice * M, sizeof *shapes);
                /* The path. Each stretch has a kind, a pitch and a level, and the levels that hear text hear each as a stream
                 * (src/holarchy): contexts of any depth, units cut where certainty halves, level 1 lending its last units down.
                 * What goes with what across them is told to their waves through the one door: a kind with the voice held, a
                 * pitch with its kind and with the voice, a level with its kind. (She dealt each from the one before it by a
                 * table of pairs of its own, tilted by tables of what went with what: a private dealer, and no path past a
                 * pair.) */
                kind_voice = with_of(n_voice, n_bore, true), pitch_kind = with_of(n_bore, n_pitch, false);
                pitch_voice = with_of(n_voice, n_pitch, true), level_kind = with_of(n_bore, n_level, false);
                for (size_t part = 0; part < SAID_PARTS; part++) holarchy_init(&said[part], 1 + 1), said[part].hold.crew = crew;
                levels_heard = true;
                holarchy_know(&said[SAID_KIND], with_knower(&kind_voice));
                holarchy_know(&said[SAID_PITCH], with_knower(&pitch_kind)), holarchy_know(&said[SAID_PITCH], with_knower(&pitch_voice));
                holarchy_know(&said[SAID_LEVEL], with_knower(&level_kind));
                for (size_t k = 0; k < n_st; k++) {
                    bheld[fig[k]]++, lheld[lev[k]]++, in_shape[fig[k] * n_voice + in_voice[k]]++;
                    for (size_t m = 0; m < M; m++) shapes[(fig[k] * n_voice + in_voice[k]) * M + m] += owns[k * M + m];
                    kind_voice.state = pitch_voice.state = in_voice[k], pitch_kind.state = level_kind.state = fig[k];
                    holarchy_hear(&said[SAID_KIND], fig[k]), holarchy_hear(&said[SAID_PITCH], pit[k]), holarchy_hear(&said[SAID_LEVEL], lev[k]);
                }
                world3 = malloc((n_st ? n_st : 1) * sizeof *world3), n_world3 = n_st;
                for (size_t k = 0; k < n_st; k++) world3[k] = (fig[k] * n_pitch + pit[k]) * n_level + lev[k];
                /* To write, reflections are a junction's. A kind's: its stretches' own, and the ground's as one stretch more (a
                 * bore of one stretch is one stretch's reflections and no class, and rang). A kind's in a voice: its stretches'
                 * own in that voice, and the kind's as one stretch more. */
                for (size_t c = 0; c < n_bore && n_st; c++)
                    for (size_t m = 0; m < M; m++) {
                        bore[c].a[m] = (bore[c].sum[m] + ground[m] / n_st) / (bore[c].held + 1);
                        for (size_t v = 0; v < n_voice; v++) shapes[(c * n_voice + v) * M + m] = (shapes[(c * n_voice + v) * M + m] + bore[c].a[m]) / (in_shape[c * n_voice + v] + 1);
                    }
                if (n_st) cur_bore = fig[n_st - 1], cur_pitch = pit[n_st - 1], cur_level = lev[n_st - 1];
                size_t most = 0, ones = 0;
                for (size_t c = 0; c < n_bore; c++) most = bore[c].held > most ? bore[c].held : most, ones += bore[c].held == 1;
                printf("  kinds: stretch=%zu stretches=%zu kinds=%zu (the largest holds %zu, %zu hold one) pitched=%zu\n", stretch, n_st, n_bore, most, ones, pitched);
                if (getenv("KINDS")) { /* each stretch's kind, a line each in order: the sound's own tokens, for the one stream */
                    FILE *kf = fopen(getenv("KINDS"), "w");
                    if (!kf) fprintf(stderr, "waves: cannot write %s\n", getenv("KINDS")), exit(1);
                    fprintf(kf, "stretch %zu kinds %zu\n", stretch, n_bore);
                    for (size_t k = 0; k < n_st; k++) fprintf(kf, "%zu\n", fig[k]);
                    fclose(kf);
                }
                static const char *const part_name[SAID_PARTS] = {"kinds", "pitches", "levels"};
                for (size_t part = 0; part < SAID_PARTS; part++) { /* her levels over each stream, and what its knowers' tubes hold */
                    const Holarchy *h = &said[part];
                    printf("  her levels over the %s: symbols=%zu units=%zu and %zu above, a class held across %zu units of %zu classes;", part_name[part],
                           h->lv[0].m.n_ports, h->lv[0].n_units, h->lv[1].n_units, h->hold.span, h->hold.n_cls);
                    for (size_t i = 0; i < h->n_knowers; i++) {
                        size_t carried = 0, missed = 0;
                        for (size_t j = SIMPLEX_TOLD + i; j < h->lv[0].m.n_lent_tubes; j += h->n_knowers)
                            for (size_t c = 0; c <= SPAN_PLACES; c++) carried += h->lv[0].m.lent_tubes[j][c].carried >> 8, missed += h->lv[0].m.lent_tubes[j][c].missed >> 8;
                        printf(" knower %zu holds %zu in 1000", i, carried + missed ? carried * 1000 / (carried + missed) : 0);
                    }
                    printf("\n");
                }
                free(us), free(un), free(ul), free(own), free(fig), free(pit), free(lev), free(left), free(met), free(form);
                free(ground), free(owns), free(in_voice), free(in_shape), free(span_voice);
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
            if (n_bore && ++since_dealt == stretch) { /* a kind's stretch ended: the next kind, its pitch and its level, said by her levels */
                since_dealt = 0;
                if (gives && given) { /* the bore that wrote it learns what it gives */
                    unsigned long long want = (((unsigned long long)1 << (cur_level >> 1)) * (cur_level & 1 ? 181 : 128) >> 7) * stretch;
                    size_t by = root_of((size_t)((unsigned __int128)want * 256 / given));
                    size_t which = cur_bore * n_voice + voice, used = gives[which] ? gives[which] : gives_all, to = used * by >> 4;
                    to = to < 4 ? 4 : to > 64 ? 64 : to;
                    gives[which] = (used + to + 1) >> 1, gives_all = (gives_all + gives_all + gives_all + to + 2) >> 2;
                }
                given = 0;
                /* The voice is held across as many kinds as its stretch of fine bores is long; then the next, by how the voices
                 * followed each other. Her levels say the stretch, a symbol from each stream's bottom wave: its kind, told
                 * the voice; its pitch, told that kind and the voice; its level, told that kind. */
                if (voices.n_cls && ++voiced == voices.span * (fine / stretch)) voiced = 0, voice = hold_next(&voices, &lv[1], voice);
                kind_voice.state = pitch_voice.state = voice;
                size_t y = holarchy_say(&said[SAID_KIND]);
                if (y != NONE && y < n_bore) cur_bore = y;
                pitch_kind.state = level_kind.state = cur_bore;
                if ((y = holarchy_say(&said[SAID_PITCH])) != NONE && y < n_pitch) cur_pitch = y;
                if ((y = holarchy_say(&said[SAID_LEVEL])) != NONE && y < n_level) cur_level = y;
                if (!bdealt) bdealt = calloc(n_bore, sizeof *bdealt);
                ldealt[cur_level]++, bdealt[cur_bore]++, n_dealt++;
                if (n_said3 == said3_cap) said3 = realloc(said3, (said3_cap = said3_cap ? said3_cap << 1 : 1024) * sizeof *said3);
                said3[n_said3++] = (cur_bore * n_pitch + cur_pitch) * n_level + cur_level;
            }
            continue;
        }
        if (t + 1 == n) levels_mix(&lvs, n); /* the world's last place, mixed after the kinds as it was */
    }
    printf("  mean millibits=%zu best=%zu/%zu\n", ((mx.code * 1000u) / (n - 1)) >> 16, mx.best[0], mx.best[1]);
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
        if (n_dealt && lheld && bheld) { /* the levels and bores she dealt beside the world's: the middle level, and the commonest bore's share */
            size_t heard_all = 0, run_w = 0, run_h = 0, mid_w = 0, mid_h = 0, top_b = 0;
            for (size_t c = 0; c < n_level; c++) heard_all += lheld[c];
            for (size_t c = 0; c < n_level; c++) {
                if (run_h * 2 < heard_all && (run_h += lheld[c]) * 2 >= heard_all) mid_h = c;
                if (run_w * 2 < n_dealt && (run_w += ldealt[c]) * 2 >= n_dealt) mid_w = c;
            }
            for (size_t c = 0; c < n_bore; c++) top_b = bheld[c] > bheld[top_b] ? c : top_b;
            size_t quiet_h = 0, quiet_w = 0; /* levels twenty or more below the middle heard: some 30 dB */
            for (size_t c = 0; c + 20 <= mid_h; c++) quiet_h += lheld[c], quiet_w += ldealt[c];
            printf("  said %zu stretches: middle level %zu (heard %zu); levels 30 dB under the heard middle %zu in 1000 (heard %zu); the commonest bore %zu in 1000 (heard %zu)\n",
                   n_dealt, mid_w, mid_h, quiet_w * 1000 / n_dealt, quiet_h * 1000 / heard_all, bdealt[top_b] * 1000 / n_dealt, bheld[top_b] * 1000 / heard_all);
        }
        if (n_said3 && n_world3) { /* how much of what she said is the world's own: her longest run of stretches found in it, and
                                    * how many of her stretches lie in a run of eight or more found there */
            size_t longest = 0, in_long = 0, *run = calloc(n_said3 + 1, sizeof *run);
            for (size_t i = 0; i < n_said3; i++) {
                size_t best = 0;
                for (size_t j = 0; j < n_world3; j++) {
                    size_t len = 0;
                    while (i + len < n_said3 && j + len < n_world3 && said3[i + len] == world3[j + len]) len++;
                    best = len > best ? len : best;
                }
                run[i] = best, longest = best > longest ? best : longest;
            }
            for (size_t i = 0, upto = 0; i < n_said3; i++) {
                if (run[i] >= 8 && i + run[i] > upto) upto = i + run[i];
                in_long += i < upto;
            }
            printf("  of the %zu stretches she said, the longest run the world held is %zu (%zu ms); %zu in 1000 lie in such a run of 8 or more\n", n_said3, longest,
                   longest * stretch / 16, in_long * 1000 / n_said3);
            free(run);
        }
        printf("  wrote %zu to %s (the mouth dealt up %zu of %zu places under a bore; %zu ended directions that repeat)\n", writes, out, ups, evens, looped);
    }
    for (size_t k = 0; k < LEVELS; k++) simplex_free(&lv[k]);
    for (size_t b = 0; b < 2; b++)
        for (size_t k = 0; k < LEVELS; k++) free(lvs.sym[b][k]);
    for (size_t k = 0; k < LEVELS; k++) free(lvs.spread[k]), free(lvs.fy[k]);
    for (size_t k = 0; k <= n_tower; k++) hold_free(&tower[k]);
    for (size_t c = 0; c < n_bore; c++) free(bore[c].a), free(bore[c].sum), free(bore[c].form), free(bore[c].meets);
    free(bore), free(bheld), free(lheld), with_free(&kind_voice), with_free(&pitch_kind), with_free(&pitch_voice), with_free(&level_kind);
    for (size_t part = 0; levels_heard && part < SAID_PARTS; part++) holarchy_free(&said[part]);
    free(world3), free(said3);
    free(tower), free(held), free(written), crew_close(crew), card_close(card), card_close(coarse_card);
    line_free(&L), free(x), free(eh), free(rf), free(rb), free(re), free(rung);
    return 0;
}
