/* rings: state that turns and a class held across a whole turn (src/ring). With no arguments it hears a small world of figures in
 * squares, given as a bare stream, and prints the lines reference/rings.py derives first.
 *
 * `card=here` runs the figures' kernels with the processor standing in for the card, and `card` on the card: the same lines.
 *
 * `rings FILE N [TURNS OUT] [card]` hears the top binary place of each of FILE's first N octets (a picture's pixel lit or not), prints the
 * rings it kept and its figures, and then writes TURNS whole turns of her own to OUT as a picture, with what her writes read beside
 * the world's: how much is lit, and how far each turn lies from the nearest turn she heard. */
#include "holarchy/holarchy.h"
#include "ring/ring.h"
#include "athena/athena.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { SIDE = 8, SQUARES = 160 };

static size_t ones(size_t n) { /* how many of n's binary places hold a one */
    size_t k = 0;
    for (; n; n >>= 1) k += n & 1;
    return k;
}

/* Squares of SIDE by SIDE lit-or-not places, one of three figures each (a box, a bar, a slope), the bar and the slope moved a
 * place aside in some squares and a place in 29 turned over. Which figure and whether aside go by the ones among a count's binary
 * places, which follow no period. */
static size_t *world_of(size_t squares, size_t *n) {
    size_t *out = malloc(squares * SIDE * SIDE * sizeof *out);
    *n = 0;
    for (size_t s = 0; s < squares; s++) {
        size_t figure = ones(s) % 3, aside = ones(3 * s + 1) % 2;
        for (size_t r = 0; r < SIDE; r++)
            for (size_t c = 0; c < SIDE; c++) {
                bool in = r >= 1 && r <= 6, lit;
                if (figure == 0) lit = in && c >= 1 && c <= 6 && (r == 1 || r == 6 || c == 1 || c == 6);
                else if (figure == 1) lit = in && (c == 3 + aside || c == 4 + aside);
                else lit = in && (c + 1 == r + aside || c == r + aside);
                out[(*n)++] = (size_t)(lit ^ ((s * 7 + r * 3 + c * 5) % 29 == 0));
            }
    }
    return out;
}

static size_t *world(size_t *n) { return world_of(SQUARES, n); }

/* The squares with names, a line each: a symbol for the square's figure (2 a box, 3 a bar, 4 a slope), the square, the same
 * symbol again and a line's end (5); none of the four is a kind of the rings'. */
static size_t *named(size_t squares, size_t *n) {
    size_t pixels, *seq = world_of(squares, &pixels), *out = malloc(squares * (SIDE * SIDE + 3) * sizeof *out);
    *n = 0;
    for (size_t s = 0; s < squares; s++) {
        out[(*n)++] = 2 + ones(s) % 3;
        memcpy(out + *n, seq + s * SIDE * SIDE, SIDE * SIDE * sizeof *out), *n += SIDE * SIDE;
        out[(*n)++] = 2 + ones(s) % 3, out[(*n)++] = 5;
    }
    free(seq);
    return out;
}

/* The squares in sixteen greys: a lit place one of the four lightest and an unlit one of the three darkest, which by the ones among
 * a count's binary places (no period), and a place in 29 the middle grey; a line each, its figure's name (16 a box, 17 a bar, 18 a
 * slope) before and after and a line's end (19), none of them a grey. */
static size_t *grey_named(size_t squares, size_t *n) {
    size_t pixels, *seq = world_of(squares, &pixels), *out = malloc(squares * (SIDE * SIDE + 3) * sizeof *out);
    *n = 0;
    for (size_t s = 0; s < squares; s++) {
        out[(*n)++] = 16 + ones(s) % 3;
        for (size_t i = 0; i < SIDE * SIDE; i++) {
            size_t r = i / SIDE, c = i % SIDE, k = s * SIDE * SIDE + i;
            out[(*n)++] = (s * 7 + r * 3 + c * 5) % 29 == 0 ? 8 : seq[k] ? 15 - ones(k) % 4 : ones(3 * k + 1) % 3;
        }
        out[(*n)++] = 16 + ones(s) % 3, out[(*n)++] = 19;
    }
    free(seq);
    return out;
}

/* A stream of two kinds of bracket and four letters: brackets open while fewer than four are open and close the last opened, and
 * a letter says whether each kind's depth is odd. Which comes next goes by the ones among a count's places. */
/* How often a named symbol was counted (nought where it was not). */
static size_t named_n(const Named *a, size_t sym) {
    for (size_t i = 0; i < a->len; i++)
        if (a->sym[i] == sym) return a->n[i];
    return 0;
}

static bool named_alike(const Named *a, const Named *b) {
    for (size_t i = 0; i < a->len; i++)
        if (a->n[i] != named_n(b, a->sym[i])) return false;
    for (size_t i = 0; i < b->len; i++)
        if (b->n[i] != named_n(a, b->sym[i])) return false;
    return true;
}

/* Whether two rings have learned the same: their figures' turns, weights and names, and what they counted of other symbols. */
static bool learned_alike(const Rings *a, const Rings *b) {
    if (a->n_figure != b->n_figure || a->cut != b->cut || a->others != b->others) return false;
    for (size_t c = 0; c < a->n_figure; c++) {
        const Figure *f = &a->figure[c], *g = &b->figure[c];
        if (f->held != g->held || f->weight != g->weight || f->moves != g->moves || f->then != g->then) return false;
        if (!named_alike(&f->before, &g->before) || !named_alike(&f->after, &g->after)) return false;
    }
    for (size_t x = 0; x < a->o_cap || x < b->o_cap; x++) {
        size_t sa = x < a->o_cap ? a->o_seen[x] : 0, sb = x < b->o_cap ? b->o_seen[x] : 0;
        size_t ba = x < a->o_cap ? a->o_began[x] : 0, bb = x < b->o_cap ? b->o_began[x] : 0;
        if (sa != sb || ba != bb) return false;
    }
    return true;
}

static size_t *nested(size_t n) {
    size_t *out = malloc(n * sizeof *out), stack[4], depth = 0;
    for (size_t i = 0; i < n; i++) {
        size_t r = (ones(i) * 3 + i) % 8, first = 0, second = 0;
        for (size_t d = 0; d < depth; d++) first += stack[d] == 0, second += stack[d] == 1;
        if (r < 2 && depth < 4) stack[depth++] = r, out[i] = 2 * r;
        else if ((r == 2 || r == 3) && depth) out[i] = 2 * stack[--depth] + 1;
        else out[i] = 4 + first % 2 + 2 * (second % 2);
    }
    return out;
}

/* The nested stream with strays: past every thousand symbols an opener that is never closed, and past every fourth thousand a
 * closer with nothing of its own to close. With each symbol, whether the stream's own brackets are all closed. */
static size_t *strayed(size_t n, bool **bare_out, size_t *len) {
    size_t *out = malloc((n + n) * sizeof *out), stack[4], depth = 0, m = 0;
    bool *bare = malloc((n + n) * sizeof *bare);
    for (size_t i = 0; i < n; i++) {
        if (i % 1000 == 500) out[m] = 2 * ((i / 1000) % 2), bare[m++] = !depth;
        if (i % 4000 == 3750) out[m] = 2 * ((i / 4000) % 2) + 1, bare[m++] = !depth;
        size_t r = (ones(i) * 3 + i) % 8, first = 0, second = 0;
        for (size_t d = 0; d < depth; d++) first += stack[d] == 0, second += stack[d] == 1;
        if (r < 2 && depth < 4) stack[depth++] = r, out[m] = 2 * r;
        else if ((r == 2 || r == 3) && depth) out[m] = 2 * stack[--depth] + 1;
        else out[m] = 4 + first % 2 + 2 * (second % 2);
        bare[m++] = !depth;
    }
    *bare_out = bare, *len = m;
    return out;
}

/* A school of sums in six digits: a line is a digit, a plus (6), a digit, an equals (7), their sum in the six digits and a rest
 * (8). Six of the 36 pairs are never said (the pairs a, b where a b + a + b leaves 2 over 5: the same either way round, each
 * answer still said by another pair). The pairs said go round `reps` times, in orders that differ. */
static bool kept_back(size_t a, size_t b) { return (a * b + a + b) % 5 == 2; }

static size_t *schooled(size_t reps, size_t *len) {
    const size_t steps[8] = {1, 7, 11, 13, 17, 19, 23, 29};
    size_t said[36][2], n_said = 0, m = 0, *out = malloc(reps * 36 * 7 * sizeof *out);
    for (size_t a = 0; a < 6; a++)
        for (size_t b = 0; b < 6; b++)
            if (!kept_back(a, b)) said[n_said][0] = a, said[n_said++][1] = b;
    for (size_t r = 0; r < reps; r++)
        for (size_t i = 0; i < n_said; i++) {
            size_t a = said[(r + i * steps[r % 8]) % n_said][0], b = said[(r + i * steps[r % 8]) % n_said][1];
            out[m++] = a, out[m++] = 6, out[m++] = b, out[m++] = 7;
            if (a + b >= 6) out[m++] = 1;
            out[m++] = (a + b) % 6, out[m++] = 8;
        }
    *len = m;
    return out;
}

/* The same school with sums and differences in one world: a plus (6) or a minus (9) between the digits, and a difference below
 * nought a minus and how far below. The same six pairs are never said of either. */
static size_t *schooled_both(size_t reps, size_t *len) {
    const size_t steps[8] = {1, 7, 11, 13, 17, 19, 23, 29};
    size_t said[36][2], n_said = 0, m = 0, *out = malloc(reps * 36 * 14 * sizeof *out);
    for (size_t a = 0; a < 6; a++)
        for (size_t b = 0; b < 6; b++)
            if (!kept_back(a, b)) said[n_said][0] = a, said[n_said++][1] = b;
    for (size_t r = 0; r < reps; r++)
        for (size_t i = 0; i < n_said; i++) {
            size_t a = said[(r + i * steps[r % 8]) % n_said][0], b = said[(r + i * steps[r % 8]) % n_said][1];
            out[m++] = a, out[m++] = 6, out[m++] = b, out[m++] = 7;
            if (a + b >= 6) out[m++] = 1;
            out[m++] = (a + b) % 6, out[m++] = 8;
            a = said[(r + i * steps[(r + 3) % 8]) % n_said][0], b = said[(r + i * steps[(r + 3) % 8]) % n_said][1];
            out[m++] = a, out[m++] = 9, out[m++] = b, out[m++] = 7;
            if (a < b) out[m++] = 9;
            out[m++] = a < b ? b - a : a - b, out[m++] = 8;
        }
    *len = m;
    return out;
}

static size_t six(size_t n, size_t *out) { /* a number in six digits, the most significant first, no leading nought */
    size_t len = 1;
    for (size_t m = n; m >= 6; m /= 6) len++;
    for (size_t i = len; i-- > 0; n /= 6) out[i] = n % 6;
    return len;
}

/* A school of sums of numbers below `top` in six digits: a line is a number, a plus (6), a number, an equals (7), their sum and a
 * rest (8). One pair in `one_in` is said (those where 7 a + 13 b + a b leaves 3 over it), each once. */
static bool said_place(size_t a, size_t b, size_t one_in) { return (7 * a + 13 * b + a * b) % one_in == 3; }

static size_t *schooled_places(size_t top, size_t one_in, const size_t *wrong, size_t n_wrong, size_t *len, size_t *n_said) {
    size_t m = 0, *out = malloc(top * top * 16 * sizeof *out);
    *n_said = 0;
    for (size_t a = 0; a < top; a++)
        for (size_t b = 0; b < top; b++) {
            if (!said_place(a, b, one_in)) continue;
            size_t c = a + b;
            for (size_t w = 0; w < n_wrong; w++) /* a line numbered wrong: its sum's first place one more, one less where it is five */
                if (wrong[w] == *n_said) c = (a + b) % 6 != 5 ? a + b + 1 : a + b - 1;
            m += six(a, out + m), out[m++] = 6, m += six(b, out + m), out[m++] = 7, m += six(c, out + m), out[m++] = 8, (*n_said)++;
        }
    *len = m;
    return out;
}

/* Sums and products of numbers below `top` in six digits: a line is a number, a plus (6) or a times (9), a number, an equals (7),
 * the answer and a rest (8). One pair in `one_in` is said of each, the sums and then the products. */
static size_t *schooled_times(size_t top, size_t one_in, size_t *len, size_t *n_said) {
    size_t m = 0, *out = malloc(top * top * 40 * sizeof *out);
    *n_said = 0;
    for (size_t way = 0; way < 2; way++)
        for (size_t a = 0; a < top; a++)
            for (size_t b = 0; b < top; b++) {
                if (!said_place(a, b, one_in)) continue;
                m += six(a, out + m), out[m++] = way ? 9 : 6, m += six(b, out + m), out[m++] = 7, m += six(way ? a * b : a + b, out + m), out[m++] = 8;
                *n_said += !way;
            }
    *len = m;
    return out;
}

static void steps_kept(const Steps *st) { /* the tries kept, with no line end */
    for (size_t k = 0; k < st->n_kept; k++) {
        const Try *t = &st->tries[st->kept[k]];
        printf("%s%zu-%zu", k ? "," : "", t->rest, t->reveal);
        if (t->mark < st->kinds) printf("-%zu", t->mark);
        if (t->read == READ_PLACED) printf(":places");
        if (t->read == READ_PRODUCT) printf(":product");
        if (t->read < READ_PRODUCT) printf(":%s,first%s", t->read == READ_SUM_BEFORE || t->read == READ_SUM_AFTER ? "sum" : "product", t->read <= READ_SUM_AFTER ? ",after" : "");
        if (t->read >= READ_TURNED) printf(":turn%zu", t->read - READ_TURNED);
        printf("@%zu(labels=%zu equations=%zu foretold=%zu)", t->kept_at, t->n_labels, t->n_rows, t->foretold);
    }
}

static size_t kept_of(const Steps *st, size_t mark, size_t read) { /* the place among the kept of the try 8-7 with that mark and reading */
    for (size_t k = 0; k < st->n_kept; k++)
        if (st->tries[st->kept[k]].rest == 8 && st->tries[st->kept[k]].reveal == 7 && st->tries[st->kept[k]].mark == mark && st->tries[st->kept[k]].read == read)
            return k;
    return NONE;
}

/* What each of the six digit kinds is worth at the last place of a segment, in the step from nought to one before the mark. */
static void worths(const Steps *st, size_t kept, size_t segment, bool back) {
    for (size_t k = 0; k < 6; k++) {
        size_t w = steps_worth(st, kept, steps_column(st, 0, segment, k), steps_column(st, 0, STEP_BEFORE, 1), steps_column(st, 0, STEP_BEFORE, 0), back);
        if (w == NONE) printf("%sNone", k ? "," : "");
        else printf("%s%zu", k ? "," : "", w);
    }
}

/* A prompt followed from rest, then what the kept tries say until they say the rest or nothing; true where it is the answer. */
static bool asked(Steps *st, const size_t *prompt, size_t n, const size_t *answer, size_t n_answer) {
    size_t wrote[32], n_wrote = 0;
    steps_rest(st);
    for (size_t i = 0; i < n; i++) steps_follow(st, prompt[i]);
    while (n_wrote < n_answer + 1 && n_wrote < sizeof wrote / sizeof *wrote) {
        size_t y = steps_said(st);
        if (y == NONE || y == 8) break;
        wrote[n_wrote++] = y, steps_follow(st, y);
    }
    return n_wrote == n_answer && !memcmp(wrote, answer, n_answer * sizeof *wrote);
}

/* What she writes after a prompt, a symbol at a time, until she says nothing or the rest (8) or has written `most`; how many. */
static size_t written(Steps *st, const size_t *prompt, size_t n, size_t *out, size_t most) {
    size_t n_out = 0;
    steps_rest(st);
    for (size_t i = 0; i < n; i++) steps_follow(st, prompt[i]);
    while (n_out < most) {
        size_t y = steps_said(st);
        if (y == NONE || y == 8) break;
        out[n_out++] = y, steps_follow(st, y);
    }
    return n_out;
}

static void show_written(Steps *st, size_t a, size_t mark, size_t b) { /* a prompt's numbers in six, and what she writes, or nothing */
    size_t prompt[16], out[8], n = six(a, prompt), got;
    prompt[n++] = mark, n += six(b, prompt + n), prompt[n++] = 7;
    got = written(st, prompt, n, out, 8);
    for (size_t i = 0; i < got; i++) printf("%zu", out[i]);
    if (!got) printf("nothing");
}

static bool asked_one(Steps *st, size_t a, size_t op, size_t b) { /* a pair of digits under a plus (6) or a minus (9) */
    const size_t prompt[4] = {a, op, b, 7};
    size_t answer[2], n = 0;
    if (op == 6 && a + b >= 6) answer[n++] = 1;
    if (op == 9 && a < b) answer[n++] = 9;
    answer[n++] = op == 6 ? (a + b) % 6 : a < b ? b - a : a - b;
    return asked(st, prompt, 4, answer, n);
}

/* A pair of digits under a plus or a minus heard as a prompt after a new start, then what she says from the bottom's wave, a
 * symbol a moment, until she says the rest or one more than the answer holds; true where it is the answer. */
static bool spoken_one(Holarchy *h, size_t a, size_t op, size_t b) {
    const size_t prompt[4] = {a, op, b, 7};
    size_t answer[2], n = 0, wrote[4], n_wrote = 0;
    if (op == 6 && a + b >= 6) answer[n++] = 1;
    if (op == 9 && a < b) answer[n++] = 9;
    answer[n++] = op == 6 ? (a + b) % 6 : a < b ? b - a : a - b;
    holarchy_reset(h);
    for (size_t i = 0; i < 4; i++) holarchy_hear(h, prompt[i]);
    while (n_wrote < n + 1) {
        size_t y = holarchy_say(h);
        if (y == NONE || y == 8) break;
        wrote[n_wrote++] = y;
    }
    return n_wrote == n && !memcmp(wrote, answer, n * sizeof *wrote);
}

static void counters_word(const Counters *c, bool octets) { /* the word's letters and what it did, with no line end */
    printf("counters word heard=%zu letters=", c->heard);
    for (size_t j = 0; j < c->n_letters; j++) {
        size_t a = c->letter[j].pair / c->kinds, b = c->letter[j].pair % c->kinds;
        if (octets && a > 32 && a < 127 && b > 32 && b < 127) printf("%s%c%c", j ? "," : "", (int)a, (int)b);
        else printf("%s%zu-%zu", j ? "," : "", a, b);
    }
    printf(" let_go=%zu taken_back=%zu seen_through=%zu alone=%zu open=%zu let_go_at=", c->let_go, c->taken_back, c->seen_through, c->alone,
           c->place[c->here].n_word);
    for (size_t j = 0; j < c->n_letters; j++) printf("%s%zu", j ? "," : "", c->letter[j].let_go_at);
}

static void counters_kept(const Counters *c, bool octets) {
    printf("counters heard=%zu kept=", c->heard);
    bool any = false;
    for (size_t a = 0; a < c->kinds; a++)
        for (size_t b = a + 1; b < c->kinds; b++) {
            const Counter *p = &c->pair[a * c->kinds + b];
            if (!p->kept_at) continue;
            if (octets && a > 32 && a < 127 && b > 32 && b < 127) printf("%s%c%c@%zu", any ? "," : "", (int)a, (int)b, p->kept_at);
            else printf("%s%zu-%zu@%zu", any ? "," : "", a, b, p->kept_at);
            if (octets) printf("(span %zu)", counters_reach(c, a, b));
            any = true;
        }
    printf("\n");
}

static size_t apart(const size_t *a, const size_t *b, size_t n) { /* the places where two turns differ */
    size_t d = 0;
    for (size_t i = 0; i < n; i++) d += a[i] != b[i];
    return d;
}

static size_t nearest(const size_t *turn, const size_t *heard, size_t n_heard, size_t places, const size_t *but) {
    size_t best = places;
    for (size_t h = 0; h + places <= n_heard; h += places) {
        if (heard + h == but) continue;
        size_t d = apart(turn, heard + h, places);
        if (d < best) best = d;
    }
    return best;
}

static void kept(const Rings *r) {
    printf("rings heard=%zu kept=", r->heard);
    for (size_t i = 0; i < r->n_ring; i++) printf("%s%zu@%zu", i ? "," : "", r->ring[i].period, r->ring[i].kept_at);
    printf(" above=");
    for (size_t i = 0; i < r->n_above; i++) printf("%s%zu@%zu", i ? "," : "", r->above[i].period, r->above[i].kept_at);
    printf(" places=%zu\nrings figures=%zu held=", rings_places(r), r->n_figure);
    for (size_t c = 0; c < r->n_figure; c++) printf("%s%zu", c ? "," : "", r->figure[c].held);
    printf(" millibits=%zu ground_millibits=%zu\n", r->scored ? (r->code * 1000 / r->scored) >> 16 : 0, r->scored ? (r->ground_code * 1000 / r->scored) >> 16 : 0);
}

static int by_size(const void *a, const void *b) {
    size_t x = *(const size_t *)a, y = *(const size_t *)b;
    return (x > y) - (x < y);
}

static void run_file(const char *path, size_t n, size_t turns, const char *out_path, Card *card) {
    FILE *f = fopen(path, "rb");
    unsigned char *raw = malloc(n);
    if (!f || !raw || fread(raw, 1, n, f) != n) fprintf(stderr, "rings: cannot read %zu octets of %s\n", n, path), exit(1);
    fclose(f);
    size_t *seq = malloc(n * sizeof *seq), lit_world = 0;
    for (size_t i = 0; i < n; i++) seq[i] = raw[i] >> 7, lit_world += seq[i];
    free(raw);
    Simplex mouth;
    Rings r;
    simplex_init(&mouth, NULL), rings_init(&r, 2, &mouth, card);
    for (size_t i = 0; i < n; i++) rings_hear(&r, seq[i]);
    kept(&r);
    size_t places = rings_places(&r);
    if (!turns || !r.n_figure) goto done;
    size_t *wrote = malloc(turns * places * sizeof *wrote), lit = 0, side = 1;
    for (size_t t = 0; t < turns; t++) rings_write(&r, wrote + t * places);
    for (size_t i = 0; i < turns * places; i++) lit += wrote[i];
    while (side * side < places) side++;
    if (side * side != places) side = places; /* a turn that is no square is drawn as one row */
    size_t across = 16 < turns ? 16 : turns, down = (turns + across - 1) / across, high = places / side;
    FILE *o = fopen(out_path, "wb");
    if (!o) fprintf(stderr, "rings: cannot write %s\n", out_path), exit(1);
    fprintf(o, "P5\n%zu %zu\n255\n", across * side, down * high);
    for (size_t y = 0; y < down * high; y++)
        for (size_t x = 0; x < across * side; x++) {
            size_t t = y / high * across + x / side;
            fputc(t < turns && wrote[t * places + y % high * side + x % side] ? 255 : 0, o);
        }
    fclose(o);
    /* each turn she wrote against the nearest turn she heard, beside the world's last turns against the nearest other one */
    size_t whole = n / places * places, *hers = malloc(turns * sizeof *hers), *its = malloc(turns * sizeof *its), n_its = 0;
    for (size_t t = 0; t < turns; t++) hers[t] = nearest(wrote + t * places, seq, whole, places, NULL);
    for (size_t t = 0; t < turns && (t + 1) * places <= whole; t++, n_its++) {
        const size_t *turn = seq + whole - (t + 1) * places;
        its[t] = nearest(turn, seq, whole, places, turn);
    }
    qsort(hers, turns, sizeof *hers, by_size), qsort(its, n_its, sizeof *its, by_size);
    printf("rings wrote=%zu turns to %s lit_permille=%zu world_lit_permille=%zu\n", turns, out_path, lit * 1000 / (turns * places), lit_world * 1000 / n);
    printf("rings nearest heard: hers tenth=%zu middle=%zu ninetieth=%zu; the world's own tenth=%zu middle=%zu ninetieth=%zu\n", hers[turns / 10],
           hers[turns / 2], hers[turns * 9 / 10], n_its ? its[n_its / 10] : 0, n_its ? its[n_its / 2] : 0, n_its ? its[n_its * 9 / 10] : 0);
    free(wrote), free(hers), free(its);
done:
    rings_free(&r), simplex_free(&mouth), free(seq);
}

static void run_named(const char *path, size_t n, size_t asks, const char *out_path, const char *shown_path, size_t shown_n, size_t K, Card *card) {
    FILE *f = fopen(path, "rb");
    unsigned char *raw = malloc(n);
    if (!f || !raw || fread(raw, 1, n, f) != n) fprintf(stderr, "rings: cannot read %zu octets of %s\n", n, path), exit(1);
    fclose(f);
    Simplex mouth;
    Rings r;
    Holarchy h;
    holarchy_init(&h, 1), simplex_init(&mouth, NULL), rings_init(&r, K, &mouth, card);
    holarchy_know(&h, rings_knower(&r)), holarchy_know(&h, rings_gate(&r));
    h.lv[0].m.banded = K; /* her mouth draws a pixel's kinds a band at a time */
    for (size_t i = 0; i < n; i++) holarchy_hear(&h, raw[i]);
    kept(&r);
    size_t places = rings_places(&r), line = places + 3, lines = n / line, names[256], n_names = 0, side = 1;
    while (side * side < places) side++;
    for (size_t x = K; x < 256 && x < r.o_cap; x++)
        if (r.o_began[x]) names[n_names++] = x;
    printf("names heard=%zu figures=%zu names=%zu:", n, r.n_figure, n_names);
    for (size_t k = 0; k < n_names; k++) printf(" %c=%zu", (int)names[k], r.o_began[names[k]]);
    printf("\n");
    if (side * side != places || !n_names || !asks) goto done;
    size_t *wrote = malloc(places * sizeof *wrote), as_asked = 0, lit = 0, *apart_of = malloc(n_names * asks * sizeof *apart_of);
    unsigned char *drawn = calloc(n_names * asks, places);
    for (size_t k = 0; k < n_names; k++)
        for (size_t a = 0; a < asks; a++) { /* a line begun with the name: the turn she says, and the symbol she says after it */
            holarchy_reset(&h), holarchy_hear(&h, raw[line - 1]), holarchy_hear(&h, names[k]);
            for (size_t i = 0; i < places; i++) wrote[i] = holarchy_say(&h), lit += wrote[i] && wrote[i] < K;
            as_asked += holarchy_say(&h) == names[k];
            size_t best = places;
            for (size_t q = 0; q < lines; q++) {
                if (raw[q * line] != names[k]) continue;
                size_t d = 0;
                for (size_t i = 0; i < places && d < best; i++) d += wrote[i] != raw[q * line + 1 + i];
                if (d < best) best = d;
            }
            apart_of[k * asks + a] = best;
            for (size_t i = 0; i < places; i++) /* a kind's grey, its last the lightest; a symbol that is no kind a middle grey */
                drawn[(k * asks + a) * places + i] = (unsigned char)(wrote[i] < K ? wrote[i] * 255 / (K - 1) : 128);
        }
    FILE *o = fopen(out_path, "wb");
    if (!o) fprintf(stderr, "rings: cannot write %s\n", out_path), exit(1);
    fprintf(o, "P5\n%zu %zu\n255\n", asks * side, n_names * side);
    for (size_t y = 0; y < n_names * side; y++)
        for (size_t x = 0; x < asks * side; x++) fputc(drawn[(y / side * asks + x / side) * places + y % side * side + x % side], o);
    fclose(o);
    qsort(apart_of, n_names * asks, sizeof *apart_of, by_size);
    printf("names asked=%zu of each to %s named as asked=%zu/%zu lit_permille=%zu nearest heard of its name: tenth=%zu middle=%zu ninetieth=%zu\n", asks,
           out_path, as_asked, n_names * asks, lit * 1000 / (n_names * asks * places), apart_of[n_names * asks / 10], apart_of[n_names * asks / 2],
           apart_of[n_names * asks * 9 / 10]);
    free(wrote), free(apart_of), free(drawn);
    f = fopen(shown_path, "rb");
    unsigned char *shown = malloc(shown_n * line);
    if (!f || !shown || fread(shown, 1, shown_n * line, f) != shown_n * line) fprintf(stderr, "rings: cannot read %zu lines of %s\n", shown_n, shown_path), exit(1);
    fclose(f);
    size_t right = 0, a_name = 0;
    for (size_t q = 0; q < shown_n; q++) { /* a raster she never heard, with no name before it: the symbol she says after it */
        holarchy_reset(&h), holarchy_hear(&h, raw[line - 1]);
        for (size_t i = 0; i < places; i++) holarchy_hear(&h, shown[q * line + 1 + i]);
        size_t said = holarchy_say(&h);
        right += said == shown[q * line], a_name += said >= K;
    }
    printf("names shown=%zu right=%zu said a name=%zu\n", shown_n, right, a_name);
    free(shown);
done:
    holarchy_free(&h), rings_free(&r), simplex_free(&mouth), free(raw);
}

/* What a medium and the rings have counted, as one sum: every vertex's counts with what writing spent given back, every tube's
 * credits, and the rings' counts, figures and names. Counts only grow, so a question that leaves it alone taught nothing. */
static size_t learned(const Simplex *m, const Rings *r) {
    size_t all = m->n_spent >> 1, cp = r->places * r->nodes * BAND, cc = r->places * r->band_contexts * r->nodes * BAND;
    size_t fp = r->places * ring_held(r->ringed) * BAND, fc = r->places * ring_figure_contexts(r->ringed, r->band_contexts, r->n_ring + 1) * ring_held(r->ringed) * BAND;
    for (size_t v = 0; v < m->n_v; v++) all += field_of(&m->vx, v, V_N);
    for (size_t d = 0; d < m->tube_len; d++)
        for (size_t c = 0; c < m->tube[d].len; c++) all += m->tube[d].at[c].carried + m->tube[d].at[c].missed;
    for (size_t j = 0; j < m->n_lent_tubes; j++)
        for (size_t c = 0; c <= SPAN_PLACES; c++) all += m->lent_tubes[j][c].carried + m->lent_tubes[j][c].missed;
    for (size_t k = 0; k < m->n_stretch_tubes; k++) all += m->stretch_tubes[k].carried + m->stretch_tubes[k].missed;
    for (size_t i = 0; i < cp; i++) all += r->k_place[i];
    for (size_t i = 0; i < cc; i++) all += r->k_context[i];
    for (size_t i = 0; i < r->n_figure * fp; i++) all += r->kf_place[i];
    for (size_t i = 0; i < r->n_figure * fc; i++) all += r->kf_context[i];
    for (size_t c = 0; c < r->n_figure; c++) {
        all += r->figure[c].held + r->figure[c].then;
        for (size_t i = 0; i < r->figure[c].after.len; i++) all += r->figure[c].after.n[i];
        for (size_t i = 0; i < r->figure[c].before.len; i++) all += r->figure[c].before.n[i];
    }
    for (size_t x = 0; x < r->o_cap; x++) all += r->o_seen[x] + r->o_began[x];
    return all + r->n_figure + r->others + r->cut;
}

/* Read the same stream into a learner and the smaller projection
 * used for questions. Test both on all the withheld products. */
static void check_equations(Steps *s, Steps *view) {
    FILE *f = tmpfile();
    if (!f) refuse("a file for the equations");
    steps_io(&(Io){f,true},s);
    if (fflush(f) || fseek(f,0,SEEK_SET)) refuse("an incomplete equation walk");
    steps_io(&(Io){f,false},s);
    if (fgetc(f) != EOF || fseek(f,0,SEEK_SET)) refuse("a different equation walk");
    steps_io(&(Io){f,false},view);
    if (fgetc(f) != EOF || fclose(f)) refuse("a different equation walk");
    size_t rows = 0;
    for (size_t k = 0; k < s->n_tries; k++) {
        const Try *t = s->tries+k;
        for (size_t j = 0; j < t->n_rows; j++) {
            const Vector *v = t->row+j;
            if (!v->source || !v->n || !v->term || v->term[0].val != 1) refuse("an equation without its pivot");
            rows++;
        }
    }
    if (!rows) refuse("no fixed rows in the school");
}

/* One reduced equation requires a label absent as a whole. The first
 * turn is interior. A further occurrence of that symbol belongs to
 * the turned side. Every shorter combination precedes this answer,
 * already more than the square of the width of the hearing. */
static void check_turn(void) {
    enum { TURN = 3, HISTORY = 5, REVEAL, REST, KINDS };
    Steps s;
    steps_init(&s,KINDS);
    s.reading = true, s.heard = 256;
    s.n_kept = s.n_tries = 1;
    s.kept = nought(1,sizeof *s.kept), s.tries = nought(1,sizeof *s.tries);
    Try *t = s.tries;
    t->mark = KINDS, t->rest = REST, t->reveal = REVEAL, t->read = READ_TURNED+TURN;
    t->foretold = t->kept_at = 1;
    t->n_labels = HISTORY, t->label = nought(HISTORY,sizeof *t->label), t->label_n = nought(HISTORY,sizeof *t->label_n);
    for (size_t k = 0; k < HISTORY; k++) {
        t->label_n[k] = 4, t->label[k] = nought(4,sizeof *t->label[k]);
        for (size_t i = 0; i < 4; i++) t->label[k][i] = k;
    }
    span back = ((span)1 << RING_PLACES)-2;
    Term terms[] = {{steps_column(&s,0,STEP_BEFORE,HISTORY),1},
                    {steps_column(&s,0,LABEL_TURNED,TURN),back},
                    {steps_column(&s,0,LABEL_UNTURNED,4),back},
                    {steps_column(&s,1,LABEL_TURNED,2),back}};
    t->n_rows = 1, t->row = nought(1,sizeof *t->row);
    t->row->n = t->row->cap = sizeof terms/sizeof *terms;
    t->row->term = nought(t->row->n,sizeof *terms);
    memcpy(t->row->term,terms,sizeof terms);
    steps_follow(&s,HISTORY), steps_follow(&s,REVEAL);
    size_t want[] = {4,TURN,2,TURN,REST};
    for (size_t i = 0; i < sizeof want/sizeof *want; i++) {
        if (steps_said(&s) != want[i]) refuse("an interior turn beyond the old label limit");
        steps_follow(&s,want[i]);
    }
    steps_free(&s);
}

/* Every change advances two coordinates together. Both target
 * coordinates lie well inside their separate arcs, but their
 * difference cannot be made at any length. A coordinate-only search
 * would have to visit a central binomial coefficient of prefixes. */
static void check_coupled_columns(void) {
    enum { TURN = 2, HISTORY, REVEAL, REST, KINDS, WIDTH = 40 };
    Steps s;
    steps_init(&s,KINDS);
    s.reading = true, s.heard = 256, s.n_kept = s.n_tries = 1;
    s.kept = nought(1,sizeof *s.kept), s.tries = nought(1,sizeof *s.tries);
    Try *t = s.tries;
    t->mark = KINDS, t->rest = REST, t->reveal = REVEAL, t->read = READ_TURNED+TURN;
    t->foretold = t->kept_at = 1;
    t->n_labels = 2, t->label = nought(2,sizeof *t->label), t->label_n = nought(2,sizeof *t->label_n);
    t->n_rows = 2*WIDTH+1, t->row = nought(t->n_rows,sizeof *t->row);
    size_t x = steps_column(&s,WIDTH,LABEL_PLAIN,0), y = x+1;
    span modulus = ((span)1 << RING_PLACES)-1;
    for (size_t k = 0; k < 2; k++) {
        t->label_n[k] = WIDTH, t->label[k] = nought(WIDTH,sizeof *t->label[k]);
        for (size_t i = 0; i < WIDTH; i++) t->label[k][i] = k;
    }
    for (size_t j = 0; j < t->n_rows; j++) {
        Vector *v = t->row+j;
        v->n = v->cap = j%2 ? 1 : 3;
        v->term = nought(v->n,sizeof *v->term);
        v->term[0] = (Term){j ? steps_column(&s,(j-1)/2,LABEL_PLAIN,(j-1)%2) : steps_column(&s,0,STEP_BEFORE,HISTORY),1};
        if (v->n == 1) continue;
        v->term[1] = (Term){x,modulus-(j ? 1 : WIDTH/2)};
        v->term[2] = (Term){y,modulus-(j ? 1 : WIDTH/2+1)};
    }
    steps_follow(&s,HISTORY), steps_follow(&s,REVEAL);
    if (steps_said(&s) != NONE) refuse("a label outside the joint reach");
    steps_free(&s);
}

/* Give the same order lessons to the hold before the scale is
 * available. Leave a false equation across the gap between places.
 * It must neither buy a vote nor interfere with the later reading. */
static void check_late(const size_t *school, size_t first, size_t end) {
    enum { GAP = 12, KINDS = GAP+1 };
    Athena a = {0};
    holarchy_init(&a.h,2);
    Steps *s = &a.st;
    steps_init(s,KINDS), s->calibrated = true;
    Level *l = a.h.lv;
    l->n_units = l->unit_cap = KINDS;
    l->unit_node = nought(KINDS,sizeof *l->unit_node);
    for (size_t i = 0; i < KINDS; i++) {
        size_t at = runs_child(&l->runs,0,i,NONE);
        l->runs.node[at].n = i, l->unit_node[i] = at;
    }
    Hold *h = &a.h.hold;
    size_t bad[] = {8,2,11,1,7,4,8};
    for (size_t k = 0; k < 5; k++) hold_heed(h,bad[k]);
    hold_enter(h,1), hold_heed(h,bad[5]), hold_heed(h,bad[6]);
    for (size_t j = 0; j < 2; j++) for (size_t i = first; i < end; i++) hold_heed(h,school[i]);
    for (size_t i = 0; i < first; i++) steps_hear(s,school[i]);
    if (kept_of(s,11,READ_PRODUCT_BEFORE) != NONE) refuse("an order not yet read");
    a.bulk = s->heard;
    athena_weigh(&a);
    size_t k = kept_of(s,11,READ_PRODUCT_BEFORE);
    if (k == NONE) refuse("an older order lost to a later scale");
    size_t id = s->kept[k], checks = s->tries[id].foretold;
    size_t prompt[] = {4,11,2,7}, answer[] = {2};
    if (checks != 4 || s->tries[id].n_seen != 4 || s->heard != first || !asked(s,prompt,4,answer,1))
        refuse("a missing or repeated order");
    athena_weigh(&a);
    if (s->tries[id].foretold != checks || s->tries[id].n_seen != checks || s->heard != first)
        refuse("a second look counted twice");
    /* Foreign noise after a scale is kept cannot pollute its equations or
     * retire dependent orders. */
    for (size_t i = 0; i < first; i++) steps_hear(s,school[i]);
    size_t noise[] = {6,GAP,7,1,8};
    for (size_t i = 0; i < sizeof noise/sizeof *noise; i++) steps_hear(s,noise[i]);
    size_t scale = steps_scale(s,8);
    if (scale == NONE) refuse("a lost scale");
    Try *code = s->tries+scale;
    bool in_row = false;
    for (size_t i = 0; i < code->n_rows; i++)
        for (size_t j = 0; j < code->row[i].n; j++) in_row |= code->row[i].term[j].col % KINDS == GAP;
    if (in_row) refuse("foreign noise entered a kept scale");
    steps_ordered(s,8,(size_t[]){GAP,2,11,GAP,1,7,4},7);
    if (s->tries[id].dead || s->tries[id].n_seen != checks || !asked(s,prompt,4,answer,1))
        refuse("a foreign frame retired an order");
    steps_free(s), holarchy_free(&a.h);
}

/* Kept algebraic laws obey MDL conservation and domain closure:
 * 1) A kept READ_PRODUCT survives a burst of wrong lines past wrong*bound > foretold while MDL stays positive.
 * 2) Kept READ_PLACED and READ_WHOLE ignore foreign-alphabet stretches without polluting rows, labels, or wrongs,
 *    while still foretelling unseen-length sums and catching genuine in-domain contradictions. */
static void check_kept_law(const size_t *school, size_t first) {
    enum { FOREIGN = 10, KINDS = FOREIGN + 1 };
    Steps st;
    steps_init(&st, KINDS);
    for (size_t i = 0; i < first; i++) steps_hear(&st, school[i]);
    size_t pk = kept_of(&st, 9, READ_PRODUCT), sk = kept_of(&st, 6, READ_PLACED), wk = kept_of(&st, 6, READ_WHOLE);
    if (pk == NONE || sk == NONE || wk == NONE) refuse("kept arithmetic tries missing");
    Try *pt = &st.tries[st.kept[pk]], *stry = &st.tries[st.kept[sk]], *wtry = &st.tries[st.kept[wk]];
    size_t rows0 = stry->n_rows, labs0 = stry->n_labels, w0 = stry->wrong, f0 = stry->foretold;
    size_t wrows0 = wtry->n_rows, wwrong0 = wtry->wrong;
    /* Feed 20 unique wrong product lines (20 * 12 = 240 > 155 foretold, yet still net-positive MDL). */
    for (size_t k = 0; k < 20; k++) {
        size_t buf[16], n = six(7 + k, buf);
        buf[n++] = 9, n += six(8 + k, buf + n), buf[n++] = 7, n += six((7 + k) * (8 + k) + 1, buf + n), buf[n++] = 8;
        for (size_t i = 0; i < n; i++) steps_hear(&st, buf[i]);
    }
    if (pt->dead || pt->wrong != 20) refuse("kept product killed before MDL");
    size_t prompt[16], answer[8], pn = six(17, prompt), an = six(17 * 23, answer);
    prompt[pn++] = 9, pn += six(23, prompt + pn), prompt[pn++] = 7;
    if (!asked(&st, prompt, pn, answer, an)) refuse("kept product lost after wrong burst");
    /* Feed foreign-alphabet stretches: neither READ_PLACED nor READ_WHOLE may absorb or charge them. */
    for (size_t k = 0; k < 20; k++) {
        size_t buf[16], n = 0;
        buf[n++] = FOREIGN, n += six(k, buf + n), buf[n++] = 6, buf[n++] = FOREIGN, buf[n++] = 7, n += six(k + 1, buf + n), buf[n++] = 8;
        for (size_t i = 0; i < n; i++) steps_hear(&st, buf[i]);
    }
    if (stry->n_rows != rows0 || stry->n_labels != labs0 || stry->wrong != w0) refuse("foreign noise touched kept placed");
    if (wtry->n_rows != wrows0 || wtry->wrong != wwrong0) refuse("foreign noise touched kept whole");
    /* Unseen 3-digit true sum increments foretold without adding rows; genuine wrong sum charges wrong. */
    size_t good[16], gn = six(40, good);
    good[gn++] = 6, gn += six(5, good + gn), good[gn++] = 7, gn += six(45, good + gn), good[gn++] = 8;
    for (size_t i = 0; i < gn; i++) steps_hear(&st, good[i]);
    if (stry->n_rows != rows0 || stry->foretold != f0 + 1 || stry->wrong != w0) refuse("kept placed missed unseen true sum");
    size_t bad[16], bn = six(40, bad);
    bad[bn++] = 6, bn += six(4, bad + bn), bad[bn++] = 7, bn += six(45, bad + bn), bad[bn++] = 8;
    for (size_t i = 0; i < bn; i++) steps_hear(&st, bad[i]);
    if (stry->n_rows != rows0 || stry->wrong != w0 + 1) refuse("kept placed missed genuine wrong sum");
    steps_free(&st);
}

/* The growing alphabet can cross a layout boundary inside a moment.
 * Compare against scalar hearing, including the intermediate readings
 * and every final equation, with one place still receiving new kinds. */
static void check_steps_moment(void) {
    size_t count, *source = schooled_both(16,&count);
    Steps a, b;
    steps_init(&a,1), steps_init(&b,1);
    a.grows = b.grows = true;
    b.crew = crew_open(2);
    size_t place[] = {0,1,4,7,10,15,16}, n = sizeof place / sizeof *place, sym[7];
    for (size_t t = 0; t < count; t++) {
        for (size_t j = 0; j < n; j++) {
            sym[j] = source[(t+3*j)%count];
            if (j == 3) sym[j] = t < count/2 ? 10 : 11+(t-count/2)/4;
            steps_enter(&a,place[j]), steps_hear(&a,sym[j]);
        }
        steps_moment(&b,n,place,sym);
        if (a.here != b.here || a.heard != b.heard || a.kinds != b.kinds ||
            a.n_kept != b.n_kept || a.n_dead != b.n_dead || a.n_tries != b.n_tries ||
            a.n_pair != b.n_pair || a.ends != b.ends) refuse("a batch changed a step");
        for (size_t j = 0; j < n; j++)
            if (steps_said_at(&a,place[j]) != steps_said_at(&b,place[j])) refuse("a batch changed a forecast");
    }
    if (!b.n_kept) refuse("no batch readings");
    if (b.kinds <= 256 || memcmp(a.count,b.count,b.kinds*sizeof *a.count))
        refuse("a growing step was not exercised");
    for (size_t k = 0; k < a.n_tries; k++) {
        Try *x = a.tries+k, *y = b.tries+k;
        if (x->dead != y->dead || x->kept_at != y->kept_at || x->foretold != y->foretold ||
            x->n_rows != y->n_rows || x->n_labels != y->n_labels) refuse("a batch changed a reading");
        if (x->dead) continue;
        for (size_t j = 0; j < x->n_rows; j++) {
            Vector u = x->row[j], v = y->row[j];
            if (u.n != v.n || (u.n && memcmp(u.term,v.term,u.n*sizeof *u.term))) refuse("a batch changed an equation");
        }
    }
    crew_loose(b.crew), crew_close(b.crew), b.crew = NULL;
    /* A reused place may be many thousands of observations from
     * its old neighbour. Its first boundary cannot finish the old
     * stretch or charge a label error to a retained equation. */
    size_t heard = b.heard, kept = b.n_kept, labels = b.n_tries;
    steps_separate(&b);
    if (b.heard != heard || b.n_kept != kept || b.n_tries != labels) refuse("a cut lost earlier readings");
    for (size_t p = 0; p < b.n_place; p++) {
        Course *c = &b.place[p];
        if (c->n_line || c->n_clean || c->proposed) refuse("a joined history");
        for (size_t k = 0; k < c->n_since; k++)
            if (c->since[k].open) refuse("a stretch across a gap");
    }
    steps_enter(&b,0), steps_hear(&b,8);
    if (b.place[0].n_seg != NONE) refuse("a gap made an equation");
    steps_hear(&b,6), steps_hear(&b,8);
    if (b.place[0].n_seg != 1 || b.place[0].seg[0] != 6) refuse("a gap swallowed the next observation");
    steps_free(&a), steps_free(&b), free(source);
}

int main(int argc, char **argv) {
    Card *card = NULL; /* card=here: the processor standing in for the card; card: the card */
    if (argc > 1 && !strcmp(argv[argc - 1], "card=here")) card = card_here(), argc--;
    else if (argc > 1 && !strcmp(argv[argc - 1], "card")) {
        const char *why = "";
        if (!(card = card_open(&why))) fprintf(stderr, "rings: no card: %s\n", why), exit(1);
        argc--;
    }
    if (argc >= 8 && !strcmp(argv[3], "named")) { /* `kinds=K` after the rest: the rings' kinds, two unless given */
        size_t K = argc >= 9 && !strncmp(argv[8], "kinds=", 6) ? strtoull(argv[8] + 6, NULL, 10) : 1 + 1;
        run_named(argv[1], strtoull(argv[2], NULL, 10), strtoull(argv[4], NULL, 10), argv[5], argv[6], strtoull(argv[7], NULL, 10), K, card);
        card_close(card);
        return 0;
    }
    if (argc >= 3) {
        run_file(argv[1], strtoull(argv[2], NULL, 10), argc >= 5 ? strtoull(argv[3], NULL, 10) : 0, argc >= 5 ? argv[4] : NULL, card);
        card_close(card);
        return 0;
    }
    check_turn(), check_coupled_columns(), check_steps_moment();
    size_t n, *seq = world(&n);
    Simplex mouth;
    Rings r;
    simplex_init(&mouth, NULL), rings_init(&r, 2, &mouth, card);
    for (size_t i = 0; i < n; i++) rings_hear(&r, seq[i]);
    kept(&r);
    size_t places = rings_places(&r), wrote[8][SIDE * SIDE * SIDE];
    printf("rings wrote=");
    for (size_t t = 0; t < 8; t++) {
        rings_write(&r, wrote[t]);
        printf("%s", t ? " " : "");
        for (size_t row = 0; row < places / SIDE; row++) {
            size_t v = 0;
            for (size_t c = 0; c < SIDE; c++) v |= wrote[t][row * SIDE + c] << (SIDE - 1 - c);
            printf("%02zx", v);
        }
    }
    printf("\nrings nearest=");
    for (size_t t = 0; t < 8; t++) printf("%s%zu", t ? "," : "", nearest(wrote[t], seq, n, places, NULL));
    printf("\n");
    rings_free(&r), simplex_free(&mouth);
    /* Sight in her one wave: the same squares heard by the medium's letters alone, by the rings alone, and by the letters with
     * the rings a knower of them, their saying a share beside the contexts; what each spends on a pixel of the second half; and
     * squares she says from the bottom's wave with the rings beside it. */
    size_t half = n / 2, spent[2] = {0, 0}, was[3] = {0, 0, 0};
    Holarchy sees;
    for (size_t knows = 0; knows < 2; knows++) {
        holarchy_init(&sees, 1), simplex_init(&mouth, NULL), rings_init(&r, 2, &mouth, card);
        if (knows) holarchy_know(&sees, rings_knower(&r));
        size_t spends = 0;
        for (size_t i = 0; i < n; i++) {
            holarchy_hear(&sees, seq[i]);
            size_t flow = sees.lv[0].m.heard_flow;
            if (i >= half) spends += flow ? hold_lg((size_t)1 << (SPAN_PLACES >> 1)) - hold_lg(flow) : (size_t)((SPAN_PLACES >> 1) + 1) << HOLD_FRACTION;
        }
        spent[knows] = (spends * 1000 / (n - half)) >> HOLD_FRACTION;
        if (!knows) holarchy_free(&sees), rings_free(&r), simplex_free(&mouth);
    }
    Simplex lone;
    Rings alone;
    simplex_init(&lone, NULL), rings_init(&alone, 2, &lone, card);
    for (size_t i = 0; i < n; i++) {
        if (i == half) was[0] = alone.code, was[1] = alone.ground_code, was[2] = alone.scored;
        rings_hear(&alone, seq[i]);
    }
    printf("sight heard=%zu second half millibits a pixel: letters=%zu rings=%zu ground=%zu letters with the rings=%zu tube=", n, spent[0],
           ((alone.code - was[0]) * 1000 / (alone.scored - was[2])) >> HOLD_FRACTION,
           ((alone.ground_code - was[1]) * 1000 / (alone.scored - was[2])) >> HOLD_FRACTION, spent[1]);
    for (size_t c = 0, any = 0; c <= SPAN_PLACES && sees.lv[0].m.n_lent_tubes >= SIMPLEX_TOLD - 1; c++) {
        const Tube *tb = &sees.lv[0].m.lent_tubes[SIMPLEX_TOLD - 1 - 1][c];
        if (tb->carried + tb->missed) printf("%s%zu:%zu-%zu", any++ ? "," : "", c, tb->carried >> 16, tb->missed >> 16);
    }
    rings_free(&alone), simplex_free(&lone);
    holarchy_reset(&sees); /* eight squares on end, as the rings alone wrote theirs */
    places = rings_places(&r);
    for (size_t t = 0; t < 8; t++)
        for (size_t i = 0; i < places; i++) wrote[t][i] = holarchy_say(&sees);
    printf("\nsight said=");
    for (size_t t = 0; t < 8; t++) {
        printf("%s", t ? " " : "");
        for (size_t row = 0; row < places / SIDE; row++) {
            size_t v = 0;
            for (size_t c = 0; c < SIDE; c++) v |= wrote[t][row * SIDE + c] << (SIDE - 1 - c);
            printf("%02zx", v);
        }
    }
    printf("\nsight nearest=");
    for (size_t t = 0; t < 8; t++) printf("%s%zu", t ? "," : "", nearest(wrote[t], seq, n, places, NULL));
    printf("\n");
    holarchy_free(&sees), rings_free(&r), simplex_free(&mouth), free(seq);
    /* Text and sight as one stream: the squares each a line with its figure's name before it and after. Asked for a figure by
     * its name she says a square and then names what she said; shown a square she never heard she names it. */
    size_t line = SIDE * SIDE + 3, heard_n = SQUARES * line;
    seq = named(SQUARES + 16, &n);
    holarchy_init(&sees, 1), simplex_init(&mouth, NULL), rings_init(&r, 2, &mouth, card);
    holarchy_know(&sees, rings_knower(&r)), holarchy_know(&sees, rings_gate(&r));
    for (size_t i = 0; i < heard_n; i++) holarchy_hear(&sees, seq[i]);
    printf("names heard=%zu figures=%zu began=", heard_n, r.n_figure);
    for (size_t x = 0, any = 0; x < r.o_cap; x++)
        if (r.o_began[x]) printf("%s%zu:%zu", any++ ? "," : "", x, r.o_began[x]);
    printf(" followed=");
    for (size_t c = 0; c < r.n_figure; c++) {
        const Named *a = &r.figure[c].after;
        printf("%s", c ? "," : "");
        for (size_t x = 0, any = 0; x < 6; x++) /* by symbol: the names are below six */
            for (size_t i = 0; i < a->len; i++)
                if (a->sym[i] == x) printf("%s%zu:%zu", any++ ? "/" : "", x, a->n[i]);
    }
    places = rings_places(&r);
    size_t after[6], apart_from[6];
    /* The same learned counts go through the panel's surface changes.
     * Subsequent names and actual drawings must still match the reference. */
    Card *other = card_here();
    rings_surface(&r,other);
    rings_surface(&r,other);
    rings_surface(&r,NULL);
    rings_surface(&r,card);
    card_close(other);
    for (size_t t = 0; t < 6; t++) { /* a line begun with a name: the square she says, and the symbol she says after it */
        size_t name = 2 + t % 3;
        holarchy_reset(&sees), holarchy_hear(&sees, 5), holarchy_hear(&sees, name);
        for (size_t i = 0; i < places; i++) wrote[t][i] = holarchy_say(&sees);
        after[t] = holarchy_say(&sees), apart_from[t] = places;
        for (size_t q = 0; q < SQUARES; q++) {
            if (seq[q * line] != name) continue;
            size_t d = 0;
            for (size_t i = 0; i < places; i++) d += wrote[t][i] != seq[q * line + 1 + i];
            if (d < apart_from[t]) apart_from[t] = d;
        }
    }
    printf("\nnames asked=");
    for (size_t t = 0; t < 6; t++) {
        printf("%s%zu:", t ? " " : "", 2 + t % 3);
        for (size_t row = 0; row < places / SIDE; row++) {
            size_t v = 0;
            for (size_t c = 0; c < SIDE; c++) v += wrote[t][row * SIDE + c] << (SIDE - 1 - c);
            printf("%02zx", v);
        }
        printf(":%zu", after[t]);
    }
    printf("\nnames asked nearest of its name=");
    for (size_t t = 0; t < 6; t++) printf("%s%zu", t ? "," : "", apart_from[t]);
    size_t named_right = 0, counted = learned(&sees.lv[0].m, &r);
    holarchy_ask(&sees, true);
    for (size_t q = SQUARES; q < SQUARES + 16; q++) { /* the same squares asked, as a question that does not teach: heeded */
        holarchy_reset(&sees), holarchy_hear(&sees, 5);
        for (size_t i = 0; i < SIDE * SIDE; i++) holarchy_hear(&sees, seq[q * line + 1 + i]);
        named_right += holarchy_say(&sees) == seq[q * line];
    }
    holarchy_ask(&sees, false);
    printf("\nnames asked shown right=%zu/%zu named=%zu nothing learned=%s", named_right, (size_t)16, sees.asked_names,
           learned(&sees.lv[0].m, &r) == counted ? "True" : "False");
    named_right = 0;
    for (size_t q = SQUARES; q < SQUARES + 16; q++) { /* a square she never heard, with no name before it: the symbol she says after */
        holarchy_reset(&sees), holarchy_hear(&sees, 5);
        for (size_t i = 0; i < SIDE * SIDE; i++) holarchy_hear(&sees, seq[q * line + 1 + i]);
        named_right += holarchy_say(&sees) == seq[q * line];
    }
    printf("\nnames shown right=%zu/%zu\n", named_right, (size_t)16);
    holarchy_free(&sees), rings_free(&r), simplex_free(&mouth);
    { /* The same squares in sixteen greys: each grey said a band at a time, the coarse band first, its cells two counts at a node. */
        size_t gn, *greys = grey_named(SQUARES + 16, &gn), gline = SIDE * SIDE + 3, right = 0;
        Simplex gm;
        Rings gr;
        Holarchy gh;
        holarchy_init(&gh, 1), simplex_init(&gm, NULL), rings_init(&gr, 16, &gm, card);
        holarchy_know(&gh, rings_knower(&gr)), holarchy_know(&gh, rings_gate(&gr));
        for (size_t i = 0; i < SQUARES * gline; i++) holarchy_hear(&gh, greys[i]);
        for (size_t q = SQUARES; q < SQUARES + 16; q++) {
            holarchy_reset(&gh), holarchy_hear(&gh, 19);
            for (size_t i = 0; i < SIDE * SIDE; i++) holarchy_hear(&gh, greys[q * gline + 1 + i]);
            right += holarchy_say(&gh) == greys[q * gline];
        }
        printf("grey kinds=16 bands=%zu rings=", gr.bands);
        for (size_t i = 0; i < gr.n_ring; i++) printf("%s%zu", i ? "," : "", gr.ring[i].period);
        printf(" figures=%zu names shown right=%zu/16 the ground's counts=%zu a figure's=%zu (one cell of sixteen kinds: %zu)\n", gr.n_figure, right,
               gr.places * gr.nodes * BAND + gr.places * gr.band_contexts * gr.nodes * BAND,
               gr.places * ring_held(gr.ringed) * BAND + gr.places * ring_figure_contexts(gr.ringed, gr.band_contexts, gr.n_ring + 1) * ring_held(gr.ringed) * BAND,
               gr.places * gr.kinds + gr.places * gr.contexts * gr.kinds);
        holarchy_free(&gh), rings_free(&gr), simplex_free(&gm), free(greys);
    }
    /* Heard with nothing told or said of it (`unsaid`), as beside the card where a world is heard as many places at once: whole
     * turns wait and are scored a batch at once against the figures as they stood, beside the rings that score each turn alone. */
    Simplex mouths[2];
    Rings two[2];
    for (size_t k = 0; k < 2; k++) {
        simplex_init(&mouths[k], NULL), rings_init(&two[k], 2, &mouths[k], card);
        Knower heard = rings_knower(&two[k]);
        two[k].unsaid = k == 1;
        for (size_t i = 0; i < heard_n; i++) heard.hear(heard.self, seq[i]);
        rings_settle(&two[k]);
    }
    printf("names unsaid figures=%zu followed=", two[1].n_figure);
    for (size_t c = 0; c < two[1].n_figure; c++) {
        const Named *a = &two[1].figure[c].after;
        printf("%s", c ? "," : "");
        for (size_t x = 0, any = 0; x < 6; x++)
            for (size_t i = 0; i < a->len; i++)
                if (a->sym[i] == x) printf("%s%zu:%zu", any++ ? "/" : "", x, a->n[i]);
    }
    printf(" the same=%s\n", learned_alike(&two[0], &two[1]) ? "True" : "False");
    for (size_t k = 0; k < 2; k++) rings_free(&two[k]), simplex_free(&mouths[k]);
    /* The door's order. The same squares and names, with a knower of what is open given before the rings: the counters, who keep
     * a pair from a nested text heard first (its symbols moved up to 6 and past) and from then on tell at every moment, the
     * squares' too, where they know nothing. A share is lent before any tilt is told, so their telling holds a flow with the
     * rings in it, and asked for a figure she draws it as she does without them. */
    Counters opens;
    size_t *text = nested(8000);
    holarchy_init(&sees, 1), simplex_init(&mouth, NULL), rings_init(&r, 2, &mouth, card), counters_init(&opens, 14);
    holarchy_know(&sees, counters_knower(&opens)), holarchy_know(&sees, rings_knower(&r)), holarchy_know(&sees, rings_gate(&r));
    for (size_t i = 0; i < 8000; i++) holarchy_hear(&sees, 6 + text[i]);
    for (size_t i = 0; i < heard_n; i++) holarchy_hear(&sees, seq[i]);
    printf("door heard=%zu kept=", 8000 + heard_n);
    for (size_t a = 0, any = 0; a < opens.kinds; a++)
        for (size_t b = a + 1; b < opens.kinds; b++)
            if (opens.pair[a * opens.kinds + b].kept_at) printf("%s%zu-%zu@%zu", any++ ? "," : "", a, b, opens.pair[a * opens.kinds + b].kept_at);
    printf(" figures=%zu asked=", r.n_figure);
    places = rings_places(&r);
    for (size_t t = 0; t < 6; t++) {
        size_t name = 2 + t % 3;
        holarchy_reset(&sees), holarchy_hear(&sees, 5), holarchy_hear(&sees, name);
        for (size_t i = 0; i < places; i++) wrote[t][i] = holarchy_say(&sees);
        after[t] = holarchy_say(&sees), apart_from[t] = places;
        for (size_t q = 0; q < SQUARES; q++) {
            if (seq[q * line] != name) continue;
            size_t d = 0;
            for (size_t i = 0; i < places; i++) d += wrote[t][i] != seq[q * line + 1 + i];
            if (d < apart_from[t]) apart_from[t] = d;
        }
        printf("%s%zu:", t ? " " : "", name);
        for (size_t row = 0; row < places / SIDE; row++) {
            size_t v = 0;
            for (size_t c = 0; c < SIDE; c++) v += (size_t)(wrote[t][row * SIDE + c] == 1) << (SIDE - 1 - c);
            printf("%02zx", v);
        }
        printf(":%zu", after[t]);
    }
    printf("\ndoor asked nearest of its name=");
    for (size_t t = 0; t < 6; t++) printf("%s%zu", t ? "," : "", apart_from[t]);
    printf("\n");
    holarchy_free(&sees), rings_free(&r), simplex_free(&mouth), counters_free(&opens), free(text), free(seq);
    Counters c;
    size_t *code = nested(8000), tilt[8]; /* short of a doubling, so the tables hold what was counted since the last */
    counters_init(&c, 8);
    for (size_t i = 0; i < 8000; i++) counters_hear(&c, code[i]);
    counters_kept(&c, false);
    const size_t opened[6] = {0, 2, 0, 1, 3, 1}; /* with nothing open, then as she opens three brackets and closes them */
    counters_rest(&c);
    printf("counters tilts=");
    for (size_t step = 0; step <= 6; step++) {
        if (step) counters_follow(&c, opened[step - 1]);
        counters_tilts(&c, tilt);
        for (size_t x = 0; x < 8; x++) printf("%s%zu", x ? " " : step ? " | " : "", tilt[x]);
    }
    printf("\n");
    counters_free(&c), free(code);
    bool *bare;
    size_t len, agree = 0, both = 0;
    code = strayed(16000, &bare, &len);
    counters_init(&c, 8);
    for (size_t i = 0; i < len; i++) { /* how often the word is empty when the stream's own brackets are all closed, and only then */
        counters_hear(&c, code[i]);
        if (c.n_letters) both++, agree += bare[i] == !c.place[c.here].n_word;
    }
    counters_word(&c, false), printf(" agree=%zu/%zu\n", agree, both);
    counters_free(&c), free(code), free(bare);
    Steps st;
    steps_init(&st, 9);
    code = schooled(40, &len);
    for (size_t i = 0; i < len; i++) steps_hear(&st, code[i]);
    printf("steps heard=%zu tried=%zu dead=%zu kept=", st.heard, st.n_tries, st.n_dead);
    steps_kept(&st), printf("\n");
    if (kept_of(&st, 9, READ_WHOLE) != NONE) printf("steps worth="), worths(&st, kept_of(&st, 9, READ_WHOLE), STEP_BEFORE, false), printf("\n");
    size_t right[4] = {0, 0, 0, 0}, pairs[2] = {0, 0};
    for (size_t a = 0; a < 6; a++)
        for (size_t b = 0; b < 6; b++) pairs[kept_back(a, b)]++, right[kept_back(a, b)] += asked_one(&st, a, 6, b);
    printf("steps wrote said=%zu/%zu unsaid=%zu/%zu\n", right[0], pairs[0], right[1], pairs[1]);
    steps_free(&st), free(code);
    steps_init(&st, 10);
    code = schooled_both(40, &len);
    for (size_t i = 0; i < len; i++) steps_hear(&st, code[i]);
    printf("steps both heard=%zu tried=%zu dead=%zu kept=", st.heard, st.n_tries, st.n_dead);
    steps_kept(&st), printf("\n");
    for (size_t mark = 6; mark <= 9; mark += 3) { /* what a digit after the mark is worth, forth and back */
        if (kept_of(&st, mark, READ_WHOLE) == NONE) continue;
        printf("steps both mark=%zu forth=", mark), worths(&st, kept_of(&st, mark, READ_WHOLE), STEP_AFTER, false);
        printf(" back="), worths(&st, kept_of(&st, mark, READ_WHOLE), STEP_AFTER, true), printf("\n");
    }
    right[0] = right[1] = 0;
    for (size_t a = 0; a < 6; a++)
        for (size_t b = 0; b < 6; b++) {
            right[kept_back(a, b)] += asked_one(&st, a, 6, b);
            right[2 + kept_back(a, b)] += asked_one(&st, a, 9, b);
        }
    printf("steps both wrote plus said=%zu/%zu unsaid=%zu/%zu minus said=%zu/%zu unsaid=%zu/%zu\n", right[0], pairs[0], right[1], pairs[1], right[2],
           pairs[0], right[3], pairs[1]);
    steps_free(&st);
    /* The same school heard by two levels of the medium with the counters and the steps as knowers of the bottom: their sayings
     * are told to her wave as she hears and as she writes, and she writes from the bottom's wave. */
    Holarchy h;
    Counters known;
    holarchy_init(&h, 2), counters_init(&known, 10), steps_init(&st, 10);
    holarchy_know(&h, counters_knower(&known)), holarchy_know(&h, steps_knower(&st));
    for (size_t i = 0; i < len; i++) holarchy_hear(&h, code[i]);
    printf("known levels=2 kept="), steps_kept(&st), printf(" tubes=");
    for (size_t j = SIMPLEX_TOLD, any = 0; j < h.lv[0].m.n_lent_tubes; j++)
        for (size_t c = 0; c <= SPAN_PLACES; c++) {
            const Tube *tb = &h.lv[0].m.lent_tubes[j][c];
            if (tb->carried + tb->missed) printf("%s%zu:%zu:%zu-%zu", any++ ? "," : "", j - SIMPLEX_TOLD, c, tb->carried >> 16, tb->missed >> 16);
        }
    printf("\n");
    right[0] = right[1] = right[2] = right[3] = 0;
    for (size_t op = 6; op <= 9; op += 3)
        for (size_t held = 0; held < 2; held++)
            for (size_t a = 0; a < 6; a++)
                for (size_t b = 0; b < 6; b++)
                    if (kept_back(a, b) == held) right[(op == 9) * 2 + held] += spoken_one(&h, a, op, b);
    printf("known levels=2 wrote plus said=%zu/%zu unsaid=%zu/%zu minus said=%zu/%zu unsaid=%zu/%zu\n", right[0], pairs[0], right[1], pairs[1], right[2],
           pairs[0], right[3], pairs[1]);
    holarchy_free(&h), counters_free(&known), steps_free(&st);
    /* The same school heard as four places of one world at once, a quarter each: the knowers have a place each, each place's tell
     * its wave and hear its symbol, the places in order, and what they learn is one. She writes from the first place. */
    holarchy_init(&h, 2), counters_init(&known, 10), steps_init(&st, 10);
    holarchy_know(&h, counters_knower(&known)), holarchy_know(&h, steps_knower(&st));
    if (card) holarchy_lay(&h, card); /* with a card, the medium hears the four places there and the knowers' tilts are told there */
    for (size_t t = 0, most = len - 3 * len / 4; t < most; t++) {
        size_t place[4], sym[4], m = 0;
        for (size_t q = 0; q < 4; q++)
            if (q * len / 4 + t < (q + 1) * len / 4) place[m] = q, sym[m++] = code[q * len / 4 + t];
        holarchy_moment(&h, m, place, sym);
    }
    if (card) holarchy_lay(&h, NULL);
    printf("known places=4 kept="), steps_kept(&st), printf(" tubes=");
    for (size_t j = SIMPLEX_TOLD, any = 0; j < h.lv[0].m.n_lent_tubes; j++)
        for (size_t c = 0; c <= SPAN_PLACES; c++) {
            const Tube *tb = &h.lv[0].m.lent_tubes[j][c];
            if (tb->carried + tb->missed) printf("%s%zu:%zu:%zu-%zu", any++ ? "," : "", j - SIMPLEX_TOLD, c, tb->carried >> 16, tb->missed >> 16);
        }
    printf("\n");
    right[0] = right[1] = right[2] = right[3] = 0;
    for (size_t op = 6; op <= 9; op += 3)
        for (size_t held = 0; held < 2; held++)
            for (size_t a = 0; a < 6; a++)
                for (size_t b = 0; b < 6; b++)
                    if (kept_back(a, b) == held) right[(op == 9) * 2 + held] += spoken_one(&h, a, op, b);
    printf("known places=4 wrote plus said=%zu/%zu unsaid=%zu/%zu minus said=%zu/%zu unsaid=%zu/%zu\n", right[0], pairs[0], right[1], pairs[1], right[2],
           pairs[0], right[3], pairs[1]);
    holarchy_free(&h), counters_free(&known), steps_free(&st), free(code);
    size_t n_said, n_unsaid = 36 * 36, picked = 0, new_answers = 0, got = 0;
    steps_init(&st, 9);
    code = schooled_places(36, 7, NULL, 0, &len, &n_said);
    for (size_t i = 0; i < len; i++) steps_hear(&st, code[i]);
    printf("steps places heard=%zu said=%zu tried=%zu dead=%zu kept=", st.heard, n_said, st.n_tries, st.n_dead);
    steps_kept(&st), printf("\n");
    n_unsaid -= n_said;
    for (size_t a = 0, at = 0; a < 36; a++) /* of the pairs never said, one in so many that some 120 are asked */
        for (size_t b = 0; b < 36; b++) {
            if (said_place(a, b, 7)) continue;
            if (at++ % (n_unsaid / 120 ? n_unsaid / 120 : 1) || picked == 120) continue;
            size_t prompt[8], answer[4], n = six(a, prompt), n_answer = six(a + b, answer);
            prompt[n++] = 6, n += six(b, prompt + n), prompt[n++] = 7;
            bool heard_it = false; /* whether a pair said has this answer */
            for (size_t c = 0; c < 36 && !heard_it; c++)
                for (size_t d = 0; d < 36 && !heard_it; d++) heard_it = said_place(c, d, 7) && c + d == a + b;
            picked++, new_answers += !heard_it, got += asked(&st, prompt, n, answer, n_answer);
        }
    printf("steps places wrote unsaid=%zu/%zu (answers never heard: %zu)\n", got, picked, new_answers);
    got = 0; /* sums of twelve places never told: past the third place each worth is the first's moved left by the base */
    for (size_t i = 0; i < 16; i++) {
        size_t a = 1, b = 1, top = 1, prompt[32], answer[16];
        for (size_t q = 0; q < 12; q++) top *= 6;
        for (size_t q = 0; q < 12 + i; q++) a = a * 7 % top, b = b * 11 % top;
        size_t n = six(a, prompt), n_answer = six(a + b, answer);
        prompt[n++] = 6, n += six(b, prompt + n), prompt[n++] = 7;
        got += asked(&st, prompt, n, answer, n_answer);
    }
    printf("steps places wrote twelve places=%zu/16\n", got);
    steps_free(&st), free(code);
    /* Products of two places by two never told: the mark 9 read as a product of the worths the kept sum gives, on the ring. */
    steps_init(&st, 10);
    code = schooled_times(36, 7, &len, &n_said);
    for (size_t i = 0; i < len; i++) steps_hear(&st, code[i]);
    Steps projection = {.reading=true};
    check_equations(&st,&projection);
    printf("steps times heard=%zu said=%zu tried=%zu dead=%zu kept=", st.heard, n_said, st.n_tries, st.n_dead);
    steps_kept(&st), printf("\n");
    got = picked = 0;
    for (size_t a = 6, at = 0; a < 36; a++)
        for (size_t b = 6; b < 36; b++) {
            if (said_place(a, b, 7) || at++ % 7 || picked == 40) continue;
            size_t prompt[8], answer[8], n = six(a, prompt), n_answer = six(a * b, answer);
            prompt[n++] = 9, n += six(b, prompt + n), prompt[n++] = 7;
            bool hit = asked(&st, prompt, n, answer, n_answer);
            if (asked(&projection,prompt,n,answer,n_answer)!=hit) refuse("a different product in the reading");
            picked++, got += hit;
        }
    printf("steps times wrote unsaid=%zu/%zu\n", got, picked);
    steps_free(&projection);
    steps_free(&st), free(code);
    /* Differences and quotients never taught: after the school of sums and products, four lines under each of two marks she has
     * never heard. A difference is the sum she holds read with its label at the first place, a quotient the product so. */
    steps_init(&st, 12);
    {
        size_t top = 36, n_d = 0, n_q = 0, *d = malloc(top * top * 2 * sizeof *d), *qu = malloc(top * top * 2 * sizeof *qu);
        code = schooled_times(top, 7, &len, &n_said);
        for (size_t a = 0; a < top; a++) /* differences a - b, and exact quotients a b / b */
            for (size_t b = 0; b <= a; b++) d[n_d << 1] = a, d[(n_d << 1) + 1] = b, n_d++;
        for (size_t a = 1; a < top; a++)
            for (size_t b = 1; b < top; b++) qu[n_q << 1] = a * b, qu[(n_q << 1) + 1] = b, n_q++;
        code = realloc(code, (len + 4 * 40) * sizeof *code);
        size_t before_orders = len;
        size_t said_d[4], said_q[4];
        for (size_t j = 0; j < 4; j++) said_d[j] = (7 + 37 * j) % n_d, said_q[j] = (7 + 37 * j) % n_q;
        for (size_t j = 0; j < 4; j++) {
            size_t a = d[said_d[j] << 1], b = d[(said_d[j] << 1) + 1], c = qu[said_q[j] << 1], e = qu[(said_q[j] << 1) + 1];
            len += six(a, code + len), code[len++] = 10, len += six(b, code + len), code[len++] = 7, len += six(a - b, code + len), code[len++] = 8;
            len += six(c, code + len), code[len++] = 11, len += six(e, code + len), code[len++] = 7, len += six(c / e, code + len), code[len++] = 8;
        }
        for (size_t i = 0; i < len; i++) steps_hear(&st, code[i]);
        check_late(code,before_orders,len);
        check_kept_law(code,before_orders);
        printf("steps orders lines=4 heard=%zu tried=%zu dead=%zu kept=", st.heard, st.n_tries, st.n_dead);
        steps_kept(&st), printf("\n");
        size_t right[2] = {0, 0};
        for (size_t way = 0; way < 2; way++) { /* of the pairs never said under each mark, 40 spread over them */
            size_t *rows = way ? qu : d, n_rows = way ? n_q : n_d, *said = way ? said_q : said_d, left = 0, *ask = malloc(n_rows * sizeof *ask);
            for (size_t k = 0; k < n_rows; k++) {
                bool was = false;
                for (size_t j = 0; j < 4 && !was; j++) was = rows[said[j] << 1] == rows[k << 1] && rows[(said[j] << 1) + 1] == rows[(k << 1) + 1];
                if (!was) ask[left++] = k;
            }
            for (size_t j = 0; j < 40; j++) {
                size_t k = ask[(11 + 53 * j) % left], a = rows[k << 1], b = rows[(k << 1) + 1], prompt[16], answer[8], n, n_answer;
                n = six(a, prompt), prompt[n++] = way ? 11 : 10, n += six(b, prompt + n), prompt[n++] = 7;
                n_answer = six(way ? a / b : a - b, answer);
                right[way] += asked(&st, prompt, n, answer, n_answer);
            }
            free(ask);
        }
        printf("steps orders wrote differences=%zu/40 quotients=%zu/40 3-5=", right[0], right[1]);
        show_written(&st, 3, 10, 5), printf(" 7/2="), show_written(&st, 7, 11, 2), printf(" 1225/35="), show_written(&st, 1225, 11, 35), printf("\n");
        /* Rows never taught: five numerals a line, each the one before and a step. Three in a row are one line of the sum she
         * holds, the first and the third twice the second, and where the row's last line held she writes the next; with the
         * product she holds, a row of one factor too (1, 2, 4, 8 goes on 16, written 24 in six). */
        const size_t counts[8][2] = {{1, 1}, {2, 2}, {10, 10}, {5, 5}, {3, 3}, {100, 100}, {7, 1}, {20, 2}}, others[2][4] = {{30, 25, 20, 15}, {1, 2, 4, 8}};
        size_t got = 0, prompt[64], answer[8], out[8];
        for (size_t r = 0; r < 8; r++) {
            size_t n = 0;
            for (size_t i = 0; i < 5; i++) n += six(counts[r][0] + counts[r][1] * i, prompt + n), prompt[n++] = 8;
            got += asked(&st, prompt, n, answer, six(counts[r][0] + counts[r][1] * 5, answer));
        }
        printf("steps rows wrote counts=%zu/8", got);
        for (size_t r = 0; r < 2; r++) {
            size_t n = 0, k;
            for (size_t i = 0; i < 4; i++) n += six(others[r][i], prompt + n), prompt[n++] = 8;
            printf(r ? " 1-2-4-8=" : " 30-25-20-15="), k = written(&st, prompt, n, out, 8);
            for (size_t i = 0; i < k; i++) printf("%zu", out[i]);
            if (!k) printf("nothing");
        }
        printf("\n");
        steps_free(&st), free(code), free(d), free(qu);
    }
    /* A school of sums with two wrong lines, one before the reading is kept and one after. A wrong label costs a reading a half
     * span; a kept one does not learn it, and one not yet kept is mended by the one line its other lines contradict. */
    steps_init(&st, 9);
    code = schooled_places(48, 7, (size_t[]){60, 200}, 2, &len, &n_said);
    for (size_t i = 0; i < len; i++) steps_hear(&st, code[i]);
    printf("steps wrong lines=2 heard=%zu said=%zu tried=%zu dead=%zu kept=", st.heard, n_said, st.n_tries, st.n_dead);
    steps_kept(&st), printf(" wrong=");
    for (size_t k = 0; k < st.n_kept; k++) printf("%s%zu", k ? "," : "", st.tries[st.kept[k]].wrong);
    printf("\n");
    n_unsaid = 48 * 48 - n_said, got = picked = 0;
    for (size_t a = 0, at = 0; a < 48; a++) /* of the pairs never said, one in so many that some 200 are asked */
        for (size_t b = 0; b < 48; b++) {
            if (said_place(a, b, 7)) continue;
            if (at++ % (n_unsaid / 200 ? n_unsaid / 200 : 1) || picked == 200) continue;
            size_t prompt[8], answer[4], n = six(a, prompt), n_answer = six(a + b, answer);
            prompt[n++] = 6, n += six(b, prompt + n), prompt[n++] = 7;
            picked++, got += asked(&st, prompt, n, answer, n_answer);
        }
    printf("steps wrong wrote unsaid=%zu/%zu\n", got, picked);
    steps_free(&st), free(code), card_close(card);
    return 0;
}
