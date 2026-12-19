/* numbers.c: the number and planes modules held to the lines reference/numbers.py derives (reference/NUMBERS.txt).
 *
 *   numbers          prints the lines, every one computed on the processor
 *   numbers card     prints the same lines with the planes computed on the card, then holds the two media to each other over
 *                    4,096 blocks (262,144 lanes) of every plane step, word for word, and reports the times on standard error
 *
 * Each closing and each join of residues is also held, as it runs, to long division by its modulus: a disagreement stops the
 * program with the value that broke it, before any line is printed wrong.
 */
#define _POSIX_C_SOURCE 200809L
#include "number/number.h"
#include "planes/planes.h"
#include "card/card.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NV 25

static Count V[NV];

static void power(Count *x, size_t base, size_t e) {
    Count b = {0};
    count_of(x, 1), count_of(&b, base);
    while (e--) count_multiply(x, x, &b);
    count_free(&b);
}

static void less_one(Count *x) {
    Count one = {0};
    Way way;
    count_of(&one, 1), count_difference(x, &way, x, &one);
    count_free(&one);
}

static void values(void) {
    const size_t small[] = {0, 1, 2, 3, 5, 7, 10, 255, 256};
    size_t i = 0;
    for (; i < 9; i++) count_of(&V[i], small[i]);
    power(&V[i++], 2, 31);
    power(&V[i], 2, 32), less_one(&V[i++]);
    power(&V[i++], 2, 32);
    power(&V[i++], 2, 63);
    power(&V[i], 2, 64), less_one(&V[i++]);
    power(&V[i++], 2, 64);
    power(&V[i], 2, 64), count_add_small(&V[i++], 1);
    power(&V[i], 2, 96), count_add_small(&V[i++], 12345);
    power(&V[i], 2, 127), less_one(&V[i++]);
    power(&V[i], 2, 128), less_one(&V[i++]);
    power(&V[i++], 2, 128);
    power(&V[i++], 3, 40);
    power(&V[i++], 10, 30);
    power(&V[i], 10, 38), count_add_small(&V[i++], 7);
    power(&V[i], 2, 192), less_one(&V[i++]);
    power(&V[i++], 6, 70);
}

static char text[4][1024];

static const char *dec(size_t slot, const Count *x) { count_decimal(text[slot], sizeof text[slot], x); return text[slot]; }

static void broke(const char *what, const Count *x, size_t n) {
    fprintf(stderr, "numbers: %s disagrees with long division at %s, n=%llu\n", what, dec(3, x), (unsigned long long)n);
    exit(1);
}

static size_t most(size_t a, size_t b) { return a > b ? a : b; }

static void sums(void) {
    Count total = {0}, s = {0};
    size_t places = 0, widest = 0;
    for (size_t i = 0; i < NV; i++) count_add(&total, &total, &V[i]), places += count_width(&V[i]), widest = most(widest, count_width(&V[i]));
    printf("values n=%d total=%s places=%llu widest=%llu\n", NV, dec(0, &total), (unsigned long long)places, (unsigned long long)widest);
    for (size_t i = 0; i < 3; i++) {
        size_t w = (size_t[]){11, 64, 182}[i];
        printf("width %zu planes=", w);
        for (size_t k = 32, first = 1; k--;)
            if (w >> k & 1) printf(first ? "%u" : ",%u", 1u << k), first = 0;
        printf("\n");
    }

    Count add = {0}, mul = {0}, dif = {0};
    size_t carried = 0, add_beyond = 0, at_need = 0, mul_beyond = 0, ways[3] = {0};
    for (size_t i = 0; i < NV; i++)
        for (size_t j = 0; j < NV; j++) {
            const Count *a = &V[i], *b = &V[j];
            size_t wa = count_width(a), wb = count_width(b);
            Way way;
            count_add(&s, a, b), count_add(&add, &add, &s);
            carried += count_width(&s) == most(wa, wb) + 1, add_beyond += count_width(&s) > most(wa, wb) + 1;
            count_multiply(&s, a, b), count_add(&mul, &mul, &s);
            at_need += a->n && b->n && count_width(&s) == wa + wb, mul_beyond += count_width(&s) > wa + wb;
            count_difference(&s, &way, a, b), count_add(&dif, &dif, &s), ways[way]++;
        }
    printf("add pairs=%d total=%s carried_out=%zu beyond_need=%zu\n", NV * NV, dec(0, &add), carried, add_beyond);
    printf("multiply pairs=%d total=%s at_need=%zu beyond_need=%zu\n", NV * NV, dec(0, &mul), at_need, mul_beyond);
    printf("difference pairs=%d total=%s above=%zu same=%zu below=%zu\n", NV * NV, dec(0, &dif), ways[ABOVE], ways[SAME], ways[BELOW]);

    Count fore = {0}, back = {0}, heat = {0}, came = {0}, left = {0};
    size_t kept = 0;
    for (size_t i = 0; i < NV; i++)
        for (size_t j = 0; j < NV; j++) {
            Pair p = {0};
            Count h = {0};
            count_copy(&p.fore, &V[i]), count_copy(&p.back, &V[j]), pair_meet(&p, &h);
            count_add(&came, &V[i], &V[j]), count_add(&left, &p.fore, &p.back), count_add(&left, &left, &h);
            kept += count_order(&came, &left) == SAME;
            count_add(&fore, &fore, &p.fore), count_add(&back, &back, &p.back), count_add(&heat, &heat, &h);
            pair_free(&p), count_free(&h);
        }
    printf("pair meet pairs=%d fore=%s back=%s heat=%s kept=%zu\n", NV * NV, dec(0, &fore), dec(1, &back), dec(2, &heat), kept);
    count_free(&fore), count_free(&back), count_free(&heat), count_free(&came), count_free(&left);

    Count q = {0}, r = {0}, tq = {0}, tr = {0};
    for (size_t i = 0; i < NV; i++)
        for (size_t k = 0; k <= 130; k++) count_release(&q, &r, &V[i], k), count_add(&tq, &tq, &q), count_add(&tr, &tr, &r);
    printf("release values=%d places=0..130 total_quotient=%s total_remainder=%s\n", NV, dec(0, &tq), dec(1, &tr));

    const char *name[] = {"path", "ring", "twist"};
    for (size_t e = PATH; e <= TWIST; e++) {
        Count tw = {0}, tres = {0}, w = {0}, res = {0}, m = {0}, dq = {0}, dr = {0}, one = {0};
        for (size_t n = 2; n < 72; n++) {
            power(&m, 2, n), count_of(&one, 1);
            if (e == RING) less_one(&m);
            if (e == TWIST) count_add(&m, &m, &one);
            for (size_t i = 0; i < NV; i++) {
                count_close(&w, &res, &V[i], (Edge)e, n);
                count_divide(&dq, &dr, &V[i], &m);
                if (count_order(&w, &dq) != SAME || count_order(&res, &dr) != SAME) broke(name[e], &V[i], n);
                count_add(&tw, &tw, &w), count_add(&tres, &tres, &res);
            }
        }
        printf("close %s n=2..71 values=%d total_winding=%s total_residue=%s\n", name[e], NV, dec(0, &tw), dec(1, &tres));
        count_free(&tw), count_free(&tres), count_free(&w), count_free(&res), count_free(&m), count_free(&dq), count_free(&dr);
        count_free(&one);
    }

    const size_t sets[3][6] = {{5, 6, 7, 11}, {4, 6}, {2, 3, 5, 7, 11, 13}}, sizes[3] = {4, 2, 6};
    for (size_t t = 0; t < 3; t++) {
        size_t m[6], rs[6];
        char rings[32] = "";
        for (size_t i = 0; i < sizes[t]; i++)
            m[i] = ((size_t)1 << sets[t][i]) - 1, snprintf(rings + strlen(rings), sizeof rings - strlen(rings), i ? ",%zu" : "%zu", sets[t][i]);
        if (!residues_coprime(m, sizes[t])) { printf("residues rings=%s refused=shared_factor\n", rings); continue; }
        Count product = {0}, ring = {0}, x = {0}, total = {0}, dq = {0}, dr = {0};
        count_of(&product, 1);
        for (size_t i = 0; i < sizes[t]; i++) count_of(&ring, m[i]), count_multiply(&product, &product, &ring);
        for (size_t i = 0; i < NV; i++) {
            residues_of(rs, &V[i], m, sizes[t]), residues_join(&x, rs, m, sizes[t]);
            count_divide(&dq, &dr, &V[i], &product);
            if (count_order(&x, &dr) != SAME) broke("residues", &V[i], t);
            count_add(&total, &total, &x);
        }
        printf("residues rings=%s modulus=%s values=%d total=%s\n", rings, dec(0, &product), NV, dec(1, &total));
        count_free(&product), count_free(&ring), count_free(&x), count_free(&total), count_free(&dq), count_free(&dr);
    }

    const size_t turn[3][3] = {{7, 3, 1000}, {13, 5, 1000000}, {((size_t)1 << 61) - 1, (size_t)1 << 62, 1000}};
    for (size_t t = 0; t < 3; t++) {
        Turning g = {turn[t][0], 0, {0}};
        for (size_t k = 0; k < turn[t][2]; k++) turning_step(&g, turn[t][1]);
        printf("ring d=%llu stride=%llu steps=%llu at=%llu turns=%s\n", (unsigned long long)turn[t][0], (unsigned long long)turn[t][1],
               (unsigned long long)turn[t][2], (unsigned long long)g.at, dec(0, &g.turns));
        count_free(&g.turns);
    }
    count_free(&add), count_free(&mul), count_free(&dif), count_free(&q), count_free(&r), count_free(&tq), count_free(&tr);
    count_free(&total), count_free(&s);
}

static size_t lanes_in(span m) { size_t n = 0; for (; m; m &= m - 1) n++; return n; }

static void block_total(Count *t, const Block *b) {
    Count x = {0};
    count_of(t, 0);
    for (size_t j = 0; j < 64; j++) block_get(&x, b, j), count_add(t, t, &x);
    count_free(&x);
}

static void planes(void) {
    Block a = {0}, b = {0}, s = {0};
    for (size_t j = 0; j < 64; j++) block_put(&a, j, &V[j % NV]), block_put(&b, j, &V[(7 * j + 3) % NV]);
    Count total = {0};
    block_add(&s, &a, &b), block_total(&total, &s);
    printf("planes lanes=64 width=%zu sum_width=%zu total=%s\n", a.w, s.w, dec(0, &total));
    span up = 0, down = 0, refused, below, same, above;
    for (size_t j = 0; j < 64; j++) up |= (span)(j % 3 == 0) << j, down |= (span)(j % 5 == 0) << j;
    Block c = {0};
    block_add(&c, &a, &(Block){0}), block_raise(&c, up), block_total(&total, &c);
    printf("planes increment lanes=%zu total=%s\n", lanes_in(up), dec(0, &total));
    span emptied = block_lower(&c, down, &refused);
    block_total(&total, &c);
    printf("planes decrement lanes=%zu refused=%zu emptied=%zu total=%s\n", lanes_in(down), lanes_in(refused), lanes_in(emptied),
           dec(0, &total));
    block_order(&below, &same, &above, &a, &b);
    printf("planes order same=%zu below=%zu above=%zu\n", lanes_in(same), lanes_in(below), lanes_in(above));
    block_free(&a), block_free(&b), block_free(&s), block_free(&c), count_free(&total);
}

/* The four plane lines again, each step run on the card over the one block of sixty-four lanes. */
static void card_block(Card *card, Block *z, const char *kernel, const Block *a, const Block *b, size_t wz) {
    size_t da = card_alloc(card, 8 * (size_t)a->w), db = card_alloc(card, 8 * (size_t)b->w), dz = card_alloc(card, 8 * (size_t)wz);
    size_t wa = a->w, wb = b->w, one = 1;
    if (wa) card_put(card, da, a->plane, 8 * (size_t)wa);
    if (wb) card_put(card, db, b->plane, 8 * (size_t)wb);
    void *args[] = {&dz, &wz, &da, &wa, &db, &wb, &one};
    card_run(card, kernel, 1, args), card_wait(card);
    free(z->plane), *z = (Block){0};
    z->plane = calloc(wz ? wz : 1, 8), z->w = z->cap = wz;
    card_get(card, z->plane, dz, 8 * (size_t)wz);
    while (z->w && !z->plane[z->w - 1]) z->w--;
    card_free(card, da), card_free(card, db), card_free(card, dz);
}

static span card_lanes(Card *card, Block *z, const char *kernel, span lanes, span *refused) {
    size_t w = z->w + 1, one = 1;                                  /* a plane to spare for a carry that leaves the top */
    span *planes = calloc(w, 8); size_t dz = card_alloc(card, 8 * (size_t)w), dl = card_alloc(card, 8), d1 = card_alloc(card, 8),
        d2 = card_alloc(card, 8), first = 0;
    memcpy(planes, z->plane, 8 * (size_t)z->w);
    card_put(card, dz, planes, 8 * (size_t)w), card_put(card, dl, &lanes, 8);
    void *raise[] = {&dz, &w, &dl, &d1, &one}, *lower[] = {&dz, &w, &dl, &d1, &d2, &one};
    card_run(card, kernel, 1, strstr(kernel, "raise") ? raise : lower), card_wait(card);
    card_get(card, planes, dz, 8 * (size_t)w), card_get(card, &first, d1, 8);
    if (refused) card_get(card, refused, d2, 8);
    free(z->plane), z->plane = planes, z->w = z->cap = w;
    while (z->w && !z->plane[z->w - 1]) z->w--;
    card_free(card, dz), card_free(card, dl), card_free(card, d1), card_free(card, d2);
    return first;
}

static void planes_on_card(Card *card) {
    Block a = {0}, b = {0}, s = {0}, c = {0};
    for (size_t j = 0; j < 64; j++) block_put(&a, j, &V[j % NV]), block_put(&b, j, &V[(7 * j + 3) % NV]);
    Count total = {0};
    card_block(card, &s, "planes_add_blocks", &a, &b, (a.w > b.w ? a.w : b.w) + 1), block_total(&total, &s);
    printf("planes lanes=64 width=%zu sum_width=%zu total=%s\n", a.w, s.w, dec(0, &total));
    span up = 0, down = 0, refused = 0, below = 0, same = 0, above = 0;
    for (size_t j = 0; j < 64; j++) up |= (span)(j % 3 == 0) << j, down |= (span)(j % 5 == 0) << j;
    block_add(&c, &a, &(Block){0});
    card_lanes(card, &c, "planes_raise_blocks", up, NULL), block_total(&total, &c);
    printf("planes increment lanes=%zu total=%s\n", lanes_in(up), dec(0, &total));
    span emptied = card_lanes(card, &c, "planes_lower_blocks", down, &refused);
    block_total(&total, &c);
    printf("planes decrement lanes=%zu refused=%zu emptied=%zu total=%s\n", lanes_in(down), lanes_in(refused), lanes_in(emptied),
           dec(0, &total));
    size_t wa = a.w, wb = b.w, one = 1;
    size_t da = card_alloc(card, 8 * (size_t)wa), db = card_alloc(card, 8 * (size_t)wb), d[3];
    for (size_t k = 0; k < 3; k++) d[k] = card_alloc(card, 8);
    card_put(card, da, a.plane, 8 * (size_t)wa), card_put(card, db, b.plane, 8 * (size_t)wb);
    void *args[] = {&d[0], &d[1], &d[2], &da, &wa, &db, &wb, &one};
    card_run(card, "planes_order_blocks", 1, args), card_wait(card);
    card_get(card, &below, d[0], 8), card_get(card, &same, d[1], 8), card_get(card, &above, d[2], 8);
    printf("planes order same=%zu below=%zu above=%zu\n", lanes_in(same), lanes_in(below), lanes_in(above));
    card_free(card, da), card_free(card, db);
    for (size_t k = 0; k < 3; k++) card_free(card, d[k]);
    block_free(&a), block_free(&b), block_free(&s), block_free(&c), count_free(&total);
}

static size_t nanoseconds(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (size_t)t.tv_sec * 1000000000u + (size_t)t.tv_nsec; }

/* Both media over many blocks, laid out as the card lays them (plane k of block t at k * blocks + t), each running planes.h's steps:
 * every word they write must agree. Lane j of block t holds VALUES[(t + j) mod 25] plus t, and meets VALUES[(7j + 3t) mod 25]; the
 * sum is raised on every third lane, lowered on the others, and then set against the first operand. */
enum { RAISED, EMPTIED, REFUSED, BELOW_, SAME_, ABOVE_, OUTS };

static void parity(Card *card) {
    const size_t blocks = 4096;
    Block a = {0}, b = {0};
    Count x = {0};
    size_t wa = 0, wb = 0;
    span *pa = NULL, *pb = NULL;
    for (size_t pass = 0; pass < 2; pass++) {                       /* the widths first, then the planes */
        if (pass) pa = calloc((size_t)wa * blocks, 8), pb = calloc((size_t)wb * blocks, 8);
        for (size_t t = 0; t < blocks; t++) {
            for (size_t j = 0; j < 64; j++) {
                count_copy(&x, &V[(t + j) % NV]), count_add_small(&x, t), block_put(&a, j, &x);
                block_put(&b, j, &V[(7 * j + 3 * t) % NV]);
            }
            if (!pass) { wa = a.w > wa ? a.w : wa, wb = b.w > wb ? b.w : wb; continue; }
            for (size_t k = 0; k < wa; k++) pa[(size_t)k * blocks + t] = k < a.w ? a.plane[k] : 0;
            for (size_t k = 0; k < wb; k++) pb[(size_t)k * blocks + t] = k < b.w ? b.plane[k] : 0;
        }
    }
    size_t wz = (wa > wb ? wa : wb) + 1, n = blocks;
    size_t nz = (size_t)wz * blocks, row = 8 * (size_t)blocks;
    span *hz = calloc(nz, 8), *cz = calloc(nz, 8), *up = calloc(blocks, 8), *down = calloc(blocks, 8), *h[OUTS], *c[OUTS]; size_t d[OUTS];
    for (size_t k = 0; k < OUTS; k++) h[k] = calloc(blocks, 8), c[k] = calloc(blocks, 8), d[k] = card_alloc(card, row);
    for (size_t t = 0; t < blocks; t++) up[t] = 0x9249249249249249u >> (t % 3), down[t] = ~up[t];

    size_t t0 = nanoseconds();
    for (size_t t = 0; t < blocks; t++) {
        planes_add(hz + t, wz, pa + t, wa, pb + t, wb, blocks);
        h[RAISED][t] = planes_raise(hz + t, wz, up[t], blocks);
        h[EMPTIED][t] = planes_lower(hz + t, wz, down[t], &h[REFUSED][t], blocks);
        planes_order(&h[BELOW_][t], &h[SAME_][t], &h[ABOVE_][t], hz + t, wz, pa + t, wa, blocks);
    }
    size_t t1 = nanoseconds();

    size_t da = card_alloc(card, 8 * (size_t)wa * blocks), db = card_alloc(card, 8 * (size_t)wb * blocks), dz = card_alloc(card, 8 * nz);
    size_t dup = card_alloc(card, row), ddown = card_alloc(card, row);
    card_put(card, da, pa, 8 * (size_t)wa * blocks), card_put(card, db, pb, 8 * (size_t)wb * blocks);
    card_put(card, dup, up, row), card_put(card, ddown, down, row);
    void *add[] = {&dz, &wz, &da, &wa, &db, &wb, &n}, *raise[] = {&dz, &wz, &dup, &d[RAISED], &n},
         *lower[] = {&dz, &wz, &ddown, &d[EMPTIED], &d[REFUSED], &n},
         *order[] = {&d[BELOW_], &d[SAME_], &d[ABOVE_], &dz, &wz, &da, &wa, &n};
    card_wait(card);
    size_t t2 = nanoseconds();
    card_run(card, "planes_add_blocks", blocks, add);
    card_run(card, "planes_raise_blocks", blocks, raise);
    card_run(card, "planes_lower_blocks", blocks, lower);
    card_run(card, "planes_order_blocks", blocks, order);
    card_wait(card);
    size_t t3 = nanoseconds();
    card_get(card, cz, dz, 8 * nz);
    for (size_t k = 0; k < OUTS; k++) card_get(card, c[k], d[k], row);

    size_t differ = 0;
    for (size_t i = 0; i < nz; i++) differ += hz[i] != cz[i];
    for (size_t k = 0; k < OUTS; k++)
        for (size_t t = 0; t < blocks; t++) differ += h[k][t] != c[k][t];
    fprintf(stderr, "card %s processors=%zu blocks=%zu lanes=%zu planes=%zu words=%zu differ=%zu processor=%llu us card=%llu us\n",
            card_name(card), card_processors(card), blocks, 64 * blocks, wz, nz + OUTS * (size_t)blocks, differ,
            (unsigned long long)((t1 - t0) / 1000), (unsigned long long)((t3 - t2) / 1000));
    if (differ) { fputs("numbers: the card and the processor disagree\n", stderr); exit(1); }
    card_free(card, da), card_free(card, db), card_free(card, dz), card_free(card, dup), card_free(card, ddown);
    for (size_t k = 0; k < OUTS; k++) card_free(card, d[k]), free(h[k]), free(c[k]);
    free(pa), free(pb), free(hz), free(cz), free(up), free(down);
    block_free(&a), block_free(&b), count_free(&x);
}

/* The sum bracketed as halves, the way a reduction over lanes brackets it (reference/numbers.py's tree). */
static void halves(Count *z, size_t lo, size_t hi) {
    if (hi - lo == 1) { count_copy(z, &V[lo]); return; }
    size_t h = lo + (hi - lo) / 2;
    Count a = {0}, b = {0};
    halves(&a, lo, h), halves(&b, h, hi), count_add(z, &a, &b);
    count_free(&a), count_free(&b);
}

static void bracketings(void) {
    Count f = {0}, k = {0}, h = {0};
    for (size_t i = 0; i < NV; i++) count_add(&f, &f, &V[i]);
    for (size_t i = NV; i--;) count_add(&k, &k, &V[i]);
    halves(&h, 0, NV);
    printf("sum terms=%d forward=%s backward=%s halves=%s\n", NV, dec(0, &f), dec(1, &k), dec(2, &h));
    count_free(&f), count_free(&k), count_free(&h);
}

/* Check the two lifted directions against every small interval, even
 * for non-coprime clocks and a zero stride. Then reach the first
 * positive witness of 1 at (d-1)^2 = d(d-2)+1 without listing it. */
static void check_lifts(void) {
    for (size_t d = 1; d <= 12; d++) {
        Turning a = {.d=d};
        for (size_t i = 0; i <= 2*d; i++,turning_step(&a,1)) {
            Turning b = {.d=d};
            for (size_t j = 0; j <= 2*d; j++,turning_step(&b,1)) {
                for (size_t stride = 0; stride <= 15; stride++) {
                    bool seen[12] = {true};
                    for (size_t x = stride; x && x <= i; x += stride) seen[x%d] = true;
                    for (size_t x = stride; x && x <= j; x += stride) seen[(d-x%d)%d] = true;
                    for (size_t r = 0; r < d; r++)
                        if (turning_reaches(&a,&b,stride,r) != seen[r]) refuse("a missed lifted residue");
                }
            }
            count_free(&b.turns);
        }
        count_free(&a.turns);
    }
    for (size_t d = SIZE_MAX; d >= SIZE_MAX-1; d--) {
        Turning a = {.d=d}, b = {.d=d};
        count_of(&a.turns,d-2);
        if (turning_reaches(&a,&b,d-1,1)) refuse("an early lift");
        turning_step(&a,1);
        if (!turning_reaches(&a,&b,d-1,1)) refuse("a missing full-width lift");
        count_free(&a.turns);
    }
}

int main(int argc, char **argv) {
    int on_card = argc == 2 && !strcmp(argv[1], "card");
    Card *card = NULL;
    if (on_card) {
        const char *why = NULL;
        if (!(card = card_open(&why))) { fprintf(stderr, "numbers: no card: %s\n", why); return 2; }
        card_load(card, "planes", NULL);
    }
    check_lifts(), values();
    sums();
    if (card) planes_on_card(card);
    else planes();
    bracketings();
    if (card) parity(card), card_close(card);
    for (size_t i = 0; i < NV; i++) count_free(&V[i]);
    return 0;
}
