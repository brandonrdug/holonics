/* numbers.c: the number module held to the lines reference/numbers.py derives (reference/NUMBERS.txt). The planes, counts held
 * bit-sliced on the card, left on December 14 (last in a6e9780b2): nothing in the machine read them.
 *
 * Each closing and each join of residues is also held, as it runs, to long division by its modulus: a disagreement stops the
 * program with the value that broke it, before any line is printed wrong.
 */
#include "number/number.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

int main(void) {
    values();
    sums();
    bracketings();
    for (size_t i = 0; i < NV; i++) count_free(&V[i]);
    return 0;
}
