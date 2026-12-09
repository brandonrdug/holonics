/* medium.c: the next medium's outcomes, printed as reference/medium.py derives them (reference/MEDIUM.txt). Each part isolates one
 * mechanism on a medium wired by hand, as the law's experiments do; the dealer and the meeting are the library's (src/medium). */
#include "medium/medium.h"

#include <stdio.h>
#include <string.h>

static size_t gcd(size_t a, size_t b) { while (b) { size_t t = a % b; a = b, b = t; } return a; }
static size_t apart(size_t a, size_t b) { return a > b ? a - b : b - a; }

static void quotient(const char *name, size_t n, const size_t *row0, const size_t *row1, size_t k) {
    size_t f[4] = {0}, b[4] = {0}, heat = 0, residual = 0, p = 0, q = 0, num = 0;
    Owed of[4] = {0}, ob[4] = {0};
    medium_deal(f, n, row0, of, k), medium_deal(b, n, row1, ob, k);
    for (size_t i = 0; i < k; i++) medium_meet(&f[i], &b[i], &heat), residual += f[i] + b[i], p += row0[i], q += row1[i];
    for (size_t i = 0; i < k; i++) num += apart(row0[i] * q, row1[i] * p);
    size_t den = 2 * p * q, g = gcd(num, den);
    char delta[64];
    if (!num) snprintf(delta, sizeof delta, "0");
    else if (num == den) snprintf(delta, sizeof delta, "1");
    else snprintf(delta, sizeof delta, "%zu/%zu", num / g, den / g);
    printf("quotient %s n=%zu heat=%zu residual=%zu delta=%s heat_is_(1-delta)2n=%s\n", name, n, heat, residual, delta,
           heat * den == (den - num) * 2 * n ? "True" : "False");
}

static const size_t CASE_X[3] = {1, 0, 1}, CASE_Y[3] = {0, 1, 1}, CASE_GOOD[3] = {0, 0, 1}; /* e, e, o */

static size_t decide(const size_t *got) { return got[0] > got[1] ? 0 : got[1] > got[0] ? 1 : 2; }

static size_t junction(size_t n, size_t x, size_t y, const size_t *width, size_t face[2][2], size_t *got) {
    size_t w[2];
    Owed at[2] = {0};
    for (size_t k = 0; k < 2; k++) w[k] = width[k] + x * face[0][k] + y * face[1][k];
    got[0] = got[1] = 0, medium_deal(got, n * (x + y), w, at, 2);
    return decide(got);
}

static void crossing_learned(size_t n, int faces, size_t cycles, int judged) {
    size_t width[2] = {1, 1}, face[2][2] = {{0, 0}, {0, 0}}, right = 0, first = 0;
    int found = 0;
    for (size_t c = 0; c < cycles; c++) {
        right = 0;
        for (size_t t = 0; t < 3; t++) {
            size_t got[2], x = CASE_X[t], y = CASE_Y[t], good = CASE_GOOD[t];
            junction(n, x, y, width, face, got);
            int ok = got[good] > got[1 - good];
            right += (size_t)ok;
            size_t steps = judged ? (size_t)!ok : got[1 - good];
            for (size_t s = 0; s < steps; s++) {
                if (width[1 - good]) width[1 - good]--;
                width[good]++;
                size_t on[2] = {x, y};
                for (size_t a = 0; a < 2; a++)
                    if (faces && on[a]) {
                        if (face[a][1 - good]) face[a][1 - good]--;
                        face[a][good]++;
                    }
            }
        }
        if (right == 3 && !found) found = 1, first = c;
    }
    char from[32];
    if (found) snprintf(from, sizeof from, "%zu", first); else snprintf(from, sizeof from, "None");
    printf("crossing n=%zu wear=%s faces=%s all_right_from_cycle=%s cycle_200_right=3:%zu width_e,o=%zu,%zu face_x=%zu,%zu "
           "face_y=%zu,%zu\n", n, judged ? "judged" : "residual", faces ? "yes" : "no", from, right, width[0], width[1],
           face[0][0], face[0][1], face[1][0], face[1][1]);
}

static void crossing(size_t n) {
    size_t best = 0;
    for (size_t code = 0; code < 7 * 7 * 7 * 7; code++) {
        size_t w[4] = {code / 343, code / 49 % 7, code / 7 % 7, code % 7}, got = 0;
        for (size_t t = 0; t < 3; t++) {
            size_t g[2] = {0, 0};
            Owed a[2] = {0}, b[2] = {0};
            if (CASE_X[t]) medium_deal(g, n, w, a, 2);
            if (CASE_Y[t]) medium_deal(g, n, w + 2, b, 2);
            got += decide(g) == CASE_GOOD[t];
        }
        if (got > best) best = got;
    }
    size_t width[2] = {4, 1}, face[2][2] = {{0, 2}, {0, 2}}, wired = 0, g[2];
    for (size_t t = 0; t < 3; t++) wired += junction(n, CASE_X[t], CASE_Y[t], width, face, g) == CASE_GOOD[t];
    printf("crossing n=%zu fixed_ratios_best=3:%zu faces_wired=3:%zu\n", n, best, wired);
    crossing_learned(n, 0, 200, 1), crossing_learned(n, 1, 200, 1), crossing_learned(n, 1, 200, 0);
}

static size_t isqrt(size_t x) {
    size_t r = 0, bit = (size_t)1 << (sizeof(size_t) * 8 - 2);
    while (bit > x) bit >>= 2;
    for (; bit; bit >>= 2)
        if (x >= r + bit) x -= r + bit, r = (r >> 1) + bit; else r >>= 1;
    return r;
}

static void urn(const char *mu) {
    printf("urn mu=%s start=5,3,2 per_mille_after", mu);
    const size_t ts[3] = {1000, 10000, 100000};
    for (size_t j = 0; j < 3; j++) {
        size_t c[3] = {5, 3, 2};
        Owed at[3] = {0};
        for (size_t t = 0; t < ts[j]; t++) {
            size_t w[3], got[3] = {0, 0, 0}, top = 0;
            for (size_t i = 1; i < 3; i++) if (c[i] > c[top]) top = i;
            for (size_t i = 0; i < 3; i++)
                w[i] = !strcmp(mu, "1/2") ? isqrt(c[i] * 25) : !strcmp(mu, "1") ? c[i] : !strcmp(mu, "2") ? c[i] * c[i] : i == top;
            medium_deal(got, 1, w, at, 3);
            for (size_t i = 0; i < 3; i++) c[i] += got[i];
        }
        size_t s = c[0] + c[1] + c[2];
        printf(" %zu:%zu,%zu,%zu", ts[j], 1000 * c[0] / s, 1000 * c[1] / s, 1000 * c[2] / s);
    }
    printf("\n");
}

static void parity(void) {
    size_t by[64][2] = {{0}}, suffix = 0, ring = 0, strings = 1024;
    for (size_t s = 0; s < strings; s++) {
        size_t brush = 0, ones = 0;
        for (size_t i = 0; i < 10; i++) brush = (brush + (s >> i & 1)) % 2, ones += s >> i & 1;
        by[s >> 4][ones & 1]++, ring += brush == ones % 2;
    }
    for (size_t k = 0; k < 64; k++) suffix += by[k][0] > by[k][1] ? by[k][0] : by[k][1];
    printf("parity strings=%zu length=10 last_six_right=%zu ring_of_two_right=%zu\n", strings, suffix, ring);
}

int main(void) {
    const size_t a[] = {1, 0}, b[] = {0, 1}, c[] = {3, 1}, d[] = {1, 3}, e[] = {2, 1, 1}, f[] = {1, 1, 2}, g[] = {5, 3};
    quotient("one_place", 400, a, a, 2), quotient("parted", 400, a, b, 2), quotient("rows_3_1", 400, c, d, 2);
    quotient("rows_2_1_1", 400, e, f, 3), quotient("rows_5_3", 400, g, g, 2);
    crossing(12), crossing(48);
    urn("1/2"), urn("1"), urn("2"), urn("top");
    parity();
    return 0;
}
