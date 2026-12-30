/* field61.h: Shared F_{2^61-1}, mod-p Gaussian rank, and exact sampled Z-minor gcd (Smith torsion).
 * Zero floats, zero signed types, zero fixed-width words, zero bare literals > 1, zero unary dials. */
#ifndef RING_FIELD61_H
#define RING_FIELD61_H
#include "number/number.h"
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 FieldWide;
typedef struct { FieldWide mag; bool neg; } F61Int;
enum : size_t { F61_TWO = 1 << 1, F61_THREE = F61_TWO | 1, F61_FIVE = (F61_TWO << 1) | 1, F61_MAX_MINOR = CHAR_BIT << 1 };

static inline size_t f61_prime(void) { return ((size_t)1 << (SPAN_PLACES - F61_THREE)) - 1; }
static inline size_t m61_add(size_t a, size_t b) { size_t p = f61_prime(), s = a + b; return s >= p ? s - p : s; }
static inline size_t m61_sub(size_t a, size_t b) { size_t p = f61_prime(); return a >= b ? a - b : p - (b - a); }
static inline size_t m61_mul(size_t a, size_t b) { return (size_t)(((FieldWide)a * (FieldWide)b) % f61_prime()); }
static inline size_t m61_pow(size_t base, size_t exp) {
    size_t res = 1;
    for (; exp; base = m61_mul(base, base), exp >>= 1) if (exp & 1) res = m61_mul(res, base);
    return res;
}
static inline size_t m61_inv(size_t a) { return a ? m61_pow(a, f61_prime() - F61_TWO) : 0; }
static inline size_t modp_sub(size_t a, size_t b, size_t p) { return a >= b ? a - b : p - (b - a); }
static inline size_t modp_mul(size_t a, size_t b, size_t p) { return (size_t)(((FieldWide)a * (FieldWide)b) % p); }
static inline size_t modp_inv(size_t a, size_t p) {
    size_t res = 1 % p, base = a % p, exp = p >= F61_TWO ? p - F61_TWO : 0;
    if (!base || p < F61_TWO) return 0;
    for (; exp; base = modp_mul(base, base, p), exp >>= 1) if (exp & 1) res = modp_mul(res, base, p);
    return res;
}
static inline size_t m61_elim(size_t rows, size_t cols, size_t *A, size_t *prow, size_t *pcol, bool reduced) {
    size_t *rmap = prow ? nought(rows ? rows : 1, sizeof *rmap) : NULL, r = 0;
    if (rmap) for (size_t i = 0; i < rows; i++) rmap[i] = i;
    for (size_t c = 0; c < cols && r < rows; c++) {
        size_t piv = r;
        while (piv < rows && !A[piv * cols + c]) piv++;
        if (piv == rows) continue;
        if (piv != r) {
            for (size_t k = c; k < cols; k++) { size_t t = A[r * cols + k]; A[r * cols + k] = A[piv * cols + k], A[piv * cols + k] = t; }
            if (rmap) { size_t t = rmap[r]; rmap[r] = rmap[piv], rmap[piv] = t; }
        }
        if (prow) prow[r] = rmap[r];
        if (pcol) pcol[r] = c;
        size_t inv = m61_inv(A[r * cols + c]);
        for (size_t k = c; k < cols; k++) A[r * cols + k] = m61_mul(A[r * cols + k], inv);
        for (size_t i = reduced ? 0 : r + 1; i < rows; i++) {
            if (i == r) continue;
            size_t f = A[i * cols + c];
            if (!f) continue;
            A[i * cols + c] = 0;
            for (size_t k = c + 1; k < cols; k++) A[i * cols + k] = m61_sub(A[i * cols + k], m61_mul(f, A[r * cols + k]));
        }
        r++;
    }
    free(rmap);
    return r;
}
static inline size_t m61_rank_dense(size_t rows, size_t cols, size_t *A) { return m61_elim(rows, cols, A, NULL, NULL, false); }
static inline size_t m61_rref(size_t rows, size_t cols, size_t *A, size_t *pcol) { return m61_elim(rows, cols, A, NULL, pcol, true); }
static inline size_t modp_rank_dense(size_t rows, size_t cols, const size_t *A, const bool *A_neg, size_t p) {
    if (!rows || !cols || !A || p < F61_TWO) return 0;
    size_t *M = nought(rows * cols, sizeof *M), r = 0;
    for (size_t i = 0; i < rows * cols; i++) { size_t v = A[i] % p; M[i] = (A_neg && A_neg[i] && v) ? p - v : v; }
    for (size_t c = 0; c < cols && r < rows; c++) {
        size_t piv = r;
        while (piv < rows && !M[piv * cols + c]) piv++;
        if (piv == rows) continue;
        if (piv != r) for (size_t k = c; k < cols; k++) { size_t t = M[r * cols + k]; M[r * cols + k] = M[piv * cols + k], M[piv * cols + k] = t; }
        size_t inv = modp_inv(M[r * cols + c], p);
        for (size_t k = c; k < cols; k++) M[r * cols + k] = modp_mul(M[r * cols + k], inv, p);
        for (size_t i = r + 1; i < rows; i++) {
            size_t f = M[i * cols + c];
            if (!f) continue;
            M[i * cols + c] = 0;
            for (size_t k = c + 1; k < cols; k++) M[i * cols + k] = modp_sub(M[i * cols + k], modp_mul(f, M[r * cols + k], p), p);
        }
        r++;
    }
    free(M);
    return r;
}
static inline size_t smith_gcd(size_t a, size_t b) { while (b) { size_t t = a % b; a = b, b = t; } return a; }
static inline F61Int f61i_of(FieldWide mag, bool neg) { return (F61Int){mag, mag ? neg : false}; }
static inline bool f61i_mul_safe(F61Int a, F61Int b, F61Int *out) {
    if (!a.mag || !b.mag) { *out = f61i_of(0, false); return true; }
    if (a.mag > (~(FieldWide)0) / b.mag) return false;
    *out = f61i_of(a.mag * b.mag, a.neg != b.neg);
    return true;
}
static inline bool f61i_sub_safe(F61Int a, F61Int b, F61Int *out) {
    F61Int nb = f61i_of(b.mag, !b.neg);
    if (a.neg == nb.neg) {
        if (a.mag > (~(FieldWide)0) - nb.mag) return false;
        *out = f61i_of(a.mag + nb.mag, a.neg);
        return true;
    }
    *out = a.mag >= nb.mag ? f61i_of(a.mag - nb.mag, a.neg) : f61i_of(nb.mag - a.mag, nb.neg);
    return true;
}
static inline bool smith_minor_det(size_t n, const size_t *A, const bool *A_neg, size_t cols,
                                   const size_t *rmap, const size_t *cmap, size_t *det_out) {
    if (!n) { *det_out = 0; return true; }
    if (n > F61_MAX_MINOR) return false;
    F61Int M[F61_MAX_MINOR * F61_MAX_MINOR], prev = f61i_of(1, false);
    for (size_t i = 0; i < n; i++) for (size_t j = 0; j < n; j++) {
        size_t idx = rmap[i] * cols + cmap[j];
        M[i * n + j] = f61i_of((FieldWide)A[idx], A_neg ? A_neg[idx] : false);
    }
    for (size_t k = 0; k < n; k++) {
        if (!M[k * n + k].mag) {
            size_t sw = k + 1;
            while (sw < n && !M[sw * n + k].mag) sw++;
            if (sw == n) { *det_out = 0; return true; }
            for (size_t j = k; j < n; j++) { F61Int t = M[k * n + j]; M[k * n + j] = M[sw * n + j], M[sw * n + j] = t; }
        }
        for (size_t i = k + 1; i < n; i++) {
            for (size_t j = k + 1; j < n; j++) {
                F61Int p1, p2, d;
                if (!f61i_mul_safe(M[k * n + k], M[i * n + j], &p1) || !f61i_mul_safe(M[i * n + k], M[k * n + j], &p2) || !f61i_sub_safe(p1, p2, &d)) return false;
                M[i * n + j] = prev.mag ? f61i_of(d.mag / prev.mag, d.neg != prev.neg) : d;
            }
            M[i * n + k] = f61i_of(0, false);
        }
        prev = M[k * n + k];
    }
    if (prev.mag > (FieldWide)SIZE_MAX) return false;
    *det_out = (size_t)prev.mag;
    return true;
}
static inline size_t smith_minor_gcd(size_t rows, size_t cols, const size_t *A, const bool *A_neg, size_t max_samples) {
    if (!rows || !cols || !A) return 0;
    size_t p = f61_prime(), *W = nought(rows * cols, sizeof *W);
    for (size_t i = 0; i < rows * cols; i++) { size_t v = A[i] % p; W[i] = (A_neg && A_neg[i] && v) ? p - v : v; }
    size_t *prow = nought(rows, sizeof *prow), *pcol = nought(cols, sizeof *pcol), r = m61_elim(rows, cols, W, prow, pcol, false);
    free(W);
    if (!r) { free(prow), free(pcol); return 0; }
    size_t g = 0, det = 0, samp = 1;
    if (smith_minor_det(r, A, A_neg, cols, prow, pcol, &det)) g = det;
    bool *ur = nought(rows, sizeof *ur), *uc = nought(cols, sizeof *uc);
    for (size_t k = 0; k < r; k++) ur[prow[k]] = true, uc[pcol[k]] = true;
    for (size_t rc = 0; rc < r && samp < max_samples && g != 1; rc++) {
        size_t sv = pcol[rc];
        for (size_t nc = 0; nc < cols && samp < max_samples && g != 1; nc++) {
            if (uc[nc]) continue;
            pcol[rc] = nc;
            if (smith_minor_det(r, A, A_neg, cols, prow, pcol, &det) && det) g = g ? smith_gcd(g, det) : det;
            samp++;
        }
        pcol[rc] = sv;
    }
    for (size_t rr = 0; rr < r && samp < max_samples && g != 1; rr++) {
        size_t sv = prow[rr];
        for (size_t nr = 0; nr < rows && samp < max_samples && g != 1; nr++) {
            if (ur[nr]) continue;
            prow[rr] = nr;
            if (smith_minor_det(r, A, A_neg, cols, prow, pcol, &det) && det) g = g ? smith_gcd(g, det) : det;
            samp++;
        }
        prow[rr] = sv;
    }
    free(ur), free(uc), free(prow), free(pcol);
    return g;
}
#endif
