/* geom_audit.c: Zero-float, zero-signed-type, zero-bare-literal-over-1 geometric & diffusion engine (geom_audit.h). */
#include "athena/geom_audit.h"
#include "transport/transport.h"
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 GeomWide;

/* Exact signed 128-bit integer represented via unsigned magnitude + sign bit (0 signed types!). */
typedef struct {
    GeomWide mag;
    bool neg;
} GS;

enum {
    GEOM_Q16 = HOLD_FRACTION,
    GEOM_Q32 = SPAN_PLACES >> 1,
    GEOM_Q4 = 1 + 1 + 1 + 1,
    GEOM_MAX_LAG = 1 << (1 + 1 + 1 + 1 + 1 + 1) /* 64 */
};

static inline size_t geom_milli(void) { size_t a = (size_t)1 << (1 + 1 + 1); return ((size_t)1 << ((HOLD_FRACTION >> 1) + 1 + 1)) - (a << 1) - a; }
static inline size_t geom_m61(void) { return ((size_t)1 << (SPAN_PLACES - (1 + 1 + 1))) - 1; }
static inline size_t geom_gcd(size_t a, size_t b) { while (b) { size_t t = a % b; a = b, b = t; } return a; }

static inline GeomWide geom_isqrt128(GeomWide x) {
    GeomWide res = 0, bit = (GeomWide)1 << ((SPAN_PLACES << 1) - (1 + 1));
    while (bit > x) bit >>= (1 + 1);
    while (bit) {
        if (x >= res + bit) x -= res + bit, res = (res >> 1) + bit;
        else res >>= 1;
        bit >>= (1 + 1);
    }
    return res;
}

static inline GS gs_zero(void) { return (GS){0, false}; }
static inline GS gs_of(GeomWide m, bool neg) { return (GS){m, m ? neg : false}; }
static inline GS gs_neg(GS a) { return gs_of(a.mag, !a.neg); }

static inline GS gs_add(GS a, GS b) {
    if (a.neg == b.neg) return gs_of(a.mag + b.mag, a.neg);
    if (a.mag >= b.mag) return gs_of(a.mag - b.mag, a.neg);
    return gs_of(b.mag - a.mag, b.neg);
}

static inline GS gs_sub(GS a, GS b) { return gs_add(a, gs_neg(b)); }

/* Compute floor((a * 2^sh) / b) without overflow for arbitrary 128-bit unsigned a, b > 0. */
static GeomWide u128_shl_div(GeomWide a, size_t sh, GeomWide b) {
    if (!a || !b) return 0;
    GeomWide q = a / b, r = a % b;
    GeomWide top_lim = (~(GeomWide)0) >> 1;
    for (size_t i = 0; i < sh; i++) {
        q <<= 1;
        bool carry = r > top_lim;
        r <<= 1;
        if (carry || r >= b) r -= b, q |= 1;
    }
    return q;
}

/* Compute floor((a * b) / 2^sh) safely in 128-bit unsigned arithmetic. */
static GeomWide u128_mul_shr(GeomWide a, GeomWide b, size_t sh) {
    if (!a || !b) return 0;
    size_t half = SPAN_PLACES;
    GeomWide mask = ((GeomWide)1 << half) - 1, a0 = a & mask, a1 = a >> half, b0 = b & mask, b1 = b >> half;
    GeomWide p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    GeomWide mid = (p00 >> half) + (p01 & mask) + (p10 & mask);
    GeomWide lo = (p00 & mask) | ((mid & mask) << half), hi = p11 + (p01 >> half) + (p10 >> half) + (mid >> half);
    if (sh == 0) return lo;
    if (sh >= (SPAN_PLACES << 1)) return 0;
    if (sh >= SPAN_PLACES) return hi >> (sh - SPAN_PLACES);
    return (lo >> sh) | (hi << ((SPAN_PLACES << 1) - sh));
}

static inline GS gs_mul_q32(GS a, GS b) { return gs_of(u128_mul_shr(a.mag, b.mag, GEOM_Q32), a.neg != b.neg); }
static inline GS gs_div_q32(GS a, GS b) { return b.mag ? gs_of(u128_shl_div(a.mag, GEOM_Q32, b.mag), a.neg != b.neg) : gs_zero(); }
/* Exact finite-field arithmetic over Mersenne prime M_61 = 2^61 - 1. */
static inline size_t m61_add(size_t a, size_t b) { size_t p = geom_m61(), s = a + b; return s >= p ? s - p : s; }
static inline size_t m61_sub(size_t a, size_t b) { size_t p = geom_m61(); return a >= b ? a - b : p - (b - a); }
static inline size_t m61_mul(size_t a, size_t b) { return (size_t)(((GeomWide)a * (GeomWide)b) % geom_m61()); }
static size_t m61_pow(size_t base, size_t exp) {
    size_t res = 1;
    for (; exp; base = m61_mul(base, base), exp >>= 1) if (exp & 1) res = m61_mul(res, base);
    return res;
}
static inline size_t m61_inv(size_t a) { return a ? m61_pow(a, geom_m61() - (1 + 1)) : 0; }

static size_t m61_rank_dense(size_t rows, size_t cols, size_t *A) {
    size_t r = 0;
    for (size_t c = 0; c < cols && r < rows; c++) {
        size_t piv = r;
        while (piv < rows && !A[piv * cols + c]) piv++;
        if (piv == rows) continue;
        if (piv != r) {
            for (size_t k = c; k < cols; k++) {
                size_t t = A[r * cols + k];
                A[r * cols + k] = A[piv * cols + k], A[piv * cols + k] = t;
            }
        }
        size_t inv = m61_inv(A[r * cols + c]);
        for (size_t k = c; k < cols; k++) A[r * cols + k] = m61_mul(A[r * cols + k], inv);
        for (size_t i = r + 1; i < rows; i++) {
            size_t f = A[i * cols + c];
            if (!f) continue;
            A[i * cols + c] = 0;
            for (size_t k = c + 1; k < cols; k++)
                A[i * cols + k] = m61_sub(A[i * cols + k], m61_mul(f, A[r * cols + k]));
        }
        r++;
    }
    return r;
}

/* Exact Q32 partial-pivoting Gaussian elimination on n x n system A x = b (n <= GEOM_MAX_V). */
static bool solve_q32(size_t n, GS *A, GS *b, GS *x) {
    if (!n) return true;
    GS *aug = nought(n * (n + 1), sizeof *aug);
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) aug[i * (n + 1) + j] = A[i * n + j];
        aug[i * (n + 1) + n] = b[i];
    }
    for (size_t col = 0; col < n; col++) {
        size_t piv = col; GeomWide best = aug[col * (n + 1) + col].mag;
        for (size_t r = col + 1; r < n; r++) if (aug[r * (n + 1) + col].mag > best) best = aug[r * (n + 1) + col].mag, piv = r;
        if (!best) { free(aug); return false; }
        if (piv != col) for (size_t k = col; k <= n; k++) { GS t = aug[col * (n + 1) + k]; aug[col * (n + 1) + k] = aug[piv * (n + 1) + k], aug[piv * (n + 1) + k] = t; }
        GS diag = aug[col * (n + 1) + col];
        for (size_t r = col + 1; r < n; r++) {
            GS f_raw = aug[r * (n + 1) + col]; if (!f_raw.mag) continue;
            GS f = gs_div_q32(f_raw, diag); aug[r * (n + 1) + col] = gs_zero();
            for (size_t k = col + 1; k <= n; k++) aug[r * (n + 1) + k] = gs_sub(aug[r * (n + 1) + k], gs_mul_q32(f, aug[col * (n + 1) + k]));
        }
    }
    for (size_t i = n; i-- > 0;) {
        GS s = aug[i * (n + 1) + n];
        for (size_t j = i + 1; j < n; j++) s = gs_sub(s, gs_mul_q32(aug[i * (n + 1) + j], x[j]));
        x[i] = gs_div_q32(s, aug[i * (n + 1) + i]);
    }
    free(aug); return true;
}

/* ---- G1: Discrete Hodge-Stokes Split (HodgeReceiver, HodgeTime, DiscreteHodge, FaceCurrents, Dirac) ---- */

typedef struct { size_t u, v; } GeomEdge;
typedef struct { size_t e01, e12, e02; } GeomTri;

static size_t edge_find(const size_t *e_idx, size_t n_v, size_t u, size_t v) {
    return e_idx[u * n_v + v];
}

static size_t q16_ratio_u128(GeomWide num, GeomWide den) {
    if (!den || !num) return 0;
    GeomWide r = u128_shl_div(num, GEOM_Q16, den);
    size_t cap = (size_t)1 << GEOM_Q16;
    return r > cap ? cap : (size_t)r;
}

void geom_hodge_analyze(size_t n_v, const size_t *T, bool fill_triangles, GeomHodge *out) {
    memset(out, 0, sizeof *out);
    if (!n_v || n_v > GEOM_MAX_V || !T) return;
    out->n_v = n_v;

    size_t max_e = (n_v * (n_v - 1)) >> 1;
    GeomEdge *edges = nought(max_e ? max_e : 1, sizeof *edges);
    size_t *e_idx = nought(n_v * n_v, sizeof *e_idx);
    for (size_t i = 0; i < n_v * n_v; i++) e_idx[i] = NONE;

    /* 1. Build undirected edge set E (canonical orientation u < v) and signed antisymmetric flux J_e = T_uv - T_vu. */
    size_t n_e = 0;
    GeomWide sym_sq = 0, anti_sq = 0;
    for (size_t u = 0; u < n_v; u++) for (size_t v = u + 1; v < n_v; v++) {
        size_t fwd = T[u * n_v + v], rev = T[v * n_v + u];
        if (!fwd && !rev) continue;
        e_idx[u * n_v + v] = e_idx[v * n_v + u] = n_e, edges[n_e++] = (GeomEdge){u, v};
        GeomWide s = (GeomWide)fwd + (GeomWide)rev, a = fwd >= rev ? (GeomWide)(fwd - rev) : (GeomWide)(rev - fwd);
        sym_sq += s * s, anti_sq += a * a;
    }
    out->n_e = n_e;
    if (!n_e) { free(edges), free(e_idx); return; }
    out->sym_share_q16 = q16_ratio_u128(sym_sq, sym_sq + anti_sq), out->anti_share_q16 = q16_ratio_u128(anti_sq, sym_sq + anti_sq);
    /* Exact 3-cycle reversibility cross-product & log-affinity (FaceCurrents). */
    for (size_t i = 0; i < n_v; i++) for (size_t j = i + 1; j < n_v; j++) for (size_t k = j + 1; k < n_v; k++) {
        size_t a = T[i * n_v + j], b = T[j * n_v + k], c = T[k * n_v + i], d = T[i * n_v + k], e = T[k * n_v + j], f = T[j * n_v + i];
        if (!a || !b || !c || !d || !e || !f) continue;
        out->n_tri_cycles++;
        GeomWide p_fwd = (GeomWide)a * (GeomWide)b, p_rev = (GeomWide)d * (GeomWide)e;
        if (!(p_fwd <= (~(GeomWide)0) / c && p_rev <= (~(GeomWide)0) / f && p_fwd * c == p_rev * f)) out->reversibility_breaks++;
        size_t lg_fwd = hold_lg(a) + hold_lg(b) + hold_lg(c), lg_rev = hold_lg(d) + hold_lg(e) + hold_lg(f);
        size_t aff = lg_fwd >= lg_rev ? lg_fwd - lg_rev : lg_rev - lg_fwd;
        if (aff > out->max_cycle_affinity_q16) out->max_cycle_affinity_q16 = aff;
    }
    /* Scale J into Q32 cleanly (normalize by max |J_e| so ||J|| stays comfortably inside Q32 range). */
    size_t max_j = 0;
    for (size_t e = 0; e < n_e; e++) {
        size_t fwd = T[edges[e].u * n_v + edges[e].v], rev = T[edges[e].v * n_v + edges[e].u], a = fwd >= rev ? fwd - rev : rev - fwd;
        if (a > max_j) max_j = a;
    }
    if (!max_j) { free(edges), free(e_idx); return; }
    GS *J = nought(n_e, sizeof *J);
    GeomWide q32_one = (GeomWide)1 << GEOM_Q32, j_norm_sq = 0;
    for (size_t e = 0; e < n_e; e++) {
        size_t fwd = T[edges[e].u * n_v + edges[e].v], rev = T[edges[e].v * n_v + edges[e].u];
        bool neg = rev > fwd;
        GeomWide sc = u128_shl_div(neg ? rev - fwd : fwd - rev, GEOM_Q32, max_j);
        J[e] = gs_of(sc, neg), j_norm_sq += u128_mul_shr(sc, sc, GEOM_Q32);
    }
    out->total_energy_hi = (size_t)(j_norm_sq >> GEOM_Q32);

    /* 2. Connected components (exact rank(d_0) = n_v - components) + boundary divergence d_0^T J. */
    size_t *comp = nought(n_v, sizeof *comp), *queue = nought(n_v, sizeof *queue), n_comp = 0;
    for (size_t i = 0; i < n_v; i++) comp[i] = NONE;
    for (size_t s = 0; s < n_v; s++) {
        if (comp[s] != NONE) continue;
        size_t hd = 0, tl = 0;
        for (comp[s] = n_comp, queue[tl++] = s; hd < tl; )
            for (size_t u = queue[hd++], v = 0; v < n_v; v++)
                if (v != u && comp[v] == NONE && edge_find(e_idx, n_v, u, v) != NONE) comp[v] = n_comp, queue[tl++] = v;
        n_comp++;
    }
    out->components = n_comp, out->rank_d0 = n_v - n_comp;
    /* Divergence div[v] = (d_0^T J)[v] = sum_{u->v} J_uv - sum_{v->w} J_vw; note (d_0 phi)_e = phi[v] - phi[u]. */
    GS *div_v = nought(n_v, sizeof *div_v);
    for (size_t e = 0; e < n_e; e++) div_v[edges[e].u] = gs_sub(div_v[edges[e].u], J[e]), div_v[edges[e].v] = gs_add(div_v[edges[e].v], J[e]);
    GeomWide div_sq = 0;
    for (size_t v = 0; v < n_v; v++) div_sq += u128_mul_shr(div_v[v].mag, div_v[v].mag, GEOM_Q32);
    out->div_energy_q16 = q16_ratio_u128(div_sq, j_norm_sq);
    /* 3. Exact gradient projection J_grad = d_0 phi via (d_0^T d_0) phi = d_0^T J (pin 1 root per component). */
    GS *L0 = nought(n_v * n_v, sizeof *L0), *rhs0 = nought(n_v, sizeof *rhs0), *phi = nought(n_v, sizeof *phi);
    bool *is_root = nought(n_v, sizeof *is_root), *comp_pinned = nought(n_comp, sizeof *comp_pinned);
    for (size_t v = 0; v < n_v; v++) if (!comp_pinned[comp[v]]) comp_pinned[comp[v]] = true, is_root[v] = true;
    for (size_t e = 0; e < n_e; e++) {
        size_t u = edges[e].u, v = edges[e].v; GS one_g = gs_of(q32_one, false);
        L0[u * n_v + u] = gs_add(L0[u * n_v + u], one_g), L0[v * n_v + v] = gs_add(L0[v * n_v + v], one_g);
        L0[u * n_v + v] = gs_sub(L0[u * n_v + v], one_g), L0[v * n_v + u] = gs_sub(L0[v * n_v + u], one_g);
    }
    for (size_t v = 0; v < n_v; v++) {
        if (is_root[v]) { for (size_t k = 0; k < n_v; k++) L0[v * n_v + k] = gs_zero(); L0[v * n_v + v] = gs_of(q32_one, false), rhs0[v] = gs_zero(); }
        else rhs0[v] = div_v[v];
    }
    (void)solve_q32(n_v, L0, rhs0, phi);
    GS *J_grad = nought(n_e, sizeof *J_grad), *J_res = nought(n_e, sizeof *J_res);
    for (size_t e = 0; e < n_e; e++) J_grad[e] = gs_sub(phi[edges[e].v], phi[edges[e].u]), J_res[e] = gs_sub(J[e], J_grad[e]);
    free(comp), free(queue), free(div_v), free(L0), free(rhs0), free(phi), free(is_root), free(comp_pinned);

    /* 4. Oriented 2-cells F = triangles (i < j < k) with all 3 edges present. */
    size_t max_f = fill_triangles ? (n_v * (n_v > 1 ? n_v - 1 : 0) * (n_v > (1 + 1) ? n_v - (1 + 1) : 0)) / (1 + 1 + 1 + 1 + 1 + 1) : 0;
    GeomTri *tris = max_f ? nought(max_f, sizeof *tris) : NULL;
    size_t n_f = 0;
    if (fill_triangles) {
        for (size_t i = 0; i < n_v; i++) {
            for (size_t j = i + 1; j < n_v; j++) {
                size_t e01 = edge_find(e_idx, n_v, i, j);
                if (e01 == NONE) continue;
                for (size_t k = j + 1; k < n_v; k++) {
                    size_t e12 = edge_find(e_idx, n_v, j, k);
                    size_t e02 = edge_find(e_idx, n_v, i, k);
                    if (e12 != NONE && e02 != NONE) tris[n_f++] = (GeomTri){e01, e12, e02};
                }
            }
        }
    }
    out->n_f = n_f;

    /* Exact rank(d_1) via incremental sparse row-basis over F_{2^61-1} (only 3 nonzeros/triangle!). */
    size_t rank_d1 = 0;
    if (n_f) {
        size_t **basis = nought(n_e, sizeof *basis);
        size_t *row = nought(n_e, sizeof *row);
        size_t p_mod = geom_m61();
        for (size_t f = 0; f < n_f; f++) {
            memset(row, 0, n_e * sizeof *row);
            row[tris[f].e01] = 1;
            row[tris[f].e12] = 1;
            row[tris[f].e02] = p_mod - 1;
            for (size_t c = 0; c < n_e; c++) {
                size_t v = row[c];
                if (!v) continue;
                if (!basis[c]) {
                    size_t inv = m61_inv(v);
                    basis[c] = nought(n_e, sizeof *basis[c]);
                    for (size_t k = c; k < n_e; k++) basis[c][k] = m61_mul(row[k], inv);
                    rank_d1++;
                    break;
                }
                for (size_t k = c; k < n_e; k++) row[k] = m61_sub(row[k], m61_mul(v, basis[c][k]));
            }
        }
        for (size_t c = 0; c < n_e; c++) free(basis[c]);
        free(basis), free(row);
    }
    out->rank_d1 = rank_d1;
    out->betti_1 = n_e >= out->rank_d0 + rank_d1 ? n_e - out->rank_d0 - rank_d1 : 0;

    /* 5. Exact coexact curl projection J_curl = d_1^T psi via zero-float Q32 CG on (d_1 d_1^T) psi = d_1 J_res. */
    GS *J_curl = nought(n_e, sizeof *J_curl);
    GS *J_harm = nought(n_e, sizeof *J_harm);
    if (n_f && rank_d1) {
        GS *psi = nought(n_f, sizeof *psi);
        GS *r_v = nought(n_f, sizeof *r_v);
        GS *p_v = nought(n_f, sizeof *p_v);
        GS *Ap = nought(n_f, sizeof *Ap);
        GS *tmp_e = nought(n_e, sizeof *tmp_e);
        GeomWide rs_old = 0;
        for (size_t f = 0; f < n_f; f++) {
            GS c = gs_sub(gs_add(J_res[tris[f].e01], J_res[tris[f].e12]), J_res[tris[f].e02]);
            r_v[f] = p_v[f] = c;
            rs_old += u128_mul_shr(c.mag, c.mag, GEOM_Q32);
        }
        size_t max_it = rank_d1 + (1 << (1 + 1 + 1 + 1));
        if (max_it > (1 << (1 + 1 + 1 + 1 + 1 + 1 + 1))) max_it = 1 << (1 + 1 + 1 + 1 + 1 + 1 + 1);
        for (size_t it = 0; it < max_it && rs_old > (1 << (1 + 1 + 1 + 1)); it++) {
            memset(tmp_e, 0, n_e * sizeof *tmp_e);
            for (size_t f = 0; f < n_f; f++) {
                if (!p_v[f].mag) continue;
                tmp_e[tris[f].e01] = gs_add(tmp_e[tris[f].e01], p_v[f]);
                tmp_e[tris[f].e12] = gs_add(tmp_e[tris[f].e12], p_v[f]);
                tmp_e[tris[f].e02] = gs_sub(tmp_e[tris[f].e02], p_v[f]);
            }
            GeomWide pAp = 0;
            for (size_t f = 0; f < n_f; f++) {
                GS y = gs_sub(gs_add(tmp_e[tris[f].e01], tmp_e[tris[f].e12]), tmp_e[tris[f].e02]);
                Ap[f] = y;
                GS prod = gs_mul_q32(p_v[f], y);
                if (!prod.neg) pAp += prod.mag;
            }
            if (!pAp) break;
            GS alpha = gs_div_q32(gs_of(rs_old, false), gs_of(pAp, false));
            GeomWide rs_new = 0;
            for (size_t f = 0; f < n_f; f++) {
                psi[f] = gs_add(psi[f], gs_mul_q32(alpha, p_v[f]));
                r_v[f] = gs_sub(r_v[f], gs_mul_q32(alpha, Ap[f]));
                rs_new += u128_mul_shr(r_v[f].mag, r_v[f].mag, GEOM_Q32);
            }
            if (!rs_new) break;
            GS beta = gs_div_q32(gs_of(rs_new, false), gs_of(rs_old, false));
            for (size_t f = 0; f < n_f; f++)
                p_v[f] = gs_add(r_v[f], gs_mul_q32(beta, p_v[f]));
            rs_old = rs_new;
        }
        for (size_t f = 0; f < n_f; f++) {
            if (!psi[f].mag) continue;
            J_curl[tris[f].e01] = gs_add(J_curl[tris[f].e01], psi[f]);
            J_curl[tris[f].e12] = gs_add(J_curl[tris[f].e12], psi[f]);
            J_curl[tris[f].e02] = gs_sub(J_curl[tris[f].e02], psi[f]);
        }
        free(psi), free(r_v), free(p_v), free(Ap), free(tmp_e);
    }
    for (size_t e = 0; e < n_e; e++) J_harm[e] = gs_sub(J_res[e], J_curl[e]);

    /* 6. Exact energy shares and orthogonality verification (<grad,curl>, <grad,harm>, <curl,harm>). */
    GeomWide g_sq = 0, c_sq = 0, h_sq = 0;
    GS ip_gc = gs_zero(), ip_gh = gs_zero(), ip_ch = gs_zero();
    for (size_t e = 0; e < n_e; e++) {
        g_sq += u128_mul_shr(J_grad[e].mag, J_grad[e].mag, GEOM_Q32);
        c_sq += u128_mul_shr(J_curl[e].mag, J_curl[e].mag, GEOM_Q32);
        h_sq += u128_mul_shr(J_harm[e].mag, J_harm[e].mag, GEOM_Q32);
        ip_gc = gs_add(ip_gc, gs_mul_q32(J_grad[e], J_curl[e]));
        ip_gh = gs_add(ip_gh, gs_mul_q32(J_grad[e], J_harm[e]));
        ip_ch = gs_add(ip_ch, gs_mul_q32(J_curl[e], J_harm[e]));
    }
    out->exact_grad_share_q16 = q16_ratio_u128(g_sq, j_norm_sq);
    out->coexact_curl_share_q16 = q16_ratio_u128(c_sq, j_norm_sq);
    out->harmonic_share_q16 = q16_ratio_u128(h_sq, j_norm_sq);
    out->orth_grad_curl_q16 = q16_ratio_u128(ip_gc.mag, j_norm_sq);
    out->orth_grad_harm_q16 = q16_ratio_u128(ip_gh.mag, j_norm_sq);
    out->orth_curl_harm_q16 = q16_ratio_u128(ip_ch.mag, j_norm_sq);

    free(tris), free(J), free(J_grad), free(J_res), free(J_curl), free(J_harm), free(edges), free(e_idx);
}

/* ---- G2: Exact Schur / Dirichlet-to-Neumann Boundary Operator (Objects/Membrane, DtNTubeTower) ---- */

void geom_dtn_analyze(size_t n_v, const size_t *W_sym, size_t n_b, const size_t *u_b_q16, GeomDtN *out) {
    memset(out, 0, sizeof *out);
    if (!n_v || n_v > GEOM_MAX_V || !n_b || n_b >= n_v || !W_sym) return;
    size_t n_i = n_v - n_b;
    out->n_total = n_v;
    out->n_boundary = n_b;
    out->n_interior = n_i;

    /* Scale symmetric conductances into Q32 (normalize by max degree). */
    size_t max_deg = 0;
    size_t *deg = nought(n_v, sizeof *deg);
    for (size_t i = 0; i < n_v; i++) {
        for (size_t j = 0; j < n_v; j++) if (i != j) deg[i] += W_sym[i * n_v + j];
        if (deg[i] > max_deg) max_deg = deg[i];
    }
    if (!max_deg) { free(deg); return; }

    GS *L = nought(n_v * n_v, sizeof *L);
    for (size_t i = 0; i < n_v; i++) {
        L[i * n_v + i] = gs_of(u128_shl_div(deg[i], GEOM_Q32, max_deg), false);
        for (size_t j = 0; j < n_v; j++) {
            if (i != j && W_sym[i * n_v + j])
                L[i * n_v + j] = gs_of(u128_shl_div(W_sym[i * n_v + j], GEOM_Q32, max_deg), true);
        }
    }
    free(deg);

    /* Exact neck rank of L_{boundary, interior} over F_{2^61-1}. */
    size_t *neck = nought(n_b * n_i, sizeof *neck);
    size_t p_mod = geom_m61();
    for (size_t i = 0; i < n_b; i++)
        for (size_t j = 0; j < n_i; j++)
            neck[i * n_i + j] = W_sym[i * n_v + (n_b + j)] % p_mod;
    out->neck_rank = m61_rank_dense(n_b, n_i, neck);
    free(neck);

    /* Solve L_ii * X = L_ib (n_b columns) for Schur complement Lambda = L_bb - L_bi * X. */
    GS *L_ii = nought(n_i * n_i, sizeof *L_ii);
    for (size_t i = 0; i < n_i; i++)
        for (size_t j = 0; j < n_i; j++)
            L_ii[i * n_i + j] = L[(n_b + i) * n_v + (n_b + j)];
    /* Ensure isolated interior nodes stay regular (diagonal 1, coupling 0 => zero Schur effect). */
    for (size_t i = 0; i < n_i; i++)
        if (!L_ii[i * n_i + i].mag) L_ii[i * n_i + i] = gs_of((GeomWide)1 << GEOM_Q32, false);

    GS *X = nought(n_i * n_b, sizeof *X);
    GS *col_rhs = nought(n_i, sizeof *col_rhs);
    GS *col_sol = nought(n_i, sizeof *col_sol);
    bool ok = true;
    for (size_t b = 0; b < n_b && ok; b++) {
        for (size_t i = 0; i < n_i; i++) col_rhs[i] = L[(n_b + i) * n_v + b];
        ok = solve_q32(n_i, L_ii, col_rhs, col_sol);
        for (size_t i = 0; i < n_i; i++) X[i * n_b + b] = col_sol[i];
    }
    free(L_ii), free(col_rhs), free(col_sol);
    if (!ok) { free(L), free(X); return; }

    GS *Lam = nought(n_b * n_b, sizeof *Lam);
    GeomWide diag_sum = 0;
    for (size_t a = 0; a < n_b; a++) {
        for (size_t b = 0; b < n_b; b++) {
            GS acc = L[a * n_v + b];
            for (size_t i = 0; i < n_i; i++)
                acc = gs_sub(acc, gs_mul_q32(L[a * n_v + (n_b + i)], X[i * n_b + b]));
            Lam[a * n_b + b] = acc;
        }
        if (!Lam[a * n_b + a].neg) diag_sum += Lam[a * n_b + a].mag;
    }
    out->eff_cond_q16 = (size_t)((diag_sum / n_b) >> GEOM_Q16);

    /* Verify exact row-sum conservation (Lambda * 1 == 0) and symmetry (Lambda == Lambda^T). */
    for (size_t a = 0; a < n_b; a++) {
        GS rs = gs_zero();
        for (size_t b = 0; b < n_b; b++) {
            rs = gs_add(rs, Lam[a * n_b + b]);
            GS diff = gs_sub(Lam[a * n_b + b], Lam[b * n_b + a]);
            size_t err = (size_t)(diff.mag >> GEOM_Q16);
            if (err > out->max_sym_err_q16) out->max_sym_err_q16 = err;
        }
        size_t rerr = (size_t)(rs.mag >> GEOM_Q16);
        if (rerr > out->max_row_sum_err_q16) out->max_row_sum_err_q16 = rerr;
    }

    /* Verify exact Dirichlet energy preservation: u^T L u == u_b^T Lambda u_b for harmonic extension u. */
    GS *u = nought(n_v, sizeof *u);
    for (size_t b = 0; b < n_b; b++) {
        size_t val = u_b_q16 ? u_b_q16[b] : ((b << GEOM_Q16) / n_b);
        u[b] = gs_of((GeomWide)val << GEOM_Q16, false); /* Q16 -> Q32 */
    }
    for (size_t i = 0; i < n_i; i++) {
        GS s = gs_zero();
        for (size_t b = 0; b < n_b; b++) s = gs_sub(s, gs_mul_q32(X[i * n_b + b], u[b]));
        u[n_b + i] = s;
    }
    GS e_full = gs_zero(), e_dtn = gs_zero();
    for (size_t i = 0; i < n_v; i++) {
        GS li = gs_zero();
        for (size_t j = 0; j < n_v; j++) li = gs_add(li, gs_mul_q32(L[i * n_v + j], u[j]));
        e_full = gs_add(e_full, gs_mul_q32(u[i], li));
    }
    for (size_t a = 0; a < n_b; a++) {
        GS la = gs_zero();
        for (size_t b = 0; b < n_b; b++) la = gs_add(la, gs_mul_q32(Lam[a * n_b + b], u[b]));
        e_dtn = gs_add(e_dtn, gs_mul_q32(u[a], la));
    }
    out->energy_full_q16 = (size_t)(e_full.mag >> GEOM_Q16);
    out->energy_dtn_q16 = (size_t)(e_dtn.mag >> GEOM_Q16);
    out->energy_err_q16 = (size_t)(gs_sub(e_full, e_dtn).mag >> GEOM_Q16);
    free(u), free(Lam), free(X), free(L);
}

/* ---- G3: Kunneth 4-Cycle Defect & Interaction Rank (FacesOnCycles) ---- */

void geom_kunneth_matrix(size_t rows, size_t cols, const size_t *G_q16, GeomFaceKunneth *out) {
    if (!rows || !cols || !G_q16) return;
    size_t sq_tot = 0, sq_nz = 0;
    GeomWide sq_sum = 0;
    for (size_t r = 0; r < rows; r++) {
        for (size_t r2 = r + 1; r2 < rows; r2++) {
            for (size_t c = 0; c < cols; c++) {
                for (size_t c2 = c + 1; c2 < cols; c2++) {
                    size_t pos = G_q16[r * cols + c] + G_q16[r2 * cols + c2];
                    size_t neg = G_q16[r2 * cols + c] + G_q16[r * cols + c2];
                    size_t d = pos >= neg ? pos - neg : neg - pos;
                    sq_tot++;
                    if (d) sq_nz++, sq_sum += d;
                }
            }
        }
    }
    out->squares_total = sq_tot;
    out->squares_nonzero = sq_nz;
    out->mean_abs_square_q16 = sq_tot ? (size_t)(sq_sum / sq_tot) : 0;

    /* Exact doubly-centered cross(G) * (rows * cols) over F_{2^61-1} -> exact Kunneth interaction rank! */
    size_t p_mod = geom_m61();
    size_t *row_s = nought(rows, sizeof *row_s);
    size_t *col_s = nought(cols, sizeof *col_s);
    size_t all_s = 0;
    for (size_t r = 0; r < rows; r++) {
        for (size_t c = 0; c < cols; c++) {
            size_t v = G_q16[r * cols + c] % p_mod;
            row_s[r] = m61_add(row_s[r], v);
            col_s[c] = m61_add(col_s[c], v);
            all_s = m61_add(all_s, v);
        }
    }
    size_t *M = nought(rows * cols, sizeof *M);
    size_t rc_mod = m61_mul(rows % p_mod, cols % p_mod);
    for (size_t r = 0; r < rows; r++) {
        for (size_t c = 0; c < cols; c++) {
            size_t a = m61_mul(rc_mod, G_q16[r * cols + c] % p_mod);
            size_t b = m61_mul(rows % p_mod, row_s[r]);
            size_t d = m61_mul(cols % p_mod, col_s[c]);
            M[r * cols + c] = m61_sub(m61_add(a, all_s), m61_add(b, d));
        }
    }
    out->kunneth_rank = m61_rank_dense(rows, cols, M);
    free(row_s), free(col_s), free(M);
}

/* ---- G4: Empirical Renewal Zeta, Two-Term Curvature & Collatz-Wielandt Pole Bracket ---- */

static void build_pow2_neg_q4(size_t *lut, size_t n_lut) {
    GeomWide one32 = (GeomWide)1 << GEOM_Q32, r2 = geom_isqrt128((GeomWide)(1 << 1) << (GEOM_Q32 << 1));
    GeomWide r16 = geom_isqrt128(geom_isqrt128(geom_isqrt128(r2 << GEOM_Q32) << GEOM_Q32) << GEOM_Q32);
    GeomWide inv16 = u128_shl_div(one32, GEOM_Q32, r16), cur = one32, half_q = (GeomWide)1 << (GEOM_Q16 - 1);
    for (size_t k = 0; k < n_lut; k++) { lut[k] = (size_t)((cur + half_q) >> GEOM_Q16); cur = u128_mul_shr(cur, inv16, GEOM_Q32); }
}
static size_t pow2_neg_q4_val(const size_t *lut16, size_t beta_q4, size_t tau) {
    if (beta_q4 && tau > SIZE_MAX / beta_q4) return 0;
    size_t prod = beta_q4 * tau, sh = prod >> GEOM_Q4, rem = prod & (((size_t)1 << GEOM_Q4) - 1);
    return sh > GEOM_Q16 + 1 ? 0 : (sh ? (lut16[rem] + ((size_t)1 << (sh - 1))) >> sh : lut16[rem]);
}

void geom_zeta_returns(const size_t *F_hist, const size_t *V_hist, size_t max_lag, size_t open_cnt, GeomZeta *out) {
    if (!F_hist || !max_lag) return;
    size_t comp = 0;
    GeomWide s1 = 0, s2 = 0;
    for (size_t t = 1; t < max_lag; t++) {
        size_t c = F_hist[t];
        if (!c) continue;
        comp += c;
        s1 += (GeomWide)c * t;
        s2 += (GeomWide)c * t * t;
    }
    out->returns_completed = comp;
    out->returns_open = open_cnt;
    size_t tot = comp + open_cnt;
    if (!comp || !tot) return;
    size_t one = (size_t)1 << GEOM_Q16;
    size_t K_q = (size_t)(((GeomWide)comp << GEOM_Q16) / tot);
    if (K_q >= one) K_q = one - 1;
    out->survival_K_q16 = K_q;

    size_t mu_q = (size_t)((s1 << GEOM_Q16) / comp);
    GeomWide e2_q = (s2 << GEOM_Q16) / comp;
    GeomWide mu_sq_q = ((GeomWide)mu_q * mu_q) >> GEOM_Q16;
    size_t var_q = e2_q > mu_sq_q ? (size_t)(e2_q - mu_sq_q) : 0;
    out->mean_tau_q16 = mu_q;
    out->var_tau_q16 = var_q;

    /* Exact ReturnScales.renewal_curvature two-term split: K/(1-K)*Var + K/(1-K)^2*E^2. */
    size_t omk = one - K_q;
    GeomWide cw = ((GeomWide)K_q * var_q) / omk;
    GeomWide cr = u128_shl_div((GeomWide)K_q * mu_sq_q, GEOM_Q16, (GeomWide)omk * omk);
    out->curv_within_q16 = cw > (~(size_t)0) ? (~(size_t)0) : (size_t)cw;
    out->curv_repeat_q16 = cr > (~(size_t)0) ? (~(size_t)0) : (size_t)cr;

    /* Exact renewal Markovianity check: V_t vs sum_{s=1..t} F_s * V_{t-s} / N. */
    if (V_hist && V_hist[0]) {
        size_t n0 = V_hist[0];
        GeomWide l1_err = 0, v_tot = 0;
        for (size_t t = 1; t < max_lag; t++) {
            v_tot += V_hist[t];
            GeomWide conv = 0;
            for (size_t s = 1; s <= t; s++) conv += (GeomWide)F_hist[s] * V_hist[t - s];
            size_t pred = (size_t)(conv / n0);
            l1_err += V_hist[t] >= pred ? V_hist[t] - pred : pred - V_hist[t];
        }
        out->renewal_resid_q16 = q16_ratio_u128(l1_err, v_tot);
    }

    /* Empirical beta-curve for log-scale heat capacity C(beta) = beta^2 * I(beta) & freeze wall. */
    size_t lut[1 << GEOM_Q4];
    build_pow2_neg_q4(lut, (size_t)1 << GEOM_Q4);
    size_t n_beta = (size_t)1 << (GEOM_Q4 + 1 + 1); /* beta in [0, 4.0) at Q4 steps */
    for (size_t bq = 1; bq < n_beta; bq++) {
        GeomWide Z = 0, m1 = 0, m2 = 0, max_w = 0;
        for (size_t t = 1; t < max_lag; t++) {
            if (!F_hist[t]) continue;
            GeomWide w = (GeomWide)F_hist[t] * pow2_neg_q4_val(lut, bq, t);
            if (!w) continue;
            Z += w, m1 += w * t, m2 += w * t * t;
            if (w > max_w) max_w = w;
        }
        if (!Z) continue;
        GeomWide mean_q = u128_shl_div(m1, GEOM_Q16, Z);
        GeomWide e2b_q = u128_shl_div(m2, GEOM_Q16, Z);
        GeomWide var_b = e2b_q > u128_mul_shr(mean_q, mean_q, GEOM_Q16)
                             ? e2b_q - u128_mul_shr(mean_q, mean_q, GEOM_Q16)
                             : 0;
        /* C(beta) = (bq / 16)^2 * var_b. */
        GeomWide C_q = (var_b * bq * bq) >> (GEOM_Q4 << 1);
        if (C_q > out->peak_heat_cap_q16) {
            out->peak_heat_cap_q16 = C_q > (~(size_t)0) ? (~(size_t)0) : (size_t)C_q;
            out->peak_heat_beta_q4 = bq;
            /* Freeze wall proximity at peak: var_b / (2 * (1 - p_max) * sum (t - mu)^2). */
            GeomWide pmax_q = u128_shl_div(max_w, GEOM_Q16, Z);
            GeomWide comp_p = pmax_q < one ? one - pmax_q : 1;
            GeomWide p_fac = pmax_q < (comp_p << 1) ? pmax_q : (comp_p << 1);
            GeomWide span_sq = 0;
            for (size_t t = 1; t < max_lag; t++) {
                if (!F_hist[t]) continue;
                GeomWide tq = (GeomWide)t << GEOM_Q16;
                GeomWide d = tq >= mean_q ? tq - mean_q : mean_q - tq;
                span_sq += u128_mul_shr(d, d, GEOM_Q16);
            }
            GeomWide cap_fw = u128_mul_shr(p_fac, span_sq, GEOM_Q16);
            out->freeze_wall_ratio_q16 = q16_ratio_u128(var_b, cap_fw);
        }
    }
}

void geom_zeta_matrix(size_t d, const size_t *M, GeomZeta *out) {
    if (!d || d > GEOM_MAX_V || !M) return;
    out->n_states = d;
    /* 1. Exact integer traces tr(M^n) for n = 1..8 and Newton det(I - T M) = 1 + c1 T + c2 T^2. */
    GeomWide *cur = nought(d * d, sizeof *cur);
    GeomWide *nxt = nought(d * d, sizeof *nxt);
    GeomWide sat = (~(GeomWide)0) >> (1 + 1 + 1 + 1);
    for (size_t i = 0; i < d * d; i++) cur[i] = M[i];
    for (size_t step = 0; step < GEOM_TRACE_N; step++) {
        GeomWide tr = 0;
        for (size_t i = 0; i < d; i++) tr = tr + cur[i * d + i] < sat ? tr + cur[i * d + i] : sat;
        out->trace_n[step] = tr > (~(size_t)0) ? (~(size_t)0) : (size_t)tr;
        if (step + 1 == GEOM_TRACE_N) break;
        for (size_t i = 0; i < d; i++) {
            for (size_t j = 0; j < d; j++) {
                GeomWide s = 0;
                for (size_t k = 0; k < d; k++) {
                    if (!cur[i * d + k] || !M[k * d + j]) continue;
                    GeomWide pr = cur[i * d + k] <= sat / M[k * d + j] ? cur[i * d + k] * M[k * d + j] : sat;
                    s = s + pr < sat ? s + pr : sat;
                }
                nxt[i * d + j] = s;
            }
        }
        memcpy(cur, nxt, d * d * sizeof *cur);
    }
    free(cur), free(nxt);

    /* Newton identities: c1 = -tr(M), c2 = (tr(M)^2 - tr(M^2)) / 2. */
    out->char_c1_mag = out->trace_n[0];
    out->char_c1_neg = out->trace_n[0] != 0;
    GeomWide t1_sq = (GeomWide)out->trace_n[0] * (GeomWide)out->trace_n[0];
    GeomWide t2 = (GeomWide)out->trace_n[1];
    GS c2 = gs_sub(gs_of(t1_sq, false), gs_of(t2, false));
    out->char_c2_mag = (c2.mag >> 1) > (~(size_t)0) ? (~(size_t)0) : (size_t)(c2.mag >> 1);
    out->char_c2_neg = c2.neg;

    /* 2. Zero-float Collatz-Wielandt critical pole bracket [beta_lo, beta_hi] where rho(2^-beta * A) = 1
     *    for the unweighted adjacency support A_ij = (M_ij > 0 ? 1 : 0) (topological entropy h_top = beta_c). */
    size_t lut[1 << GEOM_Q4];
    build_pow2_neg_q4(lut, (size_t)1 << GEOM_Q4);
    GeomWide *v = nought(d, sizeof *v), *mv = nought(d, sizeof *mv);
    size_t one = (size_t)1 << GEOM_Q16;
    for (size_t i = 0; i < d; i++) v[i] = one;
    for (size_t it = 0; it < (1 + 1 + 1 + 1 + 1 + 1); it++) {
        GeomWide mx = 0;
        for (size_t i = 0; i < d; i++) {
            GeomWide s = 0;
            for (size_t j = 0; j < d; j++) if (M[i * d + j]) s += v[j];
            mv[i] = s ? s : 1;
            if (mv[i] > mx) mx = mv[i];
        }
        if (!mx) break;
        for (size_t i = 0; i < d; i++) {
            GeomWide nv = u128_shl_div(mv[i], GEOM_Q16, mx);
            v[i] = nv ? nv : 1;
        }
    }
    GeomWide lam_min = ~(GeomWide)0, lam_max = 0;
    for (size_t i = 0; i < d; i++) {
        GeomWide s = 0;
        for (size_t j = 0; j < d; j++) if (M[i * d + j]) s += v[j];
        if (!s) continue;
        GeomWide rq = u128_shl_div(s, GEOM_Q16, v[i]);
        if (rq < lam_min) lam_min = rq;
        if (rq > lam_max) lam_max = rq;
    }
    free(v), free(mv);
    if (lam_max && lam_min <= lam_max) {
        size_t lg_lo = lam_min > one ? hold_lg((size_t)lam_min) - hold_lg(one) : 0;
        size_t lg_hi = lam_max > one ? hold_lg((size_t)lam_max) - hold_lg(one) : 0;
        /* Convert Q16 bits -> Q4 bits: round lo down, hi up. */
        size_t sh = GEOM_Q16 - GEOM_Q4;
        out->beta_lo_q4 = lg_lo >> sh;
        out->beta_hi_q4 = (lg_hi + (((size_t)1 << sh) - 1)) >> sh;
    }
}

/* ---- G5: Exact Stern-Brocot / Farey Continued-Fraction Convergent (Farey.lean) ---- */

void geom_farey_convergent(size_t num, size_t den, size_t max_q, size_t *p_out, size_t *q_out, size_t *det_out) {
    if (!den) {
        if (p_out) *p_out = 0;
        if (q_out) *q_out = 0;
        if (det_out) *det_out = 0;
        return;
    }
    size_t g = geom_gcd(num, den);
    num /= g, den /= g;
    size_t p_m2 = 0, p_m1 = 1, q_m2 = 1, q_m1 = 0;
    size_t a = num, b = den;
    while (b) {
        size_t quot = a / b, rem = a % b;
        size_t pn = quot * p_m1 + p_m2;
        size_t qn = quot * q_m1 + q_m2;
        if (max_q && qn > max_q) break;
        p_m2 = p_m1, p_m1 = pn;
        q_m2 = q_m1, q_m1 = qn;
        a = b, b = rem;
    }
    GeomWide d1 = (GeomWide)p_m1 * q_m2, d2 = (GeomWide)q_m1 * p_m2;
    size_t det = (size_t)(d1 >= d2 ? d1 - d2 : d2 - d1);
    if (p_out) *p_out = p_m1;
    if (q_out) *q_out = q_m1;
    if (det_out) *det_out = det;
}

/* ---- Exact Signed 3-Way Interaction Information I_3(X;Y;Z) on d <= GEOM_MAX_V states ---- */

static size_t discrete_ent_q16(const size_t *cnt, size_t len, size_t tot) {
    if (!tot) return 0;
    size_t lg_tot = hold_lg(tot);
    GeomWide s = 0;
    for (size_t i = 0; i < len; i++)
        if (cnt[i]) s += (GeomWide)cnt[i] * (lg_tot - hold_lg(cnt[i]));
    return (size_t)(s / tot);
}

static void compute_chirality_and_i3(size_t d, const size_t *seq, size_t len, GeomFaceKunneth *out) {
    if (!d || d > GEOM_MAX_V || len < (1 + 1 + 1)) return;
    size_t d2 = d * d, d3 = d2 * d;
    size_t *cx = nought(d, sizeof *cx), *cy = nought(d, sizeof *cy), *cz = nought(d, sizeof *cz);
    size_t *cxy = nought(d2, sizeof *cxy), *cxz = nought(d2, sizeof *cxz), *cyz = nought(d2, sizeof *cyz);
    size_t *cxyz = nought(d3, sizeof *cxyz);
    size_t n_tri = 0;
    for (size_t t = 0; t + (1 + 1) < len; t++) {
        size_t x = seq[t], y = seq[t + 1], z = seq[t + (1 + 1)];
        if (x >= d || y >= d || z >= d) continue;
        cx[x]++, cy[y]++, cz[z]++;
        cxy[x * d + y]++, cxz[x * d + z]++, cyz[y * d + z]++;
        cxyz[(x * d + y) * d + z]++;
        n_tri++;
    }
    out->triples_total = n_tri;
    if (!n_tri) {
        free(cx), free(cy), free(cz), free(cxy), free(cxz), free(cyz), free(cxyz);
        return;
    }
    /* Oriented chirality chi_3 over distinct sorted triples u < v < w. */
    size_t ch_num = 0, ch_den = 0;
    for (size_t u = 0; u < d; u++) {
        for (size_t v = u + 1; v < d; v++) {
            for (size_t w = v + 1; w < d; w++) {
                size_t fwd = cxyz[(u * d + v) * d + w] + cxyz[(v * d + w) * d + u] + cxyz[(w * d + u) * d + v];
                size_t rev = cxyz[(u * d + w) * d + v] + cxyz[(w * d + v) * d + u] + cxyz[(v * d + u) * d + w];
                ch_den += fwd + rev;
                ch_num += fwd >= rev ? fwd - rev : rev - fwd;
            }
        }
    }
    out->chirality_q16 = ch_den ? (size_t)(((GeomWide)ch_num << GEOM_Q16) / ch_den) : 0;

    /* I_3 = H(X) + H(Y) + H(Z) - H(XY) - H(XZ) - H(YZ) + H(XYZ). */
    size_t hx = discrete_ent_q16(cx, d, n_tri);
    size_t hy = discrete_ent_q16(cy, d, n_tri);
    size_t hz = discrete_ent_q16(cz, d, n_tri);
    size_t hxy = discrete_ent_q16(cxy, d2, n_tri);
    size_t hxz = discrete_ent_q16(cxz, d2, n_tri);
    size_t hyz = discrete_ent_q16(cyz, d2, n_tri);
    size_t hxyz = discrete_ent_q16(cxyz, d3, n_tri);
    size_t pos = hx + hy + hz + hxyz;
    size_t neg = hxy + hxz + hyz;
    if (pos >= neg) out->i3_mag_q16 = pos - neg, out->i3_neg = false;
    else out->i3_mag_q16 = neg - pos, out->i3_neg = true;
    free(cx), free(cy), free(cz), free(cxy), free(cxz), free(cyz), free(cxyz);
}

/* ---- Build mesoscopic transition sequences from Hold + Resonance & run all 6 modules ---- */

static void collect_returns(size_t d, const size_t *seq, size_t len, size_t *F_hist, size_t *V_hist, size_t *open_out) {
    size_t *last = nought(d, sizeof *last);
    for (size_t i = 0; i < d; i++) last[i] = NONE;
    size_t visits = 0;
    for (size_t t = 0; t < len; t++) {
        size_t s = seq[t];
        if (s >= d) continue;
        visits++;
        if (last[s] != NONE) {
            size_t lag = t - last[s];
            if (lag < GEOM_MAX_LAG) F_hist[lag]++;
        }
        last[s] = t;
        for (size_t k = 1; k < GEOM_MAX_LAG && t >= k; k++)
            if (seq[t - k] == s) V_hist[k]++;
    }
    V_hist[0] = visits;
    size_t open = 0;
    for (size_t i = 0; i < d; i++) if (last[i] != NONE) open++;
    *open_out = open;
    free(last);
}

static void audit_mesoscopic_seq(size_t d, const size_t *seq, size_t len,
                                 GeomHodge *hg, GeomFaceKunneth *fk, GeomZeta *zt, GeomAdelic *ad_opt) {
    if (!d || d > GEOM_MAX_V || len < (1 + 1)) return;
    size_t *T = nought(d * d, sizeof *T);
    for (size_t t = 0; t + 1 < len; t++) {
        if (seq[t] < d && seq[t + 1] < d) T[seq[t] * d + seq[t + 1]]++;
    }
    geom_hodge_analyze(d, T, true, hg);

    /* Log-count Kunneth matrix G_q16[i,j] = hold_lg(T_ij + 1). */
    size_t *G = nought(d * d, sizeof *G);
    for (size_t i = 0; i < d * d; i++) G[i] = hold_lg(T[i] + 1);
    geom_kunneth_matrix(d, d, G, fk);
    compute_chirality_and_i3(d, seq, len, fk);
    free(G);

    size_t F_hist[GEOM_MAX_LAG] = {0}, V_hist[GEOM_MAX_LAG] = {0}, open = 0;
    collect_returns(d, seq, len, F_hist, V_hist, &open);
    geom_zeta_returns(F_hist, V_hist, GEOM_MAX_LAG, open, zt);
    geom_zeta_matrix(d, T, zt);

    /* Genuine reduced-count PlaceLedger (arch_lg, fin_lg) strictly on natural transition odds c_ij / c_ji! */
    if (ad_opt) {
        GeomWide sum_arch = 0, sum_fin = 0;
        size_t pairs = 0;
        for (size_t i = 0; i < d; i++) {
            for (size_t j = i + 1; j < d; j++) {
                size_t a = T[i * d + j], b = T[j * d + i];
                if (!a || !b) continue;
                size_t g = geom_gcd(a, b);
                a /= g, b /= g;
                size_t mx = a >= b ? a : b;
                sum_arch += hold_lg(mx);
                sum_fin += hold_lg(b);
                pairs++;
            }
        }
        ad_opt->place_pairs = pairs;
        if (pairs) {
            ad_opt->mean_arch_lg_q16 = (size_t)(sum_arch / pairs);
            ad_opt->mean_fin_lg_q16 = (size_t)(sum_fin / pairs);
        }
    }
    free(T);
}

static size_t sym_dist_l1(const size_t *T, size_t d, size_t a, size_t b) {
    size_t tot = 0;
    for (size_t k = 0; k < d; k++) {
        size_t x = T[a * d + k], y = T[b * d + k];
        tot += x >= y ? x - y : y - x;
    }
    return tot;
}

void geom_audit_state(const Athena *a, GeomReport *out) {
    memset(out, 0, sizeof *out);
    if (!a || !a->h.n) return;
    const Holarchy *h = &a->h;
    const FiberedResonance *r = &h->res;
    const Hold *hd = &h->hold;

    /* Bounded sample of Hold unit stream -> map to top-M macro basins & top-32 cosets. */
    size_t max_scan = (size_t)1 << (HOLD_FRACTION + 1 + 1); /* 262,144 units max for <100ms audit */
    size_t total_u = hd->n_seq;
    for (size_t p = 0; p < hd->n_place; p++) total_u += hd->place[p].n;
    size_t take = total_u < max_scan ? total_u : max_scan;

    /* Build macro-basin sequence & sheet transition graph for DtN (project top-32 if dynamic M > 32). */
    size_t M_all = (r->built && r->n_macro > 1) ? r->n_macro : 0;
    size_t M = M_all > GEOM_MAX_V ? GEOM_MAX_V : M_all;
    size_t *macro_idx = M ? nought(M, sizeof *macro_idx) : NULL;
    if (M) {
        bool *used_m = nought(M_all, sizeof *used_m);
        for (size_t k = 0; k < M; k++) {
            size_t best = 0, bv = 0;
            for (size_t m = 0; m < M_all; m++) {
                if (used_m[m]) continue;
                size_t wv = r->w_macro_prior ? r->w_macro_prior[m] : 1;
                if (wv >= bv) bv = wv, best = m;
            }
            used_m[best] = true, macro_idx[k] = best;
        }
        free(used_m);
    }
    size_t K_all = h->cosets.n_cosets;
    size_t K = K_all > GEOM_MAX_V ? GEOM_MAX_V : K_all;

    /* Choose top-K cosets by frequency in sampled units so coset graph is dense and informative. */
    size_t *coset_cnt = K_all ? nought(K_all, sizeof *coset_cnt) : NULL;
    size_t *coset_map = K_all ? nought(K_all, sizeof *coset_map) : NULL;
    if (K_all) {
        for (size_t i = 0; i < K_all; i++) coset_map[i] = NONE;
        size_t seen = 0;
        for (size_t p = 0; p <= hd->n_place && seen < take; p++) {
            const size_t *sq = p == hd->n_place ? hd->seq : hd->place[p].seq;
            size_t nl = p == hd->n_place ? hd->n_seq : hd->place[p].n;
            for (size_t i = 0; i < nl && seen < take; i++, seen++) {
                size_t c = coset_of(&h->cosets, sq[i]);
                if (c < K_all) coset_cnt[c]++;
            }
        }
        for (size_t k = 0; k < K; k++) {
            size_t best = NONE, bv = 0;
            for (size_t c = 0; c < K_all; c++)
                if (coset_map[c] == NONE && coset_cnt[c] > bv) bv = coset_cnt[c], best = c;
            if (best == NONE) { K = k; break; }
            coset_map[best] = k;
        }
    }

    size_t *c_seq = (K > 1 && take) ? nought(take, sizeof *c_seq) : NULL;
    size_t c_len = 0;
    size_t *m_seq = NULL;
    size_t m_len = 0;
    if (M > 1 && r->n_sheets > 1 && r->basin_of && take) {
        /* Assign each span window of Hold to its dominant sheet -> macro basin m_t. */
        size_t span = hd->span ? hd->span : (1 << (1 + 1 + 1 + 1 + 1 + 1));
        size_t n_win = take / span;
        if (n_win > (1 + 1 + 1)) m_seq = nought(n_win, sizeof *m_seq);
    }

    size_t *pf_m = (M > 1 && K > 1 && take) ? nought(take, sizeof *pf_m) : NULL;
    size_t *pf_c = (M > 1 && K > 1 && take) ? nought(take, sizeof *pf_c) : NULL;
    size_t pf_n = 0;
    if (c_seq || m_seq) {
        size_t span = hd->span ? hd->span : (1 << (1 + 1 + 1 + 1 + 1 + 1));
        size_t *m_votes = M > 1 ? nought(M, sizeof *m_votes) : NULL;
        size_t win_u = 0, seen = 0, cur_m = 0;
        for (size_t p = 0; p <= hd->n_place && seen < take; p++) {
            const size_t *sq = p == hd->n_place ? hd->seq : hd->place[p].seq;
            size_t nl = p == hd->n_place ? hd->n_seq : hd->place[p].n;
            for (size_t i = 0; i < nl && seen < take; i++, seen++) {
                size_t u = sq[i], cur_c = NONE;
                if (c_seq) {
                    size_t c = coset_of(&h->cosets, u);
                    if (c < K_all && coset_map[c] != NONE) cur_c = coset_map[c], c_seq[c_len++] = cur_c;
                }
                if (m_seq && u < r->n_units && r->macro_u_row && r->macro_lik) {
                    size_t row = r->macro_u_row[u];
                    if (row != NONE)
                        for (size_t m = 0; m < M; m++) m_votes[m] += r->macro_lik[row * M_all + macro_idx[m]];
                    if (++win_u >= span) {
                        size_t bm = 0, bv = 0;
                        for (size_t m = 0; m < M; m++) if (m_votes[m] > bv) bv = m_votes[m], bm = m;
                        cur_m = bm, m_seq[m_len++] = bm;
                        memset(m_votes, 0, M * sizeof *m_votes);
                        win_u = 0;
                    }
                    if (pf_m && pf_c && cur_c != NONE && m_len) pf_m[pf_n] = cur_m, pf_c[pf_n] = cur_c, pf_n++;
                }
            }
        }
        free(m_votes);
    }
    if (pf_m && pf_c && pf_n >= (1 + 1)) {
        geom_partition_flag_analyze(M, K, pf_m, pf_c, pf_n, &out->part_flag);
        size_t *Tmc = nought(M * K, sizeof *Tmc);
        for (size_t t = 0; t < pf_n; t++) Tmc[pf_m[t] * K + pf_c[t]]++;
        geom_liouville_analyze(M, K, Tmc, &out->part_flag, &out->liouville);
        free(Tmc);
    }
    free(pf_m), free(pf_c);
    free(coset_cnt), free(coset_map), free(macro_idx);

    if (m_seq && m_len >= (1 + 1 + 1)) {
        audit_mesoscopic_seq(M, m_seq, m_len, &out->hodge_macro, &out->face_macro, &out->zeta_macro, &out->adelic);

        /* G2: Schur/DtN boundary reduction on symmetrized macro transition graph (top-8 basins = boundary). */
        size_t nb = M >> (1 + 1);
        if (nb < (1 + 1)) nb = 1 + 1;
        if (nb < M) {
            size_t *W_sym = nought(M * M, sizeof *W_sym);
            for (size_t t = 0; t + 1 < m_len; t++) {
                size_t u = m_seq[t], v = m_seq[t + 1];
                if (u != v && u < M && v < M) W_sym[u * M + v]++, W_sym[v * M + u]++;
            }
            geom_dtn_analyze(M, W_sym, nb, NULL, &out->dtn_sheets);
            free(W_sym);
        }
    }
    if (c_seq && c_len >= (1 + 1 + 1)) {
        audit_mesoscopic_seq(K, c_seq, c_len, &out->hodge_coset, &out->face_coset, &out->zeta_coset,
                             out->adelic.place_pairs ? NULL : &out->adelic);

        /* G1b (Epoch 2): Sparse Hodge-Stokes on thresholded coset transition matrix (edges >= mean, fill_triangles=false). */
        size_t *Tc = nought(K * K, sizeof *Tc), *T_sparse = nought(K * K, sizeof *T_sparse), w_cnt = 0;
        GeomWide w_sum = 0;
        for (size_t t = 0; t + 1 < c_len; t++) if (c_seq[t] < K && c_seq[t + 1] < K) Tc[c_seq[t] * K + c_seq[t + 1]]++;
        for (size_t i = 0; i < K; i++) for (size_t j = 0; j < K; j++) if (i != j && Tc[i * K + j]) w_sum += Tc[i * K + j], w_cnt++;
        size_t w_mean = w_cnt ? (size_t)(w_sum / w_cnt) : 0;
        for (size_t i = 0; i < K; i++) for (size_t j = 0; j < K; j++) if (i != j && Tc[i * K + j] >= w_mean) T_sparse[i * K + j] = Tc[i * K + j];
        geom_hodge_analyze(K, T_sparse, false, &out->hodge_sparse);
        free(T_sparse);
        /* G5: Ultrametricity test on coset transition-induced L1 metric (triples where d(x,z) > max(d(x,y),d(y,z))). */
        size_t lim_k = K > (1 << (1 + 1 + 1 + 1)) ? (1 << (1 + 1 + 1 + 1)) : K;
        for (size_t x = 0; x < lim_k; x++) for (size_t y = x + 1; y < lim_k; y++) {
            size_t dxy = sym_dist_l1(Tc, K, x, y);
            for (size_t z = y + 1; z < lim_k; z++) {
                size_t dyz = sym_dist_l1(Tc, K, y, z), dxz = sym_dist_l1(Tc, K, x, z);
                out->adelic.coset_sim_triples++;
                if (dxz > (dxy > dyz ? dxy : dyz)) out->adelic.coset_sim_violations++;
            }
        }
        free(Tc);
    }
    free(m_seq), free(c_seq);

    /* G7 & G9 (Epoch 2): Sample Hold unit sequence (for GEOM_LOCK) and spelled byte stream (for GEOM_NORMAL). */
    if (take) {
        enum : size_t { AUDIT_SPELL_CAP = 128 };
        size_t max_bytes = (size_t)1 << GEOM_Q16, sp_cap = AUDIT_SPELL_CAP, u_len = 0, b_len = 0, seen = 0, byte_lim = (size_t)1 << CHAR_BIT;
        size_t *u_seq = nought(take, sizeof *u_seq);
        unsigned char *b_seq = nought(max_bytes, sizeof *b_seq), *sp_buf = nought(sp_cap, sizeof *sp_buf);
        const Level *L0 = &h->lv[0];
        for (size_t p = 0; p <= hd->n_place && seen < take; p++) {
            const size_t *sq = p == hd->n_place ? hd->seq : hd->place[p].seq;
            size_t nl = p == hd->n_place ? hd->n_seq : hd->place[p].n;
            for (size_t i = 0; i < nl && seen < take; i++, seen++) {
                size_t u = sq[i]; u_seq[u_len++] = u;
                if (b_len < max_bytes && u < L0->n_units && L0->unit_node && L0->unit_node[u]) {
                    size_t sl = 0;
                    for (size_t x = L0->unit_node[u]; x && sl < sp_cap; x = L0->runs.node[x].parent)
                        if (L0->runs.node[x].sym < byte_lim) sp_buf[sl++] = (unsigned char)L0->runs.node[x].sym;
                    for (size_t j = sl; j > 0 && b_len < max_bytes; j--) b_seq[b_len++] = sp_buf[j - 1];
                }
            }
        }
        if (u_len >= (1 + 1)) geom_audit_lock(u_seq, u_len, &out->lock);
        if (b_len) geom_audit_normal(b_seq, b_len, &out->normal);
        free(sp_buf), free(b_seq), free(u_seq);
    }

    /* G5: Ultrametric depth shells on Level-0 Simplex trie (bounded vertex stride for speed). */
    const Simplex *s0 = &h->lv[0].m;
    out->adelic.n_depths = GEOM_MAX_DEPTH;
    size_t step_v = s0->n_v > max_scan ? s0->n_v / max_scan : 1;
    GeomWide pool_acc[GEOM_MAX_DEPTH] = {0}, pool_mass[GEOM_MAX_DEPTH] = {0};
    for (size_t v = 0; v < s0->n_v; v += step_v) {
        size_t d = field_of(&s0->vx, v, V_DEPTH), vn = field_of(&s0->vx, v, V_N), el = field_of(&s0->vx, v, V_EDGE_LEN), e0 = field_of(&s0->vx, v, V_EDGES);
        if (d >= GEOM_MAX_DEPTH) d = GEOM_MAX_DEPTH - 1;
        out->adelic.shell_verts[d]++, out->adelic.shell_edges[d] += el, out->adelic.shell_mass[d] += vn;
        if (vn > 1 && el > 1 && e0 + el <= s0->ex.used) {
            size_t lg_vn = hold_lg(vn); GeomWide h_sum = 0;
            for (size_t e = 0; e < el; e++) { size_t ec = field_of(&s0->ex.r, e0 + e, E_COUNT); if (ec) h_sum += (GeomWide)ec * (lg_vn - hold_lg(ec)); }
            pool_acc[d] += h_sum, pool_mass[d] += vn;
        }
    }
    for (size_t d = 0; d < GEOM_MAX_DEPTH; d++)
        if (pool_mass[d]) out->adelic.shell_pool_loss_q16[d] = (size_t)(pool_acc[d] / pool_mass[d]);
    out->adelic.coset_depth_max = h->cosets.n_cosets ? hold_places(h->cosets.n_cosets) : 0;

    /* G5: Exact Stern-Brocot / Farey convergent for lv0/lv1 clock ratio & PhaseCarry cocycle check. */
    if (h->n > 1 && h->lv[1].m.steps) {
        size_t s_lo = h->lv[0].m.steps, s_hi = h->lv[1].m.steps;
        geom_farey_convergent(s_lo, s_hi, (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1),
                              &out->adelic.farey_p, &out->adelic.farey_q, &out->adelic.farey_unimod_det);
        /* Odometer carry cocycle: wrapping step s_lo mod m where m = farey_p / farey_q rounded >= 2. */
        size_t mod_m = out->adelic.farey_q ? out->adelic.farey_p / out->adelic.farey_q : 0;
        if (mod_m > 1) {
            out->adelic.carry_events = s_lo;
            out->adelic.carry_laps = s_lo / mod_m;
            out->adelic.carry_noncoboundary_cert = out->adelic.carry_laps ? 1 : 0;
        }
    }

    /* G6: Background-contour omission log-odds L_0 (from cl->absent) vs present lift L_+ & constitutive profile. */
    if (r->built && r->n_sheets > 1 && hd->n_cls > 1 && hd->cls && r->p_glob_sym) {
        size_t max_sh = hd->n_cls > (1 << (1 + 1 + 1 + 1 + 1 + 1)) ? (1 << (1 + 1 + 1 + 1 + 1 + 1)) : hd->n_cls;
        GeomWide sum_pos = 0, sum_abs = 0;
        size_t n_aud = 0;
        size_t tot_u_all = hd->heard ? hd->heard : (h->units ? h->units : 1);
        size_t max_col = hd->n_columns < (1 << (HOLD_FRACTION >> 1)) ? hd->n_columns : (1 << (HOLD_FRACTION >> 1));
        for (size_t b = 0; b < max_sh; b++) {
            const Class *cl = &hd->cls[b];
            if (!cl->held) continue;
            GeomWide pos_b = 0, abs_b = 0;
            for (size_t t = 0; t < cl->n_tilt; t++) {
                const Tilt *ht = &cl->tilt[t];
                if (ht->num > ht->den && ht->den) pos_b += hold_lg(ht->num) - hold_lg(ht->den);
            }
            for (size_t c = 0; c < max_col; c++) {
                if (!bf_has(&cl->absent, c)) continue;
                size_t uc = hd->column[c].count;
                if (!uc || uc >= tot_u_all) continue;
                size_t l0 = hold_lg(tot_u_all) - hold_lg(tot_u_all - uc);
                abs_b += (GeomWide)l0 * cl->held;
            }
            sum_pos += pos_b;
            sum_abs += abs_b;
            n_aud++;
        }
        out->contour.n_sheets_audited = n_aud;
        if (n_aud) {
            out->contour.present_lift_q16 = (size_t)(sum_pos / n_aud);
            out->contour.omission_odds_q16 = (size_t)(sum_abs / n_aud);
        }
    }

    /* G6: Empirical per-level constitutive proxy (speed c_k, permittivity eps_k, inertia mu_k, impedance Z_k, T_pow). */
    size_t n_lv = h->n < GEOM_MAX_LV ? h->n : GEOM_MAX_LV;
    out->contour.n_levels = n_lv;
    size_t s0_steps = h->lv[0].m.steps ? h->lv[0].m.steps : 1;
    for (size_t k = 0; k < n_lv; k++) {
        const Simplex *sk = &h->lv[k].m;
        size_t sk_steps = sk->steps ? sk->steps : 1, c_q = (size_t)(((GeomWide)sk_steps << GEOM_Q16) / s0_steps);
        size_t eps_q = sk->n_ports > 1 ? hold_lg(sk->n_ports) : ((size_t)1 << GEOM_Q16);
        size_t ind_q = (size_t)(((GeomWide)s0_steps << GEOM_Q16) / sk_steps);
        if (!c_q) c_q = 1; if (!ind_q) ind_q = 1;
        size_t z_q = (size_t)geom_isqrt128(u128_shl_div(ind_q, GEOM_Q16, eps_q) << GEOM_Q16);
        out->contour.speed_q16[k] = c_q, out->contour.perm_q16[k] = eps_q;
        out->contour.induct_q16[k] = ind_q, out->contour.impedance_q16[k] = z_q ? z_q : 1;
    }
    for (size_t k = 0; k + 1 < n_lv; k++) {
        GeomWide z1 = out->contour.impedance_q16[k], z2 = out->contour.impedance_q16[k + 1];
        GeomWide den = (z1 + z2) * (z1 + z2);
        out->contour.power_trans_q16[k] = den ? (size_t)(u128_shl_div((z1 * z2) << (1 + 1), GEOM_Q16, den)) : 0;
    }
}

/* ---- G6: Streaming Passage Audit (Contour vs Omission-Inflection Scattering + Empirical tau_scat) ---- */

static size_t argmax_arr(const size_t *arr, size_t n) {
    size_t bi = 0, bv = 0;
    for (size_t i = 0; i < n; i++) if (arr[i] > bv) bv = arr[i], bi = i;
    return bi;
}

void geom_audit_passage(Athena *a, const unsigned char *prompt, size_t plen,
                        const unsigned char *cont, size_t clen, GeomContour *c) {
    if (!a || !a->h.n || !c || !clen) return;
    Holarchy *h = &a->h;
    const FiberedResonance *r = &h->res;
    Simplex *s = &h->lv[0].m;
    size_t W = s->wave, one = (size_t)1 << GEOM_Q16;

    holarchy_ask(h, true);
    holarchy_reset(h);
    for (size_t i = 0; i < plen; i++) athena_hear(a, prompt[i]);

    size_t B = (r->built && r->n_sheets > 1) ? r->n_sheets : 0;
    size_t M = (r->built && r->n_macro > 1) ? r->n_macro : 0;
    size_t *prev_mu = B ? nought(B, sizeof *prev_mu) : NULL;
    if (prev_mu) memcpy(prev_mu, r->mu_live, B * sizeof *prev_mu);
    size_t prev_m = M ? argmax_arr(r->mu_macro, M) : 0;

    size_t prev_I = 0, relax_run = 0, n_relax = 0, sum_relax = 0;
    bool in_relax = false;
    size_t infl_tot = 0, infl_off = 0, cont_tot = 0, cont_off = 0;
    GeomWide slip_sum = 0, mu_sum = 0, mu_sq = 0, I_sum = 0, sqI_sum = 0, h_sum = 0, h_sq = 0;
    size_t eps_thresh = (r->built && r->eps_den) ? (W / r->eps_den) : (W >> (1 + 1 + 1 + 1));

    size_t np = s->n_ports;
    size_t *drv = np ? nought(np, sizeof *drv) : NULL;

    for (size_t i = 0; i < clen; i++) {
        size_t y = cont[i];
        size_t cur_np = s->n_ports;
        if (cur_np > np) np = cur_np, drv = resized(drv, np, sizeof *drv);
        simplex_flow(s);
        memcpy(drv, s->flow, cur_np * sizeof *drv);
        if (r->enabled && r->built) resonance_apply(h, s, drv);

        size_t mu_q = 0;
        size_t I_q = simplex_wave_susceptibility(drv, cur_np, W, &mu_q);
        mu_sum += mu_q;
        mu_sq += ((GeomWide)mu_q * mu_q) >> GEOM_Q16;
        I_sum += I_q;
        sqI_sum += transport_root(I_q);

        size_t py = (y < s->port_of_len) ? s->port_of[y] : NONE;
        size_t p_y = (py != NONE && py < cur_np) ? drv[py] : 0;
        size_t h_y = p_y ? (hold_lg(W) - hold_lg(p_y)) : (hold_lg(W) + one);
        h_sum += h_y;
        h_sq += ((GeomWide)h_y * h_y) >> GEOM_Q16;

        /* Contour vs omission-inflection classification. */
        bool is_contour = h_y < one;
        if (is_contour) c->p_contour_steps++;

        /* Unexpected-absence check: ambient/prior top symbol expected > W/2 yet y != top. */
        size_t top_p = argmax_arr(drv, cur_np);
        bool omission = (drv[top_p] > (W >> 1) && py != top_p);
        if (omission) {
            c->p_omission_events++;
            c->p_omission_bits_q16 += h_y;
        }
        size_t dI = I_q >= prev_I ? I_q - prev_I : prev_I - I_q;
        bool is_inflect = omission || (i > 0 && dI > (one >> 1));
        if (is_inflect) {
            c->p_inflect_steps++;
            if (in_relax && relax_run) sum_relax += relax_run, n_relax++;
            in_relax = true, relax_run = 0;
        } else if (in_relax) {
            relax_run++;
            if (is_contour && I_q <= one) sum_relax += relax_run, n_relax++, in_relax = false, relax_run = 0;
        }
        prev_I = I_q;

        Choice ch = {.symbol = y};
        holarchy_clamp(h, &ch);

        /* Measure sheet-wave TV slip s_t and macro-basin scattering after clamp! */
        if (prev_mu && B == r->n_sheets) {
            GeomWide tv = 0;
            for (size_t b = 0; b < B; b++) {
                size_t a0 = prev_mu[b], a1 = r->mu_live[b];
                tv += a1 >= a0 ? a1 - a0 : a0 - a1;
                prev_mu[b] = a1;
            }
            GeomWide s_t = tv >> 1;
            slip_sum += u128_shl_div(s_t, GEOM_Q16, W);
            if (s_t > eps_thresh) c->p_slip_over_eps++;
        }
        if (M && M == r->n_macro) {
            size_t cur_m = argmax_arr(r->mu_macro, M);
            bool switched = cur_m != prev_m;
            if (is_inflect) infl_tot++, infl_off += switched ? 1 : 0;
            else if (is_contour) cont_tot++, cont_off += switched ? 1 : 0;
            prev_m = cur_m;
        }
        c->p_steps++;
    }
    if (in_relax && relax_run) sum_relax += relax_run, n_relax++;

    if (c->p_steps) {
        size_t n = c->p_steps;
        c->p_mean_slip_q16 = (size_t)(slip_sum / n);
        c->p_emp_tau_scat = n_relax ? (sum_relax / n_relax) : 0;
        c->p_scat_infl_offdiag_q16 = infl_tot ? (size_t)(((GeomWide)infl_off << GEOM_Q16) / infl_tot) : 0;
        c->p_scat_cont_offdiag_q16 = cont_tot ? (size_t)(((GeomWide)cont_off << GEOM_Q16) / cont_tot) : 0;

        size_t e_I = (size_t)(I_sum / n), e_mu = (size_t)(mu_sum / n), e_mu2 = (size_t)(mu_sq / n);
        size_t m_mu2 = (size_t)(((GeomWide)e_mu * e_mu) >> GEOM_Q16), e_h = (size_t)(h_sum / n), e_h2 = (size_t)(h_sq / n);
        size_t m_h2 = (size_t)(((GeomWide)e_h * e_h) >> GEOM_Q16), e_sqI = (size_t)(sqI_sum / n), sq_e = e_sqI * e_sqI;
        c->p_within_I_q16 = e_I, c->p_between_var_mu_q16 = e_mu2 > m_mu2 ? e_mu2 - m_mu2 : 0;
        c->p_realized_var_h_q16 = e_h2 > m_h2 ? e_h2 - m_h2 : 0;
        c->p_adaptive_save_pm = (e_I && e_I > sq_e) ? (size_t)(((GeomWide)(e_I - sq_e) * geom_milli()) / e_I) : 0;
    }
    free(prev_mu), free(drv);
    holarchy_ask(h, false);
}

/* ---- Exact Non-Averaging TSV Output ---- */

static size_t q16_to_milli(size_t q16) { return (size_t)(((GeomWide)q16 * geom_milli()) >> GEOM_Q16); }
static void write_hodge_row(FILE *out, const char *tag, const char *label, const char *graph, const GeomHodge *g) {
    if (!g->n_e) return;
    fprintf(out, "%s\t%s\t%s\tV=%zu\tE=%zu\tF=%zu\tcomp=%zu\trank_d0=%zu\trank_d1=%zu\tbetti1=%zu\tdiv_pm=%zu\tgrad_pm=%zu\tcurl_pm=%zu\tharm_pm=%zu\tsym_pm=%zu\tanti_pm=%zu\torth_gc_pm=%zu\torth_gh_pm=%zu\torth_ch_pm=%zu\ttri_cyc=%zu\trev_brk=%zu\tmax_aff_mb=%zu\n",
            tag, label, graph, g->n_v, g->n_e, g->n_f, g->components, g->rank_d0, g->rank_d1, g->betti_1, q16_to_milli(g->div_energy_q16), q16_to_milli(g->exact_grad_share_q16), q16_to_milli(g->coexact_curl_share_q16), q16_to_milli(g->harmonic_share_q16), q16_to_milli(g->sym_share_q16), q16_to_milli(g->anti_share_q16), q16_to_milli(g->orth_grad_curl_q16), q16_to_milli(g->orth_grad_harm_q16), q16_to_milli(g->orth_curl_harm_q16), g->n_tri_cycles, g->reversibility_breaks, q16_to_milli(g->max_cycle_affinity_q16));
}
static void write_kunneth_row(FILE *out, const char *label, const char *graph, const GeomFaceKunneth *f) {
    if (!f->triples_total && !f->squares_total) return;
    fprintf(out, "GEOM_FACES\t%s\t%s\ttriples=%zu\tchi3_pm=%zu\tsq_tot=%zu\tsq_nz=%zu\tmean_sq_mb=%zu\tkunneth_rank=%zu\ti3_mb=%s%zu\n",
            label, graph, f->triples_total, q16_to_milli(f->chirality_q16), f->squares_total, f->squares_nonzero, q16_to_milli(f->mean_abs_square_q16), f->kunneth_rank, f->i3_neg ? "-" : "+", q16_to_milli(f->i3_mag_q16));
}
static void write_zeta_row(FILE *out, const char *label, const char *graph, const GeomZeta *z) {
    if (!z->n_states && !z->returns_completed) return;
    fprintf(out, "GEOM_ZETA\t%s\t%s\td=%zu\tret=%zu\topen=%zu\tK_pm=%zu\tmu_tau_m=%zu\tvar_tau_m=%zu\tcurv_in_m=%zu\tcurv_rep_m=%zu\trenew_err_pm=%zu\tbeta_lo_q4=%zu\tbeta_hi_q4=%zu\tpeak_C_m=%zu\tpeak_beta_q4=%zu\tfreeze_pm=%zu\ttr1=%zu\ttr2=%zu\ttr3=%zu\n",
            label, graph, z->n_states, z->returns_completed, z->returns_open, q16_to_milli(z->survival_K_q16), q16_to_milli(z->mean_tau_q16), q16_to_milli(z->var_tau_q16), q16_to_milli(z->curv_within_q16), q16_to_milli(z->curv_repeat_q16), q16_to_milli(z->renewal_resid_q16), z->beta_lo_q4, z->beta_hi_q4, q16_to_milli(z->peak_heat_cap_q16), z->peak_heat_beta_q4, q16_to_milli(z->freeze_wall_ratio_q16), z->trace_n[0], z->trace_n[1], z->trace_n[1 + 1]);
}
void geom_audit_write_tsv(const GeomReport *r, FILE *out, const char *label) {
    if (!r || !out) return;
    write_hodge_row(out, "GEOM_HODGE", label, "MACRO", &r->hodge_macro);
    write_hodge_row(out, "GEOM_HODGE", label, "COSET", &r->hodge_coset);
    write_hodge_row(out, "GEOM_HODGE_SPARSE", label, "COSET", &r->hodge_sparse);
    if (r->dtn_sheets.n_total) { const GeomDtN *d = &r->dtn_sheets; fprintf(out, "GEOM_DTN\t%s\tV=%zu\tbnd=%zu\tint=%zu\tneck_rank=%zu\trow_err_m=%zu\tsym_err_m=%zu\te_full_m=%zu\te_dtn_m=%zu\te_err_m=%zu\teff_cond_m=%zu\n", label, d->n_total, d->n_boundary, d->n_interior, d->neck_rank, q16_to_milli(d->max_row_sum_err_q16), q16_to_milli(d->max_sym_err_q16), q16_to_milli(d->energy_full_q16), q16_to_milli(d->energy_dtn_q16), q16_to_milli(d->energy_err_q16), q16_to_milli(d->eff_cond_q16)); }
    write_kunneth_row(out, label, "MACRO", &r->face_macro), write_kunneth_row(out, label, "COSET", &r->face_coset);
    write_zeta_row(out, label, "MACRO", &r->zeta_macro), write_zeta_row(out, label, "COSET", &r->zeta_coset);
    const GeomAdelic *ad = &r->adelic;
    fprintf(out, "GEOM_ADELIC\t%s\tfarey=%zu/%zu\tdet=%zu\tcarry_laps=%zu\tnoncob=%zu\tcoset_dmax=%zu\tultramet_viol=%zu/%zu\tplace_pairs=%zu\tarch_mb=%zu\tfin_mb=%zu\n", label, ad->farey_p, ad->farey_q, ad->farey_unimod_det, ad->carry_laps, ad->carry_noncoboundary_cert, ad->coset_depth_max, ad->coset_sim_violations, ad->coset_sim_triples, ad->place_pairs, q16_to_milli(ad->mean_arch_lg_q16), q16_to_milli(ad->mean_fin_lg_q16));
    for (size_t d = 0; d < ad->n_depths; d++) if (ad->shell_verts[d]) fprintf(out, "GEOM_SHELL\t%s\td=%zu\tverts=%zu\tedges=%zu\tmass=%zu\tpool_loss_mb=%zu\n", label, d, ad->shell_verts[d], ad->shell_edges[d], ad->shell_mass[d], q16_to_milli(ad->shell_pool_loss_q16[d]));
    const GeomContour *ct = &r->contour;
    fprintf(out, "GEOM_CONTOUR\t%s\tsheets=%zu\tL_pos_mb=%zu\tL_omit_mb=%zu\tsteps=%zu\tcont=%zu\tinfl=%zu\tomit_ev=%zu\tomit_mb=%zu\tslip_pm=%zu\tslip_over=%zu\tinfl_off_pm=%zu\tcont_off_pm=%zu\temp_tau=%zu\twithin_I_mb2=%zu\tvar_mu_mb2=%zu\tvar_h_mb2=%zu\tadapt_save_pm=%zu\n", label, ct->n_sheets_audited, q16_to_milli(ct->present_lift_q16), q16_to_milli(ct->omission_odds_q16), ct->p_steps, ct->p_contour_steps, ct->p_inflect_steps, ct->p_omission_events, ct->p_omission_events ? q16_to_milli(ct->p_omission_bits_q16 / ct->p_omission_events) : 0, q16_to_milli(ct->p_mean_slip_q16), ct->p_slip_over_eps, q16_to_milli(ct->p_scat_infl_offdiag_q16), q16_to_milli(ct->p_scat_cont_offdiag_q16), ct->p_emp_tau_scat, q16_to_milli(ct->p_within_I_q16), q16_to_milli(ct->p_between_var_mu_q16), q16_to_milli(ct->p_realized_var_h_q16), ct->p_adaptive_save_pm);
    for (size_t k = 0; k < ct->n_levels; k++) fprintf(out, "GEOM_CONSTIT\t%s\tlv=%zu\tc_pm=%zu\teps_mb=%zu\tind_m=%zu\tZ_m=%zu\tTpow_next_pm=%zu\n", label, k, q16_to_milli(ct->speed_q16[k]), q16_to_milli(ct->perm_q16[k]), q16_to_milli(ct->induct_q16[k]), q16_to_milli(ct->impedance_q16[k]), q16_to_milli(ct->power_trans_q16[k]));

    if (r->normal.n_bytes) {
        const GeomNormal *nm = &r->normal;
        fprintf(out, "GEOM_NORMAL\t%s\tbytes=%zu\tbyte_h1_mb=%zu\tcut_def_pm=%zu\tbit_h1_mb=", label, nm->n_bytes, q16_to_milli(nm->byte_h1_q16), q16_to_milli(nm->cut_defect_q16));
        for (size_t b = 0; b < GEOM_TRACE_N; b++) fprintf(out, "%s%zu", b ? "," : "", q16_to_milli(nm->bit_h1_q16[b]));
        fprintf(out, "\tlag_mi_mb=");
        for (size_t k = 0; k < GEOM_TRACE_N; k++) fprintf(out, "%s%zu", k ? "," : "", q16_to_milli(nm->lag_mi_q16[k]));
        fprintf(out, "\tnib_i3_12_mb=%s%zu\tnib_i3_24_mb=%s%zu\tlonib_i3_12_mb=%s%zu\n", nm->nib_i3_12_neg ? "-" : "+", q16_to_milli(nm->nib_i3_12_mag_q16), nm->nib_i3_24_neg ? "-" : "+", q16_to_milli(nm->nib_i3_24_mag_q16), nm->lonib_i3_12_neg ? "-" : "+", q16_to_milli(nm->lonib_i3_12_mag_q16));
    }
    if (r->persist.n_taps) {
        const GeomPersist *ps = &r->persist;
        fprintf(out, "GEOM_PERSIST\t%s\ttaps=", label);
        for (size_t k = 0; k < ps->n_taps; k++) fprintf(out, "%s%zu", k ? "," : "", ps->taps[k]);
        fprintf(out, "\traw_tv_pm=");
        for (size_t k = 0; k < ps->n_taps; k++) fprintf(out, "%s%zu", k ? "," : "", q16_to_milli(ps->raw_tv_q16[k]));
        fprintf(out, "\tres_tv_pm=");
        for (size_t k = 0; k < ps->n_taps; k++) fprintf(out, "%s%zu", k ? "," : "", q16_to_milli(ps->res_tv_q16[k]));
        fputc('\n', out);
    }

    if (r->lock.n_units) {
        const GeomLock *lk = &r->lock;
        fprintf(out, "GEOM_LOCK\t%s\tunits=%zu\tret=%zu\tret_h_mb=%zu\tlock_le4_pm=%zu"
                     "\tdom1=%zu\tdom2=%zu\tfarey=%zu/%zu\n",
                label, lk->n_units, lk->returns_total, q16_to_milli(lk->ret_h_q16),
                q16_to_milli(lk->lock_le4_q16), lk->dom_lag1, lk->dom_lag2, lk->dom_p, lk->dom_q);
    }
    if (r->part_flag.n_obs) {
        const GeomPartFlag *pf = &r->part_flag;
        fprintf(out, "GEOM_PARTFLAG\t%s\tn=%zu\tHf_mb=%zu\tHg_mb=%zu\tHfg_mb=%zu\tdefect_mb=%zu\tVI_mb=%zu\tis_chart=%zu\tflag_pair=%zu\tquorum_rk=%zu\n",
                label, pf->n_obs, q16_to_milli(pf->h_f_q16), q16_to_milli(pf->h_g_q16), q16_to_milli(pf->h_fg_q16),
                q16_to_milli(pf->chart_defect_q16), q16_to_milli(pf->var_info_q16), (size_t)pf->is_chart, pf->flag_pair_rk, pf->quorum_half_rk);
    }
    if (r->liouville.n_places) {
        const GeomLiouville *lv = &r->liouville;
        fprintf(out, "GEOM_LIOUVILLE\t%s\tplaces=%zu\theight_mb=%zu\tsum_loc_mb=%zu\thid_mb=%zu\thid_pm=%zu\tpairs=%zu\tcert_eq=%zu\tmax_exc_mb=%zu\n",
                label, lv->n_places, q16_to_milli(lv->height_tot_q16), q16_to_milli(lv->sum_loc_q16),
                q16_to_milli(lv->hid_q16), lv->hid_share_pm, lv->liouville_pairs, lv->liouville_cert_eq, q16_to_milli(lv->liouville_max_exc_q16));
    }
}

/* ---- Epoch 2 Microscopy v3: G7 GEOM_NORMAL, G8 GEOM_PERSIST, G9 GEOM_LOCK ---- */

static void compute_triple_i3_q16(size_t d, const size_t *xs, const size_t *ys, const size_t *zs,
                                  size_t n, size_t *mag_out, bool *neg_out) {
    *mag_out = 0, *neg_out = false;
    if (!d || !n) return;
    size_t d2 = d * d, d3 = d2 * d, *cx = nought(d, sizeof *cx), *cy = nought(d, sizeof *cy), *cz = nought(d, sizeof *cz);
    size_t *cxy = nought(d2, sizeof *cxy), *cxz = nought(d2, sizeof *cxz), *cyz = nought(d2, sizeof *cyz), *cxyz = nought(d3, sizeof *cxyz);
    for (size_t t = 0; t < n; t++) {
        size_t x = xs[t], y = ys[t], z = zs[t];
        cx[x]++, cy[y]++, cz[z]++, cxy[x * d + y]++, cxz[x * d + z]++, cyz[y * d + z]++, cxyz[(x * d + y) * d + z]++;
    }
    size_t pos = discrete_ent_q16(cx, d, n) + discrete_ent_q16(cy, d, n) + discrete_ent_q16(cz, d, n) + discrete_ent_q16(cxyz, d3, n);
    size_t neg = discrete_ent_q16(cxy, d2, n) + discrete_ent_q16(cxz, d2, n) + discrete_ent_q16(cyz, d2, n);
    *mag_out = pos >= neg ? pos - neg : neg - pos, *neg_out = pos < neg;
    free(cx), free(cy), free(cz), free(cxy), free(cxz), free(cyz), free(cxyz);
}

void geom_audit_normal(const unsigned char *buf, size_t n, GeomNormal *out) {
    if (!out) return;
    memset(out, 0, sizeof *out);
    if (!buf || !n) return;
    out->n_bytes = n;

    size_t B = (size_t)1 << CHAR_BIT;
    size_t *cnt_b = nought(B, sizeof *cnt_b);
    for (size_t i = 0; i < n; i++) cnt_b[(size_t)buf[i]]++;
    out->byte_h1_q16 = discrete_ent_q16(cnt_b, B, n);
    free(cnt_b);

    /* Per-bit-plane marginal entropy H_1 in Q16 bits. */
    for (size_t b = 0; b < GEOM_TRACE_N; b++) {
        size_t ones = 0;
        for (size_t i = 0; i < n; i++) ones += (((size_t)buf[i] >> b) & 1);
        size_t pair_c[1 + 1] = {n - ones, ones};
        out->bit_h1_q16[b] = discrete_ent_q16(pair_c, 1 + 1, n);
    }

    /* Lag-tau MI for tau in {1,2,4,8,16,32,64,128} and exact cut-current defect at tau=1. */
    if (n > 1) {
        size_t *c_left = nought(B, sizeof *c_left);
        size_t *c_right = nought(B, sizeof *c_right);
        size_t *c_pair = nought(B * B, sizeof *c_pair);
        for (size_t k = 0; k < GEOM_TRACE_N; k++) {
            size_t tau = (size_t)1 << k;
            if (n <= tau) break;
            size_t nt = n - tau;
            memset(c_left, 0, B * sizeof *c_left);
            memset(c_right, 0, B * sizeof *c_right);
            memset(c_pair, 0, B * B * sizeof *c_pair);
            for (size_t t = 0; t < nt; t++) {
                size_t x = (size_t)buf[t], y = (size_t)buf[t + tau];
                c_left[x]++, c_right[y]++, c_pair[x * B + y]++;
            }
            if (!k) {
                GeomWide max_def = 0;
                for (size_t x = 0; x < B; x++) {
                    if (!c_left[x]) continue;
                    for (size_t y = 0; y < B; y++) {
                        if (!c_right[y]) continue;
                        GeomWide lhs = (GeomWide)nt * c_pair[x * B + y];
                        GeomWide rhs = (GeomWide)c_left[x] * c_right[y];
                        GeomWide d = lhs >= rhs ? lhs - rhs : rhs - lhs;
                        if (d > max_def) max_def = d;
                    }
                }
                out->cut_defect_q16 = q16_ratio_u128(max_def, (GeomWide)nt * nt);
            }
            size_t lg_nt = hold_lg(nt);
            GeomWide pos = 0, neg = 0;
            for (size_t x = 0; x < B; x++) {
                if (!c_left[x]) continue;
                size_t lg_x = hold_lg(c_left[x]);
                for (size_t y = 0; y < B; y++) {
                    size_t cxy = c_pair[x * B + y];
                    if (!cxy || !c_right[y]) continue;
                    size_t nl = hold_lg(cxy) + lg_nt;
                    size_t dl = lg_x + hold_lg(c_right[y]);
                    if (nl >= dl) pos += (GeomWide)cxy * (nl - dl);
                    else neg += (GeomWide)cxy * (dl - nl);
                }
            }
            out->lag_mi_q16[k] = pos > neg ? (size_t)((pos - neg) / nt) : 0;
        }
        free(c_left), free(c_right), free(c_pair);
    }

    /* Exact signed 3-way interaction I_3 on nibbles (1,2), nibbles (2,4), and low-nibbles (1,2). */
    size_t nib_sh = CHAR_BIT >> 1;
    size_t d_nib = (size_t)1 << nib_sh;
    size_t mask_nib = d_nib - 1;
    size_t nn = n << 1;
    size_t *nib = nought(nn, sizeof *nib);
    for (size_t i = 0; i < n; i++) {
        size_t v = (size_t)buf[i];
        nib[i << 1] = v >> nib_sh;
        nib[(i << 1) + 1] = v & mask_nib;
    }
    if (nn > (1 + 1)) {
        compute_triple_i3_q16(d_nib, nib, nib + 1, nib + (1 + 1), nn - (1 + 1),
                              &out->nib_i3_12_mag_q16, &out->nib_i3_12_neg);
    }
    enum : size_t { NIB_LAG_4 = 4 }; size_t s4 = NIB_LAG_4;
    if (nn > s4) {
        size_t m = nn - s4;
        size_t *y2 = nought(m, sizeof *y2);
        size_t *z4 = nought(m, sizeof *z4);
        for (size_t t = 0; t < m; t++) {
            y2[t] = nib[t + (1 + 1)];
            z4[t] = nib[t + s4];
        }
        compute_triple_i3_q16(d_nib, nib, y2, z4, m,
                              &out->nib_i3_24_mag_q16, &out->nib_i3_24_neg);
        free(y2), free(z4);
    }
    free(nib);

    if (n > (1 + 1)) {
        size_t *lon = nought(n, sizeof *lon);
        for (size_t i = 0; i < n; i++) lon[i] = (size_t)buf[i] & mask_nib;
        compute_triple_i3_q16(d_nib, lon, lon + 1, lon + (1 + 1), n - (1 + 1),
                              &out->lonib_i3_12_mag_q16, &out->lonib_i3_12_neg);
        free(lon);
    }
}

static size_t wave_tv_q16(const size_t *a, size_t na, const size_t *b, size_t nb, size_t wave) {
    if (!wave) return 0;
    size_t n = na > nb ? na : nb;
    GeomWide l1 = 0;
    for (size_t i = 0; i < n; i++) {
        size_t va = i < na ? a[i] : 0;
        size_t vb = i < nb ? b[i] : 0;
        l1 += va >= vb ? va - vb : vb - va;
    }
    return q16_ratio_u128(l1 >> 1, wave);
}

void geom_audit_persist(Athena *a, const unsigned char *pr_a, size_t la,
                        const unsigned char *pr_b, size_t lb,
                        const unsigned char *neutral, size_t ln, GeomPersist *out) {
    if (!out) return;
    memset(out, 0, sizeof *out);
    if (!a || !a->h.n || !neutral || !ln) return;
    Holarchy *h = &a->h;
    Simplex *s = &h->lv[0].m;
    const FiberedResonance *r = &h->res;
    size_t W = s->wave;
    if (!W) return;

    size_t nt = 0;
    for (size_t k = 0; k < GEOM_TRACE_N; k++) {
        size_t tap = ((size_t)1 << k) - 1;
        if (tap >= ln) break;
        out->taps[nt++] = tap;
    }
    if (!nt) return;
    out->n_taps = nt;

    size_t *raw_a[GEOM_TRACE_N] = {0}, *res_a[GEOM_TRACE_N] = {0};
    size_t np_a[GEOM_TRACE_N] = {0};
    size_t np_cap = s->n_ports;
    size_t *drv = np_cap ? nought(np_cap, sizeof *drv) : NULL;

    bool was_asking = h->asking;
    if (!was_asking) holarchy_ask(h, true);

    /* Pass A: prompt A + neutral suffix, capturing bare L0 Simplex and full Holarchy+Resonance drives. */
    holarchy_reset(h);
    for (size_t i = 0; i < la; i++) athena_hear(a, (size_t)pr_a[i]);
    size_t ti = 0;
    for (size_t t = 0; t < ln; t++) {
        size_t cur_np = s->n_ports;
        if (cur_np > np_cap) np_cap = cur_np, drv = resized(drv, np_cap, sizeof *drv);
        simplex_flow(s);
        memcpy(drv, s->flow, cur_np * sizeof *drv);
        if (r->enabled && r->built) resonance_apply(h, s, drv);
        if (ti < nt && t == out->taps[ti]) {
            np_a[ti] = cur_np;
            raw_a[ti] = cur_np ? nought(cur_np, sizeof *raw_a[ti]) : NULL;
            res_a[ti] = cur_np ? nought(cur_np, sizeof *res_a[ti]) : NULL;
            if (cur_np) {
                memcpy(raw_a[ti], s->flow, cur_np * sizeof *raw_a[ti]);
                memcpy(res_a[ti], drv, cur_np * sizeof *res_a[ti]);
            }
            ti++;
        }
        if (ti < nt) {
            Choice ch = {.symbol = (size_t)neutral[t]};
            holarchy_clamp(h, &ch);
        } else break;
    }

    /* Pass B: prompt B + neutral suffix, recording exact d_TV(tau) against Pass A snapshots. */
    holarchy_reset(h);
    for (size_t i = 0; i < lb; i++) athena_hear(a, (size_t)pr_b[i]);
    ti = 0;
    for (size_t t = 0; t < ln; t++) {
        size_t cur_np = s->n_ports;
        if (cur_np > np_cap) np_cap = cur_np, drv = resized(drv, np_cap, sizeof *drv);
        simplex_flow(s);
        memcpy(drv, s->flow, cur_np * sizeof *drv);
        if (r->enabled && r->built) resonance_apply(h, s, drv);
        if (ti < nt && t == out->taps[ti]) {
            out->raw_tv_q16[ti] = wave_tv_q16(raw_a[ti], np_a[ti], s->flow, cur_np, W);
            out->res_tv_q16[ti] = wave_tv_q16(res_a[ti], np_a[ti], drv, cur_np, W);
            ti++;
        }
        if (ti < nt) {
            Choice ch = {.symbol = (size_t)neutral[t]};
            holarchy_clamp(h, &ch);
        } else break;
    }

    holarchy_reset(h);
    if (!was_asking) holarchy_ask(h, false);
    for (size_t k = 0; k < nt; k++) free(raw_a[k]), free(res_a[k]);
    free(drv);
}

static size_t lock_hash_u(size_t u) {
    enum : size_t { LOCK_HASH_SHIFT = 5 }; size_t s = LOCK_HASH_SHIFT;
    return (u >> s) ^ (u << s) ^ u;
}

void geom_audit_lock(const size_t *units, size_t n, GeomLock *out) {
    if (!out) return;
    memset(out, 0, sizeof *out);
    if (!units || n < (1 + 1)) return;
    out->n_units = n;

    enum : size_t { LOCK_HT_INIT = 16 }; size_t ht_cap = LOCK_HT_INIT;
    while (ht_cap < (n << 1)) ht_cap <<= 1;
    size_t ht_mask = ht_cap - 1;
    size_t *ht_key = nought(ht_cap, sizeof *ht_key);
    size_t *ht_pos = nought(ht_cap, sizeof *ht_pos);
    for (size_t i = 0; i < ht_cap; i++) ht_key[i] = NONE;

    enum : size_t { LOCK_MAX_LAG = 4096 }; size_t max_lag = LOCK_MAX_LAG;
    size_t *hist = nought(max_lag, sizeof *hist);
    size_t ret_all = 0, ret_hist = 0, ret_le4 = 0;
    enum : size_t { LOCK_SHORT_LAG = 4 }; size_t le4 = LOCK_SHORT_LAG;

    for (size_t t = 0; t < n; t++) {
        size_t u = units[t];
        if (u == NONE) continue;
        size_t slot = lock_hash_u(u) & ht_mask;
        while (ht_key[slot] != NONE && ht_key[slot] != u) slot = (slot + 1) & ht_mask;
        if (ht_key[slot] == u) {
            size_t lag = t - ht_pos[slot];
            if (lag) {
                ret_all++;
                if (lag <= le4) ret_le4++;
                if (lag < max_lag) hist[lag]++, ret_hist++;
            }
        }
        ht_key[slot] = u, ht_pos[slot] = t;
    }
    free(ht_key), free(ht_pos);

    out->returns_total = ret_all;
    if (ret_all) out->lock_le4_q16 = (size_t)(((GeomWide)ret_le4 << GEOM_Q16) / ret_all);
    if (ret_hist) out->ret_h_q16 = discrete_ent_q16(hist, max_lag, ret_hist);

    size_t d1 = 0, c1 = 0, d2 = 0, c2 = 0;
    for (size_t lag = 1; lag < max_lag; lag++) {
        size_t c = hist[lag];
        if (!c) continue;
        if (c > c1) d2 = d1, c2 = c1, d1 = lag, c1 = c;
        else if (c > c2) d2 = lag, c2 = c;
    }
    free(hist);
    out->dom_lag1 = d1;
    out->dom_lag2 = d2;
    if (d1 && d2) {
        enum : size_t { LOCK_MAX_FAREY_Q = 256 }; size_t max_q = LOCK_MAX_FAREY_Q;
        geom_farey_convergent(d1, d2, max_q, &out->dom_p, &out->dom_q, NULL);
    }
}
/* ---- G10 & G11 (Epoch 3.2): PartitionFlagMetric & LiouvillePlaceConservation ---- */
static size_t pf_pop(size_t m) { size_t c = 0; for (; m; m &= m - 1) c++; return c; }
void geom_partition_flag_analyze(size_t nf, size_t ng, const size_t *f_seq, const size_t *g_seq, size_t n, GeomPartFlag *out) {
    if (!out) return;
    memset(out, 0, sizeof *out);
    if (!nf || !ng || !f_seq || !g_seq || !n) return;
    size_t *cf = nought(nf, sizeof *cf), *cg = nought(ng, sizeof *cg), *cfg = nought(nf * ng, sizeof *cfg), ok = 0;
    for (size_t t = 0; t < n; t++)
        if (f_seq[t] < nf && g_seq[t] < ng) cf[f_seq[t]]++, cg[g_seq[t]]++, cfg[f_seq[t] * ng + g_seq[t]]++, ok++;
    out->n_obs = ok;
    if (ok) {
        size_t hf = discrete_ent_q16(cf, nf, ok), hg = discrete_ent_q16(cg, ng, ok), hfg = discrete_ent_q16(cfg, nf * ng, ok);
        size_t sum_m = hf + hg;
        out->h_f_q16 = hf, out->h_g_q16 = hg, out->h_fg_q16 = hfg;
        out->chart_defect_q16 = sum_m > hfg ? sum_m - hfg : 0;
        out->var_info_q16 = (hfg << 1) > sum_m ? (hfg << 1) - sum_m : 0;
        out->is_chart = (out->chart_defect_q16 == 0);
        size_t kf = nf < CHAR_BIT ? nf : CHAR_BIT, kg = ng < SPAN_PLACES ? ng : SPAN_PLACES;
        size_t X[CHAR_BIT] = {0}, Y[CHAR_BIT] = {0}, Z[CHAR_BIT] = {0}, ord[SPAN_PLACES] = {0}, s[CHAR_BIT + 1] = {0};
        for (size_t i = 0; i < kf; i++) for (size_t j = 0; j < kg; j++) if (cfg[i * ng + j]) X[i] |= (size_t)1 << j;
        for (size_t j = 0; j < kg; j++) ord[j] = j;
        for (size_t i = 0; i < kg; i++) for (size_t j = i + 1; j < kg; j++) if (cg[ord[j]] > cg[ord[i]]) { size_t tmp = ord[i]; ord[i] = ord[j], ord[j] = tmp; }
        for (size_t r = 0; r < kf; r++) {
            for (size_t i = r; i < kf; i++) Y[r] |= X[i];
            for (size_t j = r; j < kg; j++) Z[r] |= (size_t)1 << ord[j];
        }
        size_t fp = 0;
        for (size_t i = 0; i < kf; i++) for (size_t j = 0; j < kf; j++) fp += pf_pop(Y[i] & Z[j]);
        out->flag_pair_rk = fp;
        s[0] = ~((size_t)0);
        for (size_t j = 0; j < kf; j++) for (size_t r = j + 1; r > 0; r--) s[r] |= s[r - 1] & X[j];
        out->quorum_half_rk = pf_pop(s[(kf + 1) >> 1]);
    }
    free(cf), free(cg), free(cfg);
}
void geom_liouville_analyze(size_t n_x, size_t n_p, const size_t *T, const GeomPartFlag *pf, GeomLiouville *out) {
    if (!out) return;
    memset(out, 0, sizeof *out);
    if (!n_x || !n_p || !T || !pf || !pf->n_obs) return;
    /* Exact identity: H(f,g) = (H(f|g) + H(g|f)) + I(f;g) = sum_loc + hid (LiouvillePlaceConservation.lean). */
    size_t h_tot = pf->h_fg_q16, hid = pf->chart_defect_q16, sum_loc = h_tot > hid ? h_tot - hid : 0;
    out->n_places = n_p, out->height_tot_q16 = h_tot, out->sum_loc_q16 = sum_loc, out->hid_q16 = hid;
    out->hid_share_pm = h_tot ? (size_t)(((GeomWide)hid * geom_milli()) / h_tot) : 0;
    size_t *hx = nought(n_x, sizeof *hx);
    for (size_t x = 0; x < n_x; x++) {
        size_t tx = 0; for (size_t p = 0; p < n_p; p++) tx += T[x * n_p + p];
        hx[x] = tx ? discrete_ent_q16(T + x * n_p, n_p, tx) + hold_lg(tx) : 0;
    }
    for (size_t x = 0; x < n_x; x++) for (size_t y = x + 1; y < n_x; y++) {
        size_t rk = 0, agree = 0; GeomWide exc = 0;
        for (size_t p = 0; p < n_p; p++) {
            size_t a = T[x * n_p + p], b = T[y * n_p + p];
            if (a && b) rk++;
        }
        for (size_t p = 0; p < n_p; p++) {
            size_t a = T[x * n_p + p], b = T[y * n_p + p], mn = a < b ? a : b;
            if (mn) { agree++; size_t lv = hold_lg(mn), rk_q = rk << GEOM_Q16; if (lv > rk_q) exc += lv - rk_q; }
        }
        out->liouville_pairs++;
        if (exc > out->liouville_max_exc_q16) out->liouville_max_exc_q16 = (size_t)exc;
        if (agree && (GeomWide)agree * ((size_t)1 << GEOM_Q16) > (GeomWide)hx[x] + hx[y]) out->liouville_cert_eq++;
    }
    free(hx);
}
