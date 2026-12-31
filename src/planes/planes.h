/* planes.h: counts held bit-sliced, sixty-four to a block (docs/NETWORK.md, module `planes`).
 *
 * Plane k of a block is one word whose bit j is binary place k of lane j. A block of w planes holds 64 counts of width up to w, and one
 * pass over its planes adds, compares, raises or lowers every lane at once. The carry runs from plane to plane as XOR and AND: the
 * carry of a sum, a + b = (a XOR b) + 2 (a AND b), taken one place at a time. A width costs its planes and nothing more, so a block
 * of counts that need 3 places is 3 words, and one that needs 193 is 193.
 *
 * The plane steps below are written once for both media. The processor runs them over a Block (planes.c); the card runs the same
 * functions on its own threads, one block a thread (planes.card.c), and the two are held to the same lines.
 */
#ifndef PLANES_H
#define PLANES_H

#include "card/card.h"
#include "number/number.h"

typedef struct { span *plane; size_t w, cap; } Block;   /* w planes in use, the top one not nought */

/* One place of a sum on every lane: the lanes' digits and carries in, the digits out, the carries on to the next place. */
static inline span plane_add(span a, span b, span *carry) {
    span s = a ^ b ^ *carry;
    *carry = (a & b) | (*carry & (a ^ b));
    return s;
}

/* One place of a count raised by one on the lanes still carrying, or lowered by one on the lanes still borrowing. */
static inline span plane_raise(span a, span *carry) { span s = a ^ *carry; *carry &= a; return s; }
static inline span plane_lower(span a, span *borrow) { span s = a ^ *borrow; *borrow &= ~a; return s; }

/* The steps over a block's planes. Plane k of a block lies at p[k * s]: on the processor s is one, a block's planes side by side; on
 * the card s is the number of blocks, so the threads of a warp, one block each, read neighbouring words of one plane together. */

/* A block's sum: z holds wz planes, at least the wider operand's plus one, which is the need. */
static inline void planes_add(span *z, size_t wz, const span *a, size_t wa, const span *b, size_t wb, size_t s) {
    span carry = 0;
    for (size_t k = 0; k < wz; k++) z[(size_t)k * s] = plane_add(k < wa ? a[(size_t)k * s] : 0, k < wb ? b[(size_t)k * s] : 0, &carry);
}

/* One raised on the given lanes; returns the lanes whose carry left the top plane (none, where z has a plane to spare). */
static inline span planes_raise(span *z, size_t w, span lanes, size_t s) {
    for (size_t k = 0; k < w; k++) z[(size_t)k * s] = plane_raise(z[(size_t)k * s], &lanes);
    return lanes;
}

/* One lowered on the given lanes that hold more than nought. A lane at nought is refused, not wrapped: nothing here goes below
 * nought. Returns the lanes that reached nought. */
static inline span planes_lower(span *z, size_t w, span lanes, span *refused, size_t s) {
    span held = 0, still = 0;
    for (size_t k = 0; k < w; k++) held |= z[(size_t)k * s];
    *refused = lanes & ~held;
    lanes &= held;
    span borrow = lanes;
    for (size_t k = 0; k < w; k++) z[(size_t)k * s] = plane_lower(z[(size_t)k * s], &borrow), still |= z[(size_t)k * s];
    return lanes & ~still;
}

/* Where each lane of a lies from the same lane of b, read from the top place down. */
static inline void planes_order(span *below, span *same, span *above, const span *a, size_t wa, const span *b, size_t wb, size_t s) {
    span level = ~(span)0, lo = 0, hi = 0;
    for (size_t k = wa > wb ? wa : wb; k--;) {
        span x = k < wa ? a[(size_t)k * s] : 0, y = k < wb ? b[(size_t)k * s] : 0, differ = (x ^ y) & level;
        lo |= differ & y, hi |= differ & x, level &= ~differ;
    }
    *below = lo, *same = level, *above = hi;
}

void block_free(Block *b);
void block_put(Block *b, size_t lane, const Count *x);    /* the block widens to x's need */
void block_get(Count *x, const Block *b, size_t lane);
void block_add(Block *z, const Block *a, const Block *b);
void block_raise(Block *z, span lanes);                 /* widens where a carry leaves the top */
span block_lower(Block *z, span lanes, span *refused);    /* returns the lanes emptied; refused: the lanes that were at nought */
void block_order(span *below, span *same, span *above, const Block *a, const Block *b);

/* ---- Bit-sliced dyadic-tower streaming microscope (host + NVPTX shared) ---- */
enum : size_t {
    PT_TWO = 1 << 1, PT_THREE = PT_TWO | 1, PT_FOUR = PT_TWO << 1, PT_FIVE = PT_FOUR | 1, PT_SIX = PT_THREE << 1, PT_SEVEN = PT_SIX | 1,
    PT_EIGHT = CHAR_BIT, PT_TWELVE = PT_EIGHT | PT_FOUR, PT_SIXTEEN = PT_EIGHT << 1, PT_THIRTY2 = PT_SIXTEEN << 1, PT_HANKEL = PT_THIRTY2 | 1,
    PT_BYTE = UCHAR_MAX + 1, PT_HALF_BYTE = PT_BYTE >> 1, PT_U16 = (size_t)1 << PT_SIXTEEN, PT_U16_MASK = PT_U16 - 1, PT_HALF_U16 = PT_U16 >> 1,
    PT_QTR_U16 = PT_HALF_U16 >> 1, PT_NIB_MASK = PT_SIXTEEN - 1, PT_CA_WIDTHS = PT_SIX, PT_CA_STATES = PT_EIGHT, PT_XOR3_N = PT_SIX,
    PT_LAGS_N = PT_TWELVE, PT_BPLAGS_N = PT_FIVE, PT_PCMLAGS_N = PT_FOUR, PT_MAX_LANES = PT_BYTE,
    PT_FULL_CAP = (size_t)1 << (PT_SIXTEEN + PT_FOUR), PT_SAMPLE_BLKS = (size_t)1 << PT_TWELVE,
    PT_OFF_BYTES = 0, PT_OFF_BLOCKS = 1, PT_OFF_HIST = PT_TWO, PT_OFF_CA_TOT = PT_OFF_HIST + PT_BYTE,
    PT_OFF_CA_ONE = PT_OFF_CA_TOT + PT_CA_WIDTHS * PT_CA_STATES, PT_OFF_GF2_BLK = PT_OFF_CA_ONE + PT_CA_WIDTHS * PT_CA_STATES,
    PT_OFF_GF2_LE = PT_OFF_GF2_BLK + 1, PT_OFF_GF2_BE = PT_OFF_GF2_LE + 1, PT_OFF_XOR3_ONE = PT_OFF_GF2_BE + 1,
    PT_OFF_XOR3_CNT = PT_OFF_XOR3_ONE + PT_XOR3_N * PT_EIGHT, PT_OFF_LAG_CNT = PT_OFF_XOR3_CNT + PT_XOR3_N,
    PT_OFF_LAG_EQ = PT_OFF_LAG_CNT + PT_LAGS_N, PT_OFF_LAG_CD = PT_OFF_LAG_EQ + PT_LAGS_N, PT_OFF_LAG_BEQ = PT_OFF_LAG_CD + PT_LAGS_N,
    PT_OFF_BPLAG_EQ = PT_OFF_LAG_BEQ + PT_LAGS_N, PT_OFF_BPLAG_CNT = PT_OFF_BPLAG_EQ + PT_BPLAGS_N * PT_EIGHT,
    PT_OFF_PCM_CNT = PT_OFF_BPLAG_CNT + PT_BPLAGS_N, PT_OFF_PCM_LE1 = PT_OFF_PCM_CNT + 1, PT_OFF_PCM_BE1 = PT_OFF_PCM_LE1 + 1,
    PT_OFF_PCM_EVEN = PT_OFF_PCM_BE1 + 1, PT_OFF_PCM_ODD = PT_OFF_PCM_EVEN + 1, PT_OFF_PCM_CNT2 = PT_OFF_PCM_ODD + 1,
    PT_OFF_PCM_LE2 = PT_OFF_PCM_CNT2 + 1, PT_OFF_PCM_BE2 = PT_OFF_PCM_LE2 + 1, PT_OFF_PCML_CNT = PT_OFF_PCM_BE2 + 1,
    PT_OFF_PCML_LE = PT_OFF_PCML_CNT + PT_PCMLAGS_N, PT_OFF_PCML_BE = PT_OFF_PCML_LE + PT_PCMLAGS_N, PT_OFF_NIB_CNT1 = PT_OFF_PCML_BE + PT_PCMLAGS_N,
    PT_OFF_NIB_INTRA = PT_OFF_NIB_CNT1 + 1, PT_OFF_NIB_LO1 = PT_OFF_NIB_INTRA + 1, PT_OFF_NIB_HI1 = PT_OFF_NIB_LO1 + 1,
    PT_OFF_DH_BLK = PT_OFF_NIB_HI1 + 1, PT_OFF_DH_L1 = PT_OFF_DH_BLK + 1, PT_OFF_DH_BP = PT_OFF_DH_L1 + 1,
    PT_OFF_DH_SEAM = PT_OFF_DH_BP + 1, PT_OFF_H0_HI = PT_OFF_DH_SEAM + 1, PT_OFF_H1_HI = PT_OFF_H0_HI + PT_SIXTEEN,
    PT_OFF_H0_N = PT_OFF_H1_HI + PT_SIXTEEN, PT_OFF_H1_N = PT_OFF_H0_N + 1,
    PT_OFF_H0_CD16 = PT_OFF_H1_N + 1, PT_OFF_H1_CD16 = PT_OFF_H0_CD16 + 1, PLANES_TOWER_STRIDE = PT_OFF_H1_CD16 + 1
};
typedef struct {
    size_t n_bytes, n_blocks, n_cells, w_star, delta_star, arch_q16, padic_q16, i3_q16, dh_q16, deg_q16, otp_refused;
    size_t cell_face_arch, cell_face_padic, cell_face_sym;
    size_t ca_bytes, ca_table, ca_hit_q16;
    size_t pcm_mode, pcm_lag, pcm_err, pcm_hit_q16;
    size_t arch8_lag, arch8_err, arch8_hit_q16;
    size_t vig_lag, vig_hit_q16;
    size_t lfsr_deg, lfsr_rev, lfsr_taps;
} PlanesTowerReport;
typedef struct { size_t data, out, n_bytes, n_blocks, n_lanes, stride_blk; } PlanesTowerOps;

static inline size_t pt_pop(span x) { return (size_t)__builtin_popcountll(x); }
static inline size_t pt_cdist8(size_t a, size_t b) { size_t d = a > b ? a - b : b - a; return d < PT_HALF_BYTE ? d : PT_BYTE - d; }
static inline size_t pt_cdist16(size_t a, size_t b) { size_t d = a > b ? a - b : b - a; return d < PT_HALF_U16 ? d : PT_U16 - d; }
static inline span pt_le64(const unsigned char *p) { span w = 0; for (size_t j = 0; j < PT_EIGHT; j++) w |= (span)p[j] << (j * PT_EIGHT); return w; }
static inline span pt_be64(const unsigned char *p) { span w = 0; for (size_t j = 0; j < PT_EIGHT; j++) w = (w << PT_EIGHT) | (span)p[j]; return w; }
static inline size_t pt_le16(const unsigned char *p) { return (size_t)p[0] | ((size_t)p[1] << PT_EIGHT); }
static inline size_t pt_be16(const unsigned char *p) { return ((size_t)p[0] << PT_EIGHT) | (size_t)p[1]; }
static inline size_t pt_hankel33(span lo, span hi, bool rev) {
    span basis[PT_HANKEL], piv[PT_HANKEL]; size_t rank = 0;
    for (size_t r = 0; r < PT_HANKEL; r++) {
        span v = !r ? lo : (rev ? ((lo << r) | (hi >> (SPAN_PLACES - r))) : ((lo >> r) | (hi << (SPAN_PLACES - r))));
        for (size_t k = 0; k < rank; k++) if (v & piv[k]) v ^= basis[k];
        if (v) basis[rank] = v, piv[rank++] = v & (~v + 1);
    }
    return rank;
}
static inline void pt_ca_acc(span Q, span P, span mask, size_t *tot_r, size_t *one_r) {
    span L = P << 1, C = P, Rn = P >> 1;
    for (size_t m = 0; m < PT_CA_STATES; m++) {
        span pm = ((m & PT_FOUR) ? L : ~L) & ((m & PT_TWO) ? C : ~C) & ((m & 1) ? Rn : ~Rn) & mask;
        tot_r[m] += pt_pop(pm), one_r[m] += pt_pop(pm & Q);
    }
}
static inline void planes_scan_block(const unsigned char *buf, size_t n_bytes, size_t blk_idx, size_t *row) {
    size_t start = blk_idx * SPAN_PLACES; if (start >= n_bytes) return;
    size_t end = start + SPAN_PLACES < n_bytes ? start + SPAN_PLACES : n_bytes, blen = end - start;
    span ones = ~(span)0 / UCHAR_MAX, hi7f = ones * (UCHAR_MAX >> 1), im1 = (span)((UCHAR_MAX >> 1) & ~(size_t)1), inter = ones * im1;
    row[PT_OFF_BYTES] += blen, row[PT_OFF_BLOCKS]++;
    size_t ch[PT_SIXTEEN] = {0}, cb[PT_EIGHT] = {0}, cd16_cur = 0;
    for (size_t i = start; i < end; i++) {
        size_t v = (size_t)buf[i], lo = v & PT_NIB_MASK, hi = v >> PT_FOUR; row[PT_OFF_HIST + v]++, ch[hi]++;
        for (size_t k = 0; k < PT_EIGHT; k++) if ((v >> k) & 1) cb[k]++;
        if (lo == hi) row[PT_OFF_NIB_INTRA]++;
        if (i) {
            size_t pv = (size_t)buf[i - 1]; row[PT_OFF_NIB_CNT1]++;
            if (lo == (pv & PT_NIB_MASK)) row[PT_OFF_NIB_LO1]++;
            if (hi == (pv >> PT_FOUR)) row[PT_OFF_NIB_HI1]++;
        }
    }
    for (size_t ri = 0; ri < PT_CA_WIDTHS; ri++) {
        size_t R = (size_t)1 << ri, p = start >= R ? start : R, base = ri * PT_CA_STATES;
        for (; p + PT_EIGHT <= end; p += PT_EIGHT) pt_ca_acc(pt_le64(buf + p), pt_le64(buf + p - R), inter, row + PT_OFF_CA_TOT + base, row + PT_OFF_CA_ONE + base);
        for (; p < end; p++) pt_ca_acc((span)buf[p], (span)buf[p - R], im1, row + PT_OFF_CA_TOT + base, row + PT_OFF_CA_ONE + base);
    }
    if (blen >= PT_SIXTEEN) {
        row[PT_OFF_GF2_BLK]++;
        row[PT_OFF_GF2_LE] += PT_HANKEL - pt_hankel33(pt_le64(buf + start), pt_le64(buf + start + PT_EIGHT), false);
        row[PT_OFF_GF2_BE] += PT_HANKEL - pt_hankel33(pt_be64(buf + start), pt_be64(buf + start + PT_EIGHT), true);
    }
    const size_t x1[PT_XOR3_N] = {1, 1, PT_TWO, 1, PT_TWO, 1}, x2[PT_XOR3_N] = {PT_TWO, PT_THREE, PT_THREE, PT_FOUR, PT_FOUR, PT_EIGHT};
    for (size_t pi = 0; pi < PT_XOR3_N; pi++) {
        size_t d1 = x1[pi], d2 = x2[pi], s0 = start >= d2 ? start : d2, p = s0; if (s0 >= end) continue;
        row[PT_OFF_XOR3_CNT + pi] += end - s0;
        for (; p + PT_EIGHT <= end; p += PT_EIGHT) {
            span x = pt_le64(buf + p) ^ pt_le64(buf + p - d1) ^ pt_le64(buf + p - d2);
            for (size_t k = 0; k < PT_EIGHT; k++) row[PT_OFF_XOR3_ONE + pi * PT_EIGHT + k] += pt_pop(x & (ones << k));
        }
        for (; p < end; p++) {
            size_t x = (size_t)buf[p] ^ (size_t)buf[p - d1] ^ (size_t)buf[p - d2];
            for (size_t k = 0; k < PT_EIGHT; k++) if ((x >> k) & 1) row[PT_OFF_XOR3_ONE + pi * PT_EIGHT + k]++;
        }
    }
    const size_t lags[PT_LAGS_N] = {1, PT_TWO, PT_THREE, PT_FOUR, PT_FIVE, PT_SIX, PT_SEVEN, PT_EIGHT, PT_TWELVE, PT_SIXTEEN, PT_THIRTY2, SPAN_PLACES};
    for (size_t li = 0; li < PT_LAGS_N; li++) {
        size_t L = lags[li], s0 = start >= L ? start : L, p = s0; if (s0 >= end) continue;
        size_t bpi = li < PT_FOUR ? li : (li == PT_SEVEN ? PT_FOUR : PT_BPLAGS_N);
        row[PT_OFF_LAG_CNT + li] += end - s0; if (bpi < PT_BPLAGS_N) row[PT_OFF_BPLAG_CNT + bpi] += end - s0;
        for (; p + PT_EIGHT <= end; p += PT_EIGHT) {
            span d = pt_le64(buf + p) ^ pt_le64(buf + p - L), zb = ~(((d & hi7f) + hi7f) | d | hi7f);
            row[PT_OFF_LAG_EQ + li] += pt_pop(zb), row[PT_OFF_LAG_BEQ + li] += SPAN_PLACES - pt_pop(d);
            if (bpi < PT_BPLAGS_N) for (size_t k = 0; k < PT_EIGHT; k++) row[PT_OFF_BPLAG_EQ + bpi * PT_EIGHT + k] += PT_EIGHT - pt_pop(d & (ones << k));
            for (size_t j = 0; j < PT_EIGHT; j++) row[PT_OFF_LAG_CD + li] += pt_cdist8((size_t)buf[p + j], (size_t)buf[p + j - L]);
        }
        for (; p < end; p++) {
            size_t a = (size_t)buf[p], b = (size_t)buf[p - L], d = a ^ b;
            if (!d) row[PT_OFF_LAG_EQ + li]++;
            row[PT_OFF_LAG_BEQ + li] += PT_EIGHT - pt_pop((span)d), row[PT_OFF_LAG_CD + li] += pt_cdist8(a, b);
            if (bpi < PT_BPLAGS_N) for (size_t k = 0; k < PT_EIGHT; k++) if (!((d >> k) & 1)) row[PT_OFF_BPLAG_EQ + bpi * PT_EIGHT + k]++;
        }
    }
    for (size_t i = start; i + 1 < end; i += PT_TWO) {
        size_t s0l = pt_le16(buf + i), s0b = pt_be16(buf + i);
        if (i >= PT_TWO) {
            size_t s1l = pt_le16(buf + i - PT_TWO), s1b = pt_be16(buf + i - PT_TWO), dl = pt_cdist16(s0l, s1l);
            if (i > start) cd16_cur += dl;
            row[PT_OFF_PCM_CNT]++, row[PT_OFF_PCM_LE1] += dl, row[PT_OFF_PCM_BE1] += pt_cdist16(s0b, s1b);
            row[PT_OFF_PCM_EVEN] += pt_cdist8((size_t)buf[i], (size_t)buf[i - PT_TWO]), row[PT_OFF_PCM_ODD] += pt_cdist8((size_t)buf[i + 1], (size_t)buf[i - 1]);
            if (i >= PT_FOUR) {
                size_t pl = (s1l + s1l + PT_U16 - pt_le16(buf + i - PT_FOUR)) & PT_U16_MASK, pb = (s1b + s1b + PT_U16 - pt_be16(buf + i - PT_FOUR)) & PT_U16_MASK;
                row[PT_OFF_PCM_CNT2]++, row[PT_OFF_PCM_LE2] += pt_cdist16(s0l, pl), row[PT_OFF_PCM_BE2] += pt_cdist16(s0b, pb);
            }
        }
        for (size_t pli = 0; pli < PT_PCMLAGS_N; pli++) {
            size_t off = PT_EIGHT << pli;
            if (i >= off) row[PT_OFF_PCML_CNT + pli]++, row[PT_OFF_PCML_LE + pli] += pt_cdist16(s0l, pt_le16(buf + i - off)), row[PT_OFF_PCML_BE + pli] += pt_cdist16(s0b, pt_be16(buf + i - off));
        }
    }
    bool in_h0 = start < (n_bytes >> 1);
    row[in_h0 ? PT_OFF_H0_N : PT_OFF_H1_N] += blen;
    for (size_t h = 0; h < PT_SIXTEEN; h++) row[(in_h0 ? PT_OFF_H0_HI : PT_OFF_H1_HI) + h] += ch[h];
    row[in_h0 ? PT_OFF_H0_CD16 : PT_OFF_H1_CD16] += cd16_cur;
    if (start >= SPAN_PLACES && blen == SPAN_PLACES) {
        size_t ph[PT_SIXTEEN] = {0}, pb[PT_EIGHT] = {0}, ps = start - SPAN_PLACES, cd16_prv = 0;
        for (size_t j = 0; j < SPAN_PLACES; j++) { size_t v = (size_t)buf[ps + j]; ph[v >> PT_FOUR]++; for (size_t k = 0; k < PT_EIGHT; k++) if ((v >> k) & 1) pb[k]++; }
        for (size_t j = PT_TWO; j + 1 < SPAN_PLACES; j += PT_TWO) cd16_prv += pt_cdist16(pt_le16(buf + ps + j), pt_le16(buf + ps + j - PT_TWO));
        size_t l1 = 0, c2 = 0, l1_thr = SPAN_PLACES + PT_EIGHT, bp_thr = PT_FIVE << PT_EIGHT;
        for (size_t h = 0; h < PT_SIXTEEN; h++) l1 += ch[h] > ph[h] ? ch[h] - ph[h] : ph[h] - ch[h];
        for (size_t k = 0; k < PT_EIGHT; k++) { size_t d = cb[k] > pb[k] ? cb[k] - pb[k] : pb[k] - cb[k]; c2 += d * d; }
        size_t sld = cd16_cur > cd16_prv ? cd16_cur - cd16_prv : cd16_prv - cd16_cur, sls = cd16_cur + cd16_prv;
        row[PT_OFF_DH_BLK]++; if (l1 > l1_thr) row[PT_OFF_DH_L1] += l1 - l1_thr; if (c2 > bp_thr) row[PT_OFF_DH_BP] += c2 - bp_thr;
        if (l1 > l1_thr || c2 > bp_thr) row[PT_OFF_DH_SEAM]++; else if (sls && (sld << PT_TWO) > sls) row[PT_OFF_DH_BP] += ((sld << PT_TWO) - sls) >> PT_EIGHT;
    }
}
extern const CardLane planes_lanes[];
void planes_tower_scan(Card *card, const unsigned char *buf, size_t len, PlanesTowerReport *out);
void planes_report_merge(PlanesTowerReport *dst, const PlanesTowerReport *src);
#endif
