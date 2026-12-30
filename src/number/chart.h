/* chart.h: outward dyadic interval enclosures for log2(p/q), 2^(-x), and log2Add,
 * plus adaptive Ziv cut refinement (LogChartEnclosure.lean, DynamicPrecision.lean).
 * Zero IEEE floats, zero <math.h>, zero fixed-width silent truncation. */
#ifndef NUMBER_CHART_H
#define NUMBER_CHART_H

#include "number/typed.h"

/* Certified base-2 tail cutoff (NVPTX-safe): if a >= b and a - b >= g + 1 (in units of 2^0),
 * then max(a, b) < log2Add(a, b) < max(a, b) + 2^(-g), certifying a 1-ULP enclosure with zero
 * exp/log evaluation. Returns false if the gap is not certified (caller widens or evaluates carry). */
[[nodiscard]] static inline bool chart64_log2_add_tail(DyadicEnc64 a, DyadicEnc64 b, GrainShift g, DyadicEnc64 *out) {
    typedef unsigned _BitInt(SPAN_PLACES << 1) WideBits;
    size_t gmax = a.g.v > b.g.v ? a.g.v : b.g.v;
    if (g.v > gmax) gmax = g.v;
    size_t da = gmax - a.g.v, db = gmax - b.g.v, dg = gmax - g.v;
    if (da >= TYPED_SPAN_BITS || db >= TYPED_SPAN_BITS || dg >= TYPED_SPAN_BITS) return false;
    WideBits alo = (WideBits)a.lo << da, ahi = (WideBits)a.hi << da;
    WideBits blo = (WideBits)b.lo << db, bhi = (WideBits)b.hi << db;
    size_t need;
    if (ckd_add(&need, g.v, (size_t)1)) return false;
    if (gmax >= (TYPED_SPAN_BITS << 1) || (WideBits)need > (~(WideBits)0 >> gmax)) return false;
    WideBits thresh = (WideBits)need << gmax;
    bool a_leads = alo >= bhi && (alo - bhi) >= thresh;
    bool b_leads = blo >= ahi && (blo - ahi) >= thresh;
    if (!a_leads && !b_leads) return false;
    DyadicEnc64 lead = a_leads ? a : b;
    size_t dlead = a_leads ? da : db;
    WideBits llo = ((WideBits)lead.lo << dlead) >> dg;
    WideBits lhi_raw = (WideBits)lead.hi << dlead;
    WideBits lhi = (lhi_raw >> dg) + (dg && (lhi_raw & (((WideBits)1 << dg) - (WideBits)1)) ? (WideBits)1 : (WideBits)0);
    WideBits hi_max = (WideBits)~(size_t)0;
    if (llo > hi_max || lhi >= hi_max) return false;
    *out = (DyadicEnc64){.lo = (size_t)llo, .hi = (size_t)(lhi + (WideBits)1), .g = g};
    return true;
}

#ifndef __NVPTX__

/* Sign-free arbitrary-precision dyadic enclosure: [lo * 2^(-g), hi * 2^(-g)],
 * where each endpoint is a reduced opposing-pole Pair (value = fore - back). */
typedef struct { Pair lo, hi; GrainShift g; } SignedDyadic;

/* Oracle producing an outward SignedDyadic enclosure at requested grain g. */
typedef void (*ChartOracle)(SignedDyadic *out, const void *ctx, GrainShift g);

void signed_dyadic_free(SignedDyadic *x);
void signed_dyadic_copy(SignedDyadic *dst, const SignedDyadic *src);
void signed_dyadic_point(SignedDyadic *out, const Pair *p, GrainShift g);
void signed_dyadic_neg(SignedDyadic *out, const SignedDyadic *x);
void signed_dyadic_coarsen(SignedDyadic *out, const SignedDyadic *x, GrainShift target);
Way chart_pair_order(const Pair *a, const Pair *b);
EncOrder signed_dyadic_order(const SignedDyadic *a, const SignedDyadic *b);
void signed_dyadic_add(SignedDyadic *out, const SignedDyadic *a, const SignedDyadic *b, GrainShift g);
void signed_dyadic_sub(SignedDyadic *out, const SignedDyadic *a, const SignedDyadic *b, GrainShift g);

/* Exact outward dyadic enclosures (ConstantNavigators.lean / LogChartEnclosure.lean): */
void chart_ln_unit(SignedDyadic *out, const Count *num, const Count *den, GrainShift g); /* den <= num <= 2*den */
void chart_ln2(SignedDyadic *out, GrainShift g);
void chart_log2_ratio(SignedDyadic *out, const Count *p, const Count *q, GrainShift g);  /* p > 0, q > 0 */
void chart_exp_unit(SignedDyadic *out, const SignedDyadic *x, GrainShift g);             /* |x| <= 1 */
void chart_pow2_neg(SignedDyadic *out, const SignedDyadic *x, GrainShift g);             /* 2^(-x) */
void chart_log2_add(SignedDyadic *out, const SignedDyadic *a, const SignedDyadic *b, GrainShift g);

/* Ziv adaptive cut refinement: starts at start_g, doubles grain only on ENC_OVERLAP, stops at max_g.
 * Never truncates or fakes equality: returns ENC_OVERLAP if max_g still overlaps. */
EncOrder chart_ziv_order(ChartOracle oa, const void *ca, ChartOracle ob, const void *cb,
                         GrainShift start_g, GrainShift max_g, GrainShift *used_g);
EncOrder chart_ziv_log2_cmp(const Count *p1, const Count *q1, const Count *p2, const Count *q2,
                            GrainShift start_g, GrainShift max_g, GrainShift *used_g);
EncOrder chart_ziv_log2_cut(const Count *p, const Count *q, const SignedDyadic *cut,
                            GrainShift start_g, GrainShift max_g, GrainShift *used_g);

#endif /* __NVPTX__ */
#endif
