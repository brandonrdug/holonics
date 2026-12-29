/* typed.h: nominal C23 newtypes, carried grains, relative-axis codecs,
 * outward dyadic enclosures, and combinatorial bit-chains (host + NVPTX freestanding). */
#ifndef NUMBER_TYPED_H
#define NUMBER_TYPED_H

#include <limits.h>
#include <stdbool.h>
#include <stdckdint.h>
#include <stddef.h>
#include <stdint.h>

#include "number/number.h"

#ifdef __NVPTX__
#define TYPED_REFUSE(what) ((void)(what), __builtin_trap())
#else
#define TYPED_REFUSE(what) refuse(what)
#endif

[[maybe_unused]] static constexpr size_t TYPED_SPAN_BITS = sizeof(span) * CHAR_BIT;
[[maybe_unused]] static constexpr size_t TYPED_WORD_BITS = sizeof(word) * CHAR_BIT;
[[maybe_unused]] static constexpr size_t TYPED_QUAD_BITS = (size_t)1 << 1;

/* ---- 1. Nominal scalar newtypes (cross-domain arithmetic & silent casts are compile errors) ---- */
typedef struct { size_t v; } UnitCount;   /* scalar item count (heap arbitrary-width is number.h's Count) */
typedef struct { size_t v; } Mass;        /* conserved flow / wave mass */
typedef struct { size_t v; } Ticks;       /* logical clock ticks */
typedef struct { size_t v; } Index;       /* slot / record index */
typedef struct { size_t v; } BitMask;     /* register-width bit mask */
typedef struct { size_t v; } BitWidth;    /* bit count / precision width */
typedef struct { size_t v; } GrainShift;  /* dyadic exponent g for lattice 2^(-g) */
typedef struct { span   v; } LimbWord;    /* 64-bit Count/BitChain/Records storage limb */
typedef struct { span   v; } LaneMask;    /* 64-lane bit-sliced mask for planes.h */
typedef struct { word   v; } CardWord;    /* 32-bit NVPTX carrier word (checked narrowing only) */

[[nodiscard]] static inline UnitCount  unit_count(size_t n)  { return (UnitCount){n}; }
[[nodiscard]] static inline Mass       mass_of(size_t m)     { return (Mass){m}; }
[[nodiscard]] static inline Ticks      ticks_of(size_t t)    { return (Ticks){t}; }
[[nodiscard]] static inline Index      index_of(size_t i)    { return (Index){i}; }
[[nodiscard]] static inline BitMask    bit_mask(size_t m)    { return (BitMask){m}; }
[[nodiscard]] static inline BitWidth   bit_width(size_t n)   { return (BitWidth){n}; }
[[nodiscard]] static inline GrainShift grain_shift(size_t g) { return (GrainShift){g}; }
[[nodiscard]] static inline LimbWord   limb_word(span w)     { return (LimbWord){w}; }
[[nodiscard]] static inline LaneMask   lane_mask(span m)     { return (LaneMask){m}; }

[[nodiscard]] static inline CardWord card_word_checked(size_t x, const char *what) {
    if (x > (size_t)~(word)0) TYPED_REFUSE(what);
    return (CardWord){(word)x};
}
[[nodiscard]] static inline CardWord card_word_sat(size_t x) {
    return (CardWord){x > (size_t)~(word)0 ? ~(word)0 : (word)x};
}
[[nodiscard]] static inline size_t card_word_size(CardWord w) { return (size_t)w.v; }

/* Explicit checked / saturating arithmetic & shift wrappers (no implicit cross-domain ops). */
[[nodiscard]] static inline UnitCount unit_count_add(UnitCount a, UnitCount b) {
    size_t r;
    if (ckd_add(&r, a.v, b.v)) TYPED_REFUSE("unit count overflow");
    return (UnitCount){r};
}
[[nodiscard]] static inline Mass mass_add(Mass a, Mass b) {
    size_t r;
    if (ckd_add(&r, a.v, b.v)) TYPED_REFUSE("mass overflow");
    return (Mass){r};
}
[[nodiscard]] static inline Mass mass_sub_sat(Mass a, Mass b) {
    return (Mass){a.v > b.v ? a.v - b.v : (size_t)0};
}
[[nodiscard]] static inline Ticks ticks_add(Ticks a, Ticks b) {
    size_t r;
    if (ckd_add(&r, a.v, b.v)) TYPED_REFUSE("ticks overflow");
    return (Ticks){r};
}
[[nodiscard]] static inline Index index_add(Index a, Index b) {
    size_t r;
    if (ckd_add(&r, a.v, b.v)) TYPED_REFUSE("index overflow");
    return (Index){r};
}
[[nodiscard]] static inline GrainShift grain_shift_add(GrainShift a, GrainShift b) {
    size_t r;
    if (ckd_add(&r, a.v, b.v)) TYPED_REFUSE("grain shift overflow");
    return (GrainShift){r};
}
[[nodiscard]] static inline BitWidth bit_width_add(BitWidth a, BitWidth b) {
    size_t r;
    if (ckd_add(&r, a.v, b.v)) TYPED_REFUSE("bit width overflow");
    return (BitWidth){r};
}
[[nodiscard]] static inline BitMask bit_mask_shl(BitMask m, BitWidth s) {
    return (BitMask){s.v >= TYPED_SPAN_BITS ? (size_t)0 : (m.v << s.v)};
}
[[nodiscard]] static inline BitMask bit_mask_shr(BitMask m, BitWidth s) {
    return (BitMask){s.v >= TYPED_SPAN_BITS ? (size_t)0 : (m.v >> s.v)};
}
[[nodiscard]] static inline BitMask bit_mask_or(BitMask a, BitMask b)  { return (BitMask){a.v | b.v}; }
[[nodiscard]] static inline BitMask bit_mask_and(BitMask a, BitMask b) { return (BitMask){a.v & b.v}; }

/* ---- 2. Carried grain word (DynamicPrecision.RelativeWord): value = unit * count + rest, rest < unit ---- */
typedef struct { size_t count, rest, unit; } GrainWord;

[[nodiscard]] static inline GrainWord grain_of(size_t count, size_t rest, size_t unit) {
    if (!unit) TYPED_REFUSE("zero grain unit");
    size_t q = rest / unit, r = rest % unit, c;
    if (ckd_add(&c, count, q)) TYPED_REFUSE("grain count overflow");
    return (GrainWord){.count = c, .rest = r, .unit = unit};
}

[[nodiscard]] static inline GrainWord grain_add(GrainWord a, GrainWord b) {
    if (!a.unit || a.unit != b.unit) TYPED_REFUSE("grain unit mismatch");
    if (a.rest >= a.unit || b.rest >= b.unit) TYPED_REFUSE("unnormalized grain rest");
    size_t c, r, extra = 0;
    if (ckd_add(&r, a.rest, b.rest)) {
        /* a.rest < u and b.rest < u => 2^64 <= a.rest + b.rest < 2u => exact carry == 1, new rest < u */
        r = ((size_t)0 - a.unit) + r;
        extra = 1;
    } else if (r >= a.unit) {
        r -= a.unit;
        extra = 1;
    }
    if (ckd_add(&c, a.count, b.count) || ckd_add(&c, c, extra)) TYPED_REFUSE("grain add overflow");
    return (GrainWord){.count = c, .rest = r, .unit = a.unit};
}

/* Exact carried release by k bits: unit' = unit * 2^k, conserving unit' * count' + rest' == unit * count + rest. */
[[nodiscard]] static inline GrainWord grain_release(GrainWord x, BitWidth k) {
    if (!x.unit) TYPED_REFUSE("zero grain unit");
    if (!k.v) return x;
    if (k.v >= TYPED_SPAN_BITS) TYPED_REFUSE("grain release past span");
    size_t scale = (size_t)1 << k.v, new_unit, low_mul, new_rest;
    if (ckd_mul(&new_unit, x.unit, scale)) TYPED_REFUSE("grain unit overflow");
    size_t low = x.count & (scale - 1);
    if (ckd_mul(&low_mul, low, x.unit) || ckd_add(&new_rest, low_mul, x.rest)) TYPED_REFUSE("grain rest overflow");
    return (GrainWord){.count = x.count >> k.v, .rest = new_rest, .unit = new_unit};
}

/* ---- 3. Relative-axis codecs (zero privileged sign) ---- */
typedef enum : size_t { AXIS_FORE = 0, AXIS_BACK } AxisDir;
typedef struct { size_t fore, back; } AxisPair;            /* 1D register-width opposing pair */
typedef AxisPair SignedAxis;                               /* sign-free opposing-pole axis (intEquivReduced) */
typedef struct { GrainWord fore, back; } CarriedAxis;      /* 1D carried opposing pair at shared live unit */

typedef enum : size_t { QUAD_N = 0, QUAD_E, QUAD_S, QUAD_W } QuadDir;
typedef struct { size_t n, e, s, w; } QuadCell;            /* 2-axis Z[i] cell: E=+1, N=+i, W=-1, S=-i */

[[nodiscard]] static inline AxisPair axis_of(AxisDir d, size_t mag) {
    return d == AXIS_FORE ? (AxisPair){.fore = mag, .back = 0} : (AxisPair){.fore = 0, .back = mag};
}
[[nodiscard]] static inline AxisPair axis_reverse(AxisPair p) { return (AxisPair){.fore = p.back, .back = p.fore}; }
[[nodiscard]] static inline AxisPair axis_meet(AxisPair p, size_t *heat) {
    size_t less = p.fore < p.back ? p.fore : p.back;
    if (heat) {
        size_t twice, h;
        if (ckd_add(&twice, less, less) || ckd_add(&h, *heat, twice)) TYPED_REFUSE("axis heat overflow");
        *heat = h;
    }
    return (AxisPair){.fore = p.fore - less, .back = p.back - less};
}
[[nodiscard]] static inline AxisPair axis_add(AxisPair a, AxisPair b, size_t *heat) {
    size_t f, bk;
    if (ckd_add(&f, a.fore, b.fore) || ckd_add(&bk, a.back, b.back)) TYPED_REFUSE("axis add overflow");
    return axis_meet((AxisPair){.fore = f, .back = bk}, heat);
}

[[nodiscard]] static inline CarriedAxis carried_axis_meet(CarriedAxis a, GrainWord *heat) {
    if (!a.fore.unit || a.fore.unit != a.back.unit) TYPED_REFUSE("carried axis unit mismatch");
    bool fore_less = a.fore.count < a.back.count || (a.fore.count == a.back.count && a.fore.rest < a.back.rest);
    GrainWord lo = fore_less ? a.fore : a.back, hi = fore_less ? a.back : a.fore;
    size_t dc = hi.count - lo.count, dr;
    if (hi.rest >= lo.rest) dr = hi.rest - lo.rest;
    else dc -= 1, dr = (hi.unit - lo.rest) + hi.rest;
    GrainWord diff = {.count = dc, .rest = dr, .unit = lo.unit}, zero = {.count = 0, .rest = 0, .unit = lo.unit};
    if (heat) *heat = grain_add(*heat, grain_add(lo, lo));
    return fore_less ? (CarriedAxis){.fore = zero, .back = diff} : (CarriedAxis){.fore = diff, .back = zero};
}

[[nodiscard]] static inline QuadCell quad_unit(QuadDir d, size_t mag) {
    QuadCell q = {0};
    if (d == QUAD_N) q.n = mag; else if (d == QUAD_E) q.e = mag; else if (d == QUAD_S) q.s = mag; else q.w = mag;
    return q;
}
[[nodiscard]] static inline QuadCell quad_turn_ccw(QuadCell q) { return (QuadCell){.n = q.e, .e = q.s, .s = q.w, .w = q.n}; }
[[nodiscard]] static inline QuadCell quad_turn_cw(QuadCell q)  { return (QuadCell){.n = q.w, .e = q.n, .s = q.e, .w = q.s}; }
[[nodiscard]] static inline QuadCell quad_opposite(QuadCell q) { return (QuadCell){.n = q.s, .e = q.w, .s = q.n, .w = q.e}; }
[[nodiscard]] static inline QuadCell quad_from_axis(AxisPair p) { return (QuadCell){.n = 0, .e = p.fore, .s = 0, .w = p.back}; }
[[nodiscard]] static inline QuadCell quad_meet(QuadCell q, size_t *heat_ns, size_t *heat_ew) {
    AxisPair ns = axis_meet((AxisPair){.fore = q.n, .back = q.s}, heat_ns);
    AxisPair ew = axis_meet((AxisPair){.fore = q.e, .back = q.w}, heat_ew);
    return (QuadCell){.n = ns.fore, .e = ew.fore, .s = ns.back, .w = ew.back};
}
/* Exact unsigned Z[i] product: (e-w + i(n-s)) homomorphism with overflow checks & heat conservation. */
[[nodiscard]] static inline QuadCell quad_mul(QuadCell a, QuadCell b, size_t *heat_ns, size_t *heat_ew) {
    size_t t0, t1, t2, t3, e, w, n, s;
    if (ckd_mul(&t0, a.e, b.e) || ckd_mul(&t1, a.w, b.w) || ckd_mul(&t2, a.n, b.s) || ckd_mul(&t3, a.s, b.n) ||
        ckd_add(&e, t0, t1) || ckd_add(&e, e, t2) || ckd_add(&e, e, t3)) TYPED_REFUSE("quad_mul e");
    if (ckd_mul(&t0, a.e, b.w) || ckd_mul(&t1, a.w, b.e) || ckd_mul(&t2, a.n, b.n) || ckd_mul(&t3, a.s, b.s) ||
        ckd_add(&w, t0, t1) || ckd_add(&w, w, t2) || ckd_add(&w, w, t3)) TYPED_REFUSE("quad_mul w");
    if (ckd_mul(&t0, a.e, b.n) || ckd_mul(&t1, a.w, b.s) || ckd_mul(&t2, a.n, b.e) || ckd_mul(&t3, a.s, b.w) ||
        ckd_add(&n, t0, t1) || ckd_add(&n, n, t2) || ckd_add(&n, n, t3)) TYPED_REFUSE("quad_mul n");
    if (ckd_mul(&t0, a.e, b.s) || ckd_mul(&t1, a.w, b.n) || ckd_mul(&t2, a.n, b.w) || ckd_mul(&t3, a.s, b.e) ||
        ckd_add(&s, t0, t1) || ckd_add(&s, s, t2) || ckd_add(&s, s, t3)) TYPED_REFUSE("quad_mul s");
    return quad_meet((QuadCell){.n = n, .e = e, .s = s, .w = w}, heat_ns, heat_ew);
}

/* ---- 4. Certified outward dyadic enclosures: [lo * 2^(-g), hi * 2^(-g)] (DynamicPrecision / LogChartEnclosure) ---- */
typedef enum : size_t { ENC_BELOW = 0, ENC_OVERLAP, ENC_ABOVE } EncOrder;
typedef struct { size_t lo, hi; GrainShift g; } DyadicEnc64; /* register / NVPTX fast path */
typedef struct { Count  lo, hi; GrainShift g; } DyadicEnc;   /* arbitrary-precision host Ziv enclosure */
typedef DyadicEnc64 DyadicBound;
typedef DyadicEnc   Enclosure;

[[nodiscard]] static inline DyadicEnc64 dyadic64_exact(size_t n, GrainShift g) { return (DyadicEnc64){.lo = n, .hi = n, .g = g}; }
[[nodiscard]] static inline DyadicEnc64 dyadic64_coarsen(DyadicEnc64 x, GrainShift target) {
    if (target.v >= x.g.v) return x;
    size_t d = x.g.v - target.v;
    if (d >= TYPED_SPAN_BITS) return (DyadicEnc64){.lo = 0, .hi = x.hi ? (size_t)1 : (size_t)0, .g = target};
    size_t mask = ((size_t)1 << d) - (size_t)1;
    size_t hi_out = (x.hi >> d) + ((x.hi & mask) != 0 ? (size_t)1 : (size_t)0);
    return (DyadicEnc64){.lo = x.lo >> d, .hi = hi_out, .g = target};
}
/* Forces caller's Ziv loop to widen grain on ENC_OVERLAP instead of silently deciding on truncated bits. */
[[nodiscard]] static inline EncOrder dyadic64_order(DyadicEnc64 a, DyadicEnc64 b) {
    typedef unsigned _BitInt(SPAN_PLACES << 1) WideBits;
    size_t gmax = a.g.v > b.g.v ? a.g.v : b.g.v;
    size_t da = gmax - a.g.v, db = gmax - b.g.v;
    if (da >= TYPED_SPAN_BITS || db >= TYPED_SPAN_BITS) return ENC_OVERLAP;
    WideBits alo = (WideBits)a.lo << da, ahi = (WideBits)a.hi << da;
    WideBits blo = (WideBits)b.lo << db, bhi = (WideBits)b.hi << db;
    if (ahi < blo) return ENC_BELOW;
    if (alo > bhi) return ENC_ABOVE;
    return ENC_OVERLAP;
}

/* ---- 5. Combinatorial bit-chains (exact bit length, leading zeros preserved, 2-bit QuadDir turn codec) ---- */
typedef struct { const LimbWord *limbs; BitWidth len; } BitChainView;             /* NVPTX-safe non-owning slice */
typedef struct { LimbWord *limbs; BitWidth len; size_t cap_limbs; } BitChain;     /* host dynamic bit-chain */

[[nodiscard]] static inline bool bitchain_bit(BitChainView c, BitWidth pos) {
    if (pos.v >= c.len.v) TYPED_REFUSE("bitchain pos past len");
    return ((c.limbs[pos.v / TYPED_SPAN_BITS].v >> (pos.v % TYPED_SPAN_BITS)) & (span)1) != 0;
}
[[nodiscard]] static inline QuadDir bitchain_quad(BitChainView c, size_t step) {
    size_t bit_at, bit_next;
    if (ckd_mul(&bit_at, step, TYPED_QUAD_BITS) || ckd_add(&bit_next, bit_at, (size_t)1)) TYPED_REFUSE("bitchain step overflow");
    size_t b0 = bitchain_bit(c, bit_width(bit_at)) ? (size_t)1 : (size_t)0;
    size_t b1 = bitchain_bit(c, bit_width(bit_next)) ? (size_t)1 : (size_t)0;
    return (QuadDir)(b0 | (b1 << 1));
}

#endif
