// The field's card realization (`holonics::hnn::tower::field`, records
// `2026-11-01_THE_PROBLEM_IS_ONE_FIELD_EVERY_SITE_READS_EVERY_OTHER_AND_THE_ANSWER_IS_REFINED_NOT_SPOKEN`,
// §7, and `2026-11-01_THE_FIELD_DISPERSES_A_SITE_MEETS_ITS_RESONANCE_CLASS_AT_ITS_FALLOFF_AND_THE_ANSWER_LOCKS_UNDER_THE_PUMP`,
// §6, §12 and §14): one constitution iterated over every site of every region of a batch at once, and
// its exact reverse, bit for bit the host's `Constitution::pass` and `Constitution::reverse`.
//
// [definition; agent-inferred, November 1] **The field disperses; only the plates radiate far.** Each
// head reads a key and a probe a site (§16.19: each its own chart, founded apart); a site meets its near
// field (`0 < |i - j| < NEAR`) and the definite sites whose key's class its probe reads (the shells; definite
// is known or locked, §14.1), each at the octave falloff `floor(log2 |i - j|)` bits, and a far source
// held by both ends (§14.2) at the product of their holds. Past the near field it also hears every
// definite source through its octave's crowd (§14.10). The classes are listed by one stable counting
// sort a head and region (`field_classes`), definite members first, and every contact kernel visits
// only the support. The shares and the contact's return keep the dense address `[i][j]` of the region's
// block, written and read only on the support, so a column's reads find `p_ij` without an index.
//
// [definition; agent-inferred, November 1] **The row is a series** (§14.11). A contact row is read in
// two passes over its terms (the least exponent `a_0`; then each term `face * mult * 2^(a - a_0)` summed
// whole into the mass and, times each value entry, into the numerators), in a carrier of
// `Declaration::row_bits()` bits (`LIMBS` limbs of 64, signed by two's complement), divided once
// by the mass (the exact long division, to the nearest numerator), and each term's share of the mass
// formed once by the same division on `2^-63`. Integer sums: the host's bits in any order, whatever
// the partition of the support over the warp's lanes.
//
// [definition; agent-inferred, November 1] The launch follows regions x sites x heads, never a padded
// window: a site is its global index in the batch (`site_region`, `site_pos`), a contact row is a head
// and a site, and a region's pairs are its own block of the share store (`region_eoff`). Every
// product's remainder below its grain is released to the nearest numerator (`rel`) and every sum is an
// integer sum, so a row read by 32 lanes, a covector summed over sites or a sum over regions gives the
// host's bits whatever the order.

#include <cuda_pipeline.h>
#include <stdint.h>

typedef __int128 wide;
typedef unsigned __int128 uwide;

// [the lead, November 21, E3 of #1088] The host's widths, written by the build script from `holonics_engine::width::kernel_widths`
// (FACE_BITS, MATERIAL_BITS, MOVE_BITS, COVECTOR_BITS, UNIT_BITS, CONTACT_BITS, CONTACT_BACK, SHARE_BITS, TEMPER_TOP, LN2_FACE_BITS, PACE_BITS,
// READ_BITS).
#include "widths.cuh"
// [theory, November 11 00:22] The bias offset of an affine map with no bias: no bias is added. Since the carry circles' charts took their biases
// (November 11 17:25) no driver passes it; the affine kernels keep the branch, which every plain map shares.
#define NO_BIAS 0xFFFFFFFFFFFFFFFFull
// The most crowds a receiver hears (two an octave, `2 (⌈log₂ reach⌉ − 1)` at most), kept in one warp.
#define MAX_CROWD_SLOTS 32

// The near field, `lcm(2, 3)` (the host's `NEAR`): a site meets the sites closer than it whatever
// their classes, the `2(NEAR − 1)` nearest a site's first support entries.
#define NEAR 6
#define NEAR_SLOTS (2 * (NEAR - 1))
// [the formal thread's E1] how many units behind a place the edges' prior reaches (the host's `fovea::UNIT_DEPTH`)
#define UNIT_DEPTH 4u
// [the formal thread's F2] how many figures from a unit's end an address counts, the grades whose terms add into an address's log-weight,
// and the addresses a place reads (the host's `fovea::FIG_DEPTH`, `FIG_GRADES`, `FIG_ADDRESSES`)
#define FIG_DEPTH 6u
#define FIG_GRADES (UNIT_DEPTH + FIG_DEPTH + 2u)
#define FIG_ADDRESSES (2u * UNIT_DEPTH * FIG_DEPTH)
// A carry circle's founded friction `d₀ = 1/(NEAR − 2)` on `2^(−16)` (the host's `CARRY_LEAK_FOUNDING`): the leak's log chart reads
// `d = d₀ 2^ℓ`, so a circle founded at `ℓ = 0` holds a group of `NEAR − 1` places.
#define CARRY_LEAK_FOUNDING (((wide)1 << FACE_BITS) / (NEAR - 2))
// A carry circle's founded group `N₀ = (1 + d₀)/d₀ = NEAR − 1` (the host's `CARRY_GROUP_FOUNDING`): the drive is charged through the leak,
// `κ = N₀ d/(1 + d)`, one at the founding (`carry_coupling`).
#define CARRY_GROUP_FOUNDING ((wide)(NEAR - 1))

#define REFUSED_CARRIER 1u
#define REFUSED_WORD64 2u
#define REFUSED_WORD32 4u
#define REFUSED_SHIFT 8u
// The moments' shape (`MOMENT_REFUSED_SHAPE`, 16u) is the next bit; a contact's key return past its carrier:
#define REFUSED_KEY 32u
// A temperature past its carrier in its chart (§16.12: `⌈log₂ T⌉ ≤ 7`, `T ≥ 2^(−23)`).
#define REFUSED_TEMPER 64u
// [theory, November 12, P50 step 1] A pair's or a crowd edge's skin read from the clock's store where its fill formed none
// (`SKIN_UNFILLED`, `field_skin_fill`).
#define REFUSED_UNFILLED 128u

// -------------------------------------------------------------------------------------------
// the host's integer law
//
// [agent-inferred, November 1] The field's image restates the release, the nearest quotient, the
// carriers' refusals, the root and the exponential's face that `tower.cu` carries, so the tower's
// image, read to parity on its own declarations, is left as it was; both are the host's law (`release`,
// `div_nearest`, `fit64`, `fit32`, `u128::isqrt`, `Exponential::below_one` through its resident face), and each image's parity
// against the host reads that equality.

// `x` released `bits` coarser, to the nearest numerator, half away from zero (`release`).
// [realization; November 16, the issue table] One add and one arithmetic shift, with no branch and no negation: for `x < 0`,
// `−⌊(−x + h)/2^b⌋ = ⌈(x − h)/2^b⌉ = ⌊(x − h + 2^b − 1)/2^b⌋ = ⌊(x + h − 1)/2^b⌋` with `h = 2^(b−1)`, and `>>` on a signed word is the floor
// (C++20). The same quotient for every `|x| < 2^127 − h`, the domain where the form it replaces did not overflow; `rel` held 0.33 to 0.36
// of the instructions of `field_tied_back_e` and `field_pair_scan_back` and 0.18 of `field_pace_skin_back`'s.
__device__ __forceinline__ wide rel(wide x, unsigned bits) {
    if (bits == 0) {
        return x;
    }
    const wide half = (wide)1 << (bits - 1);
    return (x + half - (wide)(x < 0)) >> bits;
}

// `x / k` to the nearest integer, half away from zero, `k > 0` (`div_nearest`).
__device__ __forceinline__ wide div_nearest(wide x, wide k) {
    const wide n = (x >= 0 ? x : -x) + k / 2;
    if (n <= (wide)INT64_MAX && k <= (wide)INT64_MAX) {
        const wide q = (wide)((uint64_t)n / (uint64_t)k);
        return x >= 0 ? q : -q;
    }
    return x >= 0 ? n / k : -(n / k);
}

// [agent-inferred, November 1] **An exact quotient by an invariant divisor.** A contact row's
// return divides one product a pair by the row's mass; a 128-bit division is a long software routine
// on the card, so the divisor is read once a row as its normalized form `d = k 2^s` and reciprocal
// `v = ⌊(2^128 − 1)/d⌋ − 2^64` (Möller and Granlund, "Improved division by invariant integers",
// 2011, Algorithm 4), and each division is two of its steps: the quotient is the integer `⌊n/k⌋`,
// whatever the route, so the bits are `div_nearest`'s.
struct Divisor {
    uint64_t k, d, v;
    uint32_t s;
};

// [realization; November 16, the theory thread's lead of 15:22 UTC] The reciprocal `v = ⌊(2^128 − 1)/d⌋ − 2^64` of a normalized `d`
// (`2^63 ≤ d < 2^64`) by the same paper's Algorithm 2 (`reciprocal_word`): a first approximation from `d`'s top nine bits by one 32-bit
// division, two Newton steps and a third in 64-bit products, and one adjustment. Before, it was a 128 by 128 division in software, a
// routine of a loop, taken twice a crowd a row in the contact rows and in the pace skin's return. `v` is the unique floor, and the
// algorithm reaches it for every normalized `d` (the paper's Theorem 2); the receipt's host ruler compares the two forms on 433 million
// values (every `k` and `k²` normalized for `k < 2^24`, both edges, and random words) with none unequal. So the quotients are the same.
__device__ __forceinline__ uint64_t reciprocal_word(uint64_t d) {
    const uint64_t d0 = d & 1, d9 = d >> 55, d40 = (d >> 24) + 1, d63 = (d >> 1) + d0;
    const uint64_t v0 = (uint32_t)((((uint32_t)1 << 19) - 3 * ((uint32_t)1 << 8)) / (uint32_t)d9);
    const uint64_t v1 = (v0 << 11) - ((v0 * v0 * d40) >> 40) - 1;
    const uint64_t v2 = (v1 << 13) + ((v1 * (((uint64_t)1 << 60) - v1 * d40)) >> 47);
    const uint64_t e = ((v2 >> 1) & ((uint64_t)0 - d0)) - v2 * d63;
    const uint64_t v3 = (__umul64hi(v2, e) >> 1) + (v2 << 31);
    const uwide p = (uwide)v3 * d + d;
    return v3 - (uint64_t)(p >> 64) - d;
}

__device__ __forceinline__ Divisor divisor_of(uint64_t k) {
    Divisor q;
    q.k = k;
    q.s = (uint32_t)__clzll((long long)k);
    q.d = k << q.s;
    // ⌊(2^128 − 1)/d⌋ − 2^64 = ⌊((2^64 − 1 − d) 2^64 + 2^64 − 1)/d⌋, below 2^64 since d ≥ 2^63.
    q.v = reciprocal_word(q.d);
    return q;
}

// `⌊(u1 2^64 + u0)/d⌋` and its remainder, `u1 < d`, `d` normalized (Algorithm 4).
__device__ __forceinline__ uint64_t divide_word(uint64_t u1, uint64_t u0, const Divisor &q, uint64_t *rem) {
    const uwide p = (uwide)q.v * (uwide)u1 + (((uwide)u1 << 64) | (uwide)u0);
    uint64_t q1 = (uint64_t)(p >> 64) + 1;
    const uint64_t q0 = (uint64_t)p;
    uint64_t r = u0 - q1 * q.d;
    if (r > q0) {
        q1 -= 1;
        r += q.d;
    }
    if (r >= q.d) {
        q1 += 1;
        r -= q.d;
    }
    *rem = r;
    return q1;
}

// `⌊n/k⌋` for a 128-bit `n`.
__device__ __forceinline__ uwide divide_by(uwide n, const Divisor &q) {
    const uint64_t nh = (uint64_t)(n >> 64), nl = (uint64_t)n;
    uint64_t n2 = 0, n1 = nh, n0 = nl;
    if (q.s != 0) {
        n2 = nh >> (64 - q.s);
        n1 = (nh << q.s) | (nl >> (64 - q.s));
        n0 = nl << q.s;
    }
    uint64_t r;
    const uint64_t qh = divide_word(n2, n1, q, &r);
    const uint64_t ql = divide_word(r, n0, q, &r);
    return ((uwide)qh << 64) | (uwide)ql;
}

// `div_nearest(x, k)` by a read divisor.
__device__ __forceinline__ wide div_nearest_by(wide x, const Divisor &q) {
    const uwide n = (uwide)(x >= 0 ? x : -x) + (uwide)(q.k / 2);
    const wide quotient = (wide)divide_by(n, q);
    return x >= 0 ? quotient : -quotient;
}

// The ring sum's atomic step on `Z/2^128` (the host's wrapping `i128` sum): the low word added
// atomically, and the high word with the low word's carry, so any order of additions leaves the same
// 128 bits.
__device__ __forceinline__ void add_wide(wide *at, wide v) {
    unsigned long long *word = (unsigned long long *)at;
    const unsigned long long lo = (unsigned long long)(uint64_t)v;
    const unsigned long long hi = (unsigned long long)(uint64_t)((uwide)v >> 64);
    const unsigned long long old = atomicAdd(word, lo);
    atomicAdd(word + 1, hi + (old + lo < old ? 1ull : 0ull));
}

// [realization; November 16, the rows' source counters] The same step in its two halves, so that several low words stand in flight before
// the first high word waits on its carry: `add_wide_low` adds the low word and returns the word it found, `add_wide_high` adds the high word
// with that carry. Each term's carry is read from its own low word's add, so any order and any interleaving leave the same 128 bits.
__device__ __forceinline__ unsigned long long add_wide_low(wide *at, wide v) {
    return atomicAdd((unsigned long long *)at, (unsigned long long)(uint64_t)v);
}

__device__ __forceinline__ void add_wide_high(wide *at, wide v, unsigned long long old) {
    const unsigned long long lo = (unsigned long long)(uint64_t)v;
    const unsigned long long hi = (unsigned long long)(uint64_t)((uwide)v >> 64);
    atomicAdd((unsigned long long *)at + 1, hi + (old + lo < old ? 1ull : 0ull));
}

__device__ __forceinline__ int64_t fit64(wide v, uint32_t *st) {
    if (v > (wide)INT64_MAX || v < (wide)INT64_MIN) {
        atomicOr(st, REFUSED_WORD64);
        return 0;
    }
    return (int64_t)v;
}

__device__ __forceinline__ int32_t fit32(wide v, uint32_t *st) {
    if (v > (wide)INT32_MAX || v < (wide)INT32_MIN) {
        atomicOr(st, REFUSED_WORD32);
        return 0;
    }
    return (int32_t)v;
}

__device__ __forceinline__ uint64_t mag64(int64_t v) {
    return v < 0 ? (uint64_t)0 - (uint64_t)v : (uint64_t)v;
}

__device__ uwide isqrt128(uwide n) {
    uwide res = 0;
    // [realization; November 16, the next kernels' source counters] The first digit's place, the largest power of four not above `n`
    // (at most `2^126`), read from `n`'s bit length. The loop it replaces stepped down from `2^126` two bits at a time, and it held
    // 0.314 of `field_chart`'s instructions. It is the same place, so the root is the same.
    if (n == 0) {
        return 0;
    }
    const uint64_t top = (uint64_t)(n >> 64);
    const uint32_t len = top != 0 ? 128 - (uint32_t)__clzll((long long)top) : 64 - (uint32_t)__clzll((long long)(uint64_t)n);
    uwide bit = (uwide)1 << ((len - 1) & ~1u);
    while (bit != 0) {
        if (n >= res + bit) {
            n -= res + bit;
            res = (res >> 1) + bit;
        } else {
            res >>= 1;
        }
        bit >>= 2;
    }
    return res;
}

// `below_one` read through the exponential's resident face (`field_exponential`): the same split into
// whole and fraction, the same shift.
__device__ __forceinline__ uint64_t below_one_face(wide x, const uint64_t *face, uint32_t digits) {
    const wide m = -x;
    const wide whole = m >> digits;
    const uint64_t frac = (uint64_t)(m & (((wide)1 << digits) - 1));
    const wide shift = frac == 0 ? whole : whole + 1;
    const uint64_t rest = frac == 0 ? 0 : ((uint64_t)1 << digits) - frac;
    const uint64_t value = face[rest];
    const uint64_t shifted = shift >= 64 ? 0 : value >> (uint32_t)shift;
    return shifted == 0 ? 1 : shifted;
}

// The binary length of a magnitude (`0` for zero).
__device__ __forceinline__ uint32_t bit_length(uint64_t m) {
    return m == 0 ? 0 : 64 - __clzll((long long)m);
}

// `⌈log₂ x⌉` (`0` for `x ≤ 1`).
__device__ __forceinline__ uint32_t ceil_log2(uint64_t x) {
    return x <= 1 ? 0 : 64 - __clzll((long long)(x - 1));
}

__device__ __forceinline__ uwide shfl_wide(uwide v, int o) {
    const uint64_t lo = __shfl_xor_sync(0xffffffffu, (uint64_t)v, o);
    const uint64_t hi = __shfl_xor_sync(0xffffffffu, (uint64_t)(v >> 64), o);
    return ((uwide)hi << 64) | lo;
}

// The warp's ring sum (`Z/2^128`, the host's wrapping `i128` sum); every lane holds it.
__device__ __forceinline__ wide warp_sum(wide v) {
    uwide u = (uwide)v;
    for (int o = 16; o > 0; o >>= 1) {
        u += shfl_wide(u, o);
    }
    return (wide)u;
}

__device__ __forceinline__ uint64_t warp_sum_u64(uint64_t v) {
    for (int o = 16; o > 0; o >>= 1) {
        v += __shfl_xor_sync(0xffffffffu, v, o);
    }
    return v;
}

__device__ __forceinline__ int64_t warp_max_signed(int64_t v) {
    uint64_t key = (uint64_t)v ^ ((uint64_t)1 << 63);
    for (int o = 16; o > 0; o >>= 1) {
        const uint64_t w = __shfl_xor_sync(0xffffffffu, key, o);
        key = w > key ? w : key;
    }
    return (int64_t)(key ^ ((uint64_t)1 << 63));
}

__device__ __forceinline__ uint64_t warp_max_u64(uint64_t v) {
    for (int o = 16; o > 0; o >>= 1) {
        const uint64_t w = __shfl_xor_sync(0xffffffffu, v, o);
        v = w > v ? w : v;
    }
    return v;
}

// -------------------------------------------------------------------------------------------
// the batch

// The batch's declaration, material, rings, regions and the tick's carriers. Every entry takes it by
// value; a tick's launches set its carriers.
struct FieldWords {
    uint32_t D, H, n, still, f, A, frames;
    // The lanes the face is charted in (§16.40), `D / lanes` coordinates each.
    uint32_t lanes;
    // The gain's shift, negative where it amplifies (`Declaration::score_shift`), the classes'
    // shells `b` (`class_trits`) and their count `3^b`.
    int32_t beta;
    uint32_t ctrits, nclasses;
    // The contact covector's carrier: `|δs| < 2^dsbits` (`Declaration::contact_return_bits`).
    uint32_t dsbits;
    uint32_t M, M2, span, digits;
    uint32_t T, R;
    // The crowds' slots a receiver keeps (`2 (levels − 1)` for the reach).
    uint32_t slots, band;
    uint64_t E;
    // `ln 2` on `2^(−30)`, the weights' return reads it (two words of a signed 128-bit value).
    uint64_t ln2_lo, ln2_hi;
    const int32_t *theta;
    uint64_t enc, enc_before, enc_after, q, q_bias, v, v_bias, out, out_bias, a, a_bias, b, b_bias, w, w_bias, read, read_bias;
    uint64_t rq, rv, rout, ra, rb, rw, rread;
    const int64_t *phasor;
    const uint64_t *ring_off;
    const uint64_t *ring_n;
    // Each turned slot's skin decay on `2^(−30)` at every distance within the reach, `[slot][d]`
    // with stride `dreach` (`Constitution::decays`).
    const int64_t *decay;
    uint64_t dreach;
    const uint64_t *roots;
    const uint32_t *site_region;
    const uint32_t *site_pos;
    const uint32_t *region_off;
    const uint64_t *region_eoff;
    const uint32_t *classes;
    const uint8_t *unresolved;
    // A definite site: known (resolved and carrying no mixture) or locked (a foil, §14.1).
    const uint8_t *definite;
    // [E] Each site's row computed (the host's `Region::window`); null where no region of the batch cuts its room.
    const uint8_t *computed;
    // Each site whose blank face a clock reads (the host's `pass`); the blank clock's face kernels read it as the open sites.
    const uint8_t *blank_read;
    // The carried mixtures: site `t`'s shares are `mix_class`, `mix_share` over `mix_off[t]..mix_off[t + 1]`
    // (none where the site is not carried).
    const uint32_t *mix_off;
    const uint32_t *mix_class;
    const uint32_t *mix_share;
    uint32_t *status;
    // The site pairs the contact met, a word a head (`Σ_i |S_i^h|` over every row and tick).
    unsigned long long *met;
    // The tick's carriers the frame, the contact and the pair contact read and write (the charts'
    // reads and scales are passed to their own launches).
    int64_t *x;
    int64_t *qkv;
    int64_t *qf, *vf;
    // The tick's classes `[h][t]`, each region's class offsets `[h][r][2·3^b + 1]` (relative to its
    // members; class `c`'s definite members at `2c`, its others at `2c + 1`) and its members `[h][t]`
    // (places within the region, ascending within each).
    uint32_t *cls;
    uint32_t *class_off;
    uint32_t *members;
    // Each definite receiver's probed classes (§15.2's multi-probe, §16.19): their number `pn[h][t]` and the
    // classes `pcls[h][t][2^b]`, its probe's own class first, and the receivers that probe each class: offsets
    // `poff[h][r][3^b + 1]` and members `pmem[h][t]` (places within the region, in the atomic's order).
    uint32_t *pn;
    uint32_t *pcls;
    uint32_t *poff;
    uint32_t *pmem;
    // The dense shares `p_ij` on `2^(−63)` (the support's entries only); while a row is read, its score.
    // `e_prev` is the previous tick's (the echo's round trip, §15.3).
    uint64_t *e;
    const uint64_t *e_prev;
    int64_t *y;
    int64_t *pa, *pb, *pc;
    // The tick's magnitude (the binary length of the largest unit word, `bits[0]`) and the
    // exponential's resident face.
    uint32_t *bits;
    const uint64_t *face;
    // The row's least whole bit `[h][t]` (read by the exposure), each head's prefix sums of the definite
    // sites' unit words and values `[h][row][span]` and their counts `[h][row]` (`row = region_off[r] +
    // r + t`, a region's `S + 1` rows, §14.10), and each receiver's crowd shares `[h][t][slots]`.
    int64_t *amin;
    wide *sw, *sv;
    uint64_t *sc;
    uint64_t *ce;
    // The reverse's scratch: the crowds' difference arrays over the places `[row][span]`.
    wide *cv, *cw;
    // The site moments `[t][2M]` (§15.1), each site's echo `B` and its logits (§15.3) and the round trips
    // `Σ_j p_ij^(t+1) p_ji^(t)` a site (`[t]`, 128 bits).
    int64_t *moment;
    const uint8_t *echo_has;
    const uint64_t *echo_b;
    const int64_t *echo_logits;
    wide *trips;
    // The unit words on 32 bits `[h][t][span]` (what `field_unit` fits them to), and the skins `[h][d][n]` on
    // 32 bits (`D ≤ 2^30`; a still head's the exact 1): the exposure reads a source's whole row as four vector
    // loads, and its skins as two.
    int32_t *qf32;
    const uint32_t *decay_t;
    // The reverse's pair covectors `⟨δỹ_i, D ṽ_j⟩` at the region block's dense address (one head's, each head's
    // rows computing them once for both of their passes).
    wide *dpb;
    // A region's definite sites' places and its open ones' (head-independent, ascending), `dlist[dstart[r] ..
    // dstart[r + 1]]` and `olist[ostart[r] .. ostart[r + 1]]` (§15.9: an open receiver hears every definite site, and
    // a definite source is heard by every open one).
    const uint32_t *dlist;
    const uint32_t *dstart;
    const uint32_t *olist;
    const uint32_t *ostart;
    // The locks' temperatures (§15.10): the material's `temper` family (`theta[temper_at + 2 h + kind]` holds `log₂ T`, kind 0 a
    // class receiver, 1 a listener, on `2^(−24)`), the covector buffer the reverse adds their covectors to, and,
    // on a return, the pairs' locks at unit gain `S` (`sb`, at the dense address, a tick's).
    uint64_t temper_at;
    // [the lead, November 21] Each head's friction of distance (`theta[friction_at + 2 h + kind]` on `2^(−16)` bits an octave, the host's
    // `Declaration::friction`); `UINT64_MAX` where the field has none.
    uint64_t friction_at;
    // [the lead, November 21] The friction's gate (`theta[gate_at + h D + i]`, `a_h` on `2^(−24)`, the host's `Declaration::friction_gate`;
    // `UINT64_MAX` where none), its largest word, the tick's gate `[t][H]` on `2^(−16)` bits an octave and its covector `[t][H]`.
    uint64_t gate_at;
    uint64_t rgate;
    int64_t *fgate;
    int64_t *dfgate;
    // The temperatures' fine roots (§16.12): the exponential's roots 17 to 24 on `2^(−62)` (`Constitution::fine_exponential`).
    const uint64_t *fine_roots;
    wide *gcov;
    int64_t *sb;
    // Every receiver's probe (§16.19): its chart of the read `pr` `[t][2M]`, framed and at unit power by head `pq`
    // `[h][t][span]` (and on 32 bits, `pq32`) with its powers `pscale` `[h][t]`; the reverse's covector of it `dp`.
    int64_t *pr;
    int64_t *pq;
    int32_t *pq32;
    wide *pscale;
    int64_t *dp;
    // (the probe chart's family offsets and reach, read by the launches)
    uint64_t probe, probe_bias, rprobe;
    // The turned heads' own clocks (§16, Law 1): the heads that read a pace (`paced`), the pace family's offset in
    // the material, the half turn on `2^(−46)` (two words), each paced head's rate, clock and variation `[p][t]` on
    // `2^(−24)`, whether its pace is plain over each region `[p][r]` (every rate 1: the byte place), and its frames
    // `[p][t][n]` (int64 pairs on `2^(−30)`); the reverse's clock covectors `[p][t]` (`2^24 ∂/∂τ`, `2^24 ∂/∂σ`).
    uint32_t paced;
    uint64_t pace_at;
    uint64_t pi_lo, pi_hi;
    int64_t *kappa;
    int64_t *tau;
    int64_t *sigma;
    uint8_t *plain;
    int64_t *pframe;
    wide *gtau;
    wide *gsig;
    // The crowds' contact covectors `[h][t][slots]` the reverse keeps for the clock's skin return (§16).
    int64_t *cds;
    // [measurement, §16.20] Where set, the contact covector's magnitude by where its pairs lie, `[h][2]`: `Σ |δs|` over
    // the near pairs (`|i − j| < NEAR`) and over the far ones (the far pairs and the crowds), the host's
    // `Constitution::covector_shares`.
    wide *dsshare;
    // [§16.44] Where set, a tick's blanks' rates `[p][t]` (`field_blank_rates`), which its clocks run each silent open
    // site at, and the face they were read from (masses `[t][A]` and totals), whose shares the clocks' return reads.
    const int64_t *blank_rate;
    const uint64_t *blank_masses;
    const uwide *blank_totals;
    // [measurement] Where set, every silent place runs its own rate past the last arrival too (`Constitution::per_blank_clock`).
    uint64_t per_blank;
    // The depth rings' count (`Declaration::depth`): the last `depth` turned ring sets.
    uint64_t depth;
    // [the unified-theory reading of November 6, 10:31] Where set, past the last arrival a silent place runs at the bare rate
    // (`Constitution::bare_stretch`): no clamp to the stretch's first place, and no fold of its covector there.
    uint64_t bare_stretch;
    // [definition; theory, November 11 17:25 and November 12 (G98)] **The carry circles** (`Declaration::carry`): the last `carry` (`C`) of the
    // `f/2` complex contacts carry the scan `Q(t) = κ(t) b(t) + γ(t) Q(t∓1)`, `p(t) = a(t) Q(t∓1)` with the gate `γ = γ̂(q)/(1 + d₀ 2^ℓ)` (`carry_gate`,
    // the leak on its log chart) and the drive charged through the same leak, `κ = N₀ d/(1 + d)` (`carry_coupling`). `wg` and `wgb` are the circles'
    // charts' and biases' offsets in the material (`Loci::carry`, `carry_bias`) and `rg` the charts' reach; `pg` the charts' reads `q`, `ℓ`
    // `[t][2C]` (`2^(−16)`), `pgam` the gate `[t][2C]` (real parts then imaginary, `2^(−30)`), `pqm` the scan's operand `Q(t∓1)` `[t][2C]`, which the
    // reverse reads, and `pkb` the coupled drive `κ b` `[t][2C]` (real parts then imaginary, `2^(−16)`), which the scan reads.
    uint64_t carry;
    uint64_t wg;
    uint64_t wgb;
    uint64_t rg;
    int64_t *pg;
    int32_t *pgam;  // [realization; November 19, Neon's note §1b] |γ| < 1 on 2^(−30): every word fits 32 bits, half the store and its traffic
    // [realization; the lead, November 21] `Q` and `κ b` stand within 21 bits on the trained state (the carriers' census of November 20):
    // each word is kept on 32 bits, written through `fit32` (a word past them is refused), half the tape's words and their traffic.
    int32_t *pqm;
    int32_t *pkb;
    // [definition; theory, November 11 04:14, step S] **The skin's exponent from site addresses**: `2π σ_x = q_x k + r_x`, `0 ≤ r_x < k`, `k = (n ln 2) << 24` of the
    // slot, written once a (site, paced head, mode) in `field_paces` beside `σ`: `[p][l][t]` three words each, `q`, then `r`'s low and high 64 bits (`r < k` is held 128 bits wide
    // from the start: `k` passes `INT64_MAX` at `n ≥ 739` and 64 unsigned bits at `n ≥ 1478`, and the pair's compare is made on 128 bits from `k` itself).
    int64_t *saddr;
    // [definition; theory, November 12; the triad record (`2026-11-12_THE_LAW_ACROSS_A_PLACE_IS_HELD_BY_A_PUMPED_CONTACT…`) §3 and §4] **The triads**
    // (`Declaration::triads`): `triads` (`J`) complex triads, each the plain pair contact with one operand more, the word of two contacts through a
    // place: `p_k(t) = α_k(t) β_k(t − 1)`, `c^T_k(t) = p_k(t) γ_k(t + 1)`, and the return `W c + W_T c^T` summed whole with the bias before its one release.
    // `wt` and `wtb` are the chart's and its biases' offsets in the material (`Loci::triad`, `triad_bias`: `6J` rows of `D`, `A` then `B` then `G`,
    // row `k` the real part and row `J + k` the imaginary part within each) and `rt` the chart's reach; `wtr` the return's offset (`Loci::w_triad`,
    // `D` rows of `2J` columns, no bias of its own) and `rwt` its reach; `pabg` the chart's read `[t][6J]` (`2^(−16)`), `ptp` the products `p` and `pct`
    // the products `c^T` `[t][2J]` (real parts then imaginary, `2^(−16)`), which the reverse reads. Zero (and no kernel reads them) where `J = 0`.
    uint64_t triads;
    uint64_t wt;
    uint64_t wtb;
    uint64_t rt;
    uint64_t wtr;
    uint64_t rwt;
    int64_t *pabg;
    int64_t *ptp;
    int64_t *pct;
    // [definition; theory, November 16 19:10Z] Whether the triads' legs stand at the site (`Declaration::crossing`): `p = α(t) β(t)`, `c^T = p γ(t)` at
    // every site where it is one; the strand's legs where it is zero.
    uint64_t crossing;
    // [definition; theory, November 12, P50 step 1 and P51] **The clock's skins** (`field_skin_fill`): a paced head's skin of each support entry
    // `[p][entry][l]` at the row's support stride (atlas `tower.field-support-stride`): `entry = region_soff[r] + i K_r + k` for receiver `i`'s entry `k`,
    // `K_r = NEAR_SLOTS + D_r` (`D_r` the region's definite sites, `dstart`), `region_soff` the prefix of `S_r K_r` over the batch's regions and `E2` its
    // sum; and of each crowd edge `[p][t][slot][l]`. A 32-bit word each. Null where the batch keeps no store (no paced head, or a level whose paces are
    // plain), where nothing reads them.
    uint32_t *skin;
    uint32_t *cskin;
    const uint64_t *region_soff;
    uint64_t E2;
    // [definition; theory, November 12, P50 step 2] **A clock's near phases and skins** (`field_clock_fill`): for each moment mode `u` (`mcmap[u]`, the
    // moment kernels' map, `tm` of them) and site `g`, at the near offsets `d = ±1..±5` (`near_slot`), `ζ^(τ_(g+d) − τ_g)` as two 32-bit words
    // `mphase[u][g][slot][2]` and the skin `e^(−2π|σ_g − σ_(g+d)|/n)` as one `mskin[u][g][slot]`; the far skins stand in the crowd edges' store
    // `cskin`. One store, formed again for each clock where its moments are read. Null where the batch keeps none.
    int32_t *mphase;
    uint32_t *mskin;
    const uint32_t *mcmap;
    uint64_t tm;
    // [definition; agent-inferred, November 14, the ring record §4] **The field that reads twice** (`Declaration::mark`): the strengths'
    // offset in the material (`Loci::mark`, `α_b` for `enc`, `before`, `after` on `2^(−24)`), and on the second read each silent site's
    // shares of the face the first read gave it, `[t][A]` on `2^(−16)` (the host's `shares`, zero at a class whose share releases to zero and at
    // every site that is not silent; `field_mark_shares`). Null on a first read and on a field that reads once, where no kernel reads a mark.
    uint64_t mark_at;
    const uint32_t *mark_share;
    // [measurement; the lead, November 18, the frontier record §6] **The known stream** (the host's `Sided::Before`, a ruler's forward at `3`,
    // `Constitution::ruler_far`): where set, every site of the batch hears only what stands before it. A support entry and a crowd on the after
    // side meet no site, a still head shares a class's face among its members before the receiver, the opening and the moments read no after
    // row, a strand contact with the site after has no mate and a circle scanned from the right stays at rest; a region's first site meets no
    // source (the batch's `computed`). Zero is the law. [the record of the two streams §9] At `2` the strand's odd contacts face the past (the
    // host's `Region::past`, a ruler's forward at `9`): an odd plain contact's mate is the second site before, and a circle of odd contact is
    // scanned from the left as an even one's is.
    uint64_t before;
    // [definition; the lead, November 18, the frontier record §6] **A passage read by two streams** (the host's `Sided::Strand`, `Region::strand`): a
    // strand region's sites are its known stream's (the first `region_heard[r]` of them, every one known) and then as many open places, each at
    // the place of the known site of its index less that count. `site_place[g]` is each site's place (its position where the batch holds no
    // strand); a site's near field, falloff, plain frame, strand mate and circle are read by its place, an open place hears the known sites
    // before its place and is heard by no one. Null where the batch holds no strand: then a place is a position and every site is heard.
    const uint32_t *site_place;
    const uint32_t *region_heard;
    // [definition; the lead, November 19 (G-1119-7)] **The pumped circles** (the host's `Declaration::pump`): one where each circle's move also
    // reflects, `Q = κ b + γ Qm + η conj(Qm)`; the pump chart's and its bias's offsets in the material (`Loci::pump`, `pump_bias`) and the chart's
    // reach; and (set per tick) the chart's read `p` `[t][2C]` on `2^(−16)` and the pump `η` `[t][2C]` on `2^(−30)` (`|η| < 1`, so 32 bits). Zero
    // (null) where the circles are not pumped, where no kernel reads them.
    uint64_t pump;
    uint64_t wp;
    uint64_t wpb;
    uint64_t rp;
    int64_t *pp;
    int32_t *peta;
    // [definition; the lead, November 24] **Each turned ring's skin denominator and rate of fade** (the host's
    // `Constitution::skin_denominator_of` and `skin_rate`): `k = n ln 2 2^24 / γ` and `b γ` on `2^(−30)`, a turned slot each, the constant skin's
    // words where the rings do not hold their fades; and, where they do (`Declaration::fade`), the material's covector at the fades `[slot]`, its
    // terms summed in any order (null where they do not).
    const wide *skin_k;
    const wide *skin_b;
    wide *gfade;
    // [the lead, November 25] Where the classes fade at their own rates, the material's offset of the paced heads' fade rows (the host's
    // `Loci::fade_rate`, one row of `A + 1` a paced head); `UINT64_MAX` where they do not.
    uint64_t fade_rate_at;
    // [definition; the lead, November 25, Fable's construction] **A passage read as its consecutive stretches** (the host's
    // `Region::stretches`, `ClassLists::cut_for`): each site's stretch start, the place where the stretch of an open place of a joined passage
    // begins, zero for every other site. An open place past its passage's first stretch hears the known sites from its stretch start on one by
    // one, those before it only where they stand in its probe's classes, and each octave's crowd before it. Null where the batch holds none.
    const uint32_t *site_stretch;
};

// [the strand's two streams] Site `g`'s place on its passage (`FieldWords::site_place`), its position where the batch holds no strand.
__device__ __forceinline__ uint32_t place_of(const FieldWords &w, uint64_t g) {
    return w.site_place ? w.site_place[g] : w.site_pos[g];
}

// [the strand's two streams] The sites of region `r` that can be heard: its known stream's, every one of its `sites` where it is no strand.
__device__ __forceinline__ uint32_t heard_of(const FieldWords &w, uint32_t r, uint32_t sites) {
    return w.region_heard ? w.region_heard[r] : sites;
}

// [the strand's two streams] An open place of a strand's second stream: a site past its region's known stream.
__device__ __forceinline__ bool twin_site(const FieldWords &w, uint64_t g) {
    if (!w.region_heard) {
        return false;
    }
    return w.site_pos[g] >= w.region_heard[w.site_region[g]];
}

// [the lead, November 25] Site `g`'s stretch start in a passage read as its stretches (`FieldWords::site_stretch`), zero where it has none.
__device__ __forceinline__ uint32_t stretch_of(const FieldWords &w, uint64_t g) {
    return w.site_stretch ? w.site_stretch[g] : 0;
}

// [the lead, November 25] Whether a receiver's probed classes (`pcls`, `n` of them) hold class `c`.
__device__ __forceinline__ bool probes_class(const uint32_t *pcls, uint32_t n, uint32_t c) {
    for (uint32_t q = 0; q < n; q++) {
        if (pcls[q] == c) {
            return true;
        }
    }
    return false;
}

// [the record of the two streams §9 and §15] The known stream's word (`FieldWords::before`) is one more than its two bits: the strand's
// odd contacts facing the past (the first), and the row of the site after reading the second site before (the second).
__device__ __forceinline__ bool before_past(const FieldWords &w) {
    return w.before != 0 && ((w.before - 1) & 1) != 0;
}

__device__ __forceinline__ bool before_second(const FieldWords &w) {
    return w.before != 0 && ((w.before - 1) & 2) != 0;
}

// [definition; agent-inferred, November 2] **A head's pace index** (§16, `Constitution::paces`): the heads that carry a moment
// (a turned ring set) in order, `−1` for the rest.
__device__ __forceinline__ int32_t paced_index(const FieldWords &w, uint32_t h) {
    const uint32_t set = h % w.frames;
    if (set < w.still) {
        return -1;
    }
    return (int32_t)((h / w.frames) * (w.frames - w.still) + set - w.still);
}

// [definition; agent-inferred, November 6] A depth ring (`Declaration::is_depth`): a turned ring set among the last
// `depth`, turning by its located increments alone, with no skin and no moment.
__device__ __forceinline__ bool depth_head(const FieldWords &w, uint32_t h) {
    const uint32_t set = h % w.frames;
    return set >= w.still && set + w.depth >= w.frames;
}

// The frame of local mode `l` of head `h` at the batch's site `g`: the identity in a head of a still ring
// set (`h mod frames < still`), the mode's ring in a turned one (slot `l (frames − still) + set − still`)
// at the site's place.
__device__ __forceinline__ void frame_of(const FieldWords &w, uint64_t g, uint32_t h, uint32_t l, wide *ur, wide *ui) {
    const uint32_t set = h % w.frames;
    if (set < w.still) {
        *ur = (wide)1 << MOVE_BITS;
        *ui = 0;
        return;
    }
    // A turned head's frame is its own clock's (§16, Law 1), the byte place where its pace is plain.
    const int32_t p = paced_index(w, h);
    if (p >= 0 && (!w.plain[(uint64_t)p * w.R + w.site_region[g]] || depth_head(w, h))) {
        const uint64_t at = ((uint64_t)p * w.T + g) * w.n + l;
        *ur = w.pframe[2 * at];
        *ui = w.pframe[2 * at + 1];
        return;
    }
    const uint32_t place = place_of(w, g);
    const uint32_t slot = l * (w.frames - w.still) + set - w.still;
    const uint64_t at = w.ring_off[slot] + place % w.ring_n[slot];
    *ur = w.phasor[2 * at];
    *ui = w.phasor[2 * at + 1];
}

// [definition; agent-inferred, November 1] **The skin decay of local mode `l` of head `h` across `d`
// sites** (`Constitution::decay`): `e^(−2π d/n)` on `2^(−30)` in a turned head; a still head's is the exact
// `1`, read by the callers as no decay at all.
__device__ __forceinline__ wide decay_of(const FieldWords &w, uint32_t h, uint32_t l, uint32_t d) {
    const uint32_t set = h % w.frames;
    return w.decay[(uint64_t)(l * (w.frames - w.still) + set - w.still) * w.dreach + d];
}

// A known site: resolved and carrying no mixture (its class arrived). The closure's holders are the
// known sites of a receiver's alphabet class (`holds`).
__device__ __forceinline__ bool known_site(const FieldWords &w, uint64_t g) {
    return w.unresolved[g] == 0 && w.mix_off[g] == w.mix_off[g + 1];
}

// A definite site (§14.1): known, or locked (a foil). Only definite sources are heard past the near
// field, and each class lists its definite members first.
// [E] A receiver outside every window of a cut room meets no source: its row is not met, its current is zero and it returns
// nothing (the host's `Constitution::tick`).
__device__ __forceinline__ bool skipped_row(const FieldWords &w, uint64_t g) {
    return w.computed != nullptr && w.computed[g] == 0;
}

__device__ __forceinline__ bool definite_site(const FieldWords &w, uint64_t g) {
    return w.definite[g] != 0;
}


// A head of a still ring set (its modes unframed): carrying no skin (`Constitution::decay` is `(1, 0)`).
__device__ __forceinline__ bool still_head(const FieldWords &w, uint32_t h) {
    return h % w.frames < w.still;
}


// A head carrying no skin (`Constitution::decay` is `(1, 0)`): a still ring set's, or a depth ring's.
__device__ __forceinline__ bool skinless(const FieldWords &w, uint32_t h) {
    return still_head(w, h) || depth_head(w, h);
}

// A value carried across a pair by its skin decay: `release(D v, 30)` in a turned head, `v` in a still
// one (`decayed`).
__device__ __forceinline__ wide carried(const FieldWords &w, uint32_t h, uint32_t l, uint32_t d, int64_t v) {
    return skinless(w, h) ? (wide)v : rel(decay_of(w, h, l, d) * (wide)v, MOVE_BITS);
}

// The skin decay itself, `D` on `2^(−30)`: the exact `1` of a still head.
__device__ __forceinline__ wide decay_raw(const FieldWords &w, uint32_t h, uint32_t l, uint32_t d) {
    return skinless(w, h) ? (wide)1 : decay_of(w, h, l, d);
}

// A wide value carried across `d` sites by its skin decay: `release(D v, 30)` in a turned head, `v` in
// a still one (`decayed_wide`).
__device__ __forceinline__ wide carried_wide(const FieldWords &w, uint32_t h, uint32_t l, uint32_t d, wide v) {
    return skinless(w, h) ? v : rel(decay_of(w, h, l, d) * v, MOVE_BITS);
}


// `e^(a + i b)` on `2^(−30)`, `a`, `b` on `2^(−30)` (the host's `exp_series`): the series summed until its term
// releases to zero at the grain.
__device__ void exp_series_dev(wide a, wide b, wide *re_out, wide *im_out) {
    wide tr = (wide)1 << MOVE_BITS, ti = 0, sr = tr, si = 0, k = 1;
    for (;;) {
        const wide re = rel(tr * a - ti * b, MOVE_BITS);
        const wide im = rel(tr * b + ti * a, MOVE_BITS);
        tr = div_nearest(re, k);
        ti = div_nearest(im, k);
        if (tr == 0 && ti == 0) {
            break;
        }
        sr += tr;
        si += ti;
        k += 1;
    }
    *re_out = sr;
    *im_out = si;
}

// [definition; theory, November 12, P50 step 3] **The turn's series on the words its bounds prove** (`exp_series_dev(0, b)`'s integers, every
// bit kept). The turn's argument is a centred phase `b = release(θ, 16)` on `2^(−30)`, `|θ| < π`: `|b| ≤ ⌊π 2^30⌉ = 3,373,259,426 < 2^32`.
// - The first argument is zero at every call (the turn), so its products are dropped: `re = release(−t_i b, 30)`, `im = release(t_r b, 30)`.
// - A term is at most `max_k π^k/k! 2^30 ≈ 5.17 · 2^30` exactly (at `k = 3`) and carries at most one unit of rounding a step forward by `|θ|/k`,
//   so `|t| < 6 · 2^30 < 2^33`; a product `t b` is under `2^65` and is formed on 64 bits only where the two magnitudes' binary lengths sum to at
//   most 62 (then under `2^62`, its release's half added without carry), on 128 bits otherwise (no 64-bit bound is proved for every step: the
//   first steps near a half turn pass `2^63`).
// - A released product is under `2^33 · 2^32 / 2^30 + 1 < 2^35` and the sums under `e^π · 2^30 + 2^10 < 2^35`: 64-bit words.
// - The quotient by the step `k` (`div_nearest(x, k)`, half away from zero) is `⌊n/k⌋` of `n = |x| + ⌊k/2⌋ < 2^36`, read as the high word of
//   `n · m_k`, `m_k = ⌈2^64/k⌉` (`SERIES_MAGIC`, the reciprocals' resident face at the grain `2^(−64)`): with `m_k k = 2^64 + e`, `0 ≤ e < k`,
//   `n m_k / 2^64 = n/k + n e/(k 2^64)` and `n e < 2^36 · 2^6 < 2^64`, so the floor is `⌊n/k⌋`. Past `SERIES_STEPS` (never reached under the
//   argument's bound: the terms release to zero by the 25th step) the quotient is the 64-bit division, the same integer.
#define SERIES_STEPS 64
struct SeriesMagic {
    uint64_t m[SERIES_STEPS + 1];
};
constexpr SeriesMagic series_magic_of() {
    SeriesMagic t{};
    for (uint32_t k = 2; k <= SERIES_STEPS; ++k) {
        t.m[k] = UINT64_MAX / k + 1;
    }
    return t;
}
__constant__ SeriesMagic SERIES_MAGIC = series_magic_of();

// `div_nearest(x, k)` for `|x| < 2^35`, `1 ≤ k`.
__device__ __forceinline__ int64_t series_quotient(int64_t x, uint32_t k) {
    const uint64_t n = (uint64_t)(x >= 0 ? x : -x) + (k >> 1);
    const uint64_t q = k == 1 ? n : k <= SERIES_STEPS ? __umul64hi(n, SERIES_MAGIC.m[k]) : n / k;
    return x >= 0 ? (int64_t)q : -(int64_t)q;
}

// `release(t b, 30)` for `|t| < 2^33`, `|b| < 2^32`: on 64 bits where the magnitudes' lengths prove the product under `2^62`.
__device__ __forceinline__ int64_t series_product(int64_t t, int64_t b) {
    if (bit_length(mag64(t)) + bit_length(mag64(b)) <= 62) {
        const int64_t x = t * b;
        const int64_t half = (int64_t)1 << (MOVE_BITS - 1);
        return (x + half - (int64_t)(x < 0)) >> MOVE_BITS;
    }
    return (int64_t)rel((wide)t * (wide)b, MOVE_BITS);
}

// `e^(i b)` on `2^(−30)` for the turn's argument `b` (`exp_series_dev(0, b)`, the same integers).
__device__ void turn_series_dev(int64_t b, wide *re_out, wide *im_out) {
    int64_t tr = (int64_t)1 << MOVE_BITS, ti = 0, sr = tr, si = 0;
    for (uint32_t k = 1;; ++k) {
        const int64_t re = series_product(-ti, b);
        const int64_t im = series_product(tr, b);
        tr = series_quotient(re, k);
        ti = series_quotient(im, k);
        if (tr == 0 && ti == 0) {
            break;
        }
        sr += tr;
        si += ti;
    }
    *re_out = sr;
    *im_out = si;
}

// [measurement; theory, November 12, P50 step 3] The turn's series against the wide one on a sweep of arguments (`exp_series_dev(0, b)`, the
// reference the narrow series keeps every bit of): each argument's two faces, the narrow's then the wide's.
extern "C" __global__ void field_series_check(const int64_t *bs, uint64_t count, int64_t *out) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < count; c += (uint64_t)gridDim.x * blockDim.x) {
        wide nr, ni, wr, wi;
        turn_series_dev(bs[c], &nr, &ni);
        exp_series_dev(0, (wide)bs[c], &wr, &wi);
        out[4 * c] = (int64_t)nr;
        out[4 * c + 1] = (int64_t)ni;
        out[4 * c + 2] = (int64_t)wr;
        out[4 * c + 3] = (int64_t)wi;
    }
}

// [definition; agent-inferred, November 2] **The turn's face at a clock** `ρ` on `2^(−24)` (the host's
// `turn_phasor`): `e^(2πi ρ/n)`, `ρ` in `(−n/2, n/2]`, its four quarter points exact.
__device__ void turn_phasor_dev(const FieldWords &w, wide rho, uint64_t n, wide *re, wide *im) {
    const wide one = (wide)1 << MOVE_BITS;
    const wide period = (wide)n << PACE_BITS;
    wide r = rho % period;
    if (r < 0) {
        r += period;
    }
    const wide c = 2 * r > period ? r - period : r;
    if (c == 0) {
        *re = one;
        *im = 0;
        return;
    }
    if (2 * c == period) {
        *re = -one;
        *im = 0;
        return;
    }
    if (4 * c == period) {
        *re = 0;
        *im = one;
        return;
    }
    if (4 * c == -period) {
        *re = 0;
        *im = -one;
        return;
    }
    const wide pi = (wide)(((uwide)w.pi_hi << 64) | (uwide)w.pi_lo);
    const wide theta = div_nearest(2 * pi * c, period);
    turn_series_dev((int64_t)rel(theta, 16), re, im);
}

// The face of turned slot `slot` at a clock `ρ` (the host's `Constitution::turn`): the resident ring at a whole place it
// holds, the series otherwise (the same bits).
__device__ void turn_dev(const FieldWords &w, uint32_t slot, wide rho, wide *re, wide *im) {
    const uint64_t n = w.ring_n[slot];
    const uint64_t resident = n < w.dreach ? n : w.dreach;
    if ((rho & (((wide)1 << PACE_BITS) - 1)) == 0) {
        wide r = (rho >> PACE_BITS) % (wide)n;
        if (r < 0) {
            r += (wide)n;
        }
        if ((uint64_t)r < resident) {
            const uint64_t at = w.ring_off[slot] + (uint64_t)r;
            *re = w.phasor[2 * at];
            *im = w.phasor[2 * at + 1];
            return;
        }
    }
    turn_phasor_dev(w, rho, n, re, im);
}

// [definition; agent-inferred, November 2] **The skin across a variation** `s` on `2^(−24)` of turned slot `slot`
// (the host's `Constitution::skin`, `skin_of`): the resident decay at a whole distance within the reach, otherwise
// `e^(−2π|s|/n)` read through the exponential's face, `release(below_one(−bits), 32)` with `bits = div_nearest(2π |s|,
// (n ln 2) 2^24)` on `2^(−16)`.
__device__ __forceinline__ wide skin_k(const FieldWords &w, uint32_t slot) {
    return w.skin_k[slot];
}

// [definition; theory, November 11 04:14, step S] **The skin across a variation from the two sites' addresses.** `div_nearest(2π |σ_i − σ_j|, k)` for the later site `a`
// (the larger `σ`) and the other `b`, with `2π σ_x = q_x k + r_x`: `Q = q_a − q_b`, `R = r_a − r_b`; where `R < 0`, `Q −= 1` and `R += k` (the borrow: the carry law's
// `winding_add`, Geometry/PhaseCarry); then `bits = Q + [R + ⌊k/2⌋ ≥ k]` (the rounding carry: `winding_add_right`). The same integer as the division, with none run in a pair.
__device__ __forceinline__ wide skin_pair(const FieldWords &w, uint32_t slot, uint32_t l, int32_t p, uint64_t gi, uint64_t gj) {
    const wide si = (wide)w.sigma[(uint64_t)p * w.T + gi], sj = (wide)w.sigma[(uint64_t)p * w.T + gj];
    wide s = si - sj;
    s = s < 0 ? -s : s;
    if ((s & (((wide)1 << PACE_BITS) - 1)) == 0 && (uint64_t)(s >> PACE_BITS) < w.dreach) {
        return (wide)w.decay[(uint64_t)slot * w.dreach + (uint64_t)(s >> PACE_BITS)];
    }
    const uint64_t base = ((uint64_t)p * w.n + l) * w.T;
    const uint64_t a = 3 * (base + (si < sj ? gj : gi)), b = 3 * (base + (si < sj ? gi : gj));
    const wide ra = (wide)(((uwide)(uint64_t)w.saddr[a + 2] << 64) | (uwide)(uint64_t)w.saddr[a + 1]);
    const wide rb = (wide)(((uwide)(uint64_t)w.saddr[b + 2] << 64) | (uwide)(uint64_t)w.saddr[b + 1]);
    wide Q = (wide)w.saddr[a] - (wide)w.saddr[b];
    wide R = ra - rb;
    const wide k = skin_k(w, slot);
    if (R < 0) {
        Q -= 1;
        R += k;
    }
    const wide bits = Q + (R + (k >> 1) >= k ? 1 : 0);
    return rel((wide)below_one_face(-bits, w.face, w.digits), UNIT_BITS - MOVE_BITS);
}

__device__ wide skin_dev(const FieldWords &w, uint32_t slot, wide s) {
    s = s < 0 ? -s : s;
    if ((s & (((wide)1 << PACE_BITS) - 1)) == 0 && (uint64_t)(s >> PACE_BITS) < w.dreach) {
        return (wide)w.decay[(uint64_t)slot * w.dreach + (uint64_t)(s >> PACE_BITS)];
    }
    const wide pi = (wide)(((uwide)w.pi_hi << 64) | (uwide)w.pi_lo);
    const wide bits = div_nearest(2 * pi * s, skin_k(w, slot));
    return rel((wide)below_one_face(-bits, w.face, w.digits), UNIT_BITS - MOVE_BITS);
}


// Whether head `h`'s skins and frames read its own clock over the region of batch site `g` (a paced head whose
// pace is not plain there).
__device__ __forceinline__ bool paced_at(const FieldWords &w, uint32_t h, uint64_t g) {
    const int32_t p = paced_index(w, h);
    return p >= 0 && !w.plain[(uint64_t)p * w.R + w.site_region[g]];
}

// [definition; agent-inferred, November 2] **The skin of local mode `l` of head `h` between batch sites `gi` and `gj`**
// (the host's `pair_decay`): on a paced head its variation's, `e^(−2π |σ_i − σ_j|/n)`; else the byte distance's
// `gap`. A still or clock head is the caller's (`still_head`).
__device__ __forceinline__ wide skin_ij(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint64_t gj, uint32_t gap) {
    if (paced_at(w, h, gi)) {
        const int32_t p = paced_index(w, h);
        const uint32_t slot = l * (w.frames - w.still) + h % w.frames - w.still;
        return skin_pair(w, slot, l, p, gi, gj);
    }
    return decay_of(w, h, l, gap);
}

// The skin itself between two sites, the exact `1` of a still head.
__device__ __forceinline__ wide skin_raw(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint64_t gj, uint32_t gap) {
    return skinless(w, h) ? (wide)1 : skin_ij(w, h, l, gi, gj, gap);
}

// A value carried across a pair by its skin: `release(D v, 30)` in a turned head, `v` in a still one.
__device__ __forceinline__ wide carried_ij(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint64_t gj, uint32_t gap, int64_t v) {
    return skinless(w, h) ? (wide)v : rel(skin_ij(w, h, l, gi, gj, gap) * (wide)v, MOVE_BITS);
}

// A wide value carried alike.
__device__ __forceinline__ wide carried_wide_ij(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint64_t gj, uint32_t gap, wide v) {
    return skinless(w, h) ? v : rel(skin_ij(w, h, l, gi, gj, gap) * v, MOVE_BITS);
}

// [definition; theory, November 12, P50 step 1 (G116 a); the engine's record §4 and §6] **A pair's skin is formed once a clock.** A paced head's skin
// across a pair depends on the pair, the head, the mode and the clock alone (`skin_pair`), so it is formed once for each support pair and each crowd
// edge of the head where its pace is not plain, by one launch after the clock is set (`field_skin_fill`: at each tick's forward before the exposure,
// and again at each tick's return for that tick's clock), and read from there by the lock, the numerators, the rows, the columns and the skin's
// return: the same integer `skin_ij` forms, read in place of formed again. A word holds a skin on 32 bits: a skin is at most 1 on `2^(−30)`
// (`skin_pair` releases a face of at most `2^62` by 32 bits, and the resident decay is at most `2^30`), so every formed word is at most `2^30`; a word
// above it was never formed (`SKIN_UNFILLED`, which the test build writes over the store before each clock's fill), and reading one is a refusal.
#define SKIN_UNFILLED 0xFFFFFFFFu
__device__ __forceinline__ wide skin_word(const FieldWords &w, uint32_t v) {
    if (v > ((uint32_t)1 << MOVE_BITS)) {
        atomicOr(w.status, REFUSED_UNFILLED);
        return 0;
    }
    return (wide)v;
}

// [definition; theory, November 12, P51] **A row's support stride** (atlas `tower.field-support-stride`, applied to the clock's skins): region `r`'s rows
// are `K_r = NEAR_SLOTS + D_r` entries long, every row's support fitting it (an open row's is the near field and the region's `D_r` definite sites; a
// definite row's the near field and its probed classes' definite runs, which are disjoint because its probed classes are distinct, `probe_classes`:
// each crossing set changes a distinct set of trits), and receiver `i`'s entry `k` stands at `region_soff[r] + i K_r + k`.
__device__ __forceinline__ uint64_t support_row(const FieldWords &w, uint32_t r, uint32_t i) {
    const uint64_t stride = NEAR_SLOTS + (uint64_t)(w.dstart[r + 1] - w.dstart[r]);
    return w.region_soff[r] + (uint64_t)i * stride;
}

// The store's word of mode `l` of paced head `p` at a support entry's address `entry` (`support_row` plus the entry), and of a crowd edge of receiver `g`.
__device__ __forceinline__ wide pair_skin_word(const FieldWords &w, int32_t p, uint64_t entry, uint32_t l) {
    if (w.skin == nullptr) {
        atomicOr(w.status, REFUSED_UNFILLED);
        return 0;
    }
    return skin_word(w, w.skin[((uint64_t)p * w.E2 + entry) * w.n + l]);
}

// [realization; the lead, November 21, the contact kernels' source counters] **A staged term's skins**: the `n ≤ 8` modes' words of paced head
// `p` at support entry `entry` read once, as `pair_skin_word` reads each (a word above `2^30` was never formed: it is refused and enters as zero),
// into the warp's staged row, so that the lane holding a chunk's term issues its loads beside every other term's.
__device__ __forceinline__ void stage_skin_words(const FieldWords &w, int32_t p, uint64_t entry, uint32_t n, uint32_t *out) {
    const uint32_t *src = w.skin + ((uint64_t)p * w.E2 + entry) * n;
    uint32_t v[8];
    if (n == 8) {
        const uint4 *s4 = reinterpret_cast<const uint4 *>(src);
        const uint4 a = s4[0], b = s4[1];
        v[0] = a.x; v[1] = a.y; v[2] = a.z; v[3] = a.w;
        v[4] = b.x; v[5] = b.y; v[6] = b.z; v[7] = b.w;
    } else {
#pragma unroll
        for (uint32_t l = 0; l < 8; l++) {
            v[l] = l < n ? src[l] : 0;
        }
    }
#pragma unroll
    for (uint32_t l = 0; l < 8; l++) {
        if (l < n) {
            out[l] = (uint32_t)skin_word(w, v[l]);
        }
    }
}

// A crowd's slot from its octave and side (`crowd_at`: `level = 2 + slot/2`, the even slots on the left).
__device__ __forceinline__ uint32_t crowd_slot_of(uint32_t level, bool right) {
    return 2 * (level - 2) + (right ? 1u : 0u);
}

__device__ __forceinline__ wide crowd_skin_word(const FieldWords &w, int32_t p, uint64_t g, uint32_t level, bool right, uint32_t l) {
    if (w.cskin == nullptr) {
        atomicOr(w.status, REFUSED_UNFILLED);
        return 0;
    }
    return skin_word(w, w.cskin[(((uint64_t)p * w.T + g) * w.slots + crowd_slot_of(level, right)) * w.n + l]);
}

// The eight modes' skins of a support entry (a head of eight modes) as two 16-octet loads: `(p E2 + entry) 8` words is a multiple of 32 octets.
__device__ __forceinline__ void pair_skins8(const FieldWords &w, int32_t p, uint64_t entry, uint32_t (&dec)[8]) {
    if (w.skin == nullptr) {
        atomicOr(w.status, REFUSED_UNFILLED);
#pragma unroll
        for (int l = 0; l < 8; l++) {
            dec[l] = 0;
        }
        return;
    }
    const uint4 *s4 = reinterpret_cast<const uint4 *>(w.skin + ((uint64_t)p * w.E2 + entry) * 8);
    const uint4 a = s4[0], b = s4[1];
    dec[0] = a.x; dec[1] = a.y; dec[2] = a.z; dec[3] = a.w;
    dec[4] = b.x; dec[5] = b.y; dec[6] = b.z; dec[7] = b.w;
    uint32_t top = 0;
#pragma unroll
    for (int l = 0; l < 8; l++) {
        top = max(top, dec[l]);
    }
    if (top > ((uint32_t)1 << MOVE_BITS)) {
        // A word no fill formed enters no sum: the row reads zero skins and the batch is refused.
        atomicOr(w.status, REFUSED_UNFILLED);
#pragma unroll
        for (int l = 0; l < 8; l++) {
            dec[l] = 0;
        }
    }
}

// `skin_ij` of receiver `gi`'s support entry at its address `entry`, read from the clock's store.
__device__ __forceinline__ wide skin_ij_at(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint64_t entry, uint32_t gap) {
    if (paced_at(w, h, gi)) {
        return pair_skin_word(w, paced_index(w, h), entry, l);
    }
    return decay_of(w, h, l, gap);
}

__device__ __forceinline__ wide skin_raw_at(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint64_t entry, uint32_t gap) {
    return skinless(w, h) ? (wide)1 : skin_ij_at(w, h, l, gi, entry, gap);
}

__device__ __forceinline__ wide carried_ij_at(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint64_t entry, uint32_t gap, int64_t v) {
    return skinless(w, h) ? (wide)v : rel(skin_ij_at(w, h, l, gi, entry, gap) * (wide)v, MOVE_BITS);
}

// `skin_ij` of receiver `gi`'s crowd edge at `level` on its side (the place `2^level` away), read from the clock's store.
__device__ __forceinline__ wide crowd_skin_ij(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint32_t level, bool right) {
    if (paced_at(w, h, gi)) {
        return crowd_skin_word(w, paced_index(w, h), gi, level, right, l);
    }
    return decay_of(w, h, l, (uint32_t)1 << level);
}

__device__ __forceinline__ wide crowd_skin_raw(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint32_t level, bool right) {
    return skinless(w, h) ? (wide)1 : crowd_skin_ij(w, h, l, gi, level, right);
}

__device__ __forceinline__ wide crowd_carried_ij(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint32_t level, bool right, int64_t v) {
    return skinless(w, h) ? (wide)v : rel(crowd_skin_ij(w, h, l, gi, level, right) * (wide)v, MOVE_BITS);
}

__device__ __forceinline__ wide crowd_carried_wide_ij(const FieldWords &w, uint32_t h, uint32_t l, uint64_t gi, uint32_t level, bool right, wide v) {
    return skinless(w, h) ? v : rel(crowd_skin_ij(w, h, l, gi, level, right) * v, MOVE_BITS);
}

// [realization; November 16, the return's source counters] **A head's ring set, read once.** Whether the head carries a skin, its pace
// index and its slot among the turned sets' decays are properties of the head alone (`h mod frames`, `h / frames`); the helpers above
// divide by the frames at every call, and in the return's loops that is every term (a fifteenth of `field_contact_rows`' instructions).
// The `_hs` forms read them from one `HeadSkin` formed where the head is fixed (a launch's or a row's): the same words, every bit kept.
struct HeadSkin {
    bool skinless;
    int32_t paced;
    uint32_t dbase, dstride;
};

__device__ __forceinline__ HeadSkin head_skin(const FieldWords &w, uint32_t h) {
    HeadSkin s;
    s.skinless = skinless(w, h);
    s.paced = paced_index(w, h);
    s.dbase = h % w.frames - w.still;
    s.dstride = w.frames - w.still;
    return s;
}

__device__ __forceinline__ bool paced_hs(const FieldWords &w, const HeadSkin &s, uint64_t g) {
    return s.paced >= 0 && !w.plain[(uint64_t)s.paced * w.R + w.site_region[g]];
}

__device__ __forceinline__ wide decay_hs(const FieldWords &w, const HeadSkin &s, uint32_t l, uint32_t d) {
    return w.decay[(uint64_t)(l * s.dstride + s.dbase) * w.dreach + d];
}

__device__ __forceinline__ wide skin_ij_hs(const FieldWords &w, const HeadSkin &s, uint32_t l, uint64_t gi, uint64_t entry, uint32_t gap) {
    if (paced_hs(w, s, gi)) {
        return pair_skin_word(w, s.paced, entry, l);
    }
    return decay_hs(w, s, l, gap);
}

__device__ __forceinline__ wide skin_raw_hs(const FieldWords &w, const HeadSkin &s, uint32_t l, uint64_t gi, uint64_t entry, uint32_t gap) {
    return s.skinless ? (wide)1 : skin_ij_hs(w, s, l, gi, entry, gap);
}

__device__ __forceinline__ wide crowd_skin_hs(const FieldWords &w, const HeadSkin &s, uint32_t l, uint64_t gi, uint32_t level, bool right) {
    if (paced_hs(w, s, gi)) {
        return crowd_skin_word(w, s.paced, gi, level, right, l);
    }
    return decay_hs(w, s, l, (uint32_t)1 << level);
}

__device__ __forceinline__ wide crowd_skin_raw_hs(const FieldWords &w, const HeadSkin &s, uint32_t l, uint64_t gi, uint32_t level, bool right) {
    return s.skinless ? (wide)1 : crowd_skin_hs(w, s, l, gi, level, right);
}

__device__ __forceinline__ wide crowd_carried_wide_hs(const FieldWords &w, const HeadSkin &s, uint32_t l, uint64_t gi, uint32_t level, bool right, wide v) {
    return s.skinless ? v : rel(crowd_skin_hs(w, s, l, gi, level, right) * v, MOVE_BITS);
}

// The site an octave's crowd is skinned to from receiver `gi` (§16): the place `2^level` away on its side.
__device__ __forceinline__ uint64_t octave_edge(uint64_t gi, uint32_t level, bool right) {
    return right ? gi + ((uint64_t)1 << level) : gi - ((uint64_t)1 << level);
}

// [agent-inferred, November 1] **The exponential's resident face**: `face[rest]` is the product of the
// roots `below_one` multiplies for the binary digits of `rest`, each `rest` of the `2^digits` read by
// the same loop on the card, so a weight read through the face is `below_one`'s bits exactly (a
// navigator's resident face at its declared grain, never a table of answers). It replaces up to
// `digits` dependent 64-bit products a pair by one read of `2^digits` words (512 KiB at 16 digits).
extern "C" __global__ void field_exponential(FieldWords w, uint64_t *face) {
    const uint64_t cells = (uint64_t)1 << w.digits;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        uint64_t value = (uint64_t)1 << UNIT_BITS;
        for (uint32_t i = 0; i < w.digits; i++) {
            if (c & ((uint64_t)1 << (w.digits - 1 - i))) {
                const uint64_t lo = value * w.roots[i];
                const uint64_t hi = __umul64hi(value, w.roots[i]);
                value = (hi << (64 - UNIT_BITS)) | (lo >> UNIT_BITS);
            }
        }
        face[c] = value;
    }
}

// A site's encoding row: its class, or the unresolved row.
__device__ __forceinline__ uint64_t row_of(const FieldWords &w, uint64_t t) {
    return w.unresolved[t] ? w.A : w.classes[t];
}

// Site `s`'s opening term in the encoding at `base`, entry `i`: its row, or the mixture of its carried
// shares' rows `release(Σ_a w_a E(a), 16)` (`Constitution::opening_term`).
__device__ __forceinline__ int64_t opening_term(const FieldWords &w, uint64_t base, uint64_t s, uint64_t i) {
    const uint32_t from = w.mix_off[s], to = w.mix_off[s + 1];
    if (from == to) {
        return w.theta[base + row_of(w, s) * w.D + i];
    }
    wide sum = 0;
    for (uint32_t k = from; k < to; k++) {
        sum += (wide)w.mix_share[k] * (wide)w.theta[base + (uint64_t)w.mix_class[k] * w.D + i];
    }
    return (int64_t)rel(sum, FACE_BITS);
}

// [definition; agent-inferred, November 14, the ring record §4] **A silent site is marked on the second read**: unresolved, carrying no
// mixture, and read where the first read's shares are uploaded (`mark_share`; the host's `Constitution::law_mark`).
__device__ __forceinline__ bool marked_site(const FieldWords &w, uint64_t s) {
    return w.mark_share && w.unresolved[s] && w.mix_off[s] == w.mix_off[s + 1];
}

// [definition; agent-inferred, November 14, the ring record §4] **The mark's difference** `Δ_(s,b,i) = release(Σ_c w_c E_b(c)_i, 16) − E_b(∗)_i` at
// a marked site `s` in the encoding at `base` (the host's `Constitution::opening_term`, its `delta`): the shares of the face the first read gave the site
// mixed through the encoding's class rows, less the open row. The sum is held in 64 bits: a share is `w_c = ⌊(m_c 2^16 + T/2)/T⌋ ≤ m_c 2^16/T + 1/2`
// with `Σ_c m_c = T` (`field_face`), so `Σ_c w_c ≤ 2^16 + A/2`, and with `|E| < 2^31` the sum is under `2^31 (2^16 + A/2) < 2^63`; each product is
// a 32 by 32 bit word, the narrow terms the precision law asks for. Zero terms (a share released to zero) add nothing, so the dense row sums to the
// host's list's bits.
__device__ __forceinline__ int64_t mark_delta(const FieldWords &w, uint64_t base, uint64_t s, uint64_t i) {
    const uint32_t *ws = w.mark_share + s * w.A;
    int64_t sum = 0;
    for (uint32_t c = 0; c < w.A; c++) {
        sum += (int64_t)ws[c] * (int64_t)w.theta[base + (uint64_t)c * w.D + i];
    }
    return (int64_t)(rel((wide)sum, FACE_BITS) - (wide)w.theta[base + (uint64_t)w.A * w.D + i]);
}

// [definition; agent-inferred, November 14, the ring record §4] **A marked site's mark in the opening**: `release(α_b Δ_(s,b,i), 24)` with `α_b`
// the strength of the encoding at `base` (`b` 0, 1, 2 for `enc`, `before`, `after`), added beside the site's open row `E_b(∗)_i` that
// `opening_term` reads (the host's `Constitution::opening_term` at a site `Constitution::marked` holds); zero at a site that is not marked. The product is
// held wide (`|α| < 2^31`, `|Δ| < 2^33`) and the release cut to the 64-bit word the host's `as i64` keeps.
__device__ __forceinline__ int64_t mark_term(const FieldWords &w, uint64_t base, uint32_t b, uint64_t s, uint64_t i) {
    if (!marked_site(w, s)) {
        return 0;
    }
    return (int64_t)rel((wide)w.theta[w.mark_at + b] * (wide)mark_delta(w, base, s, i), MATERIAL_BITS);
}

// A site's opening face `x⁰_t = E(u_t) + E₋(u_(t−1)) + E₊(u_(t+1))`: its row of the encoding (or its
// mixture's) with its strand neighbours' rows of theirs, a neighbour only within the site's own region
// (a site at its region's first place has none before it; the next site is the region's own when its
// place is not the first). [the ring record §4] On a field's second read each marked site's row carries
// its mark in every encoding it enters (`mark_term`, zero on a field that reads once).
extern "C" __global__ void field_open(FieldWords w) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, i = c % w.D;
        int64_t x = opening_term(w, w.enc, t, i) + mark_term(w, w.enc, 0, t, i);
        if (twin_site(w, t)) {
            // [the strand's two streams] An open place's opening is the retarded cavity opening `E(∗) + E₋(u_(place − 1))`: the row of the
            // known site before its place (the host's `Constitution::cavity_forward_sided`); the moment's chart joins it on the place's
            // retarded moment (`field_twin_moment`).
            if (place_of(w, t) > 0) {
                x += opening_term(w, w.enc_before, t - w.region_heard[w.site_region[t]] - 1, i);
            }
        } else if (w.site_pos[t] > 0) {
            x += opening_term(w, w.enc_before, t - 1, i) + mark_term(w, w.enc_before, 1, t - 1, i);
        }
        // [the known stream] The site after has not arrived: its row is not read.
        if (!w.before && t + 1 < w.T && w.site_pos[t + 1] > 0) {
            x += opening_term(w, w.enc_after, t + 1, i) + mark_term(w, w.enc_after, 2, t + 1, i);
        }
        // [the record of the two streams §15] With the word, the row of the site after reads the second site before: a known site's the
        // site two before it, an open place's the known site two before its place (the host's `open_sided`, `cavity_forward_sided`).
        if (before_second(w)) {
            if (twin_site(w, t)) {
                if (place_of(w, t) >= 2) {
                    x += opening_term(w, w.enc_after, t - w.region_heard[w.site_region[t]] - 2, i);
                }
            } else if (w.site_pos[t] >= 2) {
                x += opening_term(w, w.enc_after, t - 2, i);
            }
        }
        w.x[c] = x;
    }
}

// [definition; the lead, November 18, the frontier record §6] **The open places' clocks** (the host's `Constitution::cavity_clocks`, the clocks
// `Constitution::strand_pass` runs its second stream on at every tick): at an open place of a strand's second stream the rate is one bare
// stride and the clock is the clock of the known site before its place and that stride, `τ = τ_(place − 1) + 1`, `σ = σ_(place − 1) + 1`,
// zero at the first place. Launched after `field_paces` (which scans the known stream's sites, the region's first) and before the frames,
// the skins' addresses and the clock's fills. One thread a paced head and site; a site that is no open place is left as it stands.
extern "C" __global__ void field_twin_clocks(FieldWords w) {
    const uint64_t cells = (uint64_t)w.paced * w.T;
    const wide one = (wide)1 << PACE_BITS;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = c % w.T;
        if (!twin_site(w, g)) {
            continue;
        }
        const uint64_t at = c;
        w.kappa[at] = (int64_t)one;
        if (place_of(w, g) == 0) {
            w.tau[at] = 0;
            w.sigma[at] = 0;
        } else {
            const uint64_t from = at - w.region_heard[w.site_region[g]] - 1;
            w.tau[at] = fit64((wide)w.tau[from] + one, w.status);
            w.sigma[at] = fit64((wide)w.sigma[from] + one, w.status);
        }
    }
}

// [definition; the lead, November 18, the frontier record §6] **The open places' moments**: an open place reads the retarded cavity moment of
// its place (the known stream's cavity moment there, formed with no after row: `field_cavity_moment_all` under `FieldWords::before`), in the
// pass's moments `[t][2M]` where its opening's chart and its ticks read it. One thread a word; a site that is no open place is left.
extern "C" __global__ void field_twin_moment(FieldWords w, const int64_t *cmoment) {
    const uint64_t cells = (uint64_t)w.T * w.M2;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.M2;
        if (!twin_site(w, t)) {
            continue;
        }
        w.moment[c] = cmoment[c - (uint64_t)w.region_heard[w.site_region[t]] * w.M2];
    }
}

// [definition; the lead, November 18] **The open places' moment covectors, taken to their places**: `dst[known site of the place] += src[open
// place]` over `stride` words a site, and the open place's words set to zero, so what stays in `src` is the known stream's own. One thread a
// word; each known site's word is written by the one open place at its place.
extern "C" __global__ void field_twin_take_wide(FieldWords w, wide *src, wide *dst, uint32_t stride) {
    const uint64_t cells = (uint64_t)w.T * stride;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / stride;
        if (!twin_site(w, t)) {
            continue;
        }
        const uint64_t to = c - (uint64_t)w.region_heard[w.site_region[t]] * stride;
        dst[to] += src[c];
        src[c] = 0;
    }
}

// [definition; the lead, November 18] **An open place's clock returns to the known site before it** (the host's `strand_clock_return`): its
// clock is that site's and one bare stride, so its covectors `gtau`, `gsig` (`[p][T]`, 128 bits) are added at that site and set to zero at
// the open place; an open place at the first place has no site before it and its clock is zero, so its covector is dropped. One thread a
// paced head and site; each known site's word is written by the one open place after it.
extern "C" __global__ void field_twin_clock_back(FieldWords w, wide *gtau, wide *gsig) {
    const uint64_t cells = (uint64_t)w.paced * w.T;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = c % w.T;
        if (!twin_site(w, g)) {
            continue;
        }
        if (place_of(w, g) > 0) {
            const uint64_t to = c - w.region_heard[w.site_region[g]] - 1;
            gtau[to] += gtau[c];
            gsig[to] += gsig[c];
        }
        gtau[c] = 0;
        gsig[c] = 0;
    }
}

// [definition; agent-inferred, November 14, the ring record §4] **The first read's shares at the silent sites** (the host's `shares` of each
// silent site's face, `Constitution::pass`): `⌊(m_c 2^16 + T/2)/T⌋` at each class, zero where the face has no mass (the host's empty mark). A share is at
// most `2^16` (`m_c ≤ T`), one word. One thread a site and a class. [realization; agent-inferred, November 14] A row of a site that is not silent is
// left unwritten: every reader reads a row only at a marked site (`marked_site`, the return's `marked` list), so its words were never read.
extern "C" __global__ void field_mark_shares(FieldWords w, const uint64_t *masses, const uwide *totals, uint32_t *shares) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.A;
        if (!w.unresolved[t] || w.mix_off[t] != w.mix_off[t + 1]) {
            continue;
        }
        const uwide total = totals[t];
        shares[c] = total == 0 ? 0u : (uint32_t)(((((uwide)masses[c]) << FACE_BITS) + total / 2) / total);
    }
}

// `r̂ = r / ‖r‖_rms` on `2^(−16)` and `‖r‖_rms` (`ratio_to_power`), lane by lane (§16.40, the host's `lane_chart`): each
// lane's `W = D / L` coordinates a ratio to their own power, its scale at `[t][lane]`; one warp a site.
extern "C" __global__ void field_chart(FieldWords w, const int64_t *x, int32_t *read, wide *scale, uint32_t only_unresolved) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint32_t lw = w.D / w.lanes;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        if (only_unresolved && !w.unresolved[t]) {
            continue;
        }
        for (uint32_t k = 0; k < w.lanes; ++k) {
            const int64_t *xt = x + t * w.D + k * lw;
            wide power = 0;
            for (uint32_t i = lane; i < lw; i += 32) {
                power += (wide)xt[i] * (wide)xt[i];
            }
            power = warp_sum(power);
            const wide s = (wide)isqrt128((uwide)(power / (wide)lw));
            for (uint32_t i = lane; i < lw; i += 32) {
                read[t * w.D + k * lw + i] = s == 0 ? 0 : fit32(div_nearest((wide)xt[i] << FACE_BITS, s), w.status);
            }
            if (lane == 0) {
                scale[t * w.lanes + k] = s;
            }
        }
    }
}

// [realization; theory, November 13, P61 item 4 (G117); the engine record §8] **A site's maps in the tile form**: one form for the forward map
// `out[t][o] = release(Σ_i W[o][i] x[t][i] + b[o] 2^24, 24)` (`affine`), the transposed map `out[t][i] = release(Σ_o W[o][i] y[t][o], 24)`
// (`transposed`) and the outer sum `g[o][i] += Σ_t y[t][o] x[t][i]` (`outer_sum`), every integer the host's. A block holds a tile of 64 outputs
// by 64 sites (an outer sum's: 64 entries by 64 entries over a walk of sites); each of its 256 threads holds four outputs of four sites, reading
// four adjacent outputs' words at one term in one 16-octet load and four adjacent sites' words at that term in another, sixteen products of
// two 32-bit words into 64-bit sums from each pair of loads (the yardstick `field_yard_products_tile`'s layout), the terms walked in chunks
// of `MAP_KC` through shared memory.
//
// The width (`agent-inferred`, from the bits ruler's reading, P61 item 3): every operand word is a 32-bit weight or a word whose magnitude the
// tile reads as it stages it. A word under `2^31` is one signed 32-bit limb, so its product with a weight stands in 64 bits, and a tile's sum
// stands in 64 bits where its magnitudes prove it: `Σ_c len_c · a_c · b_c < 2^63` over the chunks staged so far, `len_c` a chunk's terms (a
// forward map's inputs, a transposed map's rows, an outer sum's sites walked), `a_c` and `b_c` the chunk's largest operands read from the
// words it stages (November 15; until then the tile read every word once before staging any, `k · a · b < 2^63`, the host's `tile_proves`).
// Every partial of the sum then stands under `2^63`. A tile whose chunk breaks the proof begins again in the wide form, its sums on 128 bits
// over the same words: the same integers either way, and no flag or argument chooses the path. (A word over `2^31` stood at 0.026 of the
// transposed and outer launches' tiles read, all on one kind's covector; the two-limb form is not built for them.)
//
// [realization; November 15, the maps' second loop] Two blocks a multiprocessor in the launch bounds: a block held 156 to 170 registers a
// thread, one block a multiprocessor, while the narrow and the wide sums stood live together; with their scopes apart a block holds 128. In a
// bench at the line's shapes (`the_site_maps_timed_at_the_lines_shapes`, 20,298 sites, beside a lap of the line, the least of 100 rounds) the
// forward and transposed maps read 0.62 to 0.76 of the earlier form's time, the outer sums at the walks below 0.42 to 0.43.
#define MAP_TO 64
#define MAP_TS 64
#define MAP_KC 32
// [realization; November 16, the next kernels' source counters] **The tile's staging without bank conflicts.** A chunk is staged with each
// warp's lanes on eight consecutive terms of four rows (`map_stage`), so the global reads stay whole 64-octet runs, and each staged row is
// padded by four words, so those 32 lanes fall on 32 distinct banks (`4 kc + s` is distinct for `kc < 8`, `s < 4`). The rows were staged with
// a warp's lanes on 32 consecutive terms of one row, a row's words 64 apart: one bank, 32 ways, and the store held 0.225 of
// `field_transposed`'s stall samples. The words staged and the sums over them are the same.
#define MAP_PAD 4
// The lanes of a tile's block (`THREADS`) and the words each stages a chunk (both operands' chunks are `MAP_KC` by 64).
#define MAP_THREADS 256
#define MAP_STAGE (MAP_KC * MAP_TO / MAP_THREADS)
__device__ __forceinline__ void map_stage(uint32_t c, uint32_t *kc, uint32_t *row) {
    const uint32_t g = c >> 5;
    *kc = (c & 7) + 8 * (g % (MAP_KC / 8));
    *row = ((c >> 3) & 3) + 4 * (g / (MAP_KC / 8));
}
// [realization; G191, November 14] The sites an outer sum's block walks: 64, where 512 left a launch at 35 blocks on average of the card's 80
// multiprocessors (the engine audit's finding 2). Timed with the forward contact's bound of 6 (below) in three holds on 24 sections, every
// section line kept: with the card warmed (a hold's first two runs read 10 to 20 ms slow), the pair reads 656 ms a section against 659 for
// 512 and 8, about 0.5%, where a profile that times each launch alone had forecast 20 to 35 ms. The partials go in by `add_wide`, an integer
// sum, so the walk changes no bit.
// The bias's sum keeps it. The outer sum's walk is read by the host for each launch (November 15, `outer_walk` in `contact.rs`): the sites
// that give its tiles one wave of two blocks a multiprocessor, a multiple of `MAP_KC` from 64 to 512. With the chunks' proof read as the
// words are staged, a longer walk spends no extra reading, and the bench read 64 × 128 sums at 87 millionths of a second a launch with a
// walk of 256 (160 blocks) against 178 at 64 and 189 at 1,024, and 128 × 128 sums at 124 with 512 against 292 at 64 and 192 at 1,024.
#define OUTER_WALK 64
// [realization; November 15] The sites a thread of the open places' per-entry sums walks (`field_blank_bias_enc`, `field_blank_lift_read`,
// `field_tied_back_e`): 512, where 64 added each entry's partial atomically once every 64 sites (some ten million 128-bit adds a launch of
// the encoding's 31,476 entries). Each term is released before it enters the sum, so the walk changes no bit.
#define BLANK_TILE 512


__device__ __forceinline__ uint64_t warp_max64(uint64_t v) {
    for (int o = 16; o > 0; o >>= 1) {
        const uint64_t u = __shfl_xor_sync(0xffffffffu, v, o);
        v = u > v ? u : v;
    }
    return v;
}

// A block's largest of each thread's `v` (256 threads, eight warps), in shared memory `part[8]`; every thread returns it.
__device__ __forceinline__ uint64_t block_max64(uint64_t v, uint64_t *part) {
    v = warp_max64(v);
    if ((threadIdx.x & 31) == 0) {
        part[threadIdx.x >> 5] = v;
    }
    __syncthreads();
    uint64_t m = 0;
    for (uint32_t k = 0; k < (blockDim.x >> 5); k++) {
        m = part[k] > m ? part[k] : m;
    }
    __syncthreads();
    return m;
}

// `k · a · b < 2^63` with both under `2^31` (the narrow form's proof).
__device__ __forceinline__ bool narrow_proves(uint64_t k, uint64_t a, uint64_t b) {
    if (a >= (1ull << 31) || b >= (1ull << 31)) {
        return false;
    }
    return (uwide)k * (uwide)a * (uwide)b < ((uwide)1 << 63);
}

// [realization; November 15, the maps' second loop] A chunk's proof read from the words as they are loaded: each thread's largest magnitude of the words it staged, a warp's
// by shuffles, the block's by one shared atomic maximum a warp into the chunk's slot (`slot[0]` the first operand's, `slot[1]` the second's).
__device__ __forceinline__ void chunk_max_in(uint64_t a, uint64_t b, unsigned long long *slot) {
    a = warp_max64(a);
    b = warp_max64(b);
    if ((threadIdx.x & 31) == 0) {
        atomicMax(slot, (unsigned long long)a);
        atomicMax(slot + 1, (unsigned long long)b);
    }
}

// The forward and transposed maps. `TRANSPOSED`: the outputs are `W`'s columns and the terms its rows (`W[o][i]` read at term `o`, output
// `i`); otherwise the outputs are its rows and the terms its columns. `x` (`X` words, the forward map's input or the transposed map's
// covector `y`) is `[t][term]` at `x_stride`. The forward map refuses a site whose carrier bound `wmax · xmax · (cols + 1)` reaches `2^126` (as
// `affine` did) and adds `b[o] 2^24`; with `add` its result is added to `add[t][o]`, with `accumulate` the transposed map's to `out[t][i]`; a
// site outside `only_unresolved` is computed and nothing of it is written or added.
//
// [realization; November 15, the maps' second loop] The forward and transposed maps with no reading pass before them: a chunk's words are staged in shared memory as 32-bit limbs while their largest magnitudes are
// read, and the narrow sums go on while every chunk's words stand under `2^31` and the chunks' bound `Σ len · a · b` stands under `2^63` (every
// partial of a 64-bit sum then stands under it); a tile whose chunk breaks the proof begins again in the wide form, its sums on 128 bits over
// the same words. The forward map's refusal reads each site's largest input over every term, read as the chunks are staged (a warp a site and
// chunk), or by the wide form's own reading.
template <typename X, bool TRANSPOSED, uint32_t RELEASE = MATERIAL_BITS, bool BIAS_AFTER = false, bool ZERO_SKIPPED = false>
__device__ void map_tile(const FieldWords &w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const X *x, uint64_t x_stride, int64_t *out, uint64_t out_stride, int64_t *add, uint32_t accumulate, uint32_t only_unresolved) {
    __shared__ __align__(16) int32_t as[MAP_KC][MAP_TO + MAP_PAD];
    __shared__ __align__(16) int32_t bs[MAP_KC][MAP_TS + MAP_PAD];
    __shared__ uint64_t smax[MAP_TS];
    __shared__ unsigned long long cm[2][2];
    const uint32_t outs = TRANSPOSED ? cols : rows, terms = TRANSPOSED ? rows : cols;
    const uint32_t to = threadIdx.x % 16, ts = threadIdx.x / 16;
    const uint64_t otiles = (outs + MAP_TO - 1) / MAP_TO, stiles = ((uint64_t)w.T + MAP_TS - 1) / MAP_TS;
    if (threadIdx.x < 4) {
        cm[threadIdx.x / 2][threadIdx.x % 2] = 0;
    }
    __syncthreads();
    for (uint64_t blk = blockIdx.x; blk < otiles * stiles; blk += gridDim.x) {
        const uint32_t o0 = (uint32_t)(blk % otiles) * MAP_TO;
        const uint64_t t0 = (blk / otiles) * MAP_TS;
        const auto weight_at = [&](uint32_t term, uint32_t output) -> int32_t {
            return w.theta[weight + (TRANSPOSED ? (uint64_t)term * cols + output : (uint64_t)output * cols + term)];
        };
        const auto emit = [&](int a, int b, wide sum) {
            const uint64_t t = t0 + 4 * ts + b;
            const uint32_t o = o0 + 4 * to + a;
            if (o >= outs) {
                return;
            }
            if (!TRANSPOSED && !BIAS_AFTER && bias != NO_BIAS) {
                sum += (wide)w.theta[bias + o] << RELEASE;
            }
            wide released = rel(sum, RELEASE);
            if (!TRANSPOSED && BIAS_AFTER && bias != NO_BIAS) {
                released += (wide)w.theta[bias + o];
            }
            const int64_t v = fit64(released, w.status);
            if (TRANSPOSED) {
                const uint64_t c = t * cols + o;
                out[c] = accumulate ? fit64((wide)out[c] + (wide)v, w.status) : v;
            } else if (add) {
                add[t * out_stride + o] = fit64((wide)add[t * out_stride + o] + (wide)v, w.status);
            } else {
                out[t * out_stride + o] = v;
            }
        };
        // A site outside `only_unresolved` writes zeros where `ZERO_SKIPPED` (a reader that reads every site).
        const auto skip = [&](int b) {
            const uint64_t t = t0 + 4 * ts + b;
            if (ZERO_SKIPPED && t < w.T && only_unresolved && !w.unresolved[t]) {
#pragma unroll
                for (int a = 0; a < 4; a++) {
                    const uint32_t o = o0 + 4 * to + a;
                    if (o < outs) {
                        if (TRANSPOSED) {
                            out[t * cols + o] = 0;
                        } else {
                            out[t * out_stride + o] = 0;
                        }
                    }
                }
            }
        };
        const auto live = [&](int b, bool refusable) -> bool {
            const uint64_t t = t0 + 4 * ts + b;
            if (t >= w.T || (only_unresolved && !w.unresolved[t])) {
                return false;
            }
            if (!TRANSPOSED && refusable && (uwide)wmax * (uwide)smax[4 * ts + b] * (uwide)(cols + 1) >= ((uwide)1 << 126)) {
                atomicOr(w.status, REFUSED_CARRIER);
                return false;
            }
            return true;
        };
        // The narrow pass. Its inputs stand under `2^31`, so where `wmax · 2^31 · (cols + 1)` stands under `2^126` no site of it is refused;
        // where it does not (a weight bound past any 32-bit weight), the tile takes the wide form, which reads each site's largest input.
        bool narrow = TRANSPOSED || (uwide)wmax * ((uwide)1 << 31) * (uwide)(cols + 1) < ((uwide)1 << 126);
        if (narrow) {
            int64_t acc[4][4];
#pragma unroll
            for (int a = 0; a < 4; a++) {
#pragma unroll
                for (int b = 0; b < 4; b++) {
                    acc[a][b] = 0;
                }
            }
            uwide bound = 0;
            uint32_t parity = 0;
            // [realization; November 16, the next kernels' source counters] **The next chunk's words in flight behind this chunk's
            // products.** A chunk's words are read into registers (`fetch`) as soon as the chunk before them is staged and proved narrow,
            // and staged into shared memory once its products are summed; the tile's wait was the loaded word's (long scoreboard 5.5 to
            // 7.0 an issued instruction in `field_transposed`, the shared store's samples unmoved by its conflicts' removal). The words
            // staged, their order, the proof and the sums are the same. A block is `THREADS` (256) lanes, each fetching `MAP_STAGE` words.
            int32_t pwv[MAP_STAGE];
            X pxv[MAP_STAGE];
            const auto fetch = [&](uint32_t k0) {
#pragma unroll
                for (uint32_t r = 0; r < MAP_STAGE; r++) {
                    const uint32_t c = threadIdx.x + r * MAP_THREADS;
                    uint32_t kc, o;
                    if (TRANSPOSED) {
                        kc = c / MAP_TO;
                        o = c % MAP_TO;
                    } else {
                        map_stage(c, &kc, &o);
                    }
                    const uint32_t term = k0 + kc, output = o0 + o;
                    pwv[r] = (term < terms && output < outs) ? weight_at(term, output) : 0;
                }
#pragma unroll
                for (uint32_t r = 0; r < MAP_STAGE; r++) {
                    const uint32_t c = threadIdx.x + r * MAP_THREADS;
                    uint32_t s, kc;
                    map_stage(c, &kc, &s);
                    const uint64_t t = t0 + s;
                    pxv[r] = (t < w.T && k0 + kc < terms) ? x[t * x_stride + k0 + kc] : (X)0;
                }
            };
            fetch(0);
            for (uint32_t k0 = 0; k0 < terms; k0 += MAP_KC, parity ^= 1) {
                uint64_t am = 0, bm = 0;
#pragma unroll
                for (uint32_t r = 0; r < MAP_STAGE; r++) {
                    const uint32_t c = threadIdx.x + r * MAP_THREADS;
                    uint32_t kc, o;
                    if (TRANSPOSED) {
                        kc = c / MAP_TO;
                        o = c % MAP_TO;
                    } else {
                        map_stage(c, &kc, &o);
                    }
                    const int32_t v = pwv[r];
                    as[kc][o] = v;
                    const uint64_t g = mag64((int64_t)v);
                    am = g > am ? g : am;
                }
#pragma unroll
                for (uint32_t r = 0; r < MAP_STAGE; r++) {
                    const uint32_t c = threadIdx.x + r * MAP_THREADS;
                    uint32_t s, kc;
                    map_stage(c, &kc, &s);
                    const int64_t v = (int64_t)pxv[r];
                    bs[kc][s] = (int32_t)v;
                    const uint64_t g = mag64(v);
                    bm = g > bm ? g : bm;
                }
                chunk_max_in(am, bm, cm[parity]);
                __syncthreads();
                const uint64_t ca = cm[parity][0], cb = cm[parity][1];
                if (threadIdx.x == 0) {
                    cm[parity ^ 1][0] = 0;
                    cm[parity ^ 1][1] = 0;
                }
                const uint32_t chunk = terms - k0 < MAP_KC ? terms - k0 : MAP_KC;
                if (ca >= (1ull << 31) || cb >= (1ull << 31)) {
                    narrow = false;
                } else {
                    bound += (uwide)chunk * (uwide)ca * (uwide)cb;
                    narrow = bound < ((uwide)1 << 63);
                }
                if (!narrow) {
                    __syncthreads();
                    break;
                }
                if (k0 + MAP_KC < terms) {
                    fetch(k0 + MAP_KC);
                }
                for (uint32_t kc = 0; kc < chunk; kc++) {
                    const int4 av = *reinterpret_cast<const int4 *>(&as[kc][4 * to]);
                    const int4 bv = *reinterpret_cast<const int4 *>(&bs[kc][4 * ts]);
                    const int32_t aa[4] = {av.x, av.y, av.z, av.w}, bb[4] = {bv.x, bv.y, bv.z, bv.w};
#pragma unroll
                    for (int a = 0; a < 4; a++) {
#pragma unroll
                        for (int b = 0; b < 4; b++) {
                            acc[a][b] += (int64_t)aa[a] * (int64_t)bb[b];
                        }
                    }
                }
                __syncthreads();
            }
            if (narrow) {
#pragma unroll
                for (int b = 0; b < 4; b++) {
                    if (live(b, false)) {
#pragma unroll
                        for (int a = 0; a < 4; a++) {
                            emit(a, b, (wide)acc[a][b]);
                        }
                    } else {
                        skip(b);
                    }
                }
            }
        }
        if (!narrow) {
            // The wide form: each site's largest input read again for the refusal, the sums on 128 bits.
            if (!TRANSPOSED) {
                const uint32_t s = threadIdx.x / 4, q = threadIdx.x % 4;
                const uint64_t t = t0 + s;
                uint64_t m = 0;
                if (t < w.T) {
                    for (uint32_t i = q; i < terms; i += 4) {
                        const uint64_t g = mag64((int64_t)x[t * x_stride + i]);
                        m = g > m ? g : m;
                    }
                }
                const uint64_t a = __shfl_xor_sync(0xffffffffu, m, 1);
                m = a > m ? a : m;
                const uint64_t c = __shfl_xor_sync(0xffffffffu, m, 2);
                m = c > m ? c : m;
                if (q == 0) {
                    smax[s] = m;
                }
            }
            wide accw[4][4];
#pragma unroll
            for (int a = 0; a < 4; a++) {
#pragma unroll
                for (int b = 0; b < 4; b++) {
                    accw[a][b] = 0;
                }
            }
            for (uint32_t k0 = 0; k0 < terms; k0 += MAP_KC) {
                for (uint32_t c = threadIdx.x; c < MAP_KC * MAP_TO; c += blockDim.x) {
                    uint32_t kc, o;
                    if (TRANSPOSED) {
                        kc = c / MAP_TO;
                        o = c % MAP_TO;
                    } else {
                        map_stage(c, &kc, &o);
                    }
                    const uint32_t term = k0 + kc, output = o0 + o;
                    as[kc][o] = (term < terms && output < outs) ? weight_at(term, output) : 0;
                }
                __syncthreads();
                const uint32_t chunk = terms - k0 < MAP_KC ? terms - k0 : MAP_KC;
                for (uint32_t kc = 0; kc < chunk; kc++) {
                    const int4 av = *reinterpret_cast<const int4 *>(&as[kc][4 * to]);
                    const int32_t aa[4] = {av.x, av.y, av.z, av.w};
                    wide bb[4];
#pragma unroll
                    for (int b = 0; b < 4; b++) {
                        const uint64_t t = t0 + 4 * ts + b;
                        bb[b] = t < w.T ? (wide)x[t * x_stride + k0 + kc] : 0;
                    }
#pragma unroll
                    for (int a = 0; a < 4; a++) {
#pragma unroll
                        for (int b = 0; b < 4; b++) {
                            accw[a][b] += (wide)aa[a] * bb[b];
                        }
                    }
                }
                __syncthreads();
            }
#pragma unroll
            for (int b = 0; b < 4; b++) {
                if (live(b, true)) {
#pragma unroll
                    for (int a = 0; a < 4; a++) {
                        emit(a, b, accw[a][b]);
                    }
                } else {
                    skip(b);
                }
            }
        }
        if (threadIdx.x < 4) {
            cm[threadIdx.x / 2][threadIdx.x % 2] = 0;
        }
        __syncthreads();
    }
}

extern "C" __global__ void __launch_bounds__(256, 2) field_affine_tiled_x32(FieldWords w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const int32_t *x, uint64_t x_stride, int64_t *out, uint64_t out_stride, int64_t *add, uint32_t only_unresolved) {
    map_tile<int32_t, false>(w, weight, bias, wmax, rows, cols, x, x_stride, out, out_stride, add, 0, only_unresolved);
}

extern "C" __global__ void __launch_bounds__(256, 2) field_affine_tiled_x64(FieldWords w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const int64_t *x, uint64_t x_stride, int64_t *out, uint64_t out_stride, int64_t *add, uint32_t only_unresolved) {
    map_tile<int64_t, false>(w, weight, bias, wmax, rows, cols, x, x_stride, out, out_stride, add, 0, only_unresolved);
}

// [realization; the lead, November 20, the engineering report's site maps] **The site maps on the card's integer tensor units** (`map_tile`'s law,
// the forward map on 32-bit inputs and the transposed map on 64-bit covectors). A word `v` under `TC_WORD` in magnitude is its four signed
// digits of eight bits, `v = d₀ + 2⁸ d₁ + 2¹⁶ d₂ + 2²⁴ d₃` with each `d ∈ [−128, 127]` (`tc_digits`): the word read in base 256, kept as four
// digit planes (the weights' by `field_tc_planes` once a launch, a row's terms padded with zero digits to a chunk of 32; the sites' cut as each
// chunk is staged in shared memory). A sum
// `Σ_k W[o][k] x[t][k]` is then `Σ_s 2^(8s) Σ_(a+b=s) Σ_k d_a(W[o][k]) d_b(x[t][k])`: each digit pair's products over a chunk of 32 terms are
// one `mma.sync.m16n8k32.s8.s8.s32` (sixteen outputs by eight sites), the four pairs of a place `s` summed in one 32-bit word
// (`|Σ| ≤ 4 · terms · 2^14 < 2^31` for `terms < 2^15`), and the seven places joined on 128 bits once, before the bias and the one release
// `emit` applies. Integer sums with no release between them: the same integers as `map_tile`'s narrow and wide forms, in any order. A tile
// with a row the planes flag (a word at or past `TC_WORD`), or a map of `2^15` terms or more, is summed whole in the wide form from the card's
// memory, each output on 128 bits, with the forward map's refusal read at each site's largest input as `map_tile` reads it. Why (the
// receipts of November 20): the site maps took 196 ms of a 586 ms section at 46% of the CUDA-core yardstick, their words stand within 19 to
// 28 bits, and this card's eight-bit tensor products run at 1.97 × 10¹⁴ a second, 38 times that yardstick. Blocks of 256 threads, a tile of
// 64 outputs by 64 sites; a warp holds sixteen outputs by 32 sites, seven places by four tiles of eight sites.
#define TC_TO 64
#define TC_TS 64
// The words four signed digits of eight bits hold: `|v| ≤ 127 · (1 + 2⁸ + 2¹⁶ + 2²⁴) = 2,139,062,143` (the negative side reaches −2,155,905,152).
#define TC_WORD 2139062144ull
// Whether the tensor units' route is compiled (compute capability 8.0 and over); below it every tile takes the wide form.
__device__ __forceinline__ constexpr bool defined_tc_arch() {
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 800
    return true;
#else
    return false;
#endif
}
__device__ __forceinline__ uint32_t tc_digits(int64_t v, uint32_t *d1, uint32_t *d2, uint32_t *d3) {
    int64_t r = v;
    const int32_t a0 = (int32_t)(int8_t)(r & 0xff);
    r = (r - a0) >> 8;
    const int32_t a1 = (int32_t)(int8_t)(r & 0xff);
    r = (r - a1) >> 8;
    const int32_t a2 = (int32_t)(int8_t)(r & 0xff);
    r = (r - a2) >> 8;
    *d1 = (uint32_t)(uint8_t)(int8_t)a1;
    *d2 = (uint32_t)(uint8_t)(int8_t)a2;
    *d3 = (uint32_t)(uint8_t)(int8_t)r;
    return (uint32_t)(uint8_t)(int8_t)a0;
}

// An operand's four digit planes `planes[d][r][kw]` (a word four consecutive terms' digits, `kw = 8 ⌈K/32⌉` words a row, past `K` zero) and a
// row's flag (`flags[r] = 1` where a word of the row is at or past `TC_WORD`; the flags are zeroed by the caller). `kind`: 0 the weight's rows
// (`θ[base + r · stride + k]`), 1 its columns (`θ[base + k · stride + r]`, lanes along the rows), 2 a 32-bit operand's rows, 3 a 64-bit one's
// (`src[r · stride + k]`).
// [realization; the lead, November 22] A weight's words are read in their family's unit, `θ ≫ wshift` (`wshift` the places every entry of
// the family holds under its read part, zero where none), so a family on its lattice cuts to two planes of eight bits where four stood; the
// tile shifts its sum back once (`map_tile_tc`). The host reads `wshift` from the material as it uploads it, so the integers are the same.
extern "C" __global__ void field_tc_planes(FieldWords w, uint32_t kind, uint64_t src, uint64_t base, uint64_t stride, uint32_t R, uint32_t K, uint32_t kw, uint32_t *planes, uint32_t *flags, uint32_t wshift) {
    const uint64_t cells = (uint64_t)R * kw;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t r = kind == 1 ? (uint32_t)(c % R) : (uint32_t)(c / kw), g = kind == 1 ? (uint32_t)(c / R) : (uint32_t)(c % kw);
        uint32_t p0 = 0, p1 = 0, p2 = 0, p3 = 0;
        bool big = false;
#pragma unroll
        for (uint32_t i = 0; i < 4; i++) {
            const uint32_t k = 4 * g + i;
            int64_t v = 0;
            if (k < K) {
                if (kind == 0) {
                    v = (int64_t)w.theta[base + (uint64_t)r * stride + k] >> wshift;
                } else if (kind == 1) {
                    v = (int64_t)w.theta[base + (uint64_t)k * stride + r] >> wshift;
                } else if (kind == 2) {
                    v = reinterpret_cast<const int32_t *>(src)[(uint64_t)r * stride + k];
                } else {
                    v = reinterpret_cast<const int64_t *>(src)[(uint64_t)r * stride + k];
                }
            }
            big |= mag64(v) >= TC_WORD;
            uint32_t e1, e2, e3;
            const uint32_t e0 = tc_digits(v, &e1, &e2, &e3);
            p0 |= e0 << (8 * i);
            p1 |= e1 << (8 * i);
            p2 |= e2 << (8 * i);
            p3 |= e3 << (8 * i);
        }
        const uint64_t plane = (uint64_t)R * kw, at = (uint64_t)r * kw + g;
        planes[at] = p0;
        planes[plane + at] = p1;
        planes[2 * plane + at] = p2;
        planes[3 * plane + at] = p3;
        if (big) {
            flags[r] = 1;
        }
    }
}

template <typename X, bool TRANSPOSED, bool B_PLANES>
__device__ void map_tile_tc(const FieldWords &w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const X *x, uint64_t x_stride, int64_t *out, uint64_t out_stride, int64_t *add, uint32_t accumulate, uint32_t only_unresolved, const uint32_t *pa, const uint32_t *fa, const uint32_t *pb, const uint32_t *fb, uint32_t kw, uint32_t wshift, uint32_t wplanes) {
    // The sites' digit planes of a chunk where they are staged, `bp[d][site][word]` (a row of 32 octets padded to 48, so a fragment's eight rows
    // fall on distinct banks), cut from the operand as it is staged. (Staging the tile's released words to write them along the outputs read
    // 497 µs against 391 written in place, in one hold of November 20: the second barrier and pass cost more than the scattered stores.)
    __shared__ __align__(16) uint32_t bp[B_PLANES ? 1 : 4][TC_TS][12];
    __shared__ uint32_t wide_tile;
    const uint32_t outs = TRANSPOSED ? cols : rows, terms = TRANSPOSED ? rows : cols;
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31, gid = lane >> 2, tg = lane & 3;
    const uint32_t wo = (warp & 3) * 16, ws = (warp >> 2) * 32;
    const uint64_t otiles = (outs + TC_TO - 1) / TC_TO, stiles = ((uint64_t)w.T + TC_TS - 1) / TC_TS;
    const uint64_t aplane = (uint64_t)outs * kw, bplane = (uint64_t)w.T * kw;
    const auto weight_at = [&](uint32_t term, uint32_t output) -> int64_t {
        return (int64_t)w.theta[weight + (TRANSPOSED ? (uint64_t)term * cols + output : (uint64_t)output * cols + term)];
    };
    const auto live = [&](uint64_t t) -> bool { return t < w.T && !(only_unresolved && !w.unresolved[t]); };
    // A released word written where its map writes it: the transposed map's `out[t][o]` (added with `accumulate`), the forward map's
    // `add[t][o]` added or `out[t][o]` set.
    const auto put = [&](uint32_t o, uint64_t t, int64_t v) {
        if (TRANSPOSED) {
            const uint64_t c = t * cols + o;
            out[c] = accumulate ? fit64((wide)out[c] + (wide)v, w.status) : v;
        } else if (add) {
            add[t * out_stride + o] = fit64((wide)add[t * out_stride + o] + (wide)v, w.status);
        } else {
            out[t * out_stride + o] = v;
        }
    };
    const auto released = [&](uint32_t o, wide sum) -> int64_t {
        if (!TRANSPOSED && bias != NO_BIAS) {
            sum += (wide)w.theta[bias + o] << MATERIAL_BITS;
        }
        return fit64(rel(sum, MATERIAL_BITS), w.status);
    };
    for (uint64_t blk = blockIdx.x; blk < otiles * stiles; blk += gridDim.x) {
        const uint32_t o0 = (uint32_t)(blk % otiles) * TC_TO;
        const uint64_t t0 = (blk / otiles) * TC_TS;
        // A tile is summed on the tensor units unless an output's weight row is flagged or a site's word passes `TC_WORD` as it is staged.
        bool big = terms >= (1u << 15);
        if (threadIdx.x < TC_TO) {
            const uint32_t o = o0 + threadIdx.x;
            big |= o < outs && fa[o] != 0;
        } else if (B_PLANES && threadIdx.x < TC_TO + TC_TS) {
            const uint64_t t = t0 + threadIdx.x - TC_TO;
            big |= t < w.T && fb[t] != 0;
        }
        if (threadIdx.x == 0) {
            wide_tile = 0;
        }
        __syncthreads();
        if (big) {
            wide_tile = 1;
        }
        __syncthreads();
#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 800
        if (!wide_tile) {
            int32_t acc[7][4][4];
#pragma unroll
            for (int s = 0; s < 7; s++) {
#pragma unroll
                for (int j = 0; j < 4; j++) {
#pragma unroll
                    for (int c = 0; c < 4; c++) {
                        acc[s][j][c] = 0;
                    }
                }
            }
            const uint32_t oa = o0 + wo + gid, ob = oa + 8;
            for (uint32_t c0 = 0; c0 < kw; c0 += 8) {
                uint32_t bf[4][4][2];
                if (B_PLANES) {
                    // The sites' digits read from their planes (`field_tc_planes`).
#pragma unroll
                    for (int j = 0; j < 4; j++) {
                        const uint64_t ts = t0 + ws + 8 * j + gid;
                        const bool in = ts < w.T;
#pragma unroll
                        for (int b = 0; b < 4; b++) {
                            const uint32_t *row = pb + b * bplane + ts * kw + c0;
                            bf[b][j][0] = in ? __ldg(row + tg) : 0u;
                            bf[b][j][1] = in ? __ldg(row + 4 + tg) : 0u;
                        }
                    }
                } else {
                // The sites' chunk: 64 sites by 32 terms, a thread two tasks of four consecutive terms of one site, its digits packed a word
                // a plane.
                bool over = false;
#pragma unroll
                for (uint32_t q = 0; q < 2; q++) {
                    const uint32_t task = threadIdx.x + q * blockDim.x, s = task / 8, g = task % 8;
                    const uint64_t t = t0 + s;
                    uint32_t p0 = 0, p1 = 0, p2 = 0, p3 = 0;
#pragma unroll
                    for (uint32_t i = 0; i < 4; i++) {
                        const uint32_t term = 4 * (c0 + g) + i;
                        const int64_t v = (t < w.T && term < terms) ? (int64_t)x[t * x_stride + term] : 0;
                        over |= mag64(v) >= TC_WORD;
                        uint32_t e1, e2, e3;
                        const uint32_t e0 = tc_digits(v, &e1, &e2, &e3);
                        p0 |= e0 << (8 * i);
                        p1 |= e1 << (8 * i);
                        p2 |= e2 << (8 * i);
                        p3 |= e3 << (8 * i);
                    }
                    bp[0][s][g] = p0;
                    bp[1][s][g] = p1;
                    bp[2][s][g] = p2;
                    bp[3][s][g] = p3;
                }
                if (__syncthreads_or(over)) {
                    if (threadIdx.x == 0) {
                        wide_tile = 1;
                    }
                    __syncthreads();
                    break;
                }
#pragma unroll
                for (int j = 0; j < 4; j++) {
#pragma unroll
                    for (int b = 0; b < 4; b++) {
                        bf[b][j][0] = bp[b][ws + 8 * j + gid][tg];
                        bf[b][j][1] = bp[b][ws + 8 * j + gid][4 + tg];
                    }
                }
                }
#pragma unroll
                for (int a = 0; a < 4; a++) {
                    // A weight read in its family's unit holds `wplanes` digit planes; the planes above are zero and take no product.
                    if (a >= (int)wplanes) {
                        break;
                    }
                    const uint32_t *ra = pa + a * aplane + (uint64_t)oa * kw + c0, *rb = pa + a * aplane + (uint64_t)ob * kw + c0;
                    const uint32_t a0 = oa < outs ? __ldg(ra + tg) : 0u, a1 = ob < outs ? __ldg(rb + tg) : 0u;
                    const uint32_t a2 = oa < outs ? __ldg(ra + 4 + tg) : 0u, a3 = ob < outs ? __ldg(rb + 4 + tg) : 0u;
#pragma unroll
                    for (int b = 0; b < 4; b++) {
#pragma unroll
                        for (int j = 0; j < 4; j++) {
                            int32_t *c = acc[a + b][j];
                            asm volatile("mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32 {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%0,%1,%2,%3};\n"
                                         : "+r"(c[0]), "+r"(c[1]), "+r"(c[2]), "+r"(c[3])
                                         : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(bf[b][j][0]), "r"(bf[b][j][1]));
                        }
                    }
                }
                __syncthreads();
            }
            if (!wide_tile) {
                // The seven places joined once on 128 bits and released, each written where its map writes it (a fragment's `c₀, c₁` stand at
                // output `gid`, sites `2 tg` and `2 tg + 1` of its eight; `c₂, c₃` at output `gid + 8`).
#pragma unroll
                for (int j = 0; j < 4; j++) {
#pragma unroll
                    for (int c = 0; c < 4; c++) {
                        const uint32_t o = c >= 2 ? ob : oa;
                        const uint64_t ts = t0 + ws + 8 * j + 2 * tg + (c & 1);
                        if (o < outs && live(ts)) {
                            wide sum = 0;
#pragma unroll
                            for (int s = 0; s < 7; s++) {
                                sum += (wide)acc[s][j][c] << (8 * s);
                            }
                            put(o, ts, released(o, sum * ((wide)1 << wshift)));
                        }
                    }
                }
            }
        }
#endif
        if (wide_tile || !(defined_tc_arch())) {
            // The wide form, every output of the tile summed whole on 128 bits from the card's memory; the forward map refuses a site whose
            // carrier bound `wmax · xmax · (cols + 1)` reaches `2^126`, its largest input read over every term (as `map_tile`'s wide form).
            for (uint32_t c = threadIdx.x; c < TC_TO * TC_TS; c += blockDim.x) {
                const uint32_t o = o0 + c % TC_TO;
                const uint64_t t = t0 + c / TC_TO;
                if (o >= outs || !live(t)) {
                    continue;
                }
                wide sum = 0;
                uint64_t xmax = 0;
                for (uint32_t k = 0; k < terms; k++) {
                    const int64_t xv = (int64_t)x[t * x_stride + k];
                    const uint64_t g = mag64(xv);
                    xmax = g > xmax ? g : xmax;
                    sum += (wide)weight_at(k, o) * (wide)xv;
                }
                if (!TRANSPOSED && (uwide)wmax * (uwide)xmax * (uwide)(cols + 1) >= ((uwide)1 << 126)) {
                    atomicOr(w.status, REFUSED_CARRIER);
                    continue;
                }
                put(o, t, released(o, sum));
            }
        }
        __syncthreads();
    }
}

extern "C" __global__ void __launch_bounds__(256, 1) field_affine_tiled_tc_x32(FieldWords w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const int32_t *x, uint64_t x_stride, int64_t *out, uint64_t out_stride, int64_t *add, uint32_t only_unresolved, const uint32_t *pa, const uint32_t *fa, const uint32_t *pb, const uint32_t *fb, uint32_t kw, uint32_t wshift, uint32_t wplanes) {
    map_tile_tc<int32_t, false, true>(w, weight, bias, wmax, rows, cols, x, x_stride, out, out_stride, add, 0, only_unresolved, pa, fa, pb, fb, kw, wshift, wplanes);
}

// The same map with the sites' digits cut as each chunk is staged (no planes of the sites; `pb` and `fb` unread).
extern "C" __global__ void __launch_bounds__(256, 1) field_affine_tiled_tcs_x32(FieldWords w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const int32_t *x, uint64_t x_stride, int64_t *out, uint64_t out_stride, int64_t *add, uint32_t only_unresolved, const uint32_t *pa, const uint32_t *fa, const uint32_t *pb, const uint32_t *fb, uint32_t kw, uint32_t wshift, uint32_t wplanes) {
    map_tile_tc<int32_t, false, false>(w, weight, bias, wmax, rows, cols, x, x_stride, out, out_stride, add, 0, only_unresolved, pa, fa, pb, fb, kw, wshift, wplanes);
}

extern "C" __global__ void __launch_bounds__(256, 1) field_transposed_tc(FieldWords w, uint64_t weight, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, int64_t *out, uint32_t accumulate, uint32_t only_unresolved, const uint32_t *pa, const uint32_t *fa, const uint32_t *pb, const uint32_t *fb, uint32_t kw, uint32_t wshift, uint32_t wplanes) {
    map_tile_tc<int64_t, true, true>(w, weight, NO_BIAS, 0, rows, cols, y, y_stride, out, cols, nullptr, accumulate, only_unresolved, pa, fa, pb, fb, kw, wshift, wplanes);
}

extern "C" __global__ void __launch_bounds__(256, 1) field_transposed_tcs(FieldWords w, uint64_t weight, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, int64_t *out, uint32_t accumulate, uint32_t only_unresolved, const uint32_t *pa, const uint32_t *fa, const uint32_t *pb, const uint32_t *fb, uint32_t kw, uint32_t wshift, uint32_t wplanes) {
    map_tile_tc<int64_t, true, false>(w, weight, NO_BIAS, 0, rows, cols, y, y_stride, out, cols, nullptr, accumulate, only_unresolved, pa, fa, pb, fb, kw, wshift, wplanes);
}

// `out[t][i] = release(Σ_o W[o][i] y[t][o], 24)` (`transposed`), the weight `rows × cols`; with `accumulate` it is added to `out[t][i]` (each
// addition checked as the host's `fit64`).
extern "C" __global__ void __launch_bounds__(256, 2) field_transposed(FieldWords w, uint64_t weight, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, int64_t *out, uint32_t accumulate, uint32_t only_unresolved) {
    map_tile<int64_t, true>(w, weight, NO_BIAS, 0, rows, cols, y, y_stride, out, cols, nullptr, accumulate, only_unresolved);
}

// The outer sum in the tile form: `g[at + o·cols + i] += Σ_t y[t][o] x[t][i]` over the batch's sites (with no `x`, the bias's
// `g[at + o] += Σ_t y[t][o]`), a site outside `only_unresolved` adding nothing. A block holds a tile of 64 by 64 entries and walks `walk`
// sites (a multiple of `MAP_KC`, read by the host from the launch's blocks: `outer_walk`) in chunks of `MAP_KC` through shared memory (`[site][o]` and `[site][i]`), each thread four by four entries; its sixteen
// partials stand in 64 bits while the chunks' bound holds (below), on 128 bits otherwise. Each partial is added to its entry once a walk by the ring's atomic step (`add_wide`): an integer sum, the host's bits in any
// order. The walk's two largest words go to `maxima` (atomic maxima of 64 bits, devices of compute capability 5.0 and over), where the
// outer bound reads them.
// [realization; November 15] The face read through the encoding (`field_tied_face`'s law) in the tile form: `z[t][a] = rel(Σ_i E[a][i] y[t][i], 16)
// + c[a]` at an unresolved site, the encoding's rows the map's (`A × D` at `enc`), the lift `y` its 64-bit input; no site is refused (no weight
// bound is read: the sum stands in 128 bits for any 32-bit weight and 64-bit lift over the declaration's width). The same integers.
extern "C" __global__ void __launch_bounds__(256, 2) field_tied_face_tiled(FieldWords w, uint64_t enc, uint64_t bias, const int64_t *y, int64_t *z) {
    map_tile<int64_t, false, 16, true>(w, enc, bias, 0, w.A, w.D, y, w.D, z, w.A, nullptr, 0, 1);
}

// [realization; November 15] The lift's covector from the face (`field_tied_back_y`'s law) in the tile form: `dy[t][i] = rel(Σ_a dz[t][a] E[a][i], 16)`
// at an unresolved site, zero elsewhere. The same integers.
extern "C" __global__ void __launch_bounds__(256, 2) field_tied_back_y_tiled(FieldWords w, uint64_t enc, const int64_t *dz, int64_t *dy) {
    map_tile<int64_t, true, 16, false, true>(w, enc, NO_BIAS, 0, w.A, w.D, dz, w.A, dy, w.D, nullptr, 0, 1);
}

// [realization; November 15, the maps' second loop] The outer sum's tile with no reading pass before it: a walk's chunks are staged as 32-bit limbs while their largest
// magnitudes are read, the narrow partials going on while the chunks' bound stands under `2^63`; a walk whose chunk breaks it begins again in
// the wide form. The walk's two largest words go to `maxima` as before.
// [realization; November 16, the maps' launch shapes on lap 57's sections] With `bias` given (not `NO_BIAS`), the tiles of the first column
// block also sum the rows' bias `Σ_t y_t` into `g[bias + o]` from the words they stage: the bias's own launch (`outer_bias_tile`, 192
// launches a section of 26 to 40 µs each, its products a few thousand) read the same `y` over the same sites. Integer sums, so the
// partial's walk changes no bit. [realization; November 16, the gap after lap 58] The partial stands in shared memory, a word a row and
// quarter: after each chunk's products thread `j` adds row `j mod 64`'s staged words at the chunk's places `kc ≡ ⌊j/64⌋ (mod 4)` (eight a
// chunk), so every warp carries a share and none stands behind the barrier for it (the theory thread's lead of 10:13 UTC); the four
// quarters meet at the walk's end. Held in four registers a thread, the partial had put `field_outer_x32` at 128 registers with 12 octets
// of spill and its launches at 1.02 to 1.07 of their time.
template <typename X>
__device__ void outer_tile(const FieldWords &w, wide *g, uint64_t at, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, const X *x, uint64_t x_stride, uint32_t only_unresolved, unsigned long long *maxima, uint32_t walk, uint64_t bias) {
    __shared__ __align__(16) int32_t ys[MAP_KC][MAP_TO];
    __shared__ __align__(16) int32_t xs[MAP_KC][MAP_TS];
    __shared__ uint64_t part[8];
    __shared__ unsigned long long cm[2][2];
    __shared__ int64_t bsh[4][MAP_TO];
    const uint32_t to = threadIdx.x % 16, ti = threadIdx.x / 16;
    const uint64_t otiles = (rows + MAP_TO - 1) / MAP_TO, itiles = (cols + MAP_TS - 1) / MAP_TS, walks = ((uint64_t)w.T + walk - 1) / walk;
    if (threadIdx.x < 4) {
        cm[threadIdx.x / 2][threadIdx.x % 2] = 0;
    }
    __syncthreads();
    for (uint64_t blk = blockIdx.x; blk < otiles * itiles * walks; blk += gridDim.x) {
        const uint32_t o0 = (uint32_t)(blk % otiles) * MAP_TO, i0 = (uint32_t)((blk / otiles) % itiles) * MAP_TS;
        const uint64_t s0 = (blk / (otiles * itiles)) * walk;
        const uint64_t s1 = s0 + walk < w.T ? s0 + walk : w.T;
        bool narrow = true;
        uint64_t ywalk = 0, xwalk = 0;
        const bool biased = bias != NO_BIAS && i0 == 0;
        if (biased) {
            bsh[threadIdx.x / MAP_TO][threadIdx.x % MAP_TO] = 0;
        }
        {
            int64_t acc[4][4];
#pragma unroll
            for (int a = 0; a < 4; a++) {
#pragma unroll
                for (int b = 0; b < 4; b++) {
                    acc[a][b] = 0;
                }
            }
            uwide bound = 0;
            uint32_t parity = 0;
            // [realization; November 16, as in `map_tile`] The walk's next chunk is read into registers (`fetch`) once the chunk before it
            // is staged and proved narrow, and staged once that chunk's products are summed, so its loads stand in flight behind them. The
            // words, their order, the proof and the partials are the same.
            int64_t pyv[MAP_STAGE];
            X pxv[MAP_STAGE];
            const auto fetch = [&](uint64_t k0) {
                const uint32_t chunk = s1 - k0 < MAP_KC ? (uint32_t)(s1 - k0) : MAP_KC;
#pragma unroll
                for (uint32_t r = 0; r < MAP_STAGE; r++) {
                    const uint32_t c = threadIdx.x + r * MAP_THREADS;
                    const uint32_t kc = c / MAP_TO, e = c % MAP_TO;
                    const uint64_t t = k0 + kc;
                    const bool live = kc < chunk && !(only_unresolved && !w.unresolved[t]);
                    pyv[r] = (live && o0 + e < rows) ? y[t * y_stride + o0 + e] : 0;
                    pxv[r] = (live && i0 + e < cols) ? x[t * x_stride + i0 + e] : (X)0;
                }
            };
            fetch(s0);
            for (uint64_t k0 = s0; k0 < s1; k0 += MAP_KC, parity ^= 1) {
                const uint32_t chunk = s1 - k0 < MAP_KC ? (uint32_t)(s1 - k0) : MAP_KC;
                uint64_t ym = 0, xm = 0;
#pragma unroll
                for (uint32_t r = 0; r < MAP_STAGE; r++) {
                    const uint32_t c = threadIdx.x + r * MAP_THREADS;
                    const uint32_t kc = c / MAP_TO, e = c % MAP_TO;
                    const int64_t yv = pyv[r];
                    const int64_t xv = (int64_t)pxv[r];
                    ys[kc][e] = (int32_t)yv;
                    xs[kc][e] = (int32_t)xv;
                    const uint64_t a = mag64(yv), b = mag64(xv);
                    ym = a > ym ? a : ym;
                    xm = b > xm ? b : xm;
                }
                chunk_max_in(ym, xm, cm[parity]);
                __syncthreads();
                const uint64_t cy = cm[parity][0], cx = cm[parity][1];
                if (threadIdx.x == 0) {
                    cm[parity ^ 1][0] = 0;
                    cm[parity ^ 1][1] = 0;
                }
                ywalk = cy > ywalk ? cy : ywalk;
                xwalk = cx > xwalk ? cx : xwalk;
                if (cy >= (1ull << 31) || cx >= (1ull << 31)) {
                    narrow = false;
                } else {
                    bound += (uwide)chunk * (uwide)cy * (uwide)cx;
                    narrow = bound < ((uwide)1 << 63);
                }
                if (!narrow) {
                    __syncthreads();
                    break;
                }
                if (k0 + MAP_KC < s1) {
                    fetch(k0 + MAP_KC);
                }
                for (uint32_t kc = 0; kc < chunk; kc++) {
                    const int4 yv = *reinterpret_cast<const int4 *>(&ys[kc][4 * to]);
                    const int4 xv = *reinterpret_cast<const int4 *>(&xs[kc][4 * ti]);
                    const int32_t yy[4] = {yv.x, yv.y, yv.z, yv.w}, xx[4] = {xv.x, xv.y, xv.z, xv.w};
#pragma unroll
                    for (int a = 0; a < 4; a++) {
#pragma unroll
                        for (int b = 0; b < 4; b++) {
                            acc[a][b] += (int64_t)yy[a] * (int64_t)xx[b];
                        }
                    }
                }
                if (biased) {
                    int64_t b = 0;
                    for (uint32_t kc = threadIdx.x / MAP_TO; kc < chunk; kc += 4) {
                        b += (int64_t)ys[kc][threadIdx.x % MAP_TO];
                    }
                    bsh[threadIdx.x / MAP_TO][threadIdx.x % MAP_TO] += b;
                }
                __syncthreads();
            }
            if (narrow) {
#pragma unroll
                for (int a = 0; a < 4; a++) {
#pragma unroll
                    for (int b = 0; b < 4; b++) {
                        const uint32_t o = o0 + 4 * to + a, i = i0 + 4 * ti + b;
                        if (o < rows && i < cols && acc[a][b] != 0) {
                            add_wide(g + at + (uint64_t)o * cols + i, (wide)acc[a][b]);
                        }
                    }
                }
                if (biased && threadIdx.x < MAP_TO) {
                    const uint32_t o = o0 + threadIdx.x;
                    const int64_t b = bsh[0][threadIdx.x] + bsh[1][threadIdx.x] + bsh[2][threadIdx.x] + bsh[3][threadIdx.x];
                    if (o < rows && b != 0) {
                        add_wide(g + bias + o, (wide)b);
                    }
                }
            }
        }
        if (!narrow) {
            // The wide form reads the walk's largest words again (the bound's), and its partials stand on 128 bits.
            uint64_t ym = 0, xm = 0;
            for (uint64_t c = threadIdx.x; c < (s1 - s0) * MAP_TO; c += blockDim.x) {
                const uint64_t t = s0 + c / MAP_TO;
                const uint32_t o = o0 + c % MAP_TO, i = i0 + c % MAP_TS;
                if (only_unresolved && !w.unresolved[t]) {
                    continue;
                }
                if (o < rows) {
                    const uint64_t m = mag64(y[t * y_stride + o]);
                    ym = m > ym ? m : ym;
                }
                if (i < cols) {
                    const uint64_t m = mag64((int64_t)x[t * x_stride + i]);
                    xm = m > xm ? m : xm;
                }
            }
            ywalk = block_max64(ym, part);
            xwalk = block_max64(xm, part);
            wide accw[4][4];
#pragma unroll
            for (int a = 0; a < 4; a++) {
#pragma unroll
                for (int b = 0; b < 4; b++) {
                    accw[a][b] = 0;
                }
            }
            for (uint64_t t = s0; t < s1; t++) {
                if (only_unresolved && !w.unresolved[t]) {
                    continue;
                }
                wide yy[4], xx[4];
#pragma unroll
                for (int a = 0; a < 4; a++) {
                    const uint32_t o = o0 + 4 * to + a, i = i0 + 4 * ti + a;
                    yy[a] = o < rows ? (wide)y[t * y_stride + o] : 0;
                    xx[a] = i < cols ? (wide)x[t * x_stride + i] : 0;
                }
#pragma unroll
                for (int a = 0; a < 4; a++) {
#pragma unroll
                    for (int b = 0; b < 4; b++) {
                        accw[a][b] += yy[a] * xx[b];
                    }
                }
            }
#pragma unroll
            for (int a = 0; a < 4; a++) {
#pragma unroll
                for (int b = 0; b < 4; b++) {
                    const uint32_t o = o0 + 4 * to + a, i = i0 + 4 * ti + b;
                    if (o < rows && i < cols && accw[a][b] != 0) {
                        add_wide(g + at + (uint64_t)o * cols + i, accw[a][b]);
                    }
                }
            }
            // The bias over the walk, on 128 bits as `outer_bias_tile` sums it.
            if (biased && ti == 0) {
#pragma unroll
                for (int a = 0; a < 4; a++) {
                    const uint32_t o = o0 + 4 * to + a;
                    if (o >= rows) {
                        continue;
                    }
                    wide bw = 0;
                    for (uint64_t t = s0; t < s1; t++) {
                        if (!(only_unresolved && !w.unresolved[t])) {
                            bw += (wide)y[t * y_stride + o];
                        }
                    }
                    if (bw != 0) {
                        add_wide(g + bias + o, bw);
                    }
                }
            }
        }
        if (maxima && threadIdx.x == 0) {
            atomicMax(maxima, (unsigned long long)ywalk);
            atomicMax(maxima + 1, (unsigned long long)xwalk);
        }
        if (threadIdx.x < 4) {
            cm[threadIdx.x / 2][threadIdx.x % 2] = 0;
        }
        __syncthreads();
    }
}

// The bias's sum (no `x`): one thread an entry of up to 256, a block a walk of `OUTER_WALK` sites, its partial added once a walk.
// [realization; November 16, the next kernels' source counters] The partial is summed on 128 bits in one pass over the walk. The 64-bit
// partial it replaces was chosen where `walk · ymax` stood under `2^63`, and the walk was read twice: first for its largest magnitude (half
// of the kernel's stall samples stood on that load), then for the sum. Both forms give the same integer, so this is the same partial with
// one read of `y`.
__device__ void outer_bias_tile(const FieldWords &w, wide *g, uint64_t at, uint32_t rows, const int64_t *y, uint64_t y_stride, uint32_t only_unresolved) {
    const uint64_t otiles = (rows + blockDim.x - 1) / blockDim.x, walks = ((uint64_t)w.T + OUTER_WALK - 1) / OUTER_WALK;
    for (uint64_t blk = blockIdx.x; blk < otiles * walks; blk += gridDim.x) {
        const uint32_t o = (uint32_t)(blk % otiles) * blockDim.x + threadIdx.x;
        const uint64_t s0 = (blk / otiles) * OUTER_WALK;
        const uint64_t s1 = s0 + OUTER_WALK < w.T ? s0 + OUTER_WALK : w.T;
        if (o < rows) {
            wide accw = 0;
            for (uint64_t t = s0; t < s1; t++) {
                if (only_unresolved && !w.unresolved[t]) {
                    continue;
                }
                accw += (wide)y[t * y_stride + o];
            }
            if (accw != 0) {
                add_wide(g + at + o, accw);
            }
        }
    }
}

extern "C" __global__ void __launch_bounds__(256, 2) field_outer_x32(FieldWords w, wide *g, uint64_t at, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, const int32_t *x, uint64_t x_stride, uint32_t only_unresolved, unsigned long long *maxima, uint32_t walk, uint64_t bias) {
    if (x) {
        outer_tile<int32_t>(w, g, at, rows, cols, y, y_stride, x, x_stride, only_unresolved, maxima, walk, bias);
    } else {
        outer_bias_tile(w, g, at, rows, y, y_stride, only_unresolved);
    }
}

extern "C" __global__ void __launch_bounds__(256, 2) field_outer_x64(FieldWords w, wide *g, uint64_t at, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, const int64_t *x, uint64_t x_stride, uint32_t only_unresolved, unsigned long long *maxima, uint32_t walk, uint64_t bias) {
    if (x) {
        outer_tile<int64_t>(w, g, at, rows, cols, y, y_stride, x, x_stride, only_unresolved, maxima, walk, bias);
    } else {
        outer_bias_tile(w, g, at, rows, y, y_stride, only_unresolved);
    }
}


// [definition; theory, November 12; the triad record §3 and §4] **The return of two blocks** (the host's `tick`, the pair's return where
// `Declaration::triads` is set): `out[t][o] = release(Σ_i W[o][i] x[t][i] + Σ_j W₂[o][j] x₂[t][j] + bias[o] 2^24, 24)`, the plain contacts' and
// circles' `W c` and the triads' `W_T c^T` summed whole in one wide sum with the bias before the one release, so the triads' term is never released
// apart. The carrier bound is read over both blocks together, the sum of each block's bound as `affine` reads it,
// `wmax · xmax · (cols + 1) + wmax₂ · x₂max · (cols₂ + 1)` (each at most `2^126`, so their sum never wraps 128 bits), refused at `2^126`; the sum in 64
// bits below `2^62` and in 128 otherwise (the same integer either way). With `add`, the result is added to `add[t][o]` (the residual). One thread a
// `(site, output)` cell.
__device__ void affine_two(const FieldWords &w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const int64_t *x, uint64_t x_stride, uint64_t weight2, uint64_t wmax2, uint32_t cols2, const int64_t *x2, uint64_t x2_stride, int64_t *out, uint64_t out_stride, int64_t *add) {
    const uint64_t cells = (uint64_t)w.T * rows;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / rows, o = c % rows;
        const int64_t *xt = x + t * x_stride, *x2t = x2 + t * x2_stride;
        uint64_t xmax = 0, x2max = 0;
        for (uint32_t i = 0; i < cols; i++) {
            const uint64_t m = mag64(xt[i]);
            xmax = m > xmax ? m : xmax;
        }
        for (uint32_t j = 0; j < cols2; j++) {
            const uint64_t m = mag64(x2t[j]);
            x2max = m > x2max ? m : x2max;
        }
        const uwide terms = (uwide)wmax * (uwide)xmax * (uwide)(cols + 1) + (uwide)wmax2 * (uwide)x2max * (uwide)(cols2 + 1);
        if (terms >= ((uwide)1 << 126)) {
            atomicOr(w.status, REFUSED_CARRIER);
            continue;
        }
        const int32_t *row = w.theta + weight + o * cols;
        const int32_t *row2 = w.theta + weight2 + o * cols2;
        wide sum;
        if (terms < ((uwide)1 << 62)) {
            int64_t s = 0;
            for (uint32_t i = 0; i < cols; i++) {
                s += (int64_t)row[i] * xt[i];
            }
            for (uint32_t j = 0; j < cols2; j++) {
                s += (int64_t)row2[j] * x2t[j];
            }
            sum = s;
        } else {
            sum = 0;
            for (uint32_t i = 0; i < cols; i++) {
                sum += (wide)row[i] * (wide)xt[i];
            }
            for (uint32_t j = 0; j < cols2; j++) {
                sum += (wide)row2[j] * (wide)x2t[j];
            }
        }
        if (bias != NO_BIAS) {
            sum += (wide)w.theta[bias + o] << MATERIAL_BITS;
        }
        const int64_t v = fit64(rel(sum, MATERIAL_BITS), w.status);
        if (add) {
            add[t * out_stride + o] = fit64((wide)add[t * out_stride + o] + (wide)v, w.status);
        } else {
            out[t * out_stride + o] = v;
        }
    }
}

// [definition; theory, November 12; the triad record §4] **The return of two blocks by tiles** (`affine_tiled`'s layout with a second block): a block
// holds `W` at the stride `cols + 1`, `W₂` at the stride `cols₂ + 1` (odd wherever `cols₂ = 2J`, so coprime to the 32 banks) and the bias in shared
// memory, then each pass's joint carrier bound a site (`per` of them, 128 bits each) and the pass's site rows of both blocks, and each thread forms one
// `(site, output)` cell. The same integers as `affine_two`: the joint bound, the sum in 64 bits below `2^62` and in 128 otherwise, the bias at the
// material's grain, the one release and the residual.
__device__ void affine_two_tiled(const FieldWords &w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const int64_t *x, uint64_t x_stride, uint64_t weight2, uint64_t wmax2, uint32_t cols2, const int64_t *x2, uint64_t x2_stride, int64_t *out, uint64_t out_stride, int64_t *add) {
    extern __shared__ __align__(16) unsigned char affine_two_shared[];
    const uint32_t stride = cols + 1, stride2 = cols2 + 1;
    int32_t *ws = (int32_t *)affine_two_shared;
    int32_t *ws2 = ws + (uint64_t)rows * stride;
    int32_t *bs = ws2 + (uint64_t)rows * stride2;
    uwide *terms_at = (uwide *)(affine_two_shared + ((((uint64_t)rows * stride + (uint64_t)rows * stride2 + rows) * sizeof(int32_t) + 15) & ~(uint64_t)15));
    const uint32_t per = blockDim.x / rows;
    int64_t *xs = (int64_t *)(terms_at + per);
    int64_t *x2s = xs + (uint64_t)per * cols;
    for (uint32_t i = threadIdx.x; i < rows * cols; i += blockDim.x) {
        ws[(i / cols) * stride + i % cols] = w.theta[weight + i];
    }
    for (uint32_t i = threadIdx.x; i < rows * cols2; i += blockDim.x) {
        ws2[(i / cols2) * stride2 + i % cols2] = w.theta[weight2 + i];
    }
    for (uint32_t i = threadIdx.x; i < rows; i += blockDim.x) {
        bs[i] = bias == NO_BIAS ? 0 : w.theta[bias + i];
    }
    const uint32_t p = threadIdx.x / rows, o = threadIdx.x % rows;
    for (uint64_t t0 = (uint64_t)blockIdx.x * per; t0 < w.T; t0 += (uint64_t)gridDim.x * per) {
        __syncthreads();
        for (uint32_t i = threadIdx.x; i < per * cols; i += blockDim.x) {
            const uint64_t t = t0 + i / cols;
            xs[i] = t < w.T ? x[t * x_stride + i % cols] : 0;
        }
        for (uint32_t i = threadIdx.x; i < per * cols2; i += blockDim.x) {
            const uint64_t t = t0 + i / cols2;
            x2s[i] = t < w.T ? x2[t * x2_stride + i % cols2] : 0;
        }
        __syncthreads();
        // Each site's joint carrier bound read once, by its first output's thread.
        if (o == 0 && p < per) {
            const int64_t *xt = xs + (uint64_t)p * cols, *x2t = x2s + (uint64_t)p * cols2;
            uint64_t xmax = 0, x2max = 0;
            for (uint32_t i = 0; i < cols; i++) {
                const uint64_t m = mag64(xt[i]);
                xmax = m > xmax ? m : xmax;
            }
            for (uint32_t j = 0; j < cols2; j++) {
                const uint64_t m = mag64(x2t[j]);
                x2max = m > x2max ? m : x2max;
            }
            terms_at[p] = (uwide)wmax * (uwide)xmax * (uwide)(cols + 1) + (uwide)wmax2 * (uwide)x2max * (uwide)(cols2 + 1);
        }
        __syncthreads();
        const uint64_t t = t0 + p;
        if (p >= per || t >= w.T) {
            continue;
        }
        const int64_t *xt = xs + (uint64_t)p * cols, *x2t = x2s + (uint64_t)p * cols2;
        const uwide terms = terms_at[p];
        if (terms >= ((uwide)1 << 126)) {
            atomicOr(w.status, REFUSED_CARRIER);
            continue;
        }
        const int32_t *row = ws + (uint64_t)o * stride, *row2 = ws2 + (uint64_t)o * stride2;
        wide sum;
        if (terms < ((uwide)1 << 62)) {
            int64_t s = 0;
            for (uint32_t i = 0; i < cols; i++) {
                s += (int64_t)row[i] * xt[i];
            }
            for (uint32_t j = 0; j < cols2; j++) {
                s += (int64_t)row2[j] * x2t[j];
            }
            sum = s;
        } else {
            sum = 0;
            for (uint32_t i = 0; i < cols; i++) {
                sum += (wide)row[i] * (wide)xt[i];
            }
            for (uint32_t j = 0; j < cols2; j++) {
                sum += (wide)row2[j] * (wide)x2t[j];
            }
        }
        sum += (wide)bs[o] << MATERIAL_BITS;
        const int64_t v = fit64(rel(sum, MATERIAL_BITS), w.status);
        if (add) {
            add[t * out_stride + o] = fit64((wide)add[t * out_stride + o] + (wide)v, w.status);
        } else {
            out[t * out_stride + o] = v;
        }
    }
}

extern "C" __global__ void field_affine_two_x64(FieldWords w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const int64_t *x, uint64_t x_stride, uint64_t weight2, uint64_t wmax2, uint32_t cols2, const int64_t *x2, uint64_t x2_stride, int64_t *out, uint64_t out_stride, int64_t *add) {
    affine_two(w, weight, bias, wmax, rows, cols, x, x_stride, weight2, wmax2, cols2, x2, x2_stride, out, out_stride, add);
}

extern "C" __global__ void field_affine_two_tiled_x64(FieldWords w, uint64_t weight, uint64_t bias, uint64_t wmax, uint32_t rows, uint32_t cols, const int64_t *x, uint64_t x_stride, uint64_t weight2, uint64_t wmax2, uint32_t cols2, const int64_t *x2, uint64_t x2_stride, int64_t *out, uint64_t out_stride, int64_t *add) {
    affine_two_tiled(w, weight, bias, wmax, rows, cols, x, x_stride, weight2, wmax2, cols2, x2, x2_stride, out, out_stride, add);
}

// The frame, by head: `w̃ = U ⊙ w` and so for the values, `[h][t][2n]` real parts then imaginary,
// each product released to `2^(−16)`. The word is `qkv[t][0..2M]`, the value `qkv[t][2M..4M]`.
extern "C" __global__ void field_frame(FieldWords w) {
    const uint64_t cells = (uint64_t)w.H * w.T * w.n;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t li = c % w.n;
        const uint64_t t = (c / w.n) % w.T;
        const uint32_t h = c / ((uint64_t)w.n * w.T);
        const uint32_t m = h * w.n + li;
        wide ur, ui;
        frame_of(w, t, h, li, &ur, &ui);
        const uint64_t at = ((uint64_t)h * w.T + t) * w.span;
        const int64_t *qv = w.qkv + t * 2 * w.M2;
        const wide qr = qv[m], qi = qv[w.M + m];
        const wide vr = qv[w.M2 + m], vi = qv[w.M2 + w.M + m];
        const int64_t q0 = fit64(rel(ur * qr - ui * qi, MOVE_BITS), w.status), q1 = fit64(rel(ui * qr + ur * qi, MOVE_BITS), w.status);
        const int64_t v0 = fit64(rel(ur * vr - ui * vi, MOVE_BITS), w.status), v1 = fit64(rel(ui * vr + ur * vi, MOVE_BITS), w.status);
        w.qf[at + li] = q0;
        w.qf[at + w.n + li] = q1;
        w.vf[at + li] = v0;
        w.vf[at + w.n + li] = v1;
    }
}

// Every receiver's probe framed alike (§16.19): `pr[t][0..2M]` into `pq[h][t][2n]`, each product released to `2^(−16)`.
extern "C" __global__ void field_frame_probe(FieldWords w) {
    const uint64_t cells = (uint64_t)w.H * w.T * w.n;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t li = c % w.n;
        const uint64_t t = (c / w.n) % w.T;
        const uint32_t h = c / ((uint64_t)w.n * w.T);
        const uint32_t m = h * w.n + li;
        wide ur, ui;
        frame_of(w, t, h, li, &ur, &ui);
        const uint64_t at = ((uint64_t)h * w.T + t) * w.span;
        const int64_t *pv = w.pr + t * w.M2;
        const wide qr = pv[m], qi = pv[w.M + m];
        w.pq[at + li] = fit64(rel(ur * qr - ui * qi, MOVE_BITS), w.status);
        w.pq[at + w.n + li] = fit64(rel(ui * qr + ur * qi, MOVE_BITS), w.status);
    }
}

// [agent-inferred, November 1] **The contact pairs words at unit power** (`Constitution::tick`): each head's
// framed word read in place as a ratio to its own power over the head's `2n` reals (`ratio_to_power`,
// on `2^(−16)`), its power kept for the return; one warp a head and a site (`[h][t]`). The binary
// length of the largest unit word is raised into `bits[0]`.
__device__ __forceinline__ void unit_body(const FieldWords &w, int64_t *base, int32_t *base32, wide *qscale, bool track) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint64_t rows = (uint64_t)w.H * w.T;
    uint32_t qb = 0;
    for (uint64_t hs = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hs < rows; hs += warps) {
        int64_t *c = base + hs * w.span;
        wide power = 0;
        for (uint32_t i = lane; i < w.span; i += 32) {
            power += (wide)c[i] * (wide)c[i];
        }
        power = warp_sum(power);
        const wide s = (wide)isqrt128((uwide)(power / (wide)w.span));
        for (uint32_t i = lane; i < w.span; i += 32) {
            const int64_t r = s == 0 ? 0 : (int64_t)fit32(div_nearest((wide)c[i] << FACE_BITS, s), w.status);
            c[i] = r;
            base32[hs * w.span + i] = (int32_t)r;
            qb = max(qb, bit_length(mag64(r)));
        }
        if (lane == 0) {
            qscale[hs] = s;
        }
    }
    qb = (uint32_t)warp_max_u64(qb);
    if (track && lane == 0) {
        atomicMax(&w.bits[0], qb);
    }
}

extern "C" __global__ void field_unit(FieldWords w, wide *qscale) {
    unit_body(w, w.qf, w.qf32, qscale, true);
}

// Every receiver's probe at unit power alike (§16.19), its powers in `pscale`.
extern "C" __global__ void field_unit_probe(FieldWords w, wide *pscale) {
    unit_body(w, w.pq, w.pq32, pscale, false);
}

// The return through the word's unit power (`ratio_adjoint`), in place on its framed chart's covector
// `[t][2M]` (head `h`'s slots `h n + l` and `M + h n + l`): `δw̃ = (δŵ − ŵ ⟨ŵ, δŵ⟩/2n) / ‖w̃‖_rms`;
// one warp a head and a site.
__device__ __forceinline__ void unit_back_body(const FieldWords &w, const int64_t *unit, const wide *qscale, int64_t *dq) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint64_t rows = (uint64_t)w.H * w.T;
    for (uint64_t hs = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hs < rows; hs += warps) {
        const uint32_t h = hs / w.T;
        const uint64_t t = hs % w.T;
        const int64_t *rt = unit + hs * w.span;
        const wide s = qscale[hs];
        wide dot = 0;
        for (uint32_t c = lane; c < w.span; c += 32) {
            const uint64_t slot = t * w.M2 + (c < w.n ? h * w.n + c : w.M + h * w.n + c - w.n);
            dot += (wide)rt[c] * (wide)dq[slot];
        }
        dot = warp_sum(dot);
        const wide mean = div_nearest(dot, (wide)w.span);
        for (uint32_t c = lane; c < w.span; c += 32) {
            const uint64_t slot = t * w.M2 + (c < w.n ? h * w.n + c : w.M + h * w.n + c - w.n);
            dq[slot] = s == 0 ? 0 : fit64(div_nearest(((wide)dq[slot] - rel(mean * (wide)rt[c], 2 * FACE_BITS)) << FACE_BITS, s), w.status);
        }
    }
}

extern "C" __global__ void field_unit_back(FieldWords w, const wide *qscale, int64_t *dq) {
    unit_back_body(w, w.qf, qscale, dq);
}

// The probe's return through its own power, alike (§16.19).
extern "C" __global__ void field_unit_back_probe(FieldWords w, const wide *pscale, int64_t *dp) {
    unit_back_body(w, w.pq, pscale, dp);
}

// ---------------------------------------------------------------------------------------------
// the series row's carrier
//
// [definition; agent-inferred, November 1] **A row is summed whole in `L` limbs of 64 bits**
// (`Declaration::row_bits()` rounded up to limbs, §14.11): a signed sum is its two's complement
// modulo `2^(64 L)`, exact while the sum's magnitude is below `2^(64 L − 1)` (the declaration's bound,
// which no row passes). A term `face · mult · 2^(a − a_0)` is built once a pair and added whole; the
// current and a share are each one exact long division of such sums, to the nearest numerator.
template <int L>
struct Big {
    uint64_t v[L];
};

template <int L>
__device__ __forceinline__ Big<L> big_zero() {
    Big<L> r;
#pragma unroll
    for (int k = 0; k < L; k++) {
        r.v[k] = 0;
    }
    return r;
}

// `a += b` modulo `2^(64 L)`.
template <int L>
__device__ __forceinline__ void big_add(Big<L> &a, const Big<L> &b) {
    uint64_t carry = 0;
#pragma unroll
    for (int k = 0; k < L; k++) {
        const uint64_t s = a.v[k] + b.v[k];
        const uint64_t c1 = s < a.v[k] ? 1 : 0;
        const uint64_t t = s + carry;
        const uint64_t c2 = t < s ? 1 : 0;
        a.v[k] = t;
        carry = c1 | c2;
    }
}

template <int L>
__device__ __forceinline__ void big_add_small(Big<L> &a, uint64_t x) {
    uint64_t carry = x;
#pragma unroll
    for (int k = 0; k < L; k++) {
        const uint64_t t = a.v[k] + carry;
        carry = t < carry ? 1 : 0;
        a.v[k] = t;
    }
}

// `r = a − b`; returns the borrow out.
template <int L>
__device__ __forceinline__ uint64_t big_sub(Big<L> &r, const Big<L> &a, const Big<L> &b) {
    uint64_t borrow = 0;
#pragma unroll
    for (int k = 0; k < L; k++) {
        const uint64_t d = a.v[k] - b.v[k];
        const uint64_t b1 = a.v[k] < b.v[k] ? 1 : 0;
        const uint64_t e = d - borrow;
        const uint64_t b2 = d < borrow ? 1 : 0;
        r.v[k] = e;
        borrow = b1 | b2;
    }
    return borrow;
}

template <int L>
__device__ __forceinline__ void big_shr1(Big<L> &a) {
#pragma unroll
    for (int k = 0; k < L - 1; k++) {
        a.v[k] = (a.v[k] >> 1) | (a.v[k + 1] << 63);
    }
    a.v[L - 1] >>= 1;
}

template <int L>
__device__ __forceinline__ void big_negate(Big<L> &a) {
#pragma unroll
    for (int k = 0; k < L; k++) {
        a.v[k] = ~a.v[k];
    }
    big_add_small(a, 1);
}

// The binary length (`0` for zero).
template <int L>
__device__ __forceinline__ uint32_t big_bits(const Big<L> &a) {
    uint32_t bits = 0;
#pragma unroll
    for (int k = 0; k < L; k++) {
        if (a.v[k] != 0) {
            bits = 64 * k + bit_length(a.v[k]);
        }
    }
    return bits;
}

// `x << s` (bits shifted past the carrier are lost: the declaration's bound says there are none).
//
// [agent-inferred, November 1] The shift is branch-free: the lanes of a warp are the modes of a row, whose
// terms stand at different whole bits, so a shift by a limb count chosen by a branch ran serially for each
// distinct count (the first realization, measured in the profile: a contact at 14 limbs took 7 ms a launch).
// The bits within a limb shift first (a funnel over the limbs), then the limbs move by the binary digits of
// the count, each step a select.
template <int L>
__device__ __forceinline__ Big<L> big_shl(const Big<L> &x, uint32_t s) {
    const uint32_t q = s >> 6, b = s & 63;
    Big<L> r;
    r.v[0] = x.v[0] << b;
#pragma unroll
    for (int k = 1; k < L; k++) {
        r.v[k] = (x.v[k] << b) | ((x.v[k - 1] >> 1) >> (63 - b));
    }
#pragma unroll
    for (int step = 1; step < L; step <<= 1) {
        const bool take = (q & (uint32_t)step) != 0;
#pragma unroll
        for (int k = L - 1; k >= 0; k--) {
            r.v[k] = take ? (k >= step ? r.v[k - step] : (uint64_t)0) : r.v[k];
        }
    }
    return r;
}

// A term's coefficient `face · mult`, three limbs (`face < 2^62`, `mult < 2^96`).
struct Coef {
    uint64_t c0, c1, c2;
};

__device__ __forceinline__ Coef coef_of(uint64_t face, uwide mult) {
    const uint64_t ml = (uint64_t)mult, mh = (uint64_t)(mult >> 64);
    const uwide p0 = (uwide)face * (uwide)ml;
    const uwide p1 = (uwide)face * (uwide)mh;
    const uwide mid = (p0 >> 64) + (uwide)(uint64_t)p1;
    Coef c;
    c.c0 = (uint64_t)p0;
    c.c1 = (uint64_t)mid;
    c.c2 = (uint64_t)(p1 >> 64) + (uint64_t)(mid >> 64);
    return c;
}

template <int L>
__device__ __forceinline__ Big<L> big_of(const Coef &c) {
    Big<L> r = big_zero<L>();
    r.v[0] = c.c0;
    r.v[1] = c.c1;
    r.v[2] = c.c2;
    return r;
}

// `c · m` with `m` of one limb, or two where `WIDE`, truncated to the carrier's `L` limbs (a dropped top is a quotient:
// the row's total fits its carrier, so its partials may wrap).
template <int L, bool WIDE>
__device__ __forceinline__ Big<L> big_mul(const Coef &c, uint64_t m0, uint64_t m1) {
    uint64_t r[5];
    uwide t = (uwide)c.c0 * (uwide)m0;
    r[0] = (uint64_t)t;
    uint64_t carry = (uint64_t)(t >> 64);
    t = (uwide)c.c1 * (uwide)m0 + (uwide)carry;
    r[1] = (uint64_t)t;
    carry = (uint64_t)(t >> 64);
    t = (uwide)c.c2 * (uwide)m0 + (uwide)carry;
    r[2] = (uint64_t)t;
    r[3] = (uint64_t)(t >> 64);
    r[4] = 0;
    if (WIDE) {
        t = (uwide)c.c0 * (uwide)m1 + (uwide)r[1];
        r[1] = (uint64_t)t;
        carry = (uint64_t)(t >> 64);
        t = (uwide)c.c1 * (uwide)m1 + (uwide)r[2] + (uwide)carry;
        r[2] = (uint64_t)t;
        carry = (uint64_t)(t >> 64);
        t = (uwide)c.c2 * (uwide)m1 + (uwide)r[3] + (uwide)carry;
        r[3] = (uint64_t)t;
        r[4] = (uint64_t)(t >> 64);
    }
    Big<L> b = big_zero<L>();
#pragma unroll
    for (int k = 0; k < L && k < 5; k++) {
        b.v[k] = r[k];
    }
    return b;
}

template <int L>
__device__ __forceinline__ Big<L> shfl_big(const Big<L> &x, int o) {
    Big<L> r;
#pragma unroll
    for (int k = 0; k < L; k++) {
        r.v[k] = (uint64_t)__shfl_xor_sync(0xffffffffu, (unsigned long long)x.v[k], o);
    }
    return r;
}

__device__ __forceinline__ int64_t warp_min_signed(int64_t v) {
    uint64_t key = (uint64_t)v ^ ((uint64_t)1 << 63);
    for (int o = 16; o > 0; o >>= 1) {
        const uint64_t w = __shfl_xor_sync(0xffffffffu, key, o);
        key = w < key ? w : key;
    }
    return (int64_t)(key ^ ((uint64_t)1 << 63));
}

// A score's term (the host's `Constitution::face`, §14.11): its whole bits `a = ⌊z⌋` and the face of its
// fraction on `2^(−62)`, in `[2^61, 2^62)`.
__device__ __forceinline__ void term_of(const FieldWords &w, int64_t z, int64_t *a, uint64_t *face) {
    *a = z >> FACE_BITS;
    *face = below_one_face((wide)(z & (((int64_t)1 << FACE_BITS) - 1)) - ((wide)1 << FACE_BITS), w.face, w.digits);
}

// -------------------------------------------------------------------------------------------
// the exact division of a row's sums
//
// [definition; agent-inferred, November 1] **A row's divisor, formed once** (§14.11, §15.2): the mass
// `M` normalized to the top of the carrier (`M 2^sh`, its top bit at `64 L − 1`) with the Möller and
// Granlund reciprocal of its top limb (`Divisor`), so each quotient of that row is one limb: the
// estimate `q̂ = ⌊(x_L 2^64 + x_(L−1)) / m_(L−1)⌋` from the top limbs of the normalized dividend is at
// most two above the quotient (Knuth, algorithm D, one digit), corrected by the exact product `q̂ M`.
// The shares of a row's terms (a division each) and its currents are this division, exact.
template <int L>
struct RowDiv {
    Big<L> mn;
    Big<L> half;
    uint32_t sh, mbits;
    Divisor top;
};

template <int L>
__device__ __forceinline__ RowDiv<L> rowdiv_of(const Big<L> &M) {
    RowDiv<L> d;
    d.mbits = big_bits(M);
    d.sh = d.mbits == 0 ? 0 : 64 * L - d.mbits;
    d.mn = big_shl(M, d.sh);
    d.half = M;
    big_shr1(d.half);
    d.top = divisor_of(d.mbits == 0 ? ((uint64_t)1 << 63) : d.mn.v[L - 1]);
    return d;
}

template <int L, int L2>
__device__ __forceinline__ Big<L2> big_embed(const Big<L> &a) {
    Big<L2> r = big_zero<L2>();
#pragma unroll
    for (int k = 0; k < L; k++) {
        r.v[k] = a.v[k];
    }
    return r;
}

// `a · m` truncated to the carrier (the caller keeps it within).
template <int L>
__device__ __forceinline__ Big<L> big_mul_limb(const Big<L> &a, uint64_t m) {
    Big<L> r;
    uint64_t carry = 0;
#pragma unroll
    for (int k = 0; k < L; k++) {
        const uwide t = (uwide)a.v[k] * (uwide)m + (uwide)carry;
        r.v[k] = (uint64_t)t;
        carry = (uint64_t)(t >> 64);
    }
    return r;
}

// `⌊(x + ⌊M/2⌋) / M⌋`, the nearest quotient on a magnitude, for a row's divisor; false where the quotient
// passes `2^63 + 1` (the 64-bit carrier of what the row releases).
template <int L>
__device__ bool rowdiv_nearest(Big<L> x, const RowDiv<L> &d, uint64_t *quotient) {
    big_add(x, d.half);
    const uint32_t xb = big_bits(x);
    if (xb < d.mbits) {
        *quotient = 0;
        return true;
    }
    if (xb > d.mbits + 63) {
        return false;
    }
    Big<L + 1> xn = big_shl(big_embed<L, L + 1>(x), d.sh);
    const uint64_t u1 = xn.v[L], u0 = xn.v[L - 1];
    uint64_t qh;
    if (u1 >= d.mn.v[L - 1]) {
        qh = UINT64_MAX;
    } else {
        uint64_t rem;
        qh = divide_word(u1, u0, d.top, &rem);
    }
    const Big<L + 1> mm = big_embed<L, L + 1>(d.mn);
    Big<L + 1> prod = big_mul_limb(mm, qh);
    Big<L + 1> t;
    while (big_sub(t, xn, prod) != 0) {
        qh -= 1;
        Big<L + 1> next;
        big_sub(next, prod, mm);
        prod = next;
    }
    *quotient = qh;
    return true;
}

// -------------------------------------------------------------------------------------------
// the resonance classes and their lists

// [realization; agent-inferred, November 15] The host's series row weighs a source and a crowd's value by `2^62`
// (`WEIGHT_BITS`) and a crowd's mass by its count `2^62`; the card weighs them by one and by the count. Every quotient
// the row forms (a current `N/M`, a share `e_k 2^63/M`) has the same factor in its dividend and its divisor, so it is the
// same rational, and the nearest quotient on a magnitude `⌊(|x| + ⌊m/2⌋)/m⌋` is unchanged by an even factor `K`: the
// two differ only where `2|x| + m` is a multiple of `2m` with `m` odd, and an odd number never is (the theory thread's
// lemma, `ratio.rs`'s test of it). So the row's carrier is the host's bound less the multiplier's 62 bits (`row_limbs`).
// The contact carriers up to this many limbs add each numerator term where it stands (`add_window`); wider ones
// (rare: a row spread past 512 bits) shift and complement it whole.
#define WINDOW_LIMBS 8
// Blocks a multiprocessor keeps resident (the register file shared among them): 6 blocks of 4 warps, for the forward contact and the
// exposure. [realization; G191, November 14] At 8 both spilled under a 64-register bound (778 and 220 spill stores, the engine audit's
// finding 4); timed with the outer sums' walk of 64 (above), the pair reads about 3 ms a section under 8 and 512 with the card warmed.
#define CONTACT_MIN_BLOCKS 6
// The block of `field_spread` (a region a block). [realization; November 16, the profile of lap 56's sections] 672, where 256 gave a
// region's span of 32 entries 8 chunks of about 26 sites each walked twice in order, 96 to 129 blocks a launch at 10% issue: 21 chunks. At
// the kernel's 48 registers it stands one block a multiprocessor (the register file's four quarters hold 10 warps of 1,536 each), and 640
// threads, two a multiprocessor, read 1.04 of its time a launch in the gap after lap 58: two blocks share a multiprocessor's issue, so a
// wave of two costs what two waves of one do. The prefix sums are integer sums, so the chunking changes no bit.
#define SPREAD_THREADS 672
// The block of `field_sums` (a head and a region a block), its entries' chunks of the region's sites summed, scanned and walked again.
#define SUMS_THREADS 1024
// The most address modes a head's class carries, and the most classes a receiver probes across its seams
// (`2^b − 1`, its own probe class beside them).
#define MAX_CLASS_TRITS 7
#define MAX_PROBES 127

// A receiver's stride of probed classes, `2^b`: its probe's own class and the `2^b − 1` across its seams.
__device__ __forceinline__ uint32_t probe_stride(const FieldWords &w) {
    return (uint32_t)1 << w.ctrits;
}
// Warps (rows) a contact block carries.
#define CONTACT_ROWS 4

// A receiver's probes across its seams (the host's `probes`, §15.2): for each address mode whose word lies
// within the band `ε = 2^(−band)` of its light cone, `|re² − im²| 2^band < re² + im²` exactly, the shell
// across that cone (a plate's is the bridge, the bridge's the plate on its in-phase side), and the classes
// every non-empty combination of those crossings reaches. Returns the receiver's own class, the probed
// classes in `out` (their number returned), none of them its own.
__device__ __forceinline__ uint32_t probe_classes(const int64_t *word, uint32_t M, uint32_t b, uint32_t band, uint32_t *own_out, uint32_t *out) {
    uint32_t own = 0, place = 1, cmask = 0;
    int32_t delta[MAX_CLASS_TRITS];
    for (uint32_t l = 0; l < b; l++) {
        const int64_t re = word[l], im = word[M + l];
        const uint64_t quadrature = mag64(im);
        const uint32_t s = (re > 0 && mag64(re) > quadrature) ? 2u : (re < 0 && mag64(re) > quadrature) ? 0u : 1u;
        own += place * s;
        const wide rr = (wide)re * (wide)re, ii = (wide)im * (wide)im;
        const wide diff = rr - ii;
        const uwide mag = (uwide)(diff < 0 ? -diff : diff);
        const bool near_cone = rr + ii > 0 && (mag << band) < (uwide)(rr + ii);
        const uint32_t across = s != 1 ? 1u : (re >= 0 ? 2u : 0u);
        if (near_cone) {
            cmask |= (uint32_t)1 << l;
            delta[l] = (int32_t)place * ((int32_t)across - (int32_t)s);
        }
        place *= 3;
    }
    uint32_t count = 0;
    for (uint32_t sub = cmask; sub != 0; sub = (sub - 1) & cmask) {
        int32_t c = (int32_t)own;
        for (uint32_t l = 0; l < b; l++) {
            if (sub & ((uint32_t)1 << l)) {
                c += delta[l];
            }
        }
        out[count++] = (uint32_t)c;
    }
    *own_out = own;
    return count;
}

// [definition; agent-inferred, November 1] **The resonance classes, the probes and their lists** (the
// dispersing field's §2.2, §6, §12 and §15.2; the host's `ClassLists::of` and `probes`): one block of one
// warp a head and a region. Each site's class is `Σ_l 3^l σ_l` over the shells of its unframed key word's first
// `b` modes (the sharp address: §15.2's memberships were measured and retired), listed under the key `2c`
// where it is definite (known or locked) and `2c + 1` otherwise; a definite receiver's probed classes, its
// unframed probe word's own class and those across its seams (`probe_classes`, §16.19), are kept beside it
// and counted by class. The counts are summed in the block's buckets, read as offsets in
// order, and the members placed by a stable counting sort, the region's sites in chunks of 32 in order, a
// lane its rank among the earlier lanes of its class (`__match_any_sync`), so class `c`'s members stand in
// ascending place exactly as the host lists them; the receivers that probe each class follow, in any order.
extern "C" __global__ void field_classes(FieldWords w) {
    extern __shared__ uint32_t buckets[];
    const uint32_t lane = threadIdx.x & 31;
    const uint32_t classes = w.nclasses;
    const uint32_t b = w.ctrits;
    const uint32_t pstride = probe_stride(w);
    uint32_t *pbuckets = buckets + 2 * classes;
    for (uint64_t u = blockIdx.x; u < (uint64_t)w.H * w.R; u += gridDim.x) {
        const uint32_t h = u / w.R, r = u % w.R;
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        for (uint32_t c = lane; c < 3 * classes; c += 32) {
            buckets[c] = 0;
        }
        __syncwarp();
        for (uint32_t i = lane; i < sites; i += 32) {
            const uint64_t g = first + i;
            const uint64_t hg = (uint64_t)h * w.T + g;
            const int64_t *key = w.qkv + g * 2 * w.M2 + (uint64_t)h * w.n;
            const int64_t *probe = w.pr + g * w.M2 + (uint64_t)h * w.n;
            uint32_t c, pc, probed[MAX_PROBES];
            probe_classes(key, w.M, b, w.band, &c, probed);
            // (an open site reads no class run, §15.9: its probes are not kept, nor listed among the probers; [the lead, November 25] but an
            // open place past its joined passage's first stretch hears the known sites before its stretch by its probe's classes, so its are
            // kept, and it stays off the probers' lists: it hears through the open list, `receiver_at`)
            const uint32_t count = probe_classes(probe, w.M, b, w.band, &pc, probed);
            const bool listed = definite_site(w, g);
            const uint32_t kept = listed || stretch_of(w, g) > 0 ? 1 + count : 0;
            w.cls[hg] = c;
            w.pn[hg] = kept;
            for (uint32_t k = 0; k < kept; k++) {
                const uint32_t q = k == 0 ? pc : probed[k - 1];
                w.pcls[hg * pstride + k] = q;
                if (listed) {
                    atomicAdd(&pbuckets[q], 1u);
                }
            }
            atomicAdd(&buckets[2 * c + (definite_site(w, g) ? 0u : 1u)], 1u);
        }
        __syncwarp();
        uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        uint32_t *poff = w.poff + ((uint64_t)h * w.R + r) * (classes + 1);
        if (lane == 0) {
            uint32_t at = 0;
            for (uint32_t c = 0; c < 2 * classes; c++) {
                const uint32_t n = buckets[c];
                off[c] = at;
                buckets[c] = at;
                at += n;
            }
            off[2 * classes] = at;
            at = 0;
            for (uint32_t c = 0; c < classes; c++) {
                const uint32_t n = pbuckets[c];
                poff[c] = at;
                pbuckets[c] = at;
                at += n;
            }
            poff[classes] = at;
        }
        __syncwarp();
        uint32_t *members = w.members + (uint64_t)h * w.T + first;
        uint32_t *pmem = w.pmem + ((uint64_t)h * w.T + first) * pstride;
        for (uint32_t i0 = 0; i0 < sites; i0 += 32) {
            const uint32_t i = i0 + lane;
            const bool live = i < sites;
            const uint32_t c = live ? 2 * w.cls[(uint64_t)h * w.T + first + i] + (definite_site(w, first + i) ? 0u : 1u) : 0xFFFFFFFFu;
            const uint32_t peers = __match_any_sync(0xFFFFFFFFu, c);
            const uint32_t rank = __popc(peers & ((1u << lane) - 1u));
            const uint32_t base = live ? buckets[c] : 0;
            __syncwarp();
            if (live) {
                members[base + rank] = i;
                if (rank == 0) {
                    buckets[c] = base + __popc(peers);
                }
            }
            __syncwarp();
        }
        // The probers of each class (every receiver that probes it), placed by a shared counter: their order
        // within a class is the atomic's, and every consumer sums over them (an exact integer sum, in any order).
        for (uint32_t i = lane; i < sites; i += 32) {
            const uint64_t hg = (uint64_t)h * w.T + first + i;
            for (uint32_t k = 0; k < (definite_site(w, first + i) ? w.pn[hg] : 0u); k++) {
                pmem[atomicAdd(&pbuckets[w.pcls[hg * pstride + k]], 1u)] = i;
            }
        }
        __syncwarp();
    }
}

// [definition; agent-inferred, November 1] **The definite words' and values' prefix sums** (the host's
// `Sums::of`, §14.10), one head and region: `sw[row][x]`, `sv[row][x]` the sums of the definite sites'
// unit words and framed values before place `t` (`row = region_off[r] + r + t`, a region's `S + 1`
// rows), `sc[row]` their number. [realization; November 16, the profile of lap 56's sections] A block a head and a region, each of its
// `2S + 1` entries over chunks of the region's sites: a chunk summed, the chunks' sums scanned, each chunk walked again from its offset to
// the outputs (one thread an entry walked a region's sites in order, 12,480 threads a launch at 5% issue). Integer sums: the chunking
// changes no bit. Launched with `SUMS_THREADS` threads a block.
extern "C" __global__ void __launch_bounds__(SUMS_THREADS) field_sums(FieldWords w) {
    __shared__ wide part[SUMS_THREADS];
    const uint32_t per = 2 * w.span + 1;
    const uint32_t nchunk = blockDim.x / per;
    const uint32_t x = threadIdx.x % per, ck = threadIdx.x / per;
    const bool live = ck < nchunk;
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    for (uint64_t hr = blockIdx.x; hr < (uint64_t)w.H * w.R; hr += gridDim.x) {
        const uint32_t r = hr % w.R, h = hr / w.R;
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const uint32_t len = (sites + nchunk - 1) / nchunk;
        const uint32_t lo = min(sites, ck * len), hi = min(sites, lo + len);
        const uint64_t base = (uint64_t)h * rows1 + first + r;
        const bool word = x < 2 * w.span;
        const uint32_t xx = x % w.span;
        const int64_t *src = word ? (x < w.span ? w.qf : w.vf) + ((uint64_t)h * w.T + first) * w.span + xx : nullptr;
        wide sum = 0;
        if (live) {
            for (uint32_t t = lo; t < hi; t++) {
                if (definite_site(w, first + t)) {
                    sum += word ? (wide)src[(uint64_t)t * w.span] : (wide)1;
                }
            }
            part[threadIdx.x] = sum;
        }
        __syncthreads();
        if (live) {
            wide run = 0;
            for (uint32_t c = 0; c < ck; c++) {
                run += part[c * per + x];
            }
            if (word) {
                wide *out = (x < w.span ? w.sw : w.sv) + base * w.span + xx;
                if (ck == 0) {
                    out[0] = 0;
                }
                for (uint32_t t = lo; t < hi; t++) {
                    if (definite_site(w, first + t)) {
                        run += (wide)src[(uint64_t)t * w.span];
                    }
                    out[(uint64_t)(t + 1) * w.span] = run;
                }
            } else {
                uint64_t *out = w.sc + base;
                if (ck == 0) {
                    out[0] = 0;
                }
                for (uint32_t t = lo; t < hi; t++) {
                    run += definite_site(w, first + t) ? 1 : 0;
                    out[t + 1] = (uint64_t)run;
                }
            }
        }
        __syncthreads();
    }
}

// [definition; agent-inferred, November 1] **A receiver's runs** (the host's `ClassLists::support`, §14.1 and
// §15.2, §16.19): its probe's own class and its probed classes, whose definite runs it reads past the near field. The
// warp keeps the classes and the running offsets of their runs in shared memory; an entry of the support
// is one of the near field's `NEAR_SLOTS` places or an entry of a run, found by the offsets.
struct RowCls {
    // An open receiver (not definite) reads past the near field every definite site of its region, at the full
    // lock, and no class run, probe or crowd (§15.9): `dl` them and `ndef` their number.
    uint32_t open;
    uint32_t ndef;
    const uint32_t *dl;
    uint32_t nc;
    uint32_t cl[MAX_PROBES + 1];
    uint32_t cum[MAX_PROBES + 2];
    // The region's resolutions and carried mixtures from its first site: a near place is a source only where it
    // is keyed, known or carrying a face (§16.20).
    const uint8_t *unres;
    const uint32_t *mixo;
    // [the known stream] The receiver hears only what stands before it (`FieldWords::before`): an entry whose source stands after it meets no site.
    uint32_t before;
    // [the lead, November 25] An open receiver's stretch start in a joined passage (`stretch_of`) and its head's classes of the region's sites:
    // a definite site before the stretch start is a source only where its class stands among the receiver's probed classes (`cl`, `nc`).
    uint32_t stretch;
    const uint32_t *cls;
};

// A keyed site (§16.20): known, or carrying a face. A site that carries neither has no word to be met by and is
// no receiver's source, its near field's included.
__device__ __forceinline__ bool keyed_site(const FieldWords &w, uint64_t g) {
    return w.unresolved[g] == 0 || w.mix_off[g] != w.mix_off[g + 1];
}

// Prepare the warp's row `hg` (head `h`, batch site `g`): its classes and their runs' offsets, and return the
// support's length in entries. Called by every lane of the warp.
__device__ __forceinline__ uint32_t row_prepare(const FieldWords &w, uint64_t hg, const uint32_t *off, RowCls &rc, uint32_t lane) {
    __syncwarp();
    if (lane == 0) {
        const uint64_t g = hg % w.T;
        const uint32_t r = w.site_region[g];
        rc.open = definite_site(w, g) ? 0 : 1;
        rc.ndef = w.dstart[r + 1] - w.dstart[r];
        rc.dl = w.dlist + w.dstart[r];
        rc.unres = w.unresolved + w.region_off[r];
        rc.mixo = w.mix_off + w.region_off[r];
        rc.before = w.before ? 1 : 0;
        rc.stretch = rc.open ? stretch_of(w, g) : 0;
        rc.cls = w.cls + (hg - g) + w.region_off[r];
        const uint32_t pstride = probe_stride(w);
        rc.nc = rc.open && rc.stretch == 0 ? 0 : w.pn[hg];
        for (uint32_t k = 0; k < rc.nc; k++) {
            rc.cl[k] = w.pcls[hg * pstride + k];
        }
        uint32_t at = 0;
        rc.cum[0] = 0;
        for (uint32_t q = 0; q < rc.nc; q++) {
            at += off[2 * rc.cl[q] + 1] - off[2 * rc.cl[q]];
            rc.cum[q + 1] = at;
        }
    }
    __syncwarp();
    return NEAR_SLOTS + (rc.open ? rc.ndef : rc.cum[rc.nc]);
}

// Site `i`'s support entry `k` of its region: the near field first (`k < NEAR_SLOTS`, the `NEAR − 1` places
// before and after it, nearest first, each only where it is keyed, §16.20), then the DEFINITE runs of its probe's class and its probed classes past
// the near field. Returns the source's place, or `UINT32_MAX` where the entry meets no site (a near place
// outside the region, or a member inside the near field).
__device__ __forceinline__ uint32_t support_at(const uint32_t *members, const uint32_t *off, const RowCls &rc, uint32_t i, uint32_t sites, uint32_t k) {
    if (k < NEAR_SLOTS) {
        const uint32_t d = k / 2 + 1;
        // [the known stream] An odd near entry is the place after the receiver, which has not arrived.
        const uint32_t j = k % 2 == 0 ? (i >= d ? i - d : UINT32_MAX) : (!rc.before && i + d < sites ? i + d : UINT32_MAX);
        return j != UINT32_MAX && (rc.unres[j] == 0 || rc.mixo[j] != rc.mixo[j + 1]) ? j : UINT32_MAX;
    }
    const uint32_t e = k - NEAR_SLOTS;
    if (rc.open) {
        const uint32_t j = rc.dl[e];
        if (rc.before && j > i) {
            return UINT32_MAX;
        }
        // [the lead, November 25] A joined passage's open receiver hears a site before its stretch start only by its probe's classes.
        if (j < rc.stretch && !probes_class(rc.cl, rc.nc, rc.cls[j])) {
            return UINT32_MAX;
        }
        const uint32_t gap = j > i ? j - i : i - j;
        return gap >= NEAR ? j : UINT32_MAX;
    }
    uint32_t q = 0;
    while (e >= rc.cum[q + 1]) {
        q++;
    }
    const uint32_t j = members[off[2 * rc.cl[q]] + (e - rc.cum[q])];
    if (rc.before && j > i) {
        return UINT32_MAX;
    }
    const uint32_t gap = j > i ? j - i : i - j;
    return gap >= NEAR ? j : UINT32_MAX;
}

// [definition; theory, November 12, P51] **Source `j`'s entry in receiver `i`'s support** (`support_at`'s order read backwards), for a pair the support
// holds: a near place `d = |i − j| < NEAR` is entry `2(d − 1)`, and `2(d − 1) + 1` where `j` follows `i`; past the near field an open receiver's entry
// is `NEAR_SLOTS` plus `j`'s rank among the region's definite sites (the definite prefix count `sc` of `field_sums`), and a definite receiver's is
// `NEAR_SLOTS` plus the runs of its probed classes before `j`'s class (its `pcls` in order; the classes are distinct, so `j`'s class stands once) plus
// `j`'s rank in its class's run (the definite members in ascending place, `field_classes`, found by bisection). A pair outside the support is refused.
__device__ __forceinline__ uint32_t support_entry(const FieldWords &w, uint32_t h, uint32_t r, uint64_t first, const uint32_t *members, const uint32_t *off, uint32_t i, uint32_t j) {
    // [the strand's two streams] The receiver's near field is read by its place (`place_of`), its own row by its position `i`.
    const uint32_t ip = place_of(w, first + i);
    const uint32_t gap = j > ip ? j - ip : ip - j;
    if (gap < NEAR) {
        return 2 * (gap - 1) + (j > ip ? 1u : 0u);
    }
    if (!definite_site(w, first + i)) {
        const uint64_t rows1 = (uint64_t)w.T + w.R;
        return NEAR_SLOTS + (uint32_t)w.sc[(uint64_t)h * rows1 + first + r + j];
    }
    const uint64_t hi = (uint64_t)h * w.T + first + i;
    const uint32_t cj = w.cls[(uint64_t)h * w.T + first + j];
    const uint32_t *probed = w.pcls + hi * probe_stride(w);
    uint32_t before = 0;
    for (uint32_t q = 0; q < w.pn[hi]; q++) {
        const uint32_t c = probed[q];
        const uint32_t from = off[2 * c], to = off[2 * c + 1];
        if (c == cj) {
            uint32_t lo = from, hi_ = to;
            while (lo < hi_) {
                const uint32_t mid = (lo + hi_) / 2;
                if (members[mid] < j) {
                    lo = mid + 1;
                } else {
                    hi_ = mid;
                }
            }
            return NEAR_SLOTS + before + (lo - from);
        }
        before += to - from;
    }
    atomicOr(w.status, REFUSED_UNFILLED);
    return 0;
}

// Source `j`'s receiver entry `k`: the near field, and where `j` is definite every definite receiver whose
// support holds it past the near field (the receivers that probe its key's class, their own probe's class
// among them, §16.19) and every open site of the region (§15.9: an open receiver hears every definite site). The support is
// directional: `j` is in `S_i` exactly when `j` is near `i`, or definite and heard by `i`.
// [the strand's two streams] `sites` are the sites that can be heard (`heard_of`): a near receiver is one of them. An open place of a strand's
// second stream (a position at or past them) is among the region's open sites, and receives `j` exactly where its place stands after `j`,
// its near field's places among them (`place_at` gives a position's place; null where the batch holds no strand).
__device__ __forceinline__ uint32_t receiver_at(const uint32_t *members, const uint32_t *off, const uint32_t *pmem, const uint32_t *poff, const uint32_t *olist, uint32_t c, uint32_t j, uint32_t sites, uint32_t k, const uint32_t *place_at, const uint32_t *stretch_at, const uint32_t *pn_row, const uint32_t *pcls_row, uint32_t pstride) {
    if (k < NEAR_SLOTS) {
        const uint32_t d = k / 2 + 1;
        if (k % 2 == 0) {
            return j >= d ? j - d : UINT32_MAX;
        }
        return j + d < sites ? j + d : UINT32_MAX;
    }
    const uint32_t e = k - NEAR_SLOTS;
    const uint32_t probed = poff[c + 1] - poff[c];
    const uint32_t i = e < probed ? pmem[poff[c] + e] : olist[e - probed];
    if (place_at != nullptr && i >= sites) {
        // [the lead, November 25] A joined passage's open place hears a known site before its stretch start only where the site's class
        // stands among its probed classes.
        const uint32_t s = stretch_at != nullptr ? stretch_at[i] : 0;
        const uint32_t gp = place_at[i] > j ? place_at[i] - j : j - place_at[i];
        if (j < s && gp >= NEAR && !probes_class(pcls_row + (uint64_t)i * pstride, pn_row[i], c)) {
            return UINT32_MAX;
        }
        return place_at[i] > j ? i : UINT32_MAX;
    }
    const uint32_t gap = j > i ? j - i : i - j;
    return gap >= NEAR ? i : UINT32_MAX;
}

__device__ __forceinline__ uint32_t receiver_len(const uint32_t *off, const uint32_t *poff, uint32_t nopen, uint32_t c, bool definite) {
    return NEAR_SLOTS + (definite ? poff[c + 1] - poff[c] + nopen : 0);
}

// Receiver `i`'s crowd `slot` in a region of `sites` (the host's `crowd_ranges`, §14.10): octave
// `level = 2 + ⌊slot/2⌋`, the nearer side first (even slots before `i`, odd after), the places
// `|i − j| ∈ [max(2^level, NEAR), 2^(level+1) − 1]` within the region. False where the crowd is absent.
// [the known stream] Under `FieldWords::before` a crowd on the after side (an odd slot) has not arrived and is absent.
// [the lead, November 25] With `cut` (an open receiver's stretch start in a joined passage, `stretch_of`) the receiver hears each octave's
// crowd before its stretch alone (the host's crowds of a cut at `CUT_OPEN_CROWDS`): a crowd before the receiver that begins before the cut,
// ended at the place before it; zero is the law.
__device__ __forceinline__ bool crowd_at(const FieldWords &w, uint32_t i, uint32_t sites, uint32_t slot, uint32_t *lo, uint32_t *hi, uint32_t *level, uint32_t cut) {
    const uint32_t lv = 2 + slot / 2;
    if (lv >= 31 || ((uint32_t)1 << lv) >= sites || (w.before && slot % 2 == 1) || (cut > 0 && slot % 2 == 1)) {
        return false;
    }
    const uint32_t near = max((uint32_t)1 << lv, (uint32_t)NEAR), far = ((uint32_t)2 << lv) - 1;
    if (slot % 2 == 0) {
        if (i < near) {
            return false;
        }
        *lo = i > far ? i - far : 0;
        *hi = i - near;
        if (cut > 0) {
            if (*lo >= cut) {
                return false;
            }
            *hi = min(*hi, cut - 1);
        }
    } else {
        if (i + near >= sites) {
            return false;
        }
        *lo = i + near;
        *hi = min(i + far, sites - 1);
    }
    *level = lv;
    return true;
}

// The crowd slots a region of `sites` can hold (two an octave).
__device__ __forceinline__ uint32_t crowd_slots(uint32_t sites) {
    uint32_t slots = 0;
    for (uint32_t lv = 2; lv < 31 && ((uint32_t)1 << lv) < sites; lv++) {
        slots += 2;
    }
    return slots;
}

// `⌊log₂ d⌋`, `d ≥ 1`: the falloff's octave.
__device__ __forceinline__ int64_t octave(uint32_t d) {
    return 31 - __clz(d);
}

// -------------------------------------------------------------------------------------------
// the head's lock

__device__ __forceinline__ uint32_t wide_bits(wide v) {
    const uwide m = (uwide)(v < 0 ? -v : v);
    const uint64_t hi = (uint64_t)(m >> 64);
    return hi != 0 ? 128 - __clzll((long long)hi) : (m == 0 ? 0 : 64 - __clzll((long long)(uint64_t)m));
}

// `a · b` where it fits `i128` (the host's `checked_mul`).
__device__ __forceinline__ bool mul_fits(wide a, wide b, wide *r) {
    if (wide_bits(a) + wide_bits(b) <= 126) {
        *r = a * b;
        return true;
    }
    const bool neg = (a < 0) != (b < 0);
    const uwide ua = (uwide)(a < 0 ? -a : a), ub = (uwide)(b < 0 ? -b : b);
    const uint64_t a0 = (uint64_t)ua, a1 = (uint64_t)(ua >> 64), b0 = (uint64_t)ub, b1 = (uint64_t)(ub >> 64);
    const uwide p00 = (uwide)a0 * b0, p01 = (uwide)a0 * b1, p10 = (uwide)a1 * b0, p11 = (uwide)a1 * b1;
    const uwide mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    const uwide lo = (uwide)(uint64_t)p00 | (mid << 64);
    const uwide hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    const uwide limit = neg ? ((uwide)1 << 127) : (((uwide)1 << 127) - 1);
    if (hi != 0 || lo > limit) {
        return false;
    }
    *r = neg ? (wide)(0 - lo) : (wide)lo;
    return true;
}

// [definition; the lead, November 24] **One pair's share of a ring's fade covector** (the host's `Constitution::fade_term`): the skin reads the
// clock only through `γ |s|`, so the pair's `−sgn at` on the variation `s` gives `−release(ln 2 release(|s| at, MATERIAL_BITS − FACE_BITS), LN2_FACE_BITS)` at the ring's fade,
// each term released alone so the terms sum in any order.
// ln 2 on `2^(−LN2_FACE_BITS)`, its two words joined (the face the host reads as `ln2_face`).
__device__ __forceinline__ wide ln2_of(const FieldWords &w) {
    return (wide)(((uwide)w.ln2_hi << 64) | (uwide)w.ln2_lo);
}

__device__ __forceinline__ wide fade_term_dev(const FieldWords &w, wide s, wide at) {
    const wide ln2 = ln2_of(w);
    wide x = 0, y = 0;
    if (!mul_fits(s < 0 ? -s : s, at, &x) || !mul_fits(ln2, rel(x, MATERIAL_BITS - FACE_BITS), &y)) {
        atomicOr(w.status, REFUSED_CARRIER);
    }
    return -rel(y, LN2_FACE_BITS);
}

__device__ __forceinline__ bool add_fits(wide a, wide b, wide *r) {
    const wide s = (wide)((uwide)a + (uwide)b);
    if ((a >= 0) == (b >= 0) && (s >= 0) != (a >= 0)) {
        return false;
    }
    *r = s;
    return true;
}

__device__ __forceinline__ bool sub_fits(wide a, wide b, wide *r) {
    const wide s = (wide)((uwide)a - (uwide)b);
    if ((a >= 0) != (b >= 0) && (s >= 0) != (a >= 0)) {
        return false;
    }
    *r = s;
    return true;
}

// [definition; theory, November 12, P54 step 4] **The contact's products on the words their bounds prove** (P54 item 2's table, every bit kept).
// - A product of two 64-bit words is formed from its two 64-bit halves (`mul.lo`, `mul.hi`), never as a 128 by 128 product of their sign
//   extensions: the same integer, under `2^126` in magnitude.
// - A product of two words that fit 32 bits is one 32 by 32 product to 64 bits. The words that do: a unit word or probe (`qf`, `pq`, which
//   `field_unit` fits to 32 bits, refused past them), a skin (`D ≤ 2^30`: `skin_word` refuses past it and a decay `e^(−x)` is at most one), a
//   crowd's count (`< 2^31`, read), and a crowd's summed word `W` where it is under `2^31` in magnitude. No refusal bounds `W` (a unit word is
//   at most `7 · 2^16` once its root is read, `ratio_to_power`, but a crowd's count is the declaration's), so it is read per crowd and the wide
//   forms stand where it is not.
// - A share (`e`, `ce`, an unsigned word) times a signed word is its magnitude's product, negated: under `2^127` for any two 64-bit words.
__device__ __forceinline__ wide mul64_128(int64_t a, int64_t b) {
    const uint64_t lo = (uint64_t)a * (uint64_t)b;
    const uint64_t hi = (uint64_t)__mul64hi((long long)a, (long long)b);
    return (wide)(((uwide)hi << 64) | (uwide)lo);
}

__device__ __forceinline__ uwide mulu64(uint64_t a, uint64_t b) {
    return ((uwide)__umul64hi(a, b) << 64) | (uwide)(a * b);
}

// [realization; November 16, (c) of the theory thread] `a · b` for a 64-bit word `a` (its magnitude `ua` and its sign) and a wide `b`, where it
// fits `i128` (`mul_fits`): the product formed 64 by 128 from `b`'s halves and its overflow read from the words above it, with no count of
// either operand's bits. `mul_fits` takes the 128 by 128 product where the operands' bits sum to at most 126 and the full product past them;
// both return the product exactly where it fits and refuse where it does not, so this is the same integer and the same refusal.
__device__ __forceinline__ bool mul_fits_w64(uint64_t ua, bool aneg, wide b, wide *r) {
    const bool neg = aneg != (b < 0);
    const uwide ub = (uwide)(b < 0 ? -b : b);
    const uwide p0 = mulu64(ua, (uint64_t)ub), p1 = mulu64(ua, (uint64_t)(ub >> 64));
    const uwide lo = p0 + ((uwide)(uint64_t)p1 << 64);
    const uwide limit = neg ? ((uwide)1 << 127) : (((uwide)1 << 127) - 1);
    if ((uint64_t)(p1 >> 64) != 0 || lo < p0 || lo > limit) {
        return false;
    }
    *r = neg ? (wide)(0 - lo) : (wide)lo;
    return true;
}

__device__ __forceinline__ wide mulu64_128(uint64_t a, int64_t b) {
    const wide p = (wide)mulu64(a, mag64(b));
    return b < 0 ? -p : p;
}

// `a b` for two words that fit 32 bits (the caller's bound), as the one 32 by 32 product to 64 bits (`mul.wide.s32`; the compiler lowers the
// same product of two sign-extended words to a 64-bit `mul.lo`).
__device__ __forceinline__ int64_t mul32(int64_t a, int64_t b) {
    int64_t r;
    asm("mul.wide.s32 %0, %1, %2;" : "=l"(r) : "r"((int32_t)a), "r"((int32_t)b));
    return r;
}

// A value carried by a skin read from the head's ring set once (`carried_ij_at`): the skin (`D ≤ 2^30`) and the value as one 64 by 64
// product, released by 30, the same integer as their 128 by 128 product.
__device__ __forceinline__ wide carried_hs(const FieldWords &w, const HeadSkin &s, uint32_t l, uint64_t gi, uint64_t entry, uint32_t gap, int64_t v) {
    return s.skinless ? (wide)v : rel(mul64_128((int64_t)skin_ij_hs(w, s, l, gi, entry, gap), v), MOVE_BITS);
}

// Whether a wide word is under `2^31` in magnitude, and the word on 32 bits.
__device__ __forceinline__ bool narrow31(wide v, int32_t *out) {
    *out = (int32_t)(int64_t)v;
    return (uwide)(v + ((((wide)1) << 31) - 1)) < ((((uwide)1) << 32) - 1);
}

// [definition; agent-inferred, November 1] **A mode's lock against the source that arrives** (the host's
// `lock`, §15.2): `2 count D Re(conj(a) b) 2^g − D² |b|²` for the receiver's mode `a` and a source's `b`
// (a crowd's summed word over its `count`) carried by the skin `(D, g)`, every product and sum checked
// against the 128-bit carrier (the status bit is the host's refusal).
__device__ __forceinline__ wide lock_of(wide a0, wide a1, wide b0, wide b1, wide count, wide decay, uint32_t grain, uint32_t *st) {
    wide pairing, power, result;
    bool ok = add_fits(a0 * b0, a1 * b1, &pairing);
    ok = ok && mul_fits(pairing, 2 * count * decay, &pairing);
    ok = ok && mul_fits(pairing, (wide)1 << grain, &pairing);
    ok = ok && add_fits(b0 * b0, b1 * b1, &power);
    ok = ok && mul_fits(power, decay * decay, &power);
    ok = ok && sub_fits(pairing, power, &result);
    if (!ok) {
        atomicOr(st, REFUSED_CARRIER);
        return 0;
    }
    return result;
}

// [agent-inferred, November 1] **A source site's lock, the words on 32 bits** (`lock_of` with `count = 1`): the
// contact's words are the unit words `field_unit` fits to 32 bits (`fit32`, refused past them), so each
// product of two is below `2^62`, a pairing or a power below `2^63`, the skin `D ≤ 2^30`, the grain
// `g ≤ 30`, and `pairing · 2D · 2^g < 2^125`, `power · D² < 2^123` stand inside the 128-bit carrier: none of
// `lock_of`'s checks can fail, and the value is the same integer, formed from 64-bit products.
__device__ __forceinline__ wide lock_pair(int64_t a0, int64_t a1, int64_t b0, int64_t b1, uint64_t decay, uint32_t grain) {
    const wide pairing = (wide)(a0 * b0) + (wide)(a1 * b1);
    const wide power = (wide)(b0 * b0) + (wide)(b1 * b1);
    return ((pairing * (wide)(2 * decay)) << grain) - power * (wide)(decay * decay);
}

// [definition; agent-inferred, November 2] **The temperature of a head's locks** (§15.10, §16.12, `temperature_of`):
// the material holds `ℓ = log₂ T` at the receiver's head and kind entry (`temper`, on `2^(−24)`), and `T = 2^c ·
// 2^(ℓ − c)`, `c = ⌈ℓ⌉`, the fraction read through the exponential's resident face at `ℓ`'s `2^(−16)`, released to
// `2^(−24)`; past its carrier it is refused. A score is `z = release(T S, 24) − falloff` from the lock at unit gain
// `S` (on `2^(−16)`).
__device__ __forceinline__ wide temper_of(const FieldWords &w, uint32_t h, bool listens) {
    const wide l = (wide)w.theta[w.temper_at + 2 * h + (listens ? 1 : 0)];
    const wide c = (l + ((wide)1 << MATERIAL_BITS) - 1) >> MATERIAL_BITS;
    if (c > TEMPER_TOP || c < 1 - (wide)MATERIAL_BITS) {
        atomicOr(w.status, REFUSED_TEMPER);
        return 0;
    }
    // `below_one` at the material's grain (`Constitution::fine_exponential`): the fraction's rest, its sixteen high digits
    // through the resident face (the first sixteen roots, in their order), then the eight fine roots after them.
    const uint64_t frac = (uint64_t)(c * ((wide)1 << MATERIAL_BITS) - l);
    const uint64_t rest = frac == 0 ? 0 : ((uint64_t)1 << MATERIAL_BITS) - frac;
    uint64_t value = w.face[rest >> (MATERIAL_BITS - FACE_BITS)];
    for (uint32_t i = 0; i < MATERIAL_BITS - FACE_BITS; i++) {
        if (rest & ((uint64_t)1 << (MATERIAL_BITS - FACE_BITS - 1 - i))) {
            const uint64_t lo = value * w.fine_roots[i];
            const uint64_t hi = __umul64hi(value, w.fine_roots[i]);
            value = (hi << (64 - UNIT_BITS)) | (lo >> UNIT_BITS);
        }
    }
    const uint64_t shifted = frac == 0 ? value : value >> 1;
    const uint64_t face = shifted == 0 ? 1 : shifted;
    return rel((wide)face, (unsigned)(UNIT_BITS - MATERIAL_BITS - c));
}

// [definition; agent-inferred, November 2] **A row's temperature covector in its own chart** (§16.12,
// `temperature_chain`): the row's `δT = Σ release(δz S, 16)`, carried into `ℓ = log₂ T` as `δℓ = release(δT ·
// release(T ln 2, 30), 24)`, so the rows' covectors sum in any order to the same bits.
__device__ __forceinline__ wide temper_chain(const FieldWords &w, wide temper, wide dt) {
    const wide ln2 = ln2_of(w);
    wide carried;
    if (!mul_fits(dt, rel(temper * ln2, LN2_FACE_BITS), &carried)) {
        atomicOr(w.status, REFUSED_CARRIER);
        return 0;
    }
    return rel(carried, MATERIAL_BITS);
}

__device__ __forceinline__ int64_t scored(const FieldWords &w, wide temper, int64_t base, uint32_t octave_of, wide fric) {
    return fit64(rel(temper * (wide)base, MATERIAL_BITS) - ((wide)octave_of << FACE_BITS) - fric, w.status);
}

// [definition; the lead, November 21] **A head's friction of distance** for a receiver of `kind` (one a listener) on `2^(−16)` bits an
// octave (the host's `Constitution::friction`): a source `d` places away scores `ψ ⌊log₂ d⌋` lower, an octave's crowd `ψ` times its level;
// zero where the field has none.
__device__ __forceinline__ wide friction_of(const FieldWords &w, uint32_t h, bool listens) {
    return w.friction_at == UINT64_MAX ? (wide)0 : (wide)w.theta[w.friction_at + 2 * h + (listens ? 1 : 0)];
}

// [definition; the lead, November 21] **A receiver's friction of distance read from its own state**: the head's and kind's friction and, where
// the field has the gate, `release(⟨a_h, r̂_g⟩, 24)` of the receiver `g` at this tick (the host's `Declaration::friction_gate`), formed once a
// tick by the forward map into `fgate` `[t][H]`.
__device__ __forceinline__ wide friction_at_site(const FieldWords &w, uint32_t h, bool listens, uint64_t g) {
    return friction_of(w, h, listens) + (w.gate_at == UINT64_MAX ? (wide)0 : (wide)w.fgate[g * w.H + h]);
}

// The head's lock at unit gain `S` of the word `wi` (at unit power, its `span` reals) against site `j`'s across
// `gap` sites: the sum over its `n` modes of each mode's lock carried by the skin (checked, exact), released
// `16 + 2g + 1` bits (§2.5, §12, §15.2, §15.10); its score is `scored`.
__device__ __forceinline__ int64_t pair_base(const FieldWords &w, uint32_t h, const int64_t *wi, const int64_t *wj, uint64_t gi, uint64_t entry, uint32_t gap) {
    const uint32_t g = skinless(w, h) ? 0 : MOVE_BITS;
    wide s = 0;
    for (uint32_t l = 0; l < w.n; l++) {
        const wide lk = lock_pair(wi[l], wi[w.n + l], wj[l], wj[w.n + l], (uint64_t)skin_raw_at(w, h, l, gi, entry, gap), g);
        if (!add_fits(s, lk, &s)) {
            atomicOr(w.status, REFUSED_CARRIER);
        }
    }
    return fit64(rel(s, FACE_BITS + 2 * g + 1), w.status);
}

// [agent-inferred, November 1] **The pair lock of a head of eight modes, from the vector rows** (`pair_score`
// for `n = 8`, the same integers): the source's row of sixteen 32-bit words as four `int4` loads (the lanes of
// a warp read different rows, so each load is a gather of one line a lane: sixteen 8-octet loads were
// sixteen such gathers, and the skins another eight), its skins `[h][gap][8]` as two `uint4` (a paced head's from the clock's store at the support
// entry's address `entry`, also two).
__device__ __forceinline__ int64_t pair_base8(const FieldWords &w, uint32_t h, const int32_t (&a)[16], const int4 *row, uint64_t gi, uint64_t entry, uint32_t gap) {
    const bool still = skinless(w, h);
    const uint32_t g = still ? 0 : MOVE_BITS;
    int32_t b[16];
#pragma unroll
    for (int q = 0; q < 4; q++) {
        const int4 t = row[q];
        b[4 * q] = t.x;
        b[4 * q + 1] = t.y;
        b[4 * q + 2] = t.z;
        b[4 * q + 3] = t.w;
    }
    uint32_t dec[8];
    if (still) {
#pragma unroll
        for (int l = 0; l < 8; l++) {
            dec[l] = 1;
        }
    } else if (paced_at(w, h, gi)) {
        // A paced head's skins follow its own clock (§16): each mode's from the pair's variation, formed once a clock.
        pair_skins8(w, paced_index(w, h), entry, dec);
    } else {
        const uint4 *d4 = reinterpret_cast<const uint4 *>(w.decay_t + ((uint64_t)h * w.dreach + gap) * 8);
        const uint4 d0 = d4[0], d1 = d4[1];
        dec[0] = d0.x; dec[1] = d0.y; dec[2] = d0.z; dec[3] = d0.w;
        dec[4] = d1.x; dec[5] = d1.y; dec[6] = d1.z; dec[7] = d1.w;
    }
    wide s = 0;
#pragma unroll
    for (int l = 0; l < 8; l++) {
        const wide lk = lock_pair(a[l], a[8 + l], b[l], b[8 + l], (uint64_t)dec[l], g);
        if (!add_fits(s, lk, &s)) {
            atomicOr(w.status, REFUSED_CARRIER);
        }
    }
    return fit64(rel(s, FACE_BITS + 2 * g + 1), w.status);
}

// A crowd's lock at unit gain (§14.10, §15.2, §15.10): the head's locks against its summed word `W` over its
// `count`, `div_nearest(Σ_l lock_l, count² 2^(16 + 2g + 1))`, the words' sum two reads of the prefix sums.
__device__ __forceinline__ int64_t crowd_base(const FieldWords &w, uint32_t h, const int64_t *wi, const wide *swlo, const wide *swhi, uint64_t count, uint32_t level, uint64_t gi, bool right) {
    const uint32_t g = skinless(w, h) ? 0 : MOVE_BITS;
    wide s = 0;
    for (uint32_t l = 0; l < w.n; l++) {
        const wide lk = lock_of(wi[l], wi[w.n + l], swhi[l] - swlo[l], swhi[w.n + l] - swlo[w.n + l], (wide)count, crowd_skin_raw(w, h, l, gi, level, right), g, w.status);
        if (!add_fits(s, lk, &s)) {
            atomicOr(w.status, REFUSED_CARRIER);
        }
    }
    const uint32_t bits = FACE_BITS + 2 * g + 1;
    return fit64(div_nearest(s, (wide)(count * count) << bits), w.status);
}

// [definition; theory, November 12, P54 step 4] `crowd_base` on the words its bounds prove (`field_contact_rows`' crowds): a mode whose summed
// words are under `2^31` forms its pairing `w·W` and power `|W|²` as 32-bit products (each under `2^62`, their sums under `2^63`), `2 |C| D`
// (under `2^62`) and `D²` (at most `2^60`) alike, the products of those as 64 by 64, and the grain's power as a shift where the lengths prove
// `pairing · 2|C|D · 2^g` under `2^126`. There none of `lock_of`'s checks can fail and the lock is its integer; any other mode is `lock_of`'s.
__device__ __forceinline__ int64_t crowd_base_narrow(const FieldWords &w, uint32_t h, const int64_t *wi, const wide *swlo, const wide *swhi, uint64_t count, uint32_t level, uint64_t gi, bool right) {
    const uint32_t g = skinless(w, h) ? 0 : MOVE_BITS;
    wide s = 0;
    for (uint32_t l = 0; l < w.n; l++) {
        const wide b0 = swhi[l] - swlo[l], b1 = swhi[w.n + l] - swlo[w.n + l];
        const wide d = crowd_skin_raw(w, h, l, gi, level, right);
        int32_t n0, n1;
        wide lk = 0;
        bool narrow = narrow31(b0, &n0) & narrow31(b1, &n1) & (count < ((uint64_t)1 << 31));
        if (narrow) {
            const int64_t pairing = mul32(wi[l], n0) + mul32(wi[w.n + l], n1);
            const int64_t c2d = 2 * (int64_t)count * (int64_t)d;
            narrow = bit_length(mag64(pairing)) + bit_length((uint64_t)c2d) + g <= 126;
            if (narrow) {
                const int64_t power = mul32(n0, n0) + mul32(n1, n1);
                lk = (mul64_128(pairing, c2d) << g) - mul64_128(power, mul32((int64_t)d, (int64_t)d));
            }
        }
        if (!narrow) {
            lk = lock_of(wi[l], wi[w.n + l], b0, b1, (wide)count, d, g, w.status);
        }
        if (!add_fits(s, lk, &s)) {
            atomicOr(w.status, REFUSED_CARRIER);
        }
    }
    const uint32_t bits = FACE_BITS + 2 * g + 1;
    return fit64(div_nearest(s, (wide)(count * count) << bits), w.status);
}

// A crowd's score: `z = release(T S, 24) − level 2^16`.
__device__ __forceinline__ int64_t crowd_score(const FieldWords &w, uint32_t h, const int64_t *wi, const wide *swlo, const wide *swhi, uint64_t count, uint32_t level, wide temper, uint64_t gi, bool right, bool listens = false) {
    // A crowd is heard by a class receiver (an open receiver hears every definite site sharply), so its friction is kind 0's; [the lead,
    // November 25] and by an open receiver of a joined passage before its stretch, whose friction is its own kind's.
    return scored(w, temper, crowd_base(w, h, wi, swlo, swhi, count, level, gi, right), level, friction_at_site(w, h, listens, gi) * (wide)level);
}

// The lanes that carry one entry of the span, and the parts of a chunk each lane takes: a lane an
// entry, `32 / span` parts where the span divides the warp (a power of two), else one.
__device__ __forceinline__ uint32_t span_parts(uint32_t span) {
    return 32 % span == 0 ? 32 / span : 1;
}

// A lane's partial of one entry summed over its parts (lanes `entry + p span`).
__device__ __forceinline__ wide parts_sum(wide v, uint32_t span, uint32_t parts) {
    uwide u = (uwide)v;
    for (uint32_t o = span; parts > 1 && o < 32; o <<= 1) {
        u += shfl_wide(u, (int)o);
    }
    return (wide)u;
}

// A part's lanes' partials summed over the span's entries (lanes `p span .. p span + span - 1`), every lane of the part holding the sum:
// a tree within the part where the span divides the warp, else the warp's sum (one part, its idle lanes holding zero). Every lane of the
// warp calls it.
__device__ __forceinline__ wide entries_sum(wide v, uint32_t span, uint32_t parts) {
    if (parts == 1) {
        return warp_sum(v);
    }
    uwide u = (uwide)v;
    for (uint32_t o = 1; o < span; o <<= 1) {
        u += shfl_wide(u, (int)o);
    }
    return (wide)u;
}


// -------------------------------------------------------------------------------------------
// the exposure and the contact

// [definition; agent-inferred, November 1] **The row's exponents, read before its carrier is chosen**
// (§14.11: width is dynamic, never arbitrary). One warp a head and a receiving site, a lane a support
// entry: the row's least whole bit `a_0` over its terms (the support's and the crowds'), kept in
// `amin[h][t]`, and the spread `a − a_0` the row holds, raised into `bits[1]`; the host reads the
// launch's widest row and launches the contact with the carrier it needs.
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32, CONTACT_MIN_BLOCKS) field_exposure(FieldWords w) {
    __shared__ RowCls rcs[CONTACT_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t S = w.span, classes = w.nclasses;
    const uint64_t rows = (uint64_t)w.H * w.T;
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    for (uint64_t hg = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hg < rows; hg += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        if (skipped_row(w, g)) {
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        // [the strand's two streams] The receiver's place and the sites it can hear (its position and every site where the batch holds no strand).
        const uint32_t ip = place_of(w, g), heard = heard_of(w, r, sites);
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t c = w.cls[hg];
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const int64_t *words = w.qf + ((uint64_t)h * w.T + first) * S;
        // Every receiver probes with its own probe (§16.19); sources answer with their keys.
        const int64_t *wi = w.pq + ((uint64_t)h * w.T + g) * S;
        const uint64_t prow0 = (uint64_t)h * rows1 + first + r;
        const wide *swp = w.sw + prow0 * S;
        const uint64_t *scp = w.sc + prow0;
        const uint32_t nslots = rcs[warp].open && rcs[warp].stretch == 0 ? 0 : crowd_slots(heard);
        const wide temper = temper_of(w, h, rcs[warp].open != 0);
        const wide fric = friction_at_site(w, h, rcs[warp].open != 0, g);
        // The pairs' scores are kept at the region block's dense address `[i][j]` for the contact, which reads
        // them there (a score is computed once; the entries outside the support are never read). On a return
        // the locks at unit gain are kept beside them, for the temperatures' covector.
        uint64_t *erow = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        int64_t *sbrow = w.sb ? w.sb + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites : nullptr;
        int64_t amin = INT64_MAX, amax = INT64_MIN;
        const bool eight = w.n == 8;
        int32_t ai[16];
        const int4 *rows32 = reinterpret_cast<const int4 *>(w.qf32 + ((uint64_t)h * w.T + first) * 16);
        const int4 *probe32 = reinterpret_cast<const int4 *>(w.pq32 + ((uint64_t)h * w.T + g) * 16);
        if (eight) {
#pragma unroll
            for (int q = 0; q < 4; q++) {
                const int4 t = probe32[q];
                ai[4 * q] = t.x;
                ai[4 * q + 1] = t.y;
                ai[4 * q + 2] = t.z;
                ai[4 * q + 3] = t.w;
            }
        }
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], ip, heard, k);
            if (j != UINT32_MAX) {
                const uint32_t gap = j > ip ? j - ip : ip - j;
                const uint64_t entry = support_row(w, r, i) + k;
                const int64_t base = eight ? pair_base8(w, h, ai, rows32 + (uint64_t)j * 4, g, entry, gap) : pair_base(w, h, wi, words + (uint64_t)j * S, g, entry, gap);
                // Conservation of faces (§16.38): a still head reads content at any distance, so its source shares its face's
                // mass with its resonance class's definite sources (its score lowered by the octave of their count) and is
                // not weighed by its distance; a turned head reads place, and the octave of its distance lowers its score.
                uint32_t falloff = (uint32_t)octave(gap);
                if (still_head(w, h)) {
                    const uint32_t cj = w.cls[(uint64_t)h * w.T + first + j];
                    uint32_t count = off[2 * cj + 1] - off[2 * cj];
                    if (w.before) {
                        // [the known stream] The class's face is shared among its definite members before the receiver (the host's
                        // `ClassLists::class_count`): a site after it has not arrived, and its count would tell the receiver of it. The members
                        // stand in ascending place, so the count is the partition point at the receiver's place.
                        uint32_t lo_ = off[2 * cj], hi2 = off[2 * cj + 1];
                        while (lo_ < hi2) {
                            const uint32_t mid = (lo_ + hi2) / 2;
                            if (members[mid] < ip) {
                                lo_ = mid + 1;
                            } else {
                                hi2 = mid;
                            }
                        }
                        count = lo_ - off[2 * cj];
                    }
                    falloff = (uint32_t)octave(count > 1 ? count : 1);
                }
                const int64_t z = scored(w, temper, base, falloff, fric * (wide)octave(gap));
                erow[j] = (uint64_t)z;
                if (sbrow) {
                    sbrow[j] = base;
                }
                const int64_t a = z >> FACE_BITS;
                amin = a < amin ? a : amin;
                amax = a > amax ? a : amax;
            }
        }
        uint32_t lo, hi_, lv;
        if (lane < nslots && crowd_at(w, ip, heard, lane, &lo, &hi_, &lv, rcs[warp].stretch)) {
            const uint64_t count = scp[hi_ + 1] - scp[lo];
            if (count != 0) {
                const int64_t a = crowd_score(w, h, wi, swp + (uint64_t)lo * S, swp + (uint64_t)(hi_ + 1) * S, count, lv, temper, g, lo > ip, rcs[warp].open != 0) >> FACE_BITS;
                amin = a < amin ? a : amin;
                amax = a > amax ? a : amax;
            }
        }
        amin = warp_min_signed(amin);
        amax = warp_max_signed(amax);
        if (amin == INT64_MAX) {
            amin = amax = 0;
        }
        if (lane == 0) {
            w.amin[hg] = amin;
            const uint64_t spread = (uint64_t)(amax - amin);
            atomicMax(&w.bits[1], (uint32_t)(spread > 0xFFFFFFFFull ? 0xFFFFFFFFu : spread));
        }
    }
}

// [definition; theory, November 12, P50 step 1 (G116 a) and P51] **The clock's skins, formed once**: `skin_pair` for each support pair and each crowd
// edge of a paced head, one warp a (paced head, receiving site), a lane a support entry and then a crowd slot, each mode's skin written at the entry's
// address `[p][region_soff[r] + i K_r + k][l]` (the readers' `skin_ij_at`; the crowd edges `[p][t][slot][l]` are the clock's, `field_clock_fill`). An entry that meets no
// site (a near place outside the region or unkeyed, a member inside the near field) is never read and never formed. Launched after the
// clock is set: at each tick's forward before the exposure, and at each tick's return for that tick's clock. A row the cut room skipped, and a row whose
// region's pace is plain, read no store word and form none; the support and the crowds are the readers' own (`row_prepare`, `support_at`, `crowd_at`).
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32) field_skin_fill(FieldWords w, uint32_t paced) {
    __shared__ RowCls rcs[CONTACT_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t n = w.n, classes = w.nclasses;
    const uint64_t rows = (uint64_t)paced * w.T;
    for (uint64_t pg = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; pg < rows; pg += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const int32_t p = (int32_t)(pg / w.T);
        const uint64_t g = pg % w.T;
        uint32_t h = 0;
        while (h + 1 < w.H && paced_index(w, h) != p) {
            h++;
        }
        if (skipped_row(w, g) || !paced_at(w, h, g)) {
            continue;
        }
        const uint64_t hg = (uint64_t)h * w.T + g;
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        // [the strand's two streams] The receiver's place and the sites it can hear (its position and every site where the batch holds no strand).
        const uint32_t ip = place_of(w, g), heard = heard_of(w, r, sites);
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const uint32_t set = h % w.frames - w.still, sets = w.frames - w.still;
        uint32_t *row = w.skin + ((uint64_t)p * w.E2 + support_row(w, r, i)) * n;
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], ip, heard, k);
            if (j == UINT32_MAX) {
                continue;
            }
            uint32_t *at = row + (uint64_t)k * n;
            if (n == 8) {
                uint32_t dec[8];
#pragma unroll
                for (int l = 0; l < 8; l++) {
                    dec[l] = (uint32_t)skin_pair(w, l * sets + set, l, p, g, first + j);
                }
                uint4 *a4 = reinterpret_cast<uint4 *>(at);
                a4[0] = make_uint4(dec[0], dec[1], dec[2], dec[3]);
                a4[1] = make_uint4(dec[4], dec[5], dec[6], dec[7]);
            } else {
                for (uint32_t l = 0; l < n; l++) {
                    at[l] = (uint32_t)skin_pair(w, l * sets + set, l, p, g, first + j);
                }
            }
        }
        // (the crowd edges are the clock's, formed by `field_clock_fill` at every site of the head)
    }
}

// [definition; agent-inferred, November 1] **The numerators' terms are summed by the limb they stand at**
// (`face · |v| · 2^(62 + s)`, `62 + s = 64 q + b`): the term's shifted face (`face << b`, two limbs, formed once
// a term) times the value's magnitude is three limbs standing at limb `q`. A lane takes the chunk's terms in
// the order of their `q` (the lanes rank them by `q` with ballots), sums those of one `q` as signed numbers of
// four limbs (a negative term as its two's complement, `~x + 1`, its sign limb all ones: `-x 2^(64 q) = (-x)
// 2^(64 q)`), and adds each such sum to the row's numerator once, at limb `q`, the carry rippled up the rest and
// nothing below `q` touched. The sums are the old shift-and-complement's modulo `2^(64 L)` (integer sums, in
// any order), without its `+1` counted apart.
template <int L, int Q>
__device__ __forceinline__ void add_window(Big<L> &N, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t ext) {
    uint64_t carry = 0;
#pragma unroll
    for (int k = Q; k < L; k++) {
        const int d = k - Q;
        const uint64_t a = d == 0 ? a0 : d == 1 ? a1 : d == 2 ? a2 : d == 3 ? a3 : ext;
        const uint64_t s1 = N.v[k] + a;
        const uint64_t c1 = s1 < a ? 1 : 0;
        const uint64_t s2 = s1 + carry;
        const uint64_t c2 = s2 < s1 ? 1 : 0;
        N.v[k] = s2;
        carry = c1 | c2;
    }
}

template <int L, int Q>
__device__ __forceinline__ void add_window_at(Big<L> &N, uint32_t q, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t ext) {
    if (q == (uint32_t)Q) {
        add_window<L, Q>(N, a0, a1, a2, a3, ext);
        return;
    }
    if constexpr (Q + 1 < L) {
        add_window_at<L, Q + 1>(N, q, a0, a1, a2, a3, ext);
    }
}

// A value carried across `d` sites by its skin decay on 64 bits (`carried`, whose result is below `2^63` in
// magnitude: `D ≤ 2^30`): `release(D v, 30)` from the 64-bit halves of the product, half away from zero.
__device__ __forceinline__ int64_t carry_d(uint64_t D, int64_t v) {
    const bool neg = v < 0;
    const uint64_t m = neg ? (uint64_t)0 - (uint64_t)v : (uint64_t)v;
    const uint64_t lo = m * D + ((uint64_t)1 << (MOVE_BITS - 1));
    const uint64_t hi = __umul64hi(m, D) + (lo < ((uint64_t)1 << (MOVE_BITS - 1)) ? 1 : 0);
    const uint64_t r = (lo >> MOVE_BITS) | (hi << (64 - MOVE_BITS));
    return neg ? -(int64_t)r : (int64_t)r;
}

__device__ __forceinline__ int64_t carried_s(const FieldWords &w, uint32_t h, uint32_t l, uint32_t d, int64_t v) {
    return skinless(w, h) ? v : carry_d((uint64_t)decay_of(w, h, l, d), v);
}

// [definition; agent-inferred, November 1] **The contact, the series row and the current over each
// site's support** (`Constitution::tick`, §14.10, §14.11, §15.2), one warp a head and a receiving site, the
// carrier `L` limbs the exposure chose. The terms: each support entry's (a lane an entry) and each
// crowd's (a lane a slot), `face · multiplier` shifted by `a − a_0` (the multiplier one of a source,
// a crowd's count in the mass and one in its value: the host's `2^62` cancels in every quotient), summed whole into the row's mass (the
// lanes' partials, summed over the warp) and, times each value entry, into the numerators (the lanes
// over the span's entries, a lane an entry and a part of the staged terms). The numerators are divided
// once by the mass (`RowDiv`, the exact division to the nearest numerator) and returned to the
// receiver's frame. With `store`, each term's share of the mass is formed once on `2^(−63)`: the pair's
// at the region block's dense address `[i][j]` (which held its score), a crowd's at `ce[h][t][slot]`.
// The pairs met are counted.
template <int L>
__device__ void contact_body(const FieldWords &w, uint32_t store) {
    __shared__ uint32_t stj[CONTACT_ROWS][32], sts[CONTACT_ROWS][32], stk[CONTACT_ROWS][32];
    __shared__ uint64_t st0[CONTACT_ROWS][32], st1[CONTACT_ROWS][32], st2[CONTACT_ROWS][32];
    __shared__ uint32_t crlo[CONTACT_ROWS][32], crhi[CONTACT_ROWS][32], crlv[CONTACT_ROWS][32];
    __shared__ RowCls rcs[CONTACT_ROWS];
    // A chunk's staged terms' paced skins, `[rank][mode]` (`stage_skin_words`).
    __shared__ uint32_t skn[CONTACT_ROWS][32][8];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n, classes = w.nclasses;
    const uint32_t parts = span_parts(S);
    const bool active = lane < S * parts;
    const uint32_t entry = lane % S, part = lane / S, m = entry % n;
    const uint64_t rows = (uint64_t)w.H * w.T;
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    for (uint64_t hg = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hg < rows; hg += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        if (skipped_row(w, g)) {
            if (lane < n) {
                const uint32_t mc = h * n + lane;
                w.y[g * w.M2 + mc] = 0;
                w.y[g * w.M2 + w.M + mc] = 0;
            }
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        // [the strand's two streams] The receiver's place and the sites it can hear (its position and every site where the batch holds no strand).
        const uint32_t ip = place_of(w, g), heard = heard_of(w, r, sites);
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t c = w.cls[hg];
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const int64_t *words = w.qf + ((uint64_t)h * w.T + first) * S;
        const int64_t *values = w.vf + ((uint64_t)h * w.T + first) * S;
        const int64_t *wi = w.pq + ((uint64_t)h * w.T + g) * S;
        const uint64_t prow0 = (uint64_t)h * rows1 + first + r;
        const wide *swp = w.sw + prow0 * S;
        const wide *svp = w.sv + prow0 * S;
        const uint64_t *scp = w.sc + prow0;
        const uint32_t nslots = rcs[warp].open && rcs[warp].stretch == 0 ? 0 : crowd_slots(heard);
        const wide temper = temper_of(w, h, rcs[warp].open != 0);
        const int64_t amin = w.amin[hg];
        uint64_t *erow = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        // The row's support entries' addresses (the clock's skins stand there).
        const uint64_t srow = support_row(w, r, i);
        Big<L> M = big_zero<L>();
        Big<L> N = big_zero<L>();
        uint32_t negs = 0, met = 0;
        // The numerators of a staged term: the lanes of an entry add their part of it.
        const bool still_h = skinless(w, h), paced_h = paced_at(w, h, g);
        // [realization; theory, November 16 00:55Z] The row's head is fixed, so its pace index is read once a row, not a term.
        const int32_t ph = paced_index(w, h);
        // [realization; the lead, November 21] A paced head's skins are staged with the chunk's terms where its modes fit the staged row.
        const bool stage_skins = paced_h && !still_h && n <= 8 && w.skin != nullptr;
        const auto numerators = [&](bool crowd, uint32_t nvalid) {
            if (!active) {
                return;
            }
            if constexpr (L <= WINDOW_LIMBS) {
                if (!crowd) {
                    // The chunk's terms by limb (`stj`, `sts`, `st0`, `st1` ranked), those of one limb summed.
                    // [realization; theory, November 16 00:12Z] Carry-save: a term's three words, complemented where it is negative, are
                    // added as six 32-bit chunks into six 64-bit sums with no carry between them (each holds 2^31 terms), a negative
                    // term's +1 into the lowest and its sign extension (−2^192) counted in `gneg`; the carries are released once, when
                    // the limb changes. The sum is co-present at one grain and released once, so every bit is the per-term carry's.
                    uint64_t c0 = 0, c1 = 0, c2 = 0, c3 = 0, c4 = 0, c5 = 0;
                    uint32_t gneg = 0;
                    uint32_t cq = 0xFFFFFFFFu;
                    const auto flush = [&]() {
                        if (cq == 0xFFFFFFFFu) {
                            return;
                        }
                        uint64_t v = c0;
                        const uint64_t o0 = (uint32_t)v;
                        v = (v >> 32) + c1;
                        const uint64_t o1 = (uint32_t)v;
                        v = (v >> 32) + c2;
                        const uint64_t o2 = (uint32_t)v;
                        v = (v >> 32) + c3;
                        const uint64_t o3 = (uint32_t)v;
                        v = (v >> 32) + c4;
                        const uint64_t o4 = (uint32_t)v;
                        v = (v >> 32) + c5;
                        const uint64_t o5 = (uint32_t)v;
                        const uint64_t top = (v >> 32) - (uint64_t)gneg;
                        add_window_at<L, 0>(N, cq, o0 | (o1 << 32), o2 | (o3 << 32), o4 | (o5 << 32), top, (top >> 63) != 0 ? ~(uint64_t)0 : 0);
                    };
                    // Two terms at a time: their values, skins and products are independent, so the loads and the
                    // multiplications of both are in flight together; they are then added in rank order.
                    const auto product = [&](uint32_t pos, uint64_t *w0, uint64_t *w1, uint64_t *w2, uint32_t *negative) {
                        const uint32_t j = stj[warp][pos];
                        const uint32_t gap = j > ip ? j - ip : ip - j;
                        const int64_t raw = values[(uint64_t)j * S + entry];
                        // (a head of eight modes reads its skin from the vector table: the eight modes of a gap stand together)
                        const int64_t v = still_h ? raw : paced_h ? carry_d(stage_skins ? (uint64_t)skn[warp][pos][m] : (uint64_t)pair_skin_word(w, ph, srow + stk[warp][pos], m), raw) : w.n == 8 ? carry_d((uint64_t)w.decay_t[((uint64_t)h * w.dreach + gap) * 8 + m], raw) : carried_s(w, h, m, gap, raw);
                        const bool neg = v < 0;
                        const uint64_t mag = neg ? (uint64_t)0 - (uint64_t)v : (uint64_t)v;
                        const uwide lo = (uwide)st0[warp][pos] * (uwide)mag;
                        const uwide mid = (uwide)st1[warp][pos] * (uwide)mag + (lo >> 64);
                        const uint64_t mask = neg ? ~(uint64_t)0 : 0;
                        *w0 = (uint64_t)lo ^ mask;
                        *w1 = (uint64_t)mid ^ mask;
                        *w2 = (uint64_t)(mid >> 64) ^ mask;
                        *negative = neg ? 1u : 0u;
                    };
                    const auto accumulate = [&](uint32_t pos, uint64_t x0, uint64_t x1, uint64_t x2, uint32_t neg) {
                        const uint32_t q = sts[warp][pos];
                        if (q != cq) {
                            flush();
                            cq = q;
                            c0 = c1 = c2 = c3 = c4 = c5 = 0;
                            gneg = 0;
                        }
                        c0 += (uint64_t)(uint32_t)x0 + neg;
                        c1 += x0 >> 32;
                        c2 += (uint64_t)(uint32_t)x1;
                        c3 += x1 >> 32;
                        c4 += (uint64_t)(uint32_t)x2;
                        c5 += x2 >> 32;
                        gneg += neg;
                    };
                    uint32_t pos = part;
                    for (; pos + parts < nvalid; pos += 2 * parts) {
                        uint64_t a0, a1, a2, b0, b1, b2;
                        uint32_t an, bn;
                        product(pos, &a0, &a1, &a2, &an);
                        product(pos + parts, &b0, &b1, &b2, &bn);
                        accumulate(pos, a0, a1, a2, an);
                        accumulate(pos + parts, b0, b1, b2, bn);
                    }
                    if (pos < nvalid) {
                        uint64_t a0, a1, a2;
                        uint32_t an;
                        product(pos, &a0, &a1, &a2, &an);
                        accumulate(pos, a0, a1, a2, an);
                    }
                    flush();
                    return;
                }
            }
            for (uint32_t jj = part; jj < 32; jj += parts) {
                const uint32_t j = stj[warp][jj];
                if (j == UINT32_MAX) {
                    continue;
                }
                Coef cf;
                cf.c0 = st0[warp][jj];
                cf.c1 = st1[warp][jj];
                cf.c2 = st2[warp][jj];
                Big<L> p;
                bool neg;
                if (!crowd) {
                    const wide v = carried_ij_at(w, h, m, g, srow + stk[warp][jj], j > ip ? j - ip : ip - j, values[(uint64_t)j * S + entry]);
                    neg = v < 0;
                    p = big_mul<L, false>(cf, mag64((int64_t)v), 0);
                } else {
                    const uint32_t lo = crlo[warp][jj], hi_ = crhi[warp][jj], lv = crlv[warp][jj];
                    const wide v = crowd_carried_wide_ij(w, h, m, g, lv, lo > ip, svp[(uint64_t)(hi_ + 1) * S + entry] - svp[(uint64_t)lo * S + entry]);
                    neg = v < 0;
                    const uwide mag = (uwide)(neg ? -v : v);
                    p = big_mul<L, true>(cf, (uint64_t)mag, (uint64_t)(mag >> 64));
                }
                p = big_shl(p, sts[warp][jj]);
                if (neg) {
#pragma unroll
                    for (int k = 0; k < L; k++) {
                        p.v[k] = ~p.v[k];
                    }
                    negs += 1;
                }
                big_add(N, p);
            }
        };
        for (uint32_t k0 = 0; k0 < K; k0 += 32) {
            const uint32_t k = k0 + lane;
            const uint32_t j = k < K ? support_at(members, off, rcs[warp], ip, heard, k) : UINT32_MAX;
            Coef cf = {0, 0, 0};
            uint32_t s = 0;
            uint64_t face = 0;
            if (j != UINT32_MAX) {
                // The score the exposure kept (a pair's score is computed once).
                const int64_t z = (int64_t)erow[j];
                int64_t a;
                term_of(w, z, &a, &face);
                const int64_t sh = a - amin;
                if (sh >= (int64_t)(64 * L)) {
                    atomicOr(w.status, REFUSED_CARRIER);
                } else {
                    s = (uint32_t)sh;
                }
                cf = coef_of(face, 1);
                big_add(M, big_shl(big_of<L>(cf), s));
                met += 1;
            }
            uint32_t nvalid = 32;
            if constexpr (L <= WINDOW_LIMBS) {
                // The numerators add `face |v| 2^s` by the limb `q` it stands at: the lanes rank their
                // terms by `q` (ballots), and stage the face shifted by its bits within the limb in that order.
                const uint32_t t = s, b = t & 63;
                const uint32_t key = (j != UINT32_MAX && (t >> 6) < (uint32_t)L) ? (t >> 6) : 0xFFFFFFFFu;
                const uint32_t below = lane == 0 ? 0u : 0xFFFFFFFFu >> (32 - lane);
                uint32_t rank = 0;
                nvalid = 0;
#pragma unroll
                for (int c = 0; c < L; c++) {
                    const uint32_t mk = __ballot_sync(0xFFFFFFFFu, key == (uint32_t)c);
                    rank += (key > (uint32_t)c ? __popc(mk) : 0) + (key == (uint32_t)c ? __popc(mk & below) : 0);
                    nvalid += __popc(mk);
                }
                if (key != 0xFFFFFFFFu) {
                    st0[warp][rank] = face << b;
                    st1[warp][rank] = b == 0 ? 0 : face >> (64 - b);
                    sts[warp][rank] = key;
                    stj[warp][rank] = j;
                    stk[warp][rank] = k;
                    if (stage_skins) {
                        stage_skin_words(w, ph, srow + k, n, skn[warp][rank]);
                    }
                }
            } else {
                st0[warp][lane] = cf.c0;
                st1[warp][lane] = cf.c1;
                st2[warp][lane] = cf.c2;
                sts[warp][lane] = s;
                stj[warp][lane] = j;
                stk[warp][lane] = k;
            }
            __syncwarp();
            numerators(false, nvalid);
            __syncwarp();
        }
        // The crowds' chunk: a crowd's value multiplier is one, its mass multiplier its count.
        {
            Coef cf = {0, 0, 0};
            uint32_t s = 0, slot = UINT32_MAX, lo = 0, hi_ = 0, lv = 0, sx = 0;
            if (lane < nslots && crowd_at(w, ip, heard, lane, &lo, &hi_, &lv, rcs[warp].stretch)) {
                const uint64_t count = scp[hi_ + 1] - scp[lo];
                if (count != 0) {
                    slot = lane;
                    const int64_t z = crowd_score(w, h, wi, swp + (uint64_t)lo * S, swp + (uint64_t)(hi_ + 1) * S, count, lv, temper, g, lo > ip, rcs[warp].open != 0);
                    int64_t a;
                    uint64_t face;
                    term_of(w, z, &a, &face);
                    const int64_t sh = a - amin;
                    if (sh >= (int64_t)(64 * L)) {
                        atomicOr(w.status, REFUSED_CARRIER);
                    } else {
                        s = (uint32_t)sh;
                    }
                    big_add(M, big_shl(big_of<L>(coef_of(face, (uwide)count)), s));
                    cf = coef_of(face, 1);
                    sx = (uint32_t)sh;
                }
            }
            st0[warp][lane] = cf.c0;
            st1[warp][lane] = cf.c1;
            st2[warp][lane] = cf.c2;
            sts[warp][lane] = s;
            stj[warp][lane] = slot;
            // [realization; theory, November 16 00:55Z] The crowd's term stays staged for its share in pass three: its face is
            // `st0` (`coef_of(face, 1)`) and its bits above the row's least `stk` (unread by a crowd's numerators), so the
            // crowd's score is computed once a row. The same lane holds the same slot in both passes.
            stk[warp][lane] = sx;
            crlo[warp][lane] = lo;
            crhi[warp][lane] = hi_;
            crlv[warp][lane] = lv;
            __syncwarp();
            numerators(true, 32);
            __syncwarp();
        }
        // The mass over the lanes; the numerators over the parts of each entry.
        for (int o = 16; o > 0; o >>= 1) {
            const Big<L> om = shfl_big(M, o);
            big_add(M, om);
        }
        for (uint32_t o = S; parts > 1 && o < 32; o <<= 1) {
            const Big<L> on = shfl_big(N, (int)o);
            big_add(N, on);
            negs += __shfl_xor_sync(0xFFFFFFFFu, negs, (int)o);
        }
        met = (uint32_t)warp_sum_u64(met);
        // The framed current's entry `entry`: the numerator over the row's mass, to the nearest numerator. A row whose
        // support holds no keyed source (§16.20) has no mass and gathers nothing: its current is zero and no share is
        // formed (the host's `SeriesRow::release`).
        const bool empty = big_bits(M) == 0;
        Big<L> Md = M;
        if (empty) {
            Md = big_zero<L>();
            Md.v[0] = 1;
        }
        const RowDiv<L> rd = rowdiv_of(Md);
        int64_t y = 0;
        if (active && part == 0 && !empty) {
            big_add_small(N, negs);
            const bool negative = (N.v[L - 1] >> 63) != 0;
            if (negative) {
                big_negate(N);
            }
            uint64_t q = 0;
            bool ok = rowdiv_nearest(N, rd, &q);
            ok = ok && (negative ? q <= ((uint64_t)1 << 63) : q < ((uint64_t)1 << 63));
            if (ok) {
                y = (int64_t)(negative ? (uint64_t)0 - q : q);
            } else {
                atomicOr(w.status, REFUSED_WORD64);
            }
        }
        const int64_t yi = __shfl_sync(0xFFFFFFFFu, y, (lane + n) % 32);
        if (lane == 0) {
            atomicAdd(w.met + h, (unsigned long long)met);
        }
        if (lane < n) {
            wide ur, ui;
            frame_of(w, g, h, lane, &ur, &ui);
            const uint32_t mc = h * n + lane;
            w.y[g * w.M2 + mc] = fit64(rel(ur * (wide)y + ui * (wide)yi, MOVE_BITS), w.status);
            w.y[g * w.M2 + w.M + mc] = fit64(rel(ur * (wide)yi - ui * (wide)y, MOVE_BITS), w.status);
        }
        __syncwarp();
        // Pass three: each term's share of the row's mass, once, a lane a term.
        if (store) {
            for (uint32_t k = lane; k < K; k += 32) {
                const uint32_t j = support_at(members, off, rcs[warp], ip, heard, k);
                if (j != UINT32_MAX) {
                    int64_t a;
                    uint64_t face;
                    term_of(w, (int64_t)erow[j], &a, &face);
                    const Big<L> x = big_shl(big_of<L>(coef_of(face, 1)), (uint32_t)(a - amin) + SHARE_BITS);
                    uint64_t p = 0;
                    if (!rowdiv_nearest(x, rd, &p)) {
                        p = UINT64_MAX;
                    }
                    erow[j] = p;
                }
            }
            if (lane < nslots) {
                uint64_t p = 0;
                if (stj[warp][lane] == lane) {
                    const uint64_t count = scp[crhi[warp][lane] + 1] - scp[crlo[warp][lane]];
                    const Big<L> x = big_shl(big_of<L>(coef_of(st0[warp][lane], (uwide)count)), stk[warp][lane] + SHARE_BITS);
                    if (!rowdiv_nearest(x, rd, &p)) {
                        p = UINT64_MAX;
                    }
                }
                w.ce[hg * w.slots + lane] = p;
            }
        }
        __syncwarp();
    }
}

#define CONTACT_ENTRY(LL) \
    extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32, CONTACT_MIN_BLOCKS) field_contact_l##LL(FieldWords w, uint32_t store) { contact_body<LL>(w, store); }
CONTACT_ENTRY(3)
CONTACT_ENTRY(4)
CONTACT_ENTRY(5)
CONTACT_ENTRY(6)
CONTACT_ENTRY(7)
CONTACT_ENTRY(8)
CONTACT_ENTRY(9)
CONTACT_ENTRY(10)
CONTACT_ENTRY(11)
CONTACT_ENTRY(12)
CONTACT_ENTRY(13)
CONTACT_ENTRY(14)
CONTACT_ENTRY(15)
CONTACT_ENTRY(16)
CONTACT_ENTRY(17)
CONTACT_ENTRY(18)
CONTACT_ENTRY(19)
CONTACT_ENTRY(20)

// -------------------------------------------------------------------------------------------
// the site moments and the echo (§15.1, §15.3)

#include "field_moment.cuh"

// [definition; agent-inferred, November 1] **The moment modes are batched** (§15.1): a launch carries every
// moment mode of the batch, `blockIdx.y` (or the quotient of the thread's cell) naming the mode `u`, whose
// ring slot, skin and admission flags are `ws[u]` (`MomentWords`, one per mode), and whose strands, prefix
// sums and results stand at the mode's stride in one array each. The sites' bodies are `field_moment.cuh`'s
// (`moment_site_exact`, `moment_return_site`) beside the paced admission and prefixes below, so a mode's bits
// are those it would have alone; only the launch is shared (the saving: a batch's launches no longer grow with
// its moment modes). The single-mode and unpaced entries retired on November 16: no host code launched them.

// Site `t`'s strand encoding of the moment mode `idx` (the real part, then the imaginary `T` on): its
// class's row of the family at `base` (`2T` wide), zero at a silent open site, or its carried mixture `release(
// Σ_a w_a E(a), 16)` (the host's `strand_row`).
__device__ __forceinline__ int64_t moment_strand(const FieldWords &w, uint64_t base, uint32_t tm, uint32_t idx, uint64_t t, uint32_t part) {
    const uint32_t from = w.mix_off[t], to = w.mix_off[t + 1];
    const uint32_t col = part == 0 ? idx : tm + idx;
    if (from == to) {
        // A silent open site adds nothing to the strand (§16.28, the host's `Constitution::silent`).
        return w.unresolved[t] ? 0 : w.theta[base + row_of(w, t) * 2 * tm + col];
    }
    wide sum = 0;
    for (uint32_t k = from; k < to; k++) {
        sum += (wide)w.mix_share[k] * (wide)w.theta[base + (uint64_t)w.mix_class[k] * 2 * tm + col];
    }
    return (int64_t)rel(sum, FACE_BITS);
}

// Every moment mode's strands, `before[u][t]` and `after[u][t]` (pairs of 64 bits, `2T` a mode).
extern "C" __global__ void field_moment_strands_all(FieldWords w, uint64_t base_before, uint64_t base_after, uint32_t tm, int64_t *before, int64_t *after) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < (uint64_t)w.T * tm; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c % w.T;
        const uint32_t u = c / w.T;
        for (uint32_t part = 0; part < 2; part++) {
            before[(uint64_t)u * 2 * w.T + 2 * t + part] = moment_strand(w, base_before, tm, u, t, part);
            // [the known stream] The after rows read as zero (the host's `Constitution::moments_sided`), so every term they carry is absent.
            after[(uint64_t)u * 2 * w.T + 2 * t + part] = w.before ? 0 : moment_strand(w, base_after, tm, u, t, part);
        }
    }
}

// Every moment mode's moments placed at the unframed value's mode `cmap[u]` (`h n + l` of its head and mode).
extern "C" __global__ void field_moment_scatter_all(FieldWords w, const int64_t *s, const uint32_t *cmap, uint32_t tm) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < (uint64_t)w.T * tm; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c % w.T;
        const uint32_t u = c / w.T;
        // A depth ring's mode (the map's top bit) carries no moment.
        const bool dead = cmap[u] >> 31;
        const uint32_t cm = cmap[u] & 0x7FFFFFFFu;
        w.moment[t * w.M2 + cm] = dead ? 0 : s[(uint64_t)u * 2 * w.T + 2 * t];
        w.moment[t * w.M2 + w.M + cm] = dead ? 0 : s[(uint64_t)u * 2 * w.T + 2 * t + 1];
    }
}

// A value is linear in its site's moment (§15.1), never normalized before it: `v += moment`, checked.
extern "C" __global__ void field_moment_add(FieldWords w) {
    const uint64_t cells = (uint64_t)w.T * w.M2;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.M2, k = c % w.M2;
        int64_t *v = w.qkv + t * 2 * w.M2 + w.M2 + k;
        *v = fit64((wide)*v + (wide)w.moment[c], w.status);
    }
}

// [definition; §16.20] A receiver asks with what has reached its place: its probe `[t][2M]` reads its moment at the
// turned modes, the moment its value carries (the host's `Constitution::tick`), `p += moment`, checked.
extern "C" __global__ void field_moment_add_probe(FieldWords w, int64_t *pr) {
    const uint64_t cells = (uint64_t)w.T * w.M2;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        pr[c] = fit64((wide)pr[c] + (wide)w.moment[c], w.status);
    }
}

// The values' covector summed over the ticks: `dm += dv` (`[t][2M]`, 128 bits); the probes' alike (§16.20).
extern "C" __global__ void field_moment_accumulate(FieldWords w, const int64_t *dv, wide *dm) {
    const uint64_t cells = (uint64_t)w.T * w.M2;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        dm[c] += (wide)dv[c];
    }
}

// Every moment mode's covector as 64-bit pairs (`fit64`, the host's refusal), `ds[u][t]`.
extern "C" __global__ void field_moment_ds_all(FieldWords w, const wide *dm, const uint32_t *cmap, uint32_t tm, int64_t *ds) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < (uint64_t)w.T * tm; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c % w.T;
        const uint32_t u = c / w.T;
        const bool dead = cmap[u] >> 31;
        const uint32_t cm = cmap[u] & 0x7FFFFFFFu;
        ds[(uint64_t)u * 2 * w.T + 2 * t] = dead ? 0 : fit64(dm[t * w.M2 + cm], w.status);
        ds[(uint64_t)u * 2 * w.T + 2 * t + 1] = dead ? 0 : fit64(dm[t * w.M2 + w.M + cm], w.status);
    }
}

// The strands' return (`Constitution::strand_return`) of every moment mode: `d[u][t]` (a pair of 128 bits on
// `2^(−24)`) into site `t`'s row of the family at `base` (`2T` wide), or each carried class's row by its
// share, `release(w d, 16)`; added into `g`.
extern "C" __global__ void field_moment_strand_return_all(FieldWords w, uint64_t base_before, uint64_t base_after, uint32_t tm, const wide *d_before, const wide *d_after, wide *g) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < (uint64_t)w.T * tm; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c % w.T;
        const uint32_t u = c / w.T;
        const uint32_t from = w.mix_off[t], to = w.mix_off[t + 1];
        // [the known stream] No after row was read, and none takes a covector (the host's `Constitution::moments_return_sided`).
        for (uint32_t side = 0; side < (w.before ? 1u : 2u); side++) {
            const uint64_t base = side == 0 ? base_before : base_after;
            const wide *d = side == 0 ? d_before : d_after;
            for (uint32_t part = 0; part < 2; part++) {
                const uint32_t col = part == 0 ? u : tm + u;
                const wide v = d[(uint64_t)u * 2 * w.T + 2 * t + part];
                if (v == 0) {
                    continue;
                }
                if (from == to) {
                    if (!w.unresolved[t]) {
                        add_wide(g + base + row_of(w, t) * 2 * tm + col, v);
                    }
                } else {
                    for (uint32_t k = from; k < to; k++) {
                        add_wide(g + base + (uint64_t)w.mix_class[k] * 2 * tm + col, rel((wide)w.mix_share[k] * v, FACE_BITS));
                    }
                }
            }
        }
    }
}

// [definition; agent-inferred, November 1] **The echo's round trips** (the host's `round_trips`, §15.3):
// for each site `i` of a tick after the first, `Σ_j release(p_ij^(t) p_ji^(t−1), 63)` over its row's
// sources, `p_ji^(t−1)` read at the previous tick's dense address (zero where `i` was not in `j`'s row),
// added into `trips[i]` over the heads. One warp a head and a receiving site.
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32) field_echo_trips(FieldWords w) {
    __shared__ RowCls rcs[CONTACT_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t classes = w.nclasses;
    const uint64_t rows = (uint64_t)w.H * w.T;
    for (uint64_t hg = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hg < rows; hg += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        // [the strand's two streams] The receiver's place and the sites it can hear (its position and every site where the batch holds no strand).
        const uint32_t ip = place_of(w, g), heard = heard_of(w, r, sites);
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t c = w.cls[hg];
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const uint64_t base = (uint64_t)h * w.E + w.region_eoff[r];
        uwide sum = 0;
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], ip, heard, k);
            if (j != UINT32_MAX) {
                const uwide p = w.e[base + (uint64_t)i * sites + j], back = w.e_prev[base + (uint64_t)j * sites + i];
                sum += (p * back + ((uwide)1 << (SHARE_BITS - 1))) >> SHARE_BITS;
            }
        }
        const wide total = warp_sum((wide)sum);
        if (lane == 0 && total != 0) {
            add_wide(w.trips + g, total);
        }
    }
}

// The cavity field (§15.3): a carried site's read less its own echo, `z_c −= release(B ℓ_c, 63)`, `B` its
// echo and `ℓ` the logits its face was formed from (data, no covector passes); at each unresolved site that
// carries one.
extern "C" __global__ void field_echo_apply(FieldWords w, int64_t *z) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.A;
        if (w.unresolved[t] && w.echo_has[t]) {
            z[c] = fit64((wide)z[c] - rel((wide)w.echo_b[t] * (wide)w.echo_logits[c], SHARE_BITS), w.status);
        }
    }
}


// [definition; agent-inferred, November 1] **The pair contact is a complex product** (§15.1; the host's
// `tick`): contact `e < f/2` is `a_e + i a_(f/2+e)`, so `c = a b` as complex numbers, each part released to
// `2^(−16)`: `c_re = release(ar br − ai bi, 16)`, `c_im = release(ar bi + ai br, 16)`. Two ring faces then
// compose by adding their phases. One thread a site and a pair of contacts; `f` is even (the host admits no
// other declaration).
// [§16.34] Site `g`'s strand mate for pair contact `e` (the host's `strand_mate`): the site before it at an even `e`, the
// one after at an odd, within its region; `UINT64_MAX` past the region's ends.
// [the strand's two streams] An open place's mate is the known site before its place (an even `e`; none at an odd), and a known site's is
// among the known (the host's tick under `Sided::Strand`).
__device__ __forceinline__ uint64_t strand_mate(const FieldWords &w, uint64_t g, uint64_t e) {
    const uint32_t r = w.site_region[g];
    const uint32_t sites = w.region_off[r + 1] - w.region_off[r], i = w.site_pos[g];
    const uint32_t heard = heard_of(w, r, sites);
    if (i >= heard) {
        return e % 2 == 0 && i > heard ? g - heard - 1 : UINT64_MAX;
    }
    if (e % 2 == 0) {
        return i > 0 ? g - 1 : UINT64_MAX;
    }
    return i + 1 < heard ? g + 1 : UINT64_MAX;
}

// [the strand's two streams] The open place whose mate known site `g` is at an even contact (the host's `tick_return`: a known site is then
// two sites' mate): the open place at the place after it, `UINT64_MAX` where the batch holds no strand, `g` is no known site of one, or no
// place stands after it.
__device__ __forceinline__ uint64_t strand_twin_after(const FieldWords &w, uint64_t g) {
    if (!w.region_heard) {
        return UINT64_MAX;
    }
    const uint32_t r = w.site_region[g];
    const uint32_t sites = w.region_off[r + 1] - w.region_off[r], i = w.site_pos[g];
    const uint32_t heard = w.region_heard[r];
    return i < heard && heard + i + 1 < sites ? g + heard + 1 : UINT64_MAX;
}

// [the strand's odd contacts face the past] Site `g`'s mate at an odd contact where the batch's word is `2` (the host's `sided_mate`): the
// known site two before its place, `UINT64_MAX` where fewer than two stand before it.
__device__ __forceinline__ uint64_t strand_mate_back2(const FieldWords &w, uint64_t g) {
    const uint32_t r = w.site_region[g];
    const uint32_t sites = w.region_off[r + 1] - w.region_off[r], i = w.site_pos[g];
    const uint32_t heard = heard_of(w, r, sites);
    if (i >= heard) {
        return i >= heard + 2 ? g - heard - 2 : UINT64_MAX;
    }
    return i >= 2 ? g - 2 : UINT64_MAX;
}

// [the strand's odd contacts face the past] The sites whose odd mate known site `g` is where the batch's word is `2`: the known site two
// after it (`*p`) and the open place two places after it (`*q`), each `UINT64_MAX` where there is none; an open place is no one's mate.
__device__ __forceinline__ void strand_after2(const FieldWords &w, uint64_t g, uint64_t *p, uint64_t *q) {
    const uint32_t r = w.site_region[g];
    const uint32_t sites = w.region_off[r + 1] - w.region_off[r], i = w.site_pos[g];
    const uint32_t heard = heard_of(w, r, sites);
    *p = i < heard && i + 2 < heard ? g + 2 : UINT64_MAX;
    *q = i < heard && heard < sites && heard + i + 2 < sites ? g + heard + 2 : UINT64_MAX;
}

// The pair contact along the strand (§16.34, the host's tick): `c_g = a_g · b_mate`, zero without a mate, on the plain contacts (the first
// `f/2 − C`; the carry circles are the scan's).
extern "C" __global__ void field_pair(FieldWords w) {
    const uint32_t half = w.f / 2, plain = half - (uint32_t)w.carry;
    const uint64_t cells = (uint64_t)w.T * plain;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / plain, e = c % plain;
        const uint64_t re = t * w.f + e, im = re + half;
        // [the known stream] An odd contact's mate, the site after, has not arrived (the host's tick under `Sided::Before`); where the odd
        // contacts face the past its mate is the second site before.
        const uint64_t s = w.before && e % 2 == 1 ? (before_past(w) ? strand_mate_back2(w, t) : UINT64_MAX) : strand_mate(w, t, e);
        const wide ar = w.pa[re], ai = w.pa[im];
        const wide br = s == UINT64_MAX ? 0 : w.pb[s * w.f + e], bi = s == UINT64_MAX ? 0 : w.pb[s * w.f + half + e];
        w.pc[re] = fit64(rel(ar * br - ai * bi, FACE_BITS), w.status);
        w.pc[im] = fit64(rel(ar * bi + ai * br, FACE_BITS), w.status);
    }
}

// [definition; theory, November 11 17:25 and November 12 (G98)] **The carry circles' scan** (the host's `tick`): one thread a (region, carry circle)
// scanning the region's sites in strand order, one release a step (a parallel prefix would reorder the releases). Circle `k` is complex contact
// `e = f/2 − C + k`: even `e` from the left, odd from the right, `Q` zero before the first site (past the last), `p(t) = a(t) Q(t∓1)` and
// `Q(t) = κ(t) b(t) + γ(t) Q(t∓1)` with the gate read from `pgam` and the coupled drive `κ b` from `pkb` (both written by `field_pair_gamma`). Block:
// 256 threads, grid-stride over `R C` jobs; no shared memory. Keeps `Q`'s operand per site and circle for the reverse.
extern "C" __global__ void field_pair_scan(FieldWords w) {
    const uint32_t half = w.f / 2;
    const uint64_t C = w.carry, c2 = 2 * C, plain = half - C;
    const uint64_t jobs = (uint64_t)w.R * C;
    for (uint64_t j = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; j < jobs; j += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t r = (uint32_t)(j / C);
        const uint64_t k = j % C, e = plain + k;
        const uint64_t first = w.region_off[r], all = w.region_off[r + 1] - first;
        // [the strand's two streams] The circle is scanned over the known stream's sites; an open place reads it as it stands at its place and
        // drives nothing (the host's tick under `Sided::Strand`). `sites` are the scanned ones, every site where the region is no strand.
        const uint64_t sites = heard_of(w, r, (uint32_t)all);
        // [realization; theory, November 16 05:40Z] The chain carries `Q` alone. The face's read `p = a Q(t∓1)` is never read back on it, so it is
        // formed after the scan from the operand kept a step (`field_pair_scan_face`), and the step's gate and drive are read a step ahead, so the
        // chain's loads stand in flight behind its products. The same terms on the same operands, the refusals an OR.
        wide qr = 0, qi = 0;
        // (a one-sided stream scans every circle it scans from the left)
        const bool left = e % 2 == 0 || w.before != 0;
        const auto at = [&](uint64_t step) -> uint64_t { return first + (left ? step : sites - 1 - step); };
        // [the known stream] A circle scanned from the right brings what has not arrived: it stays at rest (the host's tick under `Sided::Before`),
        // its operand zero at every site, so its face and every covector through it are zero. Where the odd contacts face the past it is
        // scanned from the left instead.
        if (w.before && !before_past(w) && e % 2 == 1) {
            for (uint64_t t = 0; t < all; ++t) {
                const uint64_t gr = (first + t) * c2 + k;
                w.pqm[gr] = 0;
                w.pqm[gr + C] = 0;
            }
            continue;
        }
        // [the lead, November 19] The pump's reflection `η conj(Qm)` joins the turn's term in its one release (the host's tick under
        // `Declaration::pump`), its gate read a step ahead with the turn's; zero where the circles are not pumped, so the sum is the unpumped one's.
        const bool pumped = w.pump != 0;
        int64_t yr = 0, yi = 0, kr = 0, ki = 0, er = 0, ei = 0;
        if (sites != 0) {
            const uint64_t gr = at(0) * c2 + k;
            yr = w.pgam[gr];
            yi = w.pgam[gr + C];
            kr = w.pkb[gr];
            ki = w.pkb[gr + C];
            if (pumped) {
                er = w.peta[gr];
                ei = w.peta[gr + C];
            }
        }
        for (uint64_t step = 0; step < sites; ++step) {
            const uint64_t gr = at(step) * c2 + k, gi = gr + C;
            const wide cyr = yr, cyi = yi, ckr = kr, cki = ki, cer = er, cei = ei;
            if (step + 1 < sites) {
                const uint64_t nr = at(step + 1) * c2 + k;
                yr = w.pgam[nr];
                yi = w.pgam[nr + C];
                kr = w.pkb[nr];
                ki = w.pkb[nr + C];
                if (pumped) {
                    er = w.peta[nr];
                    ei = w.peta[nr + C];
                }
            }
            w.pqm[gr] = fit32(qr, w.status);
            w.pqm[gi] = fit32(qi, w.status);
            wide nr, ni;
            if (pumped) {
                nr = ckr + rel(cyr * qr - cyi * qi + cer * qr + cei * qi, MOVE_BITS);
                ni = cki + rel(cyr * qi + cyi * qr + cei * qr - cer * qi, MOVE_BITS);
            } else {
                nr = ckr + rel(cyr * qr - cyi * qi, MOVE_BITS);
                ni = cki + rel(cyr * qi + cyi * qr, MOVE_BITS);
            }
            qr = fit64(nr, w.status);
            qi = fit64(ni, w.status);
        }
        // The open places: the operand the known site of their place kept.
        for (uint64_t t = sites; t < all; ++t) {
            const uint64_t gr = (first + t) * c2 + k, from = (first + t - sites) * c2 + k;
            w.pqm[gr] = w.pqm[from];
            w.pqm[gr + C] = w.pqm[from + C];
        }
    }
}

// [realization; theory, November 16 05:40Z] **The carry circles' faces, off the chain** (T C cells): `p(t) = a(t) Q(t∓1)` from the operand the scan kept
// (`pqm`, the `Q` it carried into site `t`), released at the face's grain, written to the pair's face `pc` at the circle's contact. The scan wrote these
// as it went; they are the same terms on the same operands.
extern "C" __global__ void field_pair_scan_face(FieldWords w) {
    const uint32_t half = w.f / 2;
    const uint64_t C = w.carry, c2 = 2 * C, plain = half - C;
    const uint64_t cells = (uint64_t)w.T * C;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / C, k = c % C;
        const uint64_t re = t * w.f + plain + k, im = re + half, gr = t * c2 + k, gi = gr + C;
        const wide qr = w.pqm[gr], qi = w.pqm[gi];
        const wide ar = w.pa[re], ai = w.pa[im];
        w.pc[re] = fit64(rel(ar * qr - ai * qi, FACE_BITS), w.status);
        w.pc[im] = fit64(rel(ar * qi + ai * qr, FACE_BITS), w.status);
    }
}

// [definition; theory, November 12, G96's third branch; `CarryGate.lean`, `leak`] **The leak's log chart** (the host's `carry_friction`): from `ℓ` on
// `2^(−16)` (a site's leak read), `2^ℓ` read as a score's term (`term_of`: `a = ⌊ℓ⌋` and the face `v` in `[2^61, 2^62)`, so `2^ℓ = v 2^(a − 61)`) and the
// friction `d = max(1, rel(d₀ v, 61 − a))` on `2^(−16)`, at least one grain (a circle's quality is finite). False (refused) where `a` passes 61 or `d`
// reaches `2^47`, the friction's carrier; `d₀ v < 2^76`, so a release past 77 bits leaves nothing and the floor keeps one grain. Every bit is the host's.
__device__ __forceinline__ bool carry_friction(const FieldWords &w, int64_t l, wide *d, int64_t *a, uint64_t *v) {
    term_of(w, l, a, v);
    if (*a > 61) {
        return false;
    }
    const int64_t shift = 61 - *a;
    const wide x = shift > 77 ? 0 : rel(CARRY_LEAK_FOUNDING * (wide)*v, (unsigned)shift);
    *d = x > 1 ? x : 1;
    return *d < ((wide)1 << 47);
}

// [definition; theory, November 11 17:25 and November 12 (G96's third branch); `lean/Holonics/HNN/CarryGate.lean`] **The carry circles' gate** (the host's
// `carry_gate`), off the chain on the pair's grid (T C cells, one thread a site and circle; tower.field-scan-gate-once-a-site): from the charts' reads
// `q`, `ℓ` on `2^(−16)` and the friction `d` on the leak's log chart (`carry_friction`), refused (`REFUSED_CARRIER`) where `|q|` reaches `2^39`,
// `2^34 + q²` reaches `2^78` or the chart refuses; else `den = (2^34 + q²)(2^16 + d)`, `γ_re = (2^34 − q²) 2^46 / den` and `γ_im = q 2^64 / den` on
// `2^(−30)`, each one division to the nearest (`div_nearest`), written to `pgam`. That is `γ̂(q)/(1 + d)`, `γ̂(q) = ((4 − q²) + 4iq)/(4 + q²)` the
// Cayley step of `iq/2`. Then the drive charged through the same leak (G98, the host's `carry_coupling` and `carry_drive`): the coupling
// `κ = (N₀ d) 2^30 / (2^16 + d)` to the nearest, and the circle's coupled drive `rel(κ b, 30)` (`b` at contact `e = f/2 − C + k`) written to `pkb`.
// Every bit is the host's.
extern "C" __global__ void field_pair_gamma(FieldWords w) {
    const uint32_t half = w.f / 2;
    const uint64_t C = w.carry, c2 = 2 * C, plain = half - C;
    const uint64_t cells = (uint64_t)w.T * C;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / C, k = c % C;
        const uint64_t gr = t * c2 + k, gi = gr + C;
        const wide q = w.pg[gr];
        const uwide aq = (uwide)(q >= 0 ? q : -q);
        if (aq >= ((uwide)1 << 39) || ((wide)1 << 34) + q * q >= ((wide)1 << 78)) {
            atomicOr(w.status, REFUSED_CARRIER);
            continue;
        }
        wide d;
        int64_t a;
        uint64_t v;
        if (!carry_friction(w, w.pg[gi], &d, &a, &v)) {
            atomicOr(w.status, REFUSED_CARRIER);
            continue;
        }
        // [the lead, November 19] The pump's budget `n = |p_re| + |p_im|` shares the leak (the host's `carry_gate_pumped`): `one = 2^16 + d + n`, refused
        // where a part of `p` reaches `2^39`; zero where the circles are not pumped, so every term is the unpumped gate's.
        wide pr = 0, pi = 0;
        if (w.pump) {
            pr = w.pp[gr];
            pi = w.pp[gi];
            if ((uwide)(pr >= 0 ? pr : -pr) >= ((uwide)1 << 39) || (uwide)(pi >= 0 ? pi : -pi) >= ((uwide)1 << 39)) {
                atomicOr(w.status, REFUSED_CARRIER);
                continue;
            }
        }
        const wide one = ((wide)1 << FACE_BITS) + d + (pr >= 0 ? pr : -pr) + (pi >= 0 ? pi : -pi);
        const wide turn = ((wide)1 << 34) + q * q;
        const wide den = turn * one;
        w.pgam[gr] = fit32(div_nearest((((wide)1 << 34) - q * q) << 46, den), w.status);
        w.pgam[gi] = fit32(div_nearest(q << 64, den), w.status);
        if (w.pump) {
            w.peta[gr] = fit32(div_nearest(pr << MOVE_BITS, one), w.status);
            w.peta[gi] = fit32(div_nearest(pi << MOVE_BITS, one), w.status);
        }
        const wide kappa = div_nearest((CARRY_GROUP_FOUNDING * d) << MOVE_BITS, one);
        const uint64_t re = t * w.f + plain + k, im = re + half;
        w.pkb[gr] = fit32(rel(kappa * (wide)w.pb[re], MOVE_BITS), w.status);
        w.pkb[gi] = fit32(rel(kappa * (wide)w.pb[im], MOVE_BITS), w.status);
    }
}

// The carry circles' reverse (the host's `tick_return`): the same (region, circle) jobs in the opposite strand order, with the producing operands. With `u` the
// covector of `Q(t)` (the next site of the reverse) and `δp(t)` the pair's covector: `u` written to `db` (the coupled drive's covector, which
// `field_pair_gate_back` carries through the coupling), `δa(t) = conj(Qm(t)) δp(t)`, `δγ(t) = conj(Qm(t)) u` released at the face's grain and written to `dg`
// `[t][2C]` (real parts then imaginary), `X(t) = conj(a(t)) δp(t) + conj(γ(t)) u` (the next `u`). The gate's and the coupling's covectors are formed off the
// chain (`field_pair_gate_back`).
// [realization; theory, November 16 05:40Z] **The reverse's terms off the chain** (T C cells): the pair's part `h(t) = conj(a(t)) δp(t)` released at the
// face's grain, kept on 64 bits through `fit64` (since November 21: a part past 64 bits is refused, where it had been carried on 128 to the chain's
// sum and refused there; every part read on the trained state stands far under it), and `δa(t) = conj(Qm(t)) δp(t)`, which
// reads no `u`. The chain then carries `u` alone, and `δγ` is formed after it by the gate's reverse. The same terms on the same operands.
extern "C" __global__ void field_pair_scan_pre(FieldWords w, const int64_t *dc, int64_t *da, int64_t *dh) {
    const uint32_t half = w.f / 2;
    const uint64_t C = w.carry, c2 = 2 * C, plain = half - C;
    const uint64_t cells = (uint64_t)w.T * C;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / C, k = c % C;
        const uint64_t re = t * w.f + plain + k, im = re + half, gr = t * c2 + k, gi = gr + C;
        const wide pr = dc[re], pi = dc[im];
        const wide ar = w.pa[re], ai = w.pa[im];
        const wide qr = w.pqm[gr], qi = w.pqm[gi];
        da[re] = fit64(rel(qr * pr + qi * pi, FACE_BITS), w.status);
        da[im] = fit64(rel(qr * pi - qi * pr, FACE_BITS), w.status);
        dh[gr] = fit64(rel(ar * pr + ai * pi, FACE_BITS), w.status);
        dh[gi] = fit64(rel(ar * pi - ai * pr, FACE_BITS), w.status);
    }
}

// The carry circles' reverse (the host's `tick_return`): the same (region, circle) jobs in the opposite strand order. With `u` the covector of `Q(t)` (the
// next site of the reverse), `u` is written to `db` (the coupled drive's covector, which `field_pair_gate_back` carries through the coupling and from which
// it forms `δγ(t) = conj(Qm(t)) u`), and `X(t) = h(t) + conj(γ(t)) u` (the next `u`), `h` the pair's part `field_pair_scan_pre` formed. The step's `h` and
// gate are read a step ahead.
extern "C" __global__ void field_pair_scan_back(FieldWords w, const int64_t *dh, int64_t *db) {
    const uint32_t half = w.f / 2;
    const uint64_t C = w.carry, c2 = 2 * C, plain = half - C;
    const uint64_t jobs = (uint64_t)w.R * C;
    for (uint64_t j = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; j < jobs; j += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t r = (uint32_t)(j / C);
        const uint64_t k = j % C, e = plain + k;
        const uint64_t first = w.region_off[r], all = w.region_off[r + 1] - first;
        // [the strand's two streams] The chain runs over the known stream's sites; the open place at a place read the same `Qm(t)`, so its term
        // of that operand's covector stands beside the known site's (each released as it stands alone, `field_pair_scan_pre`), and it drives
        // nothing: its drive's covector is zero (the host's `tick_return`).
        const uint64_t sites = heard_of(w, r, (uint32_t)all);
        const bool left = e % 2 == 0 || w.before != 0;
        const auto at = [&](uint64_t step) -> uint64_t { return first + (left ? sites - 1 - step : step); };
        // The pair's part of `Qm`'s covector at a known site: its own and, where an open place stands at its place, that place's.
        const auto part = [&](uint64_t site, wide *pr, wide *pi) {
            const uint64_t gr = site * c2 + k;
            *pr = dh[gr];
            *pi = dh[gr + C];
            if (site - first + sites < all) {
                const uint64_t tw = (site + sites) * c2 + k;
                *pr += dh[tw];
                *pi += dh[tw + C];
            }
        };
        for (uint64_t t = sites; t < all; ++t) {
            const uint64_t re = (first + t) * w.f + e;
            db[re] = 0;
            db[re + half] = 0;
        }
        // [the known stream] A circle from the right stayed at rest: its drive takes no covector (the host's `tick_return`), and with `u` zero the gate's
        // reverse writes zero for its gate and its leak.
        if (w.before && !before_past(w) && e % 2 == 1) {
            for (uint64_t step = 0; step < sites; ++step) {
                const uint64_t re = at(step) * w.f + e;
                db[re] = 0;
                db[re + half] = 0;
            }
            continue;
        }
        // [the lead, November 19] The pump's reflection returns `η conj(u)` beside the turn's `conj(γ) u`, in the turn's one release (the host's
        // `tick_return` under `Declaration::pump`); zero where the circles are not pumped.
        const bool pumped = w.pump != 0;
        wide xr = 0, xi = 0;
        wide hr = 0, hi = 0;
        int64_t yr = 0, yi = 0, er = 0, ei = 0;
        if (sites != 0) {
            const uint64_t gr = at(0) * c2 + k;
            part(at(0), &hr, &hi);
            yr = w.pgam[gr];
            yi = w.pgam[gr + C];
            if (pumped) {
                er = w.peta[gr];
                ei = w.peta[gr + C];
            }
        }
        for (uint64_t step = 0; step < sites; ++step) {
            const uint64_t t = at(step);
            const uint64_t re = t * w.f + e, im = re + half;
            const wide chr = hr, chi = hi, cyr = yr, cyi = yi, cer = er, cei = ei;
            if (step + 1 < sites) {
                const uint64_t nr = at(step + 1) * c2 + k;
                part(at(step + 1), &hr, &hi);
                yr = w.pgam[nr];
                yi = w.pgam[nr + C];
                if (pumped) {
                    er = w.peta[nr];
                    ei = w.peta[nr + C];
                }
            }
            const wide ur = xr, ui = xi;
            db[re] = fit64(ur, w.status);
            db[im] = fit64(ui, w.status);
            if (pumped) {
                xr = fit64(chr + rel(cyr * ur + cyi * ui + cer * ur + cei * ui, MOVE_BITS), w.status);
                xi = fit64(chi + rel(cyr * ui - cyi * ur + cei * ur - cer * ui, MOVE_BITS), w.status);
            } else {
                xr = fit64(chr + rel(cyr * ur + cyi * ui, MOVE_BITS), w.status);
                xi = fit64(chi + rel(cyr * ui - cyi * ur, MOVE_BITS), w.status);
            }
        }
    }
}

// [definition; theory, November 11 17:25 and November 12 (G96's third branch, G98); `CarryGate.lean`, `leak_hasDerivAt`, `coupling_hasDerivAt`] **The
// gate's and the coupling's covectors** (the host's `carry_gate_return`), off the chain on the pair's grid (T C cells): from `δγ` in `dg`, `u` in `db` (the
// scan's reverse wrote it at the circle's contact), the drive `b` in `pb` (the pair's affine's, before its coupling), the gate and the charts' reads,
// `im = Im(conj(γ) δγ)` and `re = Re(conj(γ) δγ)` each released from `2^(−30)`, then `δq = im 2^34 / (2^34 + q²)`, and at the friction the forward applied
// (`carry_friction`) the gate's `δd = −re 2^16 / (2^16 + d)` and the coupling's `δd_κ = N₀ w 2^32 / (2^16 + d)²` with `w = rel(Re(conj(b) u), 16)` within
// 64 bits (`δd_κ` within 64 bits), each one division to the nearest; each lifted through the leak chart's derivative `ln 2 · d₀ 2^ℓ · δd` read at the
// chart's face (`v` released 15 bits): `rel(rel(δd ln 2, 30) d₀ rel(v, 15), 62 − a)`, under `2^126` before the release, nothing past a release of 126 bits,
// the two added into `δℓ`. Written over `δγ` in place (`δq` at the real part's slot, `δℓ` at the imaginary's: the circles' charts' row order), and the
// drive's covector `δb = rel(κ u, 30)` over `u` in `db`.
// [the lead, November 19] Where the circles are pumped (the host's `carry_gate_return_pumped`): `δη = u Qm` released at the face's grain, `re` gains
// `Re(conj(η) δη)` (its own release), `one = 2^16 + d + n` stands where `2^16 + d` stood, the coupling's `δd_κ = N₀ w (2^16 + n) 2^16 / one²` (the
// unpumped term's integers at `n = 0`), and the pump's covector `δp = δη 2^16 / one + sgn(p) δn` with `δn = δd − (N₀ w 2^16 / one) d / one` is
// written to `dp` `[t][2C]` (null where the circles are not pumped).
extern "C" __global__ void field_pair_gate_back(FieldWords w, int64_t *dg, int64_t *db, int64_t *dp) {
    const uint32_t half = w.f / 2;
    const uint64_t C = w.carry, c2 = 2 * C, plain = half - C;
    const uint64_t cells = (uint64_t)w.T * C;
    const wide ln2 = ln2_of(w);
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / C, k = c % C;
        const uint64_t gr = t * c2 + k, gi = gr + C;
        const uint64_t bre = t * w.f + plain + k, bim = bre + half;
        const wide ur = db[bre], ui = db[bim];
        // [realization; theory, November 16 05:40Z] `δγ = conj(Qm) u`, formed here from the scan's `u` (in `db`) and the operand the forward kept, where the
        // scan's reverse wrote it before: the same term, written to `dg` before anything can refuse, so a refused cell keeps it as it did.
        {
            const wide qr = w.pqm[gr], qi = w.pqm[gi];
            dg[gr] = fit64(rel(qr * ur + qi * ui, FACE_BITS), w.status);
            dg[gi] = fit64(rel(qr * ui - qi * ur, FACE_BITS), w.status);
        }
        const wide yr = w.pgam[gr], yi = w.pgam[gi], dr = dg[gr], di = dg[gi];
        const wide im = rel(yr * di - yi * dr, MOVE_BITS);
        wide re = rel(yr * dr + yi * di, MOVE_BITS);
        // [the lead, November 19] The pump's covector `δη = u Qm` and its pairing with `η`, where the circles are pumped.
        wide pr = 0, pi = 0, fr = 0, fi = 0, n = 0;
        if (w.pump) {
            const wide qr = w.pqm[gr], qi = w.pqm[gi];
            fr = fit64(rel(qr * ur - qi * ui, FACE_BITS), w.status);
            fi = fit64(rel(qr * ui + qi * ur, FACE_BITS), w.status);
            re += rel((wide)w.peta[gr] * fr + (wide)w.peta[gi] * fi, MOVE_BITS);
            pr = w.pp[gr];
            pi = w.pp[gi];
            n = (pr >= 0 ? pr : -pr) + (pi >= 0 ? pi : -pi);
        }
        const wide q = w.pg[gr];
        const wide dq = div_nearest(im << 34, ((wide)1 << 34) + q * q);
        wide d;
        int64_t a;
        uint64_t v;
        if (!carry_friction(w, w.pg[gi], &d, &a, &v)) {
            atomicOr(w.status, REFUSED_CARRIER);
            continue;
        }
        const wide one = ((wide)1 << FACE_BITS) + d + n;
        const wide dd = -div_nearest(re << 16, one);
        const wide cw = fit64(rel((wide)w.pb[bre] * ur + (wide)w.pb[bim] * ui, FACE_BITS), w.status);
        // `N₀ w (2^16 + n) 2^16`: at `n = 0` the unpumped `N₀ w 2^32` in integers.
        const wide nw = CARRY_GROUP_FOUNDING * cw;
        const wide ddk = fit64(div_nearest((nw * (((wide)1 << FACE_BITS) + n)) << FACE_BITS, one * one), w.status);
        if (w.pump) {
            const wide m = div_nearest(nw << FACE_BITS, one);
            const wide dn = dd - div_nearest(m * d, one);
            const wide sr = pr > 0 ? 1 : (pr < 0 ? -1 : 0), si = pi > 0 ? 1 : (pi < 0 ? -1 : 0);
            dp[gr] = fit64(div_nearest(fr << FACE_BITS, one) + sr * dn, w.status);
            dp[gi] = fit64(div_nearest(fi << FACE_BITS, one) + si * dn, w.status);
        }
        const int64_t shift = 62 - a;
        const wide lift = rel(dd * ln2, LN2_FACE_BITS) * CARRY_LEAK_FOUNDING * rel((wide)v, 15);
        const wide liftk = rel(ddk * ln2, LN2_FACE_BITS) * CARRY_LEAK_FOUNDING * rel((wide)v, 15);
        const wide dl = shift > 126 ? 0 : rel(lift, (unsigned)shift) + rel(liftk, (unsigned)shift);
        const wide kappa = div_nearest((CARRY_GROUP_FOUNDING * d) << MOVE_BITS, one);
        dg[gr] = fit64(dq, w.status);
        dg[gi] = fit64(dl, w.status);
        db[bre] = fit64(rel(kappa * ur, MOVE_BITS), w.status);
        db[bim] = fit64(rel(kappa * ui, MOVE_BITS), w.status);
    }
}

// [measurement; theory, November 11 18:33, part P2, and November 12] **The carry circles' gates, read** (the host's `Constitution::carry_gates_of`): at each
// open site and carry circle of the tick just formed, `|γ|` on `2^(−30)` (the floor of the square root of `γ_re² + γ_im²`, at most `2^60`) added into
// `acc[k]`, the leak read `ℓ ≥ 0` (the friction at its founding or above) counted into `acc[C + k]`, and the site counted once into `acc[2C]`. A
// reading: it writes only its accumulator.
extern "C" __global__ void field_carry_gates_read(FieldWords w, unsigned long long *acc) {
    const uint64_t C = w.carry, c2 = 2 * C;
    const uint64_t cells = (uint64_t)w.T * C;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / C, k = c % C;
        if (!w.unresolved[t]) {
            continue;
        }
        const wide re = w.pgam[t * c2 + k], im = w.pgam[t * c2 + C + k];
        atomicAdd(acc + k, (unsigned long long)isqrt128((uwide)(re * re + im * im)));
        if (w.pg[t * c2 + C + k] >= 0) {
            atomicAdd(acc + C + k, 1ull);
        }
        if (k == 0) {
            atomicAdd(acc + c2, 1ull);
        }
    }
}

// [definition; theory, November 12; the triad record §3 and §4] **The triads** (the host's `tick`, `Declaration::triads`), after the carry scan and
// before the return: at each site `t` with both strand mates in its region (its place `i` with `0 < i < S − 1`) and triad `k`, from the chart's read
// `abg` (`pabg` `[t][6J]` on `2^(−16)`: α's real parts then imaginary, then β's, then γ's; `field_affine_x32` over the pair chart, as `a` and `b` are
// read), `p = release(α_k(t) β_k(t − 1), 16)` and `c^T = release(p γ_k(t + 1), 16)`, each a complex product as the plain contact forms it
// (`re = ar br − ai bi`, `im = ar bi + ai br`) and fitted to 64 bits as `c` is; `p` written to `ptp` and `c^T` to `pct` `[t][2J]` (real parts then
// imaginary), both zero at a region's first and last sites. The left mate's contact with the place, then the place's with the right mate: a word of
// two contacts whose phase is the sum of its three legs' (`cell.word-holonomy`). One thread a site and triad (T J cells, grid-stride); no shared
// memory; each thread writes only its own slots, so nothing is summed and no order is chosen. Every bit is the host's.
extern "C" __global__ void field_triad(FieldWords w) {
    const uint64_t J = w.triads, j2 = 2 * J, j6 = 6 * J;
    const uint64_t cells = (uint64_t)w.T * J;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / J, k = c % J;
        const uint32_t r = w.site_region[t];
        const uint32_t sites = w.region_off[r + 1] - w.region_off[r], i = w.site_pos[t];
        const uint64_t pr = t * j2 + k, pi = pr + J;
        if (!w.crossing && (i == 0 || i + 1 >= sites)) {
            w.ptp[pr] = 0;
            w.ptp[pi] = 0;
            w.pct[pr] = 0;
            w.pct[pi] = 0;
            continue;
        }
        // [theory, November 16 19:10Z] With the crossing every leg is the site's own.
        const int64_t *at = w.pabg + t * j6, *before = w.crossing ? at : at - j6, *after = w.crossing ? at : at + j6;
        const wide ar = at[k], ai = at[J + k];
        const wide br = before[2 * J + k], bi = before[3 * J + k];
        const wide gr = after[4 * J + k], gi = after[5 * J + k];
        const int64_t qr = fit64(rel(ar * br - ai * bi, FACE_BITS), w.status);
        const int64_t qi = fit64(rel(ar * bi + ai * br, FACE_BITS), w.status);
        w.ptp[pr] = qr;
        w.ptp[pi] = qi;
        w.pct[pr] = fit64(rel((wide)qr * gr - (wide)qi * gi, FACE_BITS), w.status);
        w.pct[pi] = fit64(rel((wide)qr * gi + (wide)qi * gr, FACE_BITS), w.status);
    }
}

// Each unresolved site's face from its readout `z` (`[t][A]`): the masses `2^(z − peak)` on `2^(−62)`
// and their total.
extern "C" __global__ void field_face(FieldWords w, const int64_t *z, uint64_t *masses, uwide *totals) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        if (!w.unresolved[t]) {
            continue;
        }
        const int64_t *zt = z + t * w.A;
        int64_t peak = INT64_MIN;
        for (uint32_t c = lane; c < w.A; c += 32) {
            peak = zt[c] > peak ? zt[c] : peak;
        }
        peak = warp_max_signed(peak);
        wide total = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const uint64_t m = below_one_face((wide)zt[c] - (wide)peak, w.face, w.digits);
            masses[t * w.A + c] = m;
            total += (wide)m;
        }
        total = warp_sum(total);
        if (lane == 0) {
            totals[t] = (uwide)total;
        }
    }
}

// [realization; theory, November 13, P58 item 3] The training path's reading of a face (the host's `compared`): each open site's mass at
// its class, gathered so that the pass's end fetches one word a site beside its total in place of the face's every class; zero at a
// resolved site, which carries no face. The host refuses a class past the alphabet at an open site before the launch. One thread a site.
extern "C" __global__ void field_face_at_class(FieldWords w, const uint64_t *masses, uint64_t *picked) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        picked[t] = w.unresolved[t] ? masses[t * w.A + w.classes[t]] : 0;
    }
}

// [measurement; theory, November 13, P57 item 2 (G132)] A reading's gather: rows `at[k]` of a `[T][width]` array of 32-bit words into a
// compact `[count][width]`. One thread a word.
extern "C" __global__ void field_gather_rows32(const int32_t *src, const uint32_t *at, uint64_t count, uint32_t width, int32_t *dst) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < count * width; c += (uint64_t)gridDim.x * blockDim.x) {
        dst[c] = src[(uint64_t)at[c / width] * width + c % width];
    }
}

// -------------------------------------------------------------------------------------------
// the reverse

// The face's covector `p̂ − [· = class]` on `2^(−24)` at each unresolved site (`covector`), zero at a
// resolved one.
extern "C" __global__ void field_face_covector(FieldWords w, const uint64_t *masses, const uwide *totals, int64_t *dz) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.A, cl = c % w.A;
        if (!w.unresolved[t]) {
            dz[c] = 0;
            continue;
        }
        const uwide total = totals[t];
        const uwide p = (((uwide)masses[c] << COVECTOR_BITS) + total / 2) / total;
        dz[c] = (int64_t)p - (cl == w.classes[t] ? ((int64_t)1 << COVECTOR_BITS) : 0);
    }
}

// [definition; agent-inferred, November 2, §16.23] The face covector weighed as its region's state in the joint code:
// `δz ← div_nearest(δz · m, K)` at an unresolved site whose region declares `m ≠ K` (the host's `returned_with`),
// checked as the host's `fit64`.
extern "C" __global__ void field_face_weigh(FieldWords w, const uint64_t *wm, const uint64_t *wk, int64_t *dz) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.A;
        if (!w.unresolved[t] || wm[t] == wk[t]) {
            continue;
        }
        dz[c] = fit64(div_nearest((wide)dz[c] * (wide)wm[t], (wide)wk[t]), w.status);
    }
}

// [definition; agent-inferred, November 3, §16.26] The face read through the encoding (the host's `Constitution::tied`): at an
// unresolved site, `z[t][a] = rel(Σ_i E[a][i] y[t][i], 16) + c[a]`, `E` the encoding's rows at `enc`, `y` the lift on 2^(−16), `c` the class
// bias at `bias`; and the lift's covector `dy[t][i] = rel(Σ_a dz[t][a] E[a][i], 16)` at an unresolved site (zero elsewhere). Both run in the
// tile form (`field_tied_face_tiled`, `field_tied_back_y_tiled`, November 15), where one thread a cell walked every term on 128 bits.

// The encoding's covector from the face (§16.26): `g[enc + a D + i] += Σ_t rel(dz[t][a] y[t][i], 16)` over the
// unresolved sites, each term released to the encoding's covector grain before the integer sum (any order, the same
// bits). One thread an entry and a tile of `OUTER_TILE` sites, as `outer`.
extern "C" __global__ void field_tied_back_e(FieldWords w, wide *g, uint64_t enc, const int64_t *dz, const int64_t *y) {
    const uint64_t entries = (uint64_t)w.A * w.D;
    const uint64_t tiles = ((uint64_t)w.T + BLANK_TILE - 1) / BLANK_TILE;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < entries * tiles; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t entry = c % entries, tile = c / entries;
        const uint64_t a = entry / w.D, i = entry % w.D;
        const uint64_t from = tile * BLANK_TILE;
        const uint64_t to = from + BLANK_TILE < w.T ? from + BLANK_TILE : w.T;
        wide sum = 0;
        for (uint64_t t = from; t < to; t++) {
            if (!w.unresolved[t]) {
                continue;
            }
            sum += rel((wide)dz[t * w.A + a] * (wide)y[t * w.D + i], 16);
        }
        if (sum != 0) {
            add_wide(g + enc + entry, sum);
        }
    }
}

// [definition; Brandon, November 15 02:06Z] The face's loudness (the host's `Declaration::loud`, `Constitution::loud_beta`, `Constitution::tied_sharp`,
// `Constitution::loud_return`). `log2` of a power on the face's grain, as the host's `log2_grain` (`log2_face` by repeated squaring, `UNIT_BITS = 62`):
// a mantissa under `2^63` squares under `2^126`, inside `uwide`.
__device__ __forceinline__ wide loud_log2_face(uwide p, unsigned digits) {
    const uint32_t width = wide_bits((wide)p);
    const wide whole = (wide)width - 1 - 62;
    uwide mantissa = p << (62 + 1 - width);
    wide fraction = 0;
    for (unsigned k = 0; k < digits; k++) {
        mantissa = (mantissa * mantissa) >> 62;
        fraction <<= 1;
        if (mantissa >= ((uwide)2 << 62)) {
            fraction |= 1;
            mantissa >>= 1;
        }
    }
    return (whole << digits) + fraction;
}

__device__ __forceinline__ int64_t loud_log2_grain(wide s) {
    const uwide n = s < 1 ? (uwide)1 : (uwide)s;
    const wide whole = (wide)wide_bits((wide)n) - 1;
    const uwide p = n << (61 - whole);
    return (int64_t)(loud_log2_face(p, 16) + ((whole + 1) << 16));
}

// Each open site's sharpness from its lanes' powers: `λ_ℓ = log2_grain(s_ℓ)`, `β = 2^16 + rel(Σ_ℓ κ_ℓ λ_ℓ, 16) + b`, `κ_ℓ` and `b` at `loud`.
extern "C" __global__ void field_loud_beta(FieldWords w, const wide *scale, uint64_t loud, wide *beta, int64_t *lambda) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        if (!w.unresolved[t]) {
            continue;
        }
        wide sum = 0;
        for (uint32_t l = 0; l < w.lanes; l++) {
            const int64_t lam = loud_log2_grain(scale[t * w.lanes + l]);
            lambda[t * w.lanes + l] = lam;
            sum += (wide)w.theta[loud + l] * (wide)lam;
        }
        beta[t] = ((wide)1 << 16) + rel(sum, 16) + (wide)w.theta[loud + w.lanes];
    }
}

// The readout's face at its sharpness: `v = rel(⟨E(a), y⟩, 16)` kept in `v`, `z(a) = rel(β v, 16) + c_a` at an open site.
extern "C" __global__ void field_tied_face_sharp(FieldWords w, uint64_t enc, uint64_t bias, const int64_t *y, const wide *beta, int64_t *z, int64_t *v) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.A, a = c % w.A;
        if (!w.unresolved[t]) {
            continue;
        }
        const int32_t *row = w.theta + enc + a * w.D;
        const int64_t *yt = y + t * w.D;
        wide sum = 0;
        for (uint32_t i = 0; i < w.D; i++) {
            sum += (wide)row[i] * (wide)yt[i];
        }
        const wide plain = rel(sum, 16);
        v[c] = fit64(plain, w.status);
        z[c] = fit64(rel(beta[t] * plain, 16) + (wide)w.theta[bias + a], w.status);
    }
}

// The return through the sharpness at an open site: `δβ = rel(Σ_a δz_a v_a, 16)`; `δv_a = rel(β δz_a, 16)` into `dzv` (the encoding's and
// the lift's covectors read it in `δz`'s place); `δκ_ℓ = rel(δβ λ_ℓ, 16)` and `δb = δβ` into `g`; and `δλ_ℓ = rel(δβ κ_ℓ, 16)` returned
// radially into the state, `radial_i = (δλ_ℓ r̂_i 2^30) / (W s_ℓ ln 2)`, the base the chart's adjoint adds to. One thread a site; every site's
// radial row written (zero where closed or where the lane has no power).
extern "C" __global__ void field_loud_back(FieldWords w, uint64_t loud, const int64_t *dz, const int64_t *v, const wide *beta, const int64_t *lambda, const wide *scale, const int32_t *read, wide *g, int64_t *dzv, int64_t *radial) {
    const wide ln2 = ln2_of(w);
    const uint32_t lw = w.D / w.lanes;
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        for (uint32_t i = 0; i < w.D; i++) {
            radial[t * w.D + i] = 0;
        }
        if (!w.unresolved[t]) {
            continue;
        }
        wide sum = 0;
        for (uint32_t a = 0; a < w.A; a++) {
            sum += (wide)dz[t * w.A + a] * (wide)v[t * w.A + a];
        }
        const wide dbeta = rel(sum, 16);
        for (uint32_t a = 0; a < w.A; a++) {
            dzv[t * w.A + a] = fit64(rel(beta[t] * (wide)dz[t * w.A + a], 16), w.status);
        }
        for (uint32_t l = 0; l < w.lanes; l++) {
            add_wide(g + loud + l, rel(dbeta * (wide)lambda[t * w.lanes + l], 16));
            const wide s = scale[t * w.lanes + l];
            if (s == 0) {
                continue;
            }
            const wide dlam = rel(dbeta * (wide)w.theta[loud + l], 16);
            const wide den = (wide)lw * s * ln2;
            for (uint32_t i = l * lw; i < (l + 1) * lw; i++) {
                radial[t * w.D + i] = fit64(div_nearest((dlam * (wide)read[t * w.D + i]) << 30, den), w.status);
            }
        }
        add_wide(g + loud + w.lanes, dbeta);
    }
}

// [definition; agent-inferred, November 3, §16.24] A port's places take their coupling's covector, read on the host
// (`port_reading`): row `k` of `rows` written over the face covector of site `at[k]`.
extern "C" __global__ void field_face_set(FieldWords w, const uint32_t *at, const int64_t *rows, uint64_t count, int64_t *dz) {
    const uint64_t cells = count * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        dz[(uint64_t)at[c / w.A] * w.A + c % w.A] = rows[c];
    }
}

// The adjoint of the chart (`ratio_adjoint`) of each site's covector `cov`, added to `base`, lane by lane (§16.40, the host's
// `lane_adjoint`): `dst = base + (cov − r̂ ⟨r̂, cov⟩/W) / ‖r‖_rms` over each lane's `W` coordinates, one warp a site.
extern "C" __global__ void field_ratio_adjoint(FieldWords w, const int32_t *read, const wide *scale, const int64_t *cov, const int64_t *base, int64_t *dst, uint32_t only_unresolved) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint32_t lw = w.D / w.lanes;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        if (only_unresolved && !w.unresolved[t]) {
            for (uint32_t i = lane; i < w.D; i += 32) {
                dst[t * w.D + i] = base ? base[t * w.D + i] : 0;
            }
            continue;
        }
        for (uint32_t k = 0; k < w.lanes; ++k) {
            const uint64_t at = t * w.D + k * lw;
            const int32_t *rt = read + at;
            const int64_t *ct = cov + at;
            const wide s = scale[t * w.lanes + k];
            wide dot = 0;
            for (uint32_t i = lane; i < lw; i += 32) {
                dot += (wide)rt[i] * (wide)ct[i];
            }
            dot = warp_sum(dot);
            const wide mean = div_nearest(dot, (wide)lw);
            for (uint32_t i = lane; i < lw; i += 32) {
                const int64_t back = s == 0 ? 0 : fit64(div_nearest(((wide)ct[i] - rel(mean * (wide)rt[i], 2 * FACE_BITS)) << FACE_BITS, s), w.status);
                dst[at + i] = base ? fit64((wide)base[at + i] + (wide)back, w.status) : back;
            }
        }
    }
}

// The complex product's return (the host's `returned`): `δa = conj(b) δc`, `δb = conj(a) δc`, each part
// released to `2^(−16)`: `δa_re = release(br gr + bi gi, 16)`, `δa_im = release(br gi − bi gr, 16)`, and so
// for `δb` against `a`.
// [§16.34] Along the strand: `δa_g = conj(b_mate) δc_g`, and `δb_g = conj(a_p) δc_p` from the one site `p` whose mate `g` is
// (the site after it at an even `e`, before it at an odd), each zero where there is none.
extern "C" __global__ void field_pair_back(FieldWords w, const int64_t *dc, int64_t *da, int64_t *db) {
    const uint32_t half = w.f / 2, plain = half - (uint32_t)w.carry;
    const uint64_t cells = (uint64_t)w.T * plain;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / plain, e = c % plain;
        const uint64_t re = t * w.f + e, im = re + half;
        // [the known stream] An odd contact met no mate, and returns to none; where the odd contacts face the past its mate is the second
        // site before, and a known site is the mate of the known site and of the open place two after it.
        const bool odd_back = before_past(w) && e % 2 == 1;
        const bool unmet = w.before && !before_past(w) && e % 2 == 1;
        const uint64_t s = unmet ? UINT64_MAX : (odd_back ? strand_mate_back2(w, t) : strand_mate(w, t, e));
        if (s == UINT64_MAX) {
            da[re] = 0;
            da[im] = 0;
        } else {
            const wide gr = dc[re], gi = dc[im];
            const wide br = w.pb[s * w.f + e], bi = w.pb[s * w.f + half + e];
            da[re] = fit64(rel(br * gr + bi * gi, FACE_BITS), w.status);
            da[im] = fit64(rel(br * gi - bi * gr, FACE_BITS), w.status);
        }
        // The site whose mate `t` is: its mate on the other side of `t`, read from `t` itself.
        // [the strand's two streams] A known site is also the mate of the open place after it: its `δb` is the sum of both terms, each
        // released as it stands alone.
        uint64_t p = UINT64_MAX, q = UINT64_MAX;
        if (odd_back) {
            strand_after2(w, t, &p, &q);
        } else if (!unmet) {
            p = twin_site(w, t) ? UINT64_MAX : strand_mate(w, t, e ^ 1);
            q = e % 2 == 1 ? UINT64_MAX : strand_twin_after(w, t);
        }
        wide dbr = 0, dbi = 0;
        if (p != UINT64_MAX) {
            const uint64_t pre = p * w.f + e, pim = pre + half;
            const wide gr = dc[pre], gi = dc[pim];
            const wide ar = w.pa[pre], ai = w.pa[pim];
            dbr = rel(ar * gr + ai * gi, FACE_BITS);
            dbi = rel(ar * gi - ai * gr, FACE_BITS);
        }
        if (q != UINT64_MAX) {
            const uint64_t qre = q * w.f + e, qim = qre + half;
            const wide gr = dc[qre], gi = dc[qim];
            const wide ar = w.pa[qre], ai = w.pa[qim];
            dbr = fit64(dbr, w.status) + rel(ar * gr + ai * gi, FACE_BITS);
            dbi = fit64(dbi, w.status) + rel(ar * gi - ai * gr, FACE_BITS);
        }
        db[re] = fit64(dbr, w.status);
        db[im] = fit64(dbi, w.status);
    }
}

// `conj(z) u` released at the face's grain, `re = zr ur + zi ui`, `im = zr ui − zi ur` (the plain contact's `δa`), each fitted to 64 bits.
__device__ __forceinline__ void triad_conj_product(const FieldWords &w, wide zr, wide zi, wide ur, wide ui, int64_t *re, int64_t *im) {
    *re = fit64(rel(zr * ur + zi * ui, FACE_BITS), w.status);
    *im = fit64(rel(zr * ui - zi * ur, FACE_BITS), w.status);
}

// [definition; theory, November 12; the triad record §4] **The triads' reverse** (the host's `tick_return`), by the product rule through the producing
// operands: at each place `t` with both strand mates and triad `k`, with `u = δc^T_k(t)` (`dct` `[t][2J]`, `W_Tᵀ δx_t` by `field_transposed`),
// `δγ_k(t + 1) = release(conj(p_k(t)) u, 16)`, `δp = release(conj(γ_k(t + 1)) u, 16)`, `δα_k(t) = release(conj(β_k(t − 1)) δp, 16)` and
// `δβ_k(t − 1) = release(conj(α_k(t)) δp, 16)`, written to `dabg` `[t][6J]` in the chart's row order. A site's α is read by its own place, its β by the
// place after it and its γ by the place before it, so each slot is one term: one thread a site and triad (T J cells) gathers its own three legs from the
// one place that read each (`δp` formed by each thread that needs it, the same integer each time), every slot written by its own thread (zero where no
// place read it: α at a region's two ends, β at its last two sites, γ at its first two). Nothing is summed and no order is chosen; every bit is the
// host's.
extern "C" __global__ void field_triad_back(FieldWords w, const int64_t *dct, int64_t *dabg) {
    const uint64_t J = w.triads, j2 = 2 * J, j6 = 6 * J;
    const uint64_t cells = (uint64_t)w.T * J;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t s = c / J, k = c % J;
        const uint32_t r = w.site_region[s];
        const uint32_t sites = w.region_off[r + 1] - w.region_off[r], i = w.site_pos[s];
        int64_t *out = dabg + s * j6;
        // [theory, November 16 19:10Z] With the crossing each site's three legs are read by the site alone: `δγ(s) = conj(p(s)) u`, `δp = conj(γ(s))
        // u`, `δα(s) = conj(β(s)) δp`, `δβ(s) = conj(α(s)) δp`, at every site.
        if (w.crossing) {
            const int64_t *at = w.pabg + s * j6;
            const int64_t ur = dct[s * j2 + k], ui = dct[s * j2 + J + k];
            int64_t dpr, dpi, v0, v1;
            triad_conj_product(w, at[4 * J + k], at[5 * J + k], ur, ui, &dpr, &dpi);
            triad_conj_product(w, at[2 * J + k], at[3 * J + k], dpr, dpi, &v0, &v1);
            out[k] = v0;
            out[J + k] = v1;
            triad_conj_product(w, at[k], at[J + k], dpr, dpi, &v0, &v1);
            out[2 * J + k] = v0;
            out[3 * J + k] = v1;
            triad_conj_product(w, w.ptp[s * j2 + k], w.ptp[s * j2 + J + k], ur, ui, &v0, &v1);
            out[4 * J + k] = v0;
            out[5 * J + k] = v1;
            continue;
        }
        // `δp` at place `t` (interior): `release(conj(γ_k(t + 1)) δc^T_k(t), 16)`.
        const auto dp_at = [&](uint64_t t, int64_t *dpr, int64_t *dpi) {
            const int64_t *after = w.pabg + (t + 1) * j6;
            triad_conj_product(w, after[4 * J + k], after[5 * J + k], dct[t * j2 + k], dct[t * j2 + J + k], dpr, dpi);
        };
        int64_t ar = 0, ai = 0, br = 0, bi = 0, gr = 0, gi = 0;
        // α_k(s), read by place `s` itself.
        if (i > 0 && i + 1 < sites) {
            int64_t dpr, dpi;
            dp_at(s, &dpr, &dpi);
            const int64_t *before = w.pabg + (s - 1) * j6;
            triad_conj_product(w, before[2 * J + k], before[3 * J + k], dpr, dpi, &ar, &ai);
        }
        // β_k(s), read by place `s + 1` (interior where `i + 2 < S`).
        if (i + 2 < sites) {
            int64_t dpr, dpi;
            dp_at(s + 1, &dpr, &dpi);
            const int64_t *next = w.pabg + (s + 1) * j6;
            triad_conj_product(w, next[k], next[J + k], dpr, dpi, &br, &bi);
        }
        // γ_k(s), read by place `s − 1` (interior where `i ≥ 2`): `conj(p_k(s − 1)) δc^T_k(s − 1)`.
        if (i >= 2) {
            const uint64_t t = s - 1;
            triad_conj_product(w, w.ptp[t * j2 + k], w.ptp[t * j2 + J + k], dct[t * j2 + k], dct[t * j2 + J + k], &gr, &gi);
        }
        out[k] = ar;
        out[J + k] = ai;
        out[2 * J + k] = br;
        out[3 * J + k] = bi;
        out[4 * J + k] = gr;
        out[5 * J + k] = gi;
    }
}

// The wrapping sum of two drives' returns (the host's `i64` addition).
extern "C" __global__ void field_add(FieldWords w, const int64_t *p, int64_t *q, uint64_t cells) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        q[c] = (int64_t)((uint64_t)p[c] + (uint64_t)q[c]);
    }
}

// `δỹ = U ⊙ δy` by head: both `[h][t][2n]`.
extern "C" __global__ void field_current_back(FieldWords w, const int64_t *dy, int64_t *dyh) {
    const uint64_t cells = (uint64_t)w.H * w.T * w.n;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t li = c % w.n;
        const uint64_t t = (c / w.n) % w.T;
        const uint32_t h = c / ((uint64_t)w.n * w.T);
        const uint32_t m = h * w.n + li;
        wide ur, ui;
        frame_of(w, t, h, li, &ur, &ui);
        const wide gr = dy[t * w.M2 + m], gi = dy[t * w.M2 + w.M + m];
        const uint64_t at = ((uint64_t)h * w.T + t) * w.span;
        dyh[at + li] = fit64(rel(ur * gr - ui * gi, MOVE_BITS), w.status);
        dyh[at + w.n + li] = fit64(rel(ui * gr + ur * gi, MOVE_BITS), w.status);
    }
}

// `v · 2^(−β)` (the host's `gained`): released `β` bits where the gain shifts down, `−β` exact
// doublings where it amplifies, refused past the carrier.
__device__ __forceinline__ wide gained(wide v, int32_t beta, uint32_t *st) {
    if (beta >= 0) {
        return rel(v, (uint32_t)beta);
    }
    // The host's `checked_mul` by `2^(−β)`: in range exactly when `−2^(127+β) ≤ v < 2^(127+β)`.
    const wide limit = (wide)((uwide)1 << (127 + beta));
    if (v >= limit || v < -limit) {
        atomicOr(st, REFUSED_CARRIER);
        return 0;
    }
    return v * ((wide)1 << -beta);
}

// [definition; agent-inferred, November 1] **The contact's return over one head's rows**, one warp a
// receiving site `i` (`Constitution::returned`, §14.2, §14.10, §14.11, §15.2). Over its support,
// `δp_k = ⟨δỹ_i, D ṽ_k⟩` (a crowd's the same against its decayed mean value), the row's mean `μ =
// release(Σ p δp, 63)`, `δz = release(ln2 release(p (δp − μ), 63), 30)` (the closure retired, §16.19),
// `δs = gained(δz, β)` held at the region block's dense address `[i][j]` for the columns. The
// word's row return (the probe role of the lock) `release(Σ δs D ŵ_j + Σ_C div_nearest(δs_C D W_C,
// |C|), 32)` is written to the framed chart slot; a crowd's share of the values and of the word (the key
// role: `δs_C (D ŵ_i |C| 2^g − D² W_C) / |C|²`) spreads over its members by the difference arrays `cv`,
// `cw`. A lane is a pair for the row's sums and the staged `δs`, and an entry of the span for the row's
// return.
#define REV_ROWS 4
// [theory, November 13, P55 step 5, G126 (e)] Four blocks a multiprocessor in the launch bounds: in one hold the rows read 0.881 of their time at
// four, 128 registers and 8 octets of stack against six's cap of 80 registers, 136 octets of stack and 208 and 384 octets of spills (p55_helpers.txt).
// [realization; November 16, the theory thread's pick of 10:52 UTC] Pass B's words are staged a half-chunk at a time into dynamic shared memory
// (`REV_ROWS · 16 · S` words of 32 bits, `rows_words` below) by asynchronous copies, each lane the entries it then reads, and waited for once:
// the sixteen staged pairs' words, which the inner loop read one by one behind each load, now stand in flight together with no register held
// for them. The word is read on 32 bits as `mul32` reads it, so the products are the same.
extern "C" __global__ void __launch_bounds__(REV_ROWS * 32, 4) field_contact_rows(FieldWords w, uint32_t h, const int64_t *dyh, int64_t *ds, int64_t *dq, const wide *heard_dp) {
    extern __shared__ __align__(16) int32_t rows_words[];
    __shared__ uint32_t stj[REV_ROWS][32], stk[REV_ROWS][32];
    __shared__ int64_t dss[REV_ROWS][32];
    __shared__ wide dpcs[REV_ROWS][MAX_CROWD_SLOTS];
    __shared__ int64_t dsks[REV_ROWS][MAX_CROWD_SLOTS];
    __shared__ uint64_t cnts[REV_ROWS][32];
    __shared__ uint32_t crlo[REV_ROWS][32], crhi[REV_ROWS][32], crlv[REV_ROWS][32];
    __shared__ Divisor cdiv[REV_ROWS][32], cdiv2[REV_ROWS][32];
    __shared__ RowCls rcs[REV_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n, classes = w.nclasses;
    const uint32_t parts = span_parts(S);
    const bool active = lane < S * parts;
    const uint32_t entry = lane % S, part = lane / S, m = entry % n;
    const wide ln2 = ln2_of(w);
    const bool still = skinless(w, h);
    const HeadSkin hs = head_skin(w, h);
    const uint32_t g0 = still ? 0 : MOVE_BITS;
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    for (uint64_t g = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; g < w.T; g += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint64_t hg = (uint64_t)h * w.T + g;
        if (skipped_row(w, g)) {
            if (lane < S) {
                const uint32_t mc = h * n + lane % n;
                const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
                w.dp[slot] = 0;
                dq[slot] = 0;
            }
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint32_t i = w.site_pos[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        // [the strand's two streams] The receiver's place and the sites it can hear (its position and every site where the batch holds no strand).
        const uint32_t ip = place_of(w, g), heard = heard_of(w, r, sites);
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t c = w.cls[hg];
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const uint64_t *e = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        int64_t *dsr = ds + w.region_eoff[r] + (uint64_t)i * sites;
        wide *dpr = w.dpb + w.region_eoff[r] + (uint64_t)i * sites;
        // The row's support entries' addresses (the clock's skins stand there).
        const uint64_t srow = support_row(w, r, i);
        const int64_t *dyi = dyh + hg * S;
        const int64_t *values = w.vf + ((uint64_t)h * w.T + first) * S;
        const int64_t *words = w.qf + ((uint64_t)h * w.T + first) * S;
        const uint64_t prow0 = (uint64_t)h * rows1 + first + r;
        const wide *swp = w.sw + prow0 * S;
        const wide *svp = w.sv + prow0 * S;
        const uint64_t *scp = w.sc + prow0;
        const uint32_t nslots = rcs[warp].open && rcs[warp].stretch == 0 ? 0 : crowd_slots(heard);
        const wide temper = temper_of(w, h, rcs[warp].open != 0);
        const int64_t *sbr = w.sb + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        // [definition; the lead, November 30] The heard rows' covector at a definite source of an open row (`field_heard_back_dpi`, on the same
        // `2^(−40)`), where this head and tick carry heard rows (`heard_dp` given), zero elsewhere.
        const auto heard_at = [&](uint32_t j) -> wide {
            if (heard_dp == nullptr || !rcs[warp].open || !definite_site(w, first + j)) {
                return 0;
            }
            const uint32_t u = w.classes[first + j];
            return u < w.A ? heard_dp[g * w.A + u] : 0;
        };
        // The pair's covector `⟨δỹ_i, D ṽ_j⟩` on `2^(−40)`.
        const auto pair_dp = [&](uint32_t j, uint32_t k, uint32_t gap) -> wide {
            const int64_t *vj = values + (uint64_t)j * S;
            wide dp = 0;
            for (uint32_t x = 0; x < S; x++) {
                // [P54 step 4] The carried value is under `2^63` (`D ≤ 2^30`): the covector's product is 64 by 64.
                dp += mul64_128(dyi[x], (int64_t)carried_hs(w, hs, x % n, g, srow + k, gap, vj[x]));
            }
            return dp + heard_at(j);
        };
        // The same for a head of eight modes, from vector rows: the source's sixteen values as eight 16-octet loads
        // and its skins as two (`pair_score8`).
        const bool eight = w.n == 8;
        const bool still_h = hs.skinless, paced_h = paced_hs(w, hs, g);
        const auto pair_dp8 = [&](uint32_t j, uint32_t k, uint32_t gap) -> wide {
            const longlong2 *v2 = reinterpret_cast<const longlong2 *>(values + (uint64_t)j * S);
            uint32_t dec[8];
            if (still_h) {
#pragma unroll
                for (int l = 0; l < 8; l++) {
                    dec[l] = 1;
                }
            } else if (paced_h) {
                pair_skins8(w, hs.paced, srow + k, dec);
            } else {
                const uint4 *d4 = reinterpret_cast<const uint4 *>(w.decay_t + ((uint64_t)h * w.dreach + gap) * 8);
                const uint4 d0 = d4[0], d1 = d4[1];
                dec[0] = d0.x; dec[1] = d0.y; dec[2] = d0.z; dec[3] = d0.w;
                dec[4] = d1.x; dec[5] = d1.y; dec[6] = d1.z; dec[7] = d1.w;
            }
            wide dp = 0;
#pragma unroll
            for (int q = 0; q < 8; q++) {
                const longlong2 t = v2[q];
                dp += mul64_128(dyi[2 * q], still_h ? t.x : carry_d(dec[(2 * q) & 7], t.x));
                dp += mul64_128(dyi[2 * q + 1], still_h ? t.y : carry_d(dec[(2 * q + 1) & 7], t.y));
            }
            return dp + heard_at(j);
        };
        // The crowds: counts, places and their divisors.
        {
            uint64_t count = 0;
            uint32_t lo = 0, hi_ = 0, lv = 0;
            if (lane < nslots && crowd_at(w, ip, heard, lane, &lo, &hi_, &lv, rcs[warp].stretch)) {
                count = scp[hi_ + 1] - scp[lo];
            }
            cnts[warp][lane] = count;
            crlo[warp][lane] = lo;
            crhi[warp][lane] = hi_;
            crlv[warp][lane] = lv;
            if (count != 0) {
                cdiv[warp][lane] = divisor_of(count);
                cdiv2[warp][lane] = divisor_of(count * count);
            }
        }
        __syncwarp();
        // Pass A: the weighted sum of the pairs' and crowds' covectors.
        wide weighted = 0;
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], ip, heard, k);
            if (j == UINT32_MAX) {
                continue;
            }
            const wide p = (wide)e[j];
            const uint32_t gap = j > ip ? j - ip : ip - j;
            const wide dpj = eight ? pair_dp8(j, k, gap) : pair_dp(j, k, gap);
            dpr[j] = dpj;
            weighted += p * dpj;
        }
        // [realization; November 16, the rows' source counters and the theory thread's reading of 13:37 UTC] The crowds' sums with a part's
        // lanes over the span's entries of one crowd at a time, as the crowds' returns read them: a crowd's two summed rows are read whole
        // (an entry a lane, 16 octets each), each lane's term carries its one `δỹ_i` entry, and the part's lanes add their terms by a tree.
        // Before, a lane was a crowd and walked the span, so each load took one entry of each of 32 crowds' rows, half of each sector, and
        // the line held 0.050 of the rows' stall samples with 45% of its L2 sectors in excess. A ring sum in any bracketing: the same bits.
        // The crowd's sum is staged in `dpcs`, where its lane then divides it.
        {
            const int64_t dye = dyi[entry];
            for (uint32_t c0 = 0; c0 < nslots; c0 += parts) {
                const uint32_t jj = c0 + part;
                wide term = 0;
                if (active && jj < nslots && cnts[warp][jj] != 0) {
                    const uint32_t lo = crlo[warp][jj], hi_ = crhi[warp][jj], lv = crlv[warp][jj];
                    term = (wide)dye * crowd_carried_wide_hs(w, hs, m, g, lv, lo > ip, svp[(uint64_t)(hi_ + 1) * S + entry] - svp[(uint64_t)lo * S + entry]);
                }
                term = entries_sum(term, S, parts);
                if (active && entry == 0 && jj < nslots) {
                    dpcs[warp][jj] = term;
                }
            }
            __syncwarp();
        }
        if (cnts[warp][lane] != 0) {
            const wide dpc = div_nearest_by(dpcs[warp][lane], cdiv[warp][lane]);
            dpcs[warp][lane] = dpc;
            weighted += (wide)w.ce[hg * w.slots + lane] * dpc;
        }
        const wide mean = rel(warp_sum(weighted), SHARE_BITS);
        // The comparison of a term `p` (its covector `dpk`): the face's.
        const auto compare = [&](wide p, wide dpk) -> wide { return rel(ln2 * rel(p * (dpk - mean), SHARE_BITS), MOVE_BITS); };
        // Pass B: δs over the pairs, in chunks of 32 into the warp's shared chunk, whose sum over the word is
        // read with the lanes over the span's entries (the probe role: `δs D ŵ_j`).
        wide sum = 0;
        // The temperature's covector (§15.10): `δT[h][kind] += release(δz S, 16)` over the row's sources and crowds,
        // each released alone and summed (an exact integer sum, the lanes' partials added over the warp).
        wide tacc = 0;
        // [the lead, November 21] The friction's covector, `−Σ δz ⌊log₂ d⌋` (a crowd's `δz` times its level), released once a row as the host's.
        wide facc = 0;
        // The covector's magnitude near and far (§16.20), where read.
        wide near_ds = 0, far_ds = 0;
        for (uint32_t k0 = 0; k0 < K; k0 += 32) {
            const uint32_t k = k0 + lane;
            const uint32_t j = k < K ? support_at(members, off, rcs[warp], ip, heard, k) : UINT32_MAX;
            int64_t dsv = 0;
            if (j != UINT32_MAX) {
                const wide dzj = compare((wide)e[j], dpr[j]);
                tacc += rel(dzj * (wide)sbr[j], FACE_BITS);
                facc -= dzj * (wide)octave(j > ip ? j - ip : ip - j);
                const wide dz = rel(temper * dzj, MATERIAL_BITS);
                if ((dz < 0 ? -dz : dz) >> min(w.dsbits, 63u) != 0) {
                    atomicOr(w.status, REFUSED_CARRIER);
                }
                dsv = (int64_t)dz;
                dsr[j] = dsv;
                const wide mag = dz < 0 ? -dz : dz;
                if ((j > ip ? j - ip : ip - j) < NEAR) {
                    near_ds += mag;
                } else {
                    far_ds += mag;
                }
            }
            dss[warp][lane] = dsv;
            stj[warp][lane] = j;
            stk[warp][lane] = k;
            __syncwarp();
            if (active) {
                int32_t *ws = rows_words + (uint64_t)warp * 16 * S;
                for (uint32_t half = 0; half < 32; half += 16) {
                    for (uint32_t jj = half + part; jj < half + 16; jj += parts) {
                        const uint32_t jx = stj[warp][jj];
                        if (jx != UINT32_MAX) {
                            __pipeline_memcpy_async(&ws[(jj - half) * S + entry], &words[(uint64_t)jx * S + entry], 4);
                        }
                    }
                    __pipeline_commit();
                    __pipeline_wait_prior(0);
                    for (uint32_t jj = half + part; jj < half + 16; jj += parts) {
                        const uint32_t jx = stj[warp][jj];
                        if (jx != UINT32_MAX) {
                            // [P54 step 4] `δs (D ŵ_j)`: the skin and the unit word on 32 bits (their product under `2^61`), then 64 by 64.
                            sum += mul64_128(dss[warp][jj], mul32((int64_t)skin_raw_hs(w, hs, m, g, srow + stk[warp][jj], jx > ip ? jx - ip : ip - jx), (int64_t)ws[(jj - half) * S + entry]));
                        }
                    }
                }
            }
            __syncwarp();
        }
        // The crowds' δs, then their share of the row's return and of the values' and the word's member
        // returns through the difference arrays.
        if (cnts[warp][lane] != 0) {
            const wide dzc = compare((wide)w.ce[hg * w.slots + lane], dpcs[warp][lane]);
            const uint32_t clo = crlo[warp][lane], chi = crhi[warp][lane], clv = crlv[warp][lane];
            const int64_t cs = crowd_base_narrow(w, h, w.pq + ((uint64_t)h * w.T + g) * S, swp + (uint64_t)clo * S, swp + (uint64_t)(chi + 1) * S, cnts[warp][lane], clv, g, clo > ip);
            tacc += rel(dzc * (wide)cs, FACE_BITS);
            facc -= dzc * (wide)clv;
            const wide dz = rel(temper * dzc, MATERIAL_BITS);
            if ((dz < 0 ? -dz : dz) >> min(w.dsbits, 63u) != 0) {
                atomicOr(w.status, REFUSED_CARRIER);
            }
            dsks[warp][lane] = (int64_t)dz;
            if (w.cds != nullptr) {
                w.cds[hg * w.slots + lane] = (int64_t)dz;
            }
            far_ds += dz < 0 ? -dz : dz;
        }
        if (w.dsshare != nullptr) {
            near_ds = warp_sum(near_ds);
            far_ds = warp_sum(far_ds);
            if (lane == 0) {
                add_wide(w.dsshare + 2 * h, near_ds);
                add_wide(w.dsshare + 2 * h + 1, far_ds);
            }
        }
        tacc = warp_sum(tacc);
        if (lane == 0 && tacc != 0) {
            // Into the temperature's own chart (§16.12): `δℓ = release(δT · release(T ln 2, 30), 24)`, the row's.
            add_wide(w.gcov + w.temper_at + 2 * h + (rcs[warp].open ? 1 : 0), temper_chain(w, temper, tacc));
        }
        if (w.friction_at != UINT64_MAX) {
            facc = warp_sum(facc);
            if (lane == 0 && facc != 0) {
                add_wide(w.gcov + w.friction_at + 2 * h + (rcs[warp].open ? 1 : 0), rel(facc, FACE_BITS));
            }
            // The gate's row covector at its receiver, `release(δψ_g, 16)` (`[t][H]`), which the gate's maps return after the heads.
            if (lane == 0 && w.gate_at != UINT64_MAX) {
                w.dfgate[g * w.H + h] = fit64(rel(facc, FACE_BITS), w.status);
            }
        }
        __syncwarp();
        if (active) {
            for (uint32_t jj = part; jj < nslots; jj += parts) {
                const uint64_t count = cnts[warp][jj];
                if (count == 0) {
                    continue;
                }
                const uint32_t lo = crlo[warp][jj], hi_ = crhi[warp][jj], lv = crlv[warp][jj];
                const wide d = crowd_skin_raw_hs(w, hs, m, g, lv, lo > ip);
                const wide dsk = dsks[warp][jj];
                const wide wsum = swp[(uint64_t)(hi_ + 1) * S + entry] - swp[(uint64_t)lo * S + entry];
                // [P54 step 4] Where the crowd's summed word is under `2^31`: `D W`, `D ŵ_i` and `D²` on 32 bits (under `2^61`), their
                // products by the covector, the count and `W` as 64 by 64; otherwise the wide forms.
                int32_t w32;
                wide bracket;
                if (narrow31(wsum, &w32)) {
                    sum += div_nearest_by(mul64_128(dsks[warp][jj], mul32((int64_t)d, w32)), cdiv[warp][jj]);
                    // The key's bracket released by the skin's bits once, its product by the covector checked.
                    bracket = rel((mul64_128(mul32((int64_t)d, w.pq[((uint64_t)h * w.T + g) * S + entry]), (int64_t)count) << g0) - mul64_128(mul32((int64_t)d, (int64_t)d), w32), g0);
                } else {
                    sum += div_nearest_by(dsk * d * wsum, cdiv[warp][jj]);
                    bracket = rel(((d * (wide)w.pq[((uint64_t)h * w.T + g) * S + entry] * (wide)count) << g0) - d * d * wsum, g0);
                }
                wide prod = 0;
                if (!mul_fits(dsk, bracket, &prod)) {
                    atomicOr(w.status, REFUSED_KEY);
                }
                const wide pw = div_nearest_by(prod, cdiv2[warp][jj]);
                // [P54 step 4] The carried covector `release(D δỹ, 30)` on 64 bits (`carry_d`, under `2^63`), its share's product unsigned by signed.
                const int64_t cy = still ? dyi[entry] : carry_d((uint64_t)crowd_skin_hs(w, hs, m, g, lv, lo > ip), dyi[entry]);
                const wide pv = div_nearest_by(mulu64_128(w.ce[hg * w.slots + jj], cy), cdiv[warp][jj]);
                // [realization; November 16] The crowd's four ring sums into the difference arrays at its two ends: the four low words first,
                // so their round trips stand together (the returned low word held 0.077 of the rows' stall samples when each waited alone).
                wide *const w0 = w.cw + (first + r + lo) * S + entry, *const w1 = w.cw + (first + r + hi_ + 1) * S + entry;
                wide *const v0 = w.cv + (first + r + lo) * S + entry, *const v1 = w.cv + (first + r + hi_ + 1) * S + entry;
                const unsigned long long ow0 = add_wide_low(w0, pw), ow1 = add_wide_low(w1, -pw);
                const unsigned long long ov0 = add_wide_low(v0, pv), ov1 = add_wide_low(v1, -pv);
                add_wide_high(w0, pw, ow0);
                add_wide_high(w1, -pw, ow1);
                add_wide_high(v0, pv, ov0);
                add_wide_high(v1, -pv, ov1);
            }
        }
        sum = parts_sum(active ? sum : 0, S, parts);
        if (lane < S) {
            const uint32_t mc = h * n + lane % n;
            const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
            const int64_t probe_role = fit64(rel(sum, CONTACT_BACK + g0), w.status);
            // The probe role goes to the probe chart's covector, the key role (the columns) to the key's (§16.19).
            w.dp[slot] = probe_role;
            dq[slot] = 0;
        }
        __syncwarp();
    }
}

// [definition; agent-inferred, November 1] **The word's column return and the values' over one head**
// (`Constitution::returned`, §15.2), one warp a source site `j` over its receivers (the support is directional:
// `j` is heard by its near field and, where `j` is definite, by every member of its class):
// `δw̃_j += release(Σ_i δs_ij ((D q_i) 2^g − D² q_j), 32 + 2g)` added to the rows' return in its framed
// chart slot (the key role of the lock), and `δṽ_j = release(Σ_i p_ij D δỹ_i, 63)`, the lanes over the
// span's entries (a lane an entry and a part of the receivers), `p_ij` and `δs_ij` read at the region
// block's dense address `[i][j]`.
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32) field_contact_columns(FieldWords w, uint32_t h, const int64_t *dyh, const int64_t *ds, int64_t *dq, int64_t *dv) {
    // [realization; November 16, the columns' source counters] A chunk of 32 receivers is located and its column entries `δs_ij` and
    // `p_ij` read at once, a lane a receiver, into the warp's shared rows, before the lanes over the span read them. Before, each pass of
    // the loop waited on a chain, the receiver's index and then its two column entries, and the line that adds `δs_ij` times the bracket
    // held 0.233 of the kernel's stall samples. Each part keeps its receivers and their order, so the sums are the same.
    __shared__ uint32_t cgi[CONTACT_ROWS][32];
    __shared__ int64_t cgd[CONTACT_ROWS][32];
    __shared__ uint64_t cge[CONTACT_ROWS][32];
    // [realization; the lead, November 21, the columns' source counters] The receiver's distance and its skins' support entry, formed once by the
    // lane that gathers the receiver: every lane of the part had formed them again behind the receiver's place, and the distance's line held 0.160
    // of the kernel's stall samples. The same integers in the same order.
    __shared__ uint32_t cgg[CONTACT_ROWS][32];
    __shared__ uint64_t cgs[CONTACT_ROWS][32];
    const uint32_t warp = threadIdx.x >> 5;
    const uint32_t lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n, classes = w.nclasses;
    const uint32_t parts = span_parts(S);
    const uint32_t entry = lane % S, part = lane / S, m = entry % n;
    const bool still = skinless(w, h);
    const uint32_t g0 = still ? 0 : MOVE_BITS;
    const bool paced_c = !still && paced_index(w, h) >= 0;
    const HeadSkin hs = head_skin(w, h);
    for (uint64_t g = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; g < w.T; g += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint32_t r = w.site_region[g];
        const uint32_t j = w.site_pos[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t c = w.cls[(uint64_t)h * w.T + g];
        const uint32_t *poff = w.poff + ((uint64_t)h * w.R + r) * (classes + 1);
        const uint32_t *pmem = w.pmem + ((uint64_t)h * w.T + first) * probe_stride(w);
        const uint32_t *olist = w.olist + w.ostart[r];
        // A source with no key is in no receiver's support (§16.20).
        const uint32_t K = keyed_site(w, g) ? receiver_len(off, poff, w.ostart[r + 1] - w.ostart[r], c, definite_site(w, g)) : 0;
        const uint64_t *e = w.e + (uint64_t)h * w.E + w.region_eoff[r] + j;
        const int64_t *dsc = ds + w.region_eoff[r] + j;
        const int64_t *words = w.qf + ((uint64_t)h * w.T + first) * S;
        const int64_t *dyr = dyh + ((uint64_t)h * w.T + first) * S;
        wide sk = 0, sv = 0;
        // The source's own word, read once for its receivers.
        const int64_t word_j = words[(uint64_t)j * S + entry];
        for (uint32_t k0 = 0; k0 < K; k0 += 32) {
            {
                const uint32_t k = k0 + lane;
                uint32_t iv = UINT32_MAX, gv = 0;
                int64_t dsv = 0;
                uint64_t ev = 0, sv_entry = 0;
                if (k < K) {
                    const uint32_t i = receiver_at(members, off, pmem, poff, olist, c, j, heard_of(w, r, sites), k, w.site_place ? w.site_place + first : nullptr, w.site_stretch ? w.site_stretch + first : nullptr, w.pn + (uint64_t)h * w.T + first, w.pcls + ((uint64_t)h * w.T + first) * probe_stride(w), probe_stride(w));
                    // [the known stream] A receiver before the source does not hear it (`support_at`): its row holds no entry for it.
                    if (i != UINT32_MAX && !(w.before && i < j) && !skipped_row(w, first + i)) {
                        const uint64_t at = (uint64_t)i * sites;
                        iv = i;
                        dsv = dsc[at];
                        ev = e[at];
                        // (the pair's distance by the receiver's place: an open place of a strand's second stream stands at its place)
                        const uint32_t ipl = place_of(w, first + i);
                        gv = j > ipl ? j - ipl : ipl - j;
                        // The pair's support entry in receiver `i`'s row (`support_entry`), where the clock's skins stand: read only on a paced head
                        // whose pace is not plain there, the one row that reads the store.
                        sv_entry = paced_c && paced_hs(w, hs, first + i) ? support_row(w, r, i) + support_entry(w, h, r, first, members, off, i, j) : 0;
                    }
                }
                cgi[warp][lane] = iv;
                cgd[warp][lane] = dsv;
                cge[warp][lane] = ev;
                cgg[warp][lane] = gv;
                cgs[warp][lane] = sv_entry;
            }
            __syncwarp();
            const uint32_t kn = K - k0 < 32 ? K - k0 : 32;
            for (uint32_t kk = part; part < parts && kk < kn; kk += parts) {
                const uint32_t i = cgi[warp][kk];
                if (i == UINT32_MAX) {
                    continue;
                }
                // [realization; November 16, the columns' source counters after the gather] The receiver's probe and its covector entry are
                // asked for as soon as the receiver is known, so their loads stand in flight while its skin is formed; the bracket's line,
                // which waited on the probe, held 0.255 of the kernel's stall samples. The same integers in the same order.
                const int64_t probe_i = w.pq[((uint64_t)h * w.T + first + i) * S + entry];
                const int64_t dy_i = dyr[(uint64_t)i * S + entry];
                const uint32_t gap = cgg[warp][kk];
                const uint64_t sentry = cgs[warp][kk];
                const wide dec = skin_raw_hs(w, hs, m, first + i, sentry, gap);
                // The key's bracket released by the skin's bits once (the probe's grain), then by the covector,
                // against the receiver's probe (§16.19).
                // [realization; November 16] The bracket on the words P54's bounds give: the skin (`D ≤ 2^30`) and the probe and the word
                // (32 bits each, `field_unit`) as one 32 by 32 product each, `D²` (under `2^61`) times the word as one 64 by 64, the
                // bracket under `2^92` released to under `2^63`, and the covector times it one 64 by 64; the share times the carried
                // value (under `2^63`) is its magnitude's product. The same integers as the 128 by 128 products they replace.
                const wide bracket = rel(((wide)mul32((int64_t)dec, probe_i) << g0) - mul64_128(mul32((int64_t)dec, (int64_t)dec), word_j), g0);
                sk += mul64_128(cgd[warp][kk], (int64_t)bracket);
                sv += mulu64_128(cge[warp][kk], (int64_t)carried_hs(w, hs, m, first + i, sentry, gap, dy_i));
            }
            __syncwarp();
        }
        sk = parts_sum(part < parts ? sk : 0, S, parts);
        sv = parts_sum(part < parts ? sv : 0, S, parts);
        if (lane < S) {
            const uint32_t mc = h * n + lane % n;
            const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
            dq[slot] = fit64((wide)dq[slot] + rel(sk, CONTACT_BACK + g0), w.status);
            dv[slot] = fit64(rel(sv, SHARE_BITS), w.status);
        }
    }
}

// The crowds' members' share (§14.10): the difference arrays `cv`, `cw` summed over the places (the
// host's `spread`), added at the definite sites only, each released as its own sum:
// `dv = fit64(dv + release(Σ cv, 63))`, `dq = fit64(dq + release(Σ cw, 32 + 2g))`. One thread an entry of
// the span and a region, each over its region's sites in order.
extern "C" __global__ void field_spread(FieldWords w, uint32_t h, int64_t *dq, int64_t *dv) {
    // A block a region: the span's entries across the block's threads, a thread's chunk of the region's sites
    // (`blockDim / span` chunks) summed, the chunks' sums scanned, and each chunk's prefix walked again to the
    // outputs. The prefix sums are exact integers (the ring `Z/2^128`), so any chunking gives the same bits.
    __shared__ wide psv[SPREAD_THREADS], psw[SPREAD_THREADS];
    const bool still = skinless(w, h);
    const uint32_t g0 = still ? 0 : MOVE_BITS;
    const uint32_t S = w.span;
    const uint32_t nchunk = blockDim.x / S;
    const uint32_t x = threadIdx.x % S, ck = threadIdx.x / S;
    const bool live = ck < nchunk;
    for (uint32_t r = blockIdx.x; r < w.R; r += gridDim.x) {
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const uint32_t len = (sites + nchunk - 1) / nchunk;
        const uint32_t lo = ck * len, hi = min(sites, lo + len);
        wide sv = 0, sw = 0;
        if (live) {
            for (uint32_t t = lo; t < hi; t++) {
                const uint64_t row = first + r + t;
                sv += w.cv[row * S + x];
                sw += w.cw[row * S + x];
            }
            psv[threadIdx.x] = sv;
            psw[threadIdx.x] = sw;
        }
        __syncthreads();
        if (live) {
            wide runv = 0, runw = 0;
            for (uint32_t c = 0; c < ck; c++) {
                runv += psv[c * S + x];
                runw += psw[c * S + x];
            }
            for (uint32_t t = lo; t < hi; t++) {
                const uint64_t row = first + r + t;
                runv += w.cv[row * S + x];
                runw += w.cw[row * S + x];
                if (definite_site(w, first + t)) {
                    const uint32_t m = h * w.n + x % w.n;
                    const uint64_t slot = (first + t) * w.M2 + (x < w.n ? m : w.M + m);
                    dq[slot] = fit64((wide)dq[slot] + rel(runw, CONTACT_BACK + g0), w.status);
                    dv[slot] = fit64((wide)dv[slot] + rel(runv, SHARE_BITS), w.status);
                }
            }
        }
        __syncthreads();
    }
}

// [measurement; agent-inferred, November 2] **A held read's rows by where their mass lies** (the host's
// `Constitution::held_rows`): one warp a head and an unresolved site, over a kept tick's shares at the dense address:
// the rows, the shares of the question group (a definite site before the region's answer start `qstart[r]`), of
// the near field's sources that are not definite, and of the rest (with the crowds'), and the question group's
// current `Σ release(p Σ_x |D ṽ_x|, 63)`; the question's far part (past the near field), and where its collision
// `C = Σ release(p², 63)` is positive the row's effective count `((Σ p)² >> 55) / C` on `2^(−8)` and the row counted.
// The nine sums of a cell `[tick · H + h]` are added to `acc` (exact integers), the ninth the near field's definite
// sources at or past the answer start (§16.31).
extern "C" __global__ void field_held_rows(FieldWords w, const uint32_t *qstart, uint32_t tick, wide *acc) {
    const uint32_t lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n;
    const uint64_t rows = (uint64_t)w.H * w.T;
    for (uint64_t hg = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hg < rows; hg += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        if (!w.unresolved[g]) {
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        const uint32_t question = qstart[r];
        const uint64_t *erow = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        const int64_t *values = w.vf + ((uint64_t)h * w.T + first) * S;
        wide q = 0, soft = 0, other = 0, cur = 0, far = 0, coll = 0, neard = 0;
        for (uint32_t j = lane; j < sites; j += 32) {
            const wide p = (wide)erow[j];
            if (p == 0) {
                continue;
            }
            const uint32_t gap = j > i ? j - i : i - j;
            const bool definite = definite_site(w, first + j);
            if (definite && j < question) {
                q += p;
                if (gap >= NEAR) {
                    far += p;
                    coll += rel(p * p, SHARE_BITS);
                }
                wide current = 0;
                for (uint32_t x = 0; x < S; x++) {
                    const wide v = carried_ij(w, h, x % n, g, first + j, gap, values[(uint64_t)j * S + x]);
                    current += v < 0 ? -v : v;
                }
                cur += rel(p * current, SHARE_BITS);
            } else if (gap < NEAR && !definite) {
                soft += p;
            } else if (gap < NEAR) {
                neard += p;
            } else {
                other += p;
            }
        }
        if (definite_site(w, g)) {
            for (uint32_t slot = lane; slot < crowd_slots(sites); slot += 32) {
                other += (wide)w.ce[hg * w.slots + slot];
            }
        }
        q = warp_sum(q);
        soft = warp_sum(soft);
        other = warp_sum(other);
        cur = warp_sum(cur);
        far = warp_sum(far);
        coll = warp_sum(coll);
        neard = warp_sum(neard);
        if (lane == 0) {
            wide *cell = acc + ((uint64_t)tick * w.H + h) * 9;
            add_wide(cell, 1);
            add_wide(cell + 1, q);
            add_wide(cell + 2, soft);
            add_wide(cell + 3, other);
            add_wide(cell + 4, cur);
            add_wide(cell + 5, far);
            if (coll > 0) {
                const uwide f = (uwide)far;
                add_wide(cell + 6, (wide)(((f * f) >> (SHARE_BITS - 8)) / (uwide)coll));
                add_wide(cell + 7, 1);
            }
            add_wide(cell + 8, neard);
        }
    }
}

// [measurement; agent-inferred, November 2] **A held answer row's current by where it comes from** (the host's
// `Constitution::row_currents`, §16.21): one warp a head and an unresolved site, over a kept tick's shares at the dense address:
// the framed current's part from the question past the near field (a definite site before `qstart[r]` at `|i − j| ≥
// NEAR`) and from the near field (every source at `|i − j| < NEAR`), each entry `Σ release(p D ṽ_j, 63)` over the head's
// `S` reals, and the row's largest share. `far[(h T + g) S + x]`, `near` alike, `top[h T + g]`.
#define ROW_CURRENT_SPAN 32
extern "C" __global__ void field_row_currents(FieldWords w, const uint32_t *qstart, wide *far, wide *near, wide *rest, uint64_t *top) {
    const uint32_t lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n;
    const uint64_t rows = (uint64_t)w.H * w.T;
    for (uint64_t hg = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hg < rows; hg += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        if (!w.unresolved[g] || S > ROW_CURRENT_SPAN) {
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        const uint32_t question = qstart[r];
        const uint64_t *erow = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        const int64_t *values = w.vf + ((uint64_t)h * w.T + first) * S;
        wide f[ROW_CURRENT_SPAN], m[ROW_CURRENT_SPAN], o[ROW_CURRENT_SPAN];
        for (uint32_t x = 0; x < S; x++) {
            f[x] = 0;
            m[x] = 0;
            o[x] = 0;
        }
        int64_t best = 0;
        for (uint32_t j = lane; j < sites; j += 32) {
            const wide p = (wide)erow[j];
            if (p == 0) {
                continue;
            }
            best = (int64_t)p > best ? (int64_t)p : best;
            const uint32_t gap = j > i ? j - i : i - j;
            const bool is_near = gap < NEAR;
            const bool is_far = !is_near && definite_site(w, first + j) && j < question;
            for (uint32_t x = 0; x < S; x++) {
                const wide v = rel(p * carried_ij(w, h, x % n, g, first + j, gap, values[(uint64_t)j * S + x]), SHARE_BITS);
                if (is_near) {
                    m[x] += v;
                } else if (is_far) {
                    f[x] += v;
                } else {
                    o[x] += v;
                }
            }
        }
        for (uint32_t x = 0; x < S; x++) {
            f[x] = warp_sum(f[x]);
            m[x] = warp_sum(m[x]);
            o[x] = warp_sum(o[x]);
        }
        best = warp_max_signed(best);
        if (lane == 0) {
            for (uint32_t x = 0; x < S; x++) {
                far[hg * S + x] = f[x];
                near[hg * S + x] = m[x];
                rest[hg * S + x] = o[x];
            }
            top[hg] = (uint64_t)best;
        }
    }
}

// Undo the frame on a chart's covector: `δq = conj(U) ⊙ δq̃` (`[t][2M]`).
extern "C" __global__ void field_unframe(FieldWords w, int64_t *chart) {
    const uint64_t cells = (uint64_t)w.T * w.M;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.M;
        const uint32_t m = c % w.M;
        wide ur, ui;
        frame_of(w, t, m / w.n, m % w.n, &ur, &ui);
        const wide gr = chart[t * w.M2 + m], gi = chart[t * w.M2 + w.M + m];
        chart[t * w.M2 + m] = fit64(rel(ur * gr + ui * gi, MOVE_BITS), w.status);
        chart[t * w.M2 + w.M + m] = fit64(rel(ur * gi - ui * gr, MOVE_BITS), w.status);
    }
}

// The host's refusal of an outer sum, region by region: `Σ_t max|y_t| max|x_t| ≥ 2^126` refused
// (`outer_sum`'s bound, read per region as the host reads each region's sum). One block a region.
template <typename X>
__device__ void outer_bound(const FieldWords &w, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, const X *x, uint64_t x_stride, uint32_t only_unresolved, const unsigned long long *maxima) {
    __shared__ uwide part[32];
    const uint32_t r = blockIdx.x;
    if (r >= w.R) {
        return;
    }
    // [realization; P61 item 4f] A cheap bound first: the region's sites times the outer pass's largest `y` and `x` (its `maxima`, read after
    // it) bound every term's sum, so where that product stands under `2^126` no partial can be refused and the region is not read again.
    if (maxima) {
        const uwide p = (uwide)maxima[0] * (uwide)maxima[1];
        const uwide n = (uwide)(w.region_off[r + 1] - w.region_off[r]);
        if (p == 0 || (p < ((uwide)1 << 126) && n <= (((uwide)1 << 126) - 1) / p)) {
            return;
        }
    }
    uwide bound = 0;
    bool over = false;
    for (uint64_t t = w.region_off[r] + threadIdx.x; t < w.region_off[r + 1]; t += blockDim.x) {
        if (only_unresolved && !w.unresolved[t]) {
            continue;
        }
        uint64_t ym = 0, xm = 0;
        for (uint32_t o = 0; o < rows; o++) {
            const uint64_t m = mag64(y[t * y_stride + o]);
            ym = m > ym ? m : ym;
        }
        for (uint32_t i = 0; i < cols; i++) {
            const uint64_t m = mag64((int64_t)x[t * x_stride + i]);
            xm = m > xm ? m : xm;
        }
        const uwide term = (uwide)ym * (uwide)xm;
        over = over || bound + term < bound || bound + term >= ((uwide)1 << 126);
        bound += term;
    }
    // Each thread's partial is below 2^126 unless it is over; the block's sum of 32 such is read in
    // the ring and compared, any partial over refusing.
    const uint32_t lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
    uwide v = bound;
    uint32_t flag = over ? 1u : 0u;
    for (int o = 16; o > 0; o >>= 1) {
        const uwide u = shfl_wide(v, o);
        flag |= __shfl_xor_sync(0xffffffffu, flag, o);
        flag |= (v + u < v) ? 1u : 0u;
        v += u;
    }
    if (lane == 0) {
        part[warp] = v;
        if (flag || v >= ((uwide)1 << 126)) {
            atomicOr(w.status, REFUSED_CARRIER);
        }
    }
    __syncthreads();
    if (threadIdx.x == 0) {
        uwide s = 0;
        for (uint32_t k = 0; k < (blockDim.x >> 5); k++) {
            if (s + part[k] < s || s + part[k] >= ((uwide)1 << 126)) {
                atomicOr(w.status, REFUSED_CARRIER);
            }
            s += part[k];
        }
    }
}

extern "C" __global__ void field_outer_bound_x32(FieldWords w, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, const int32_t *x, uint64_t x_stride, uint32_t only_unresolved, const unsigned long long *maxima) {
    outer_bound<int32_t>(w, rows, cols, y, y_stride, x, x_stride, only_unresolved, maxima);
}

extern "C" __global__ void field_outer_bound_x64(FieldWords w, uint32_t rows, uint32_t cols, const int64_t *y, uint64_t y_stride, const int64_t *x, uint64_t x_stride, uint32_t only_unresolved, const unsigned long long *maxima) {
    outer_bound<int64_t>(w, rows, cols, y, y_stride, x, x_stride, only_unresolved, maxima);
}

// An encoding's covector: each row's `Σ_t release(w_t dx_t, 16)` over the sites that opened on it,
// `w_t` the site's share of that row (`2^16` where it opened on the row itself, so the term is `dx_t`
// exactly; a carried site's shares of its mixture, `Constitution::opening_return`); `E`'s by their own class,
// `E₋`'s by the site before them, `E₊`'s by the site after; one launch each, `base` the encoding's
// offset), the entries sorted by row (`rows_sites`, `rows_shares`) and cut into segments of at most
// `OUTER_TILE` of one row (`segments`, each its row, first and end in `rows_sites`), one thread a
// segment and a column, its partial added by the ring's atomic step.
extern "C" __global__ void field_encoding(FieldWords w, wide *g, const int64_t *dx, const uint32_t *rows_sites, const uint32_t *rows_shares, const uint32_t *segments, uint32_t count, uint64_t base) {
    const uint64_t cells = (uint64_t)count * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t segment = c / w.D, i = c % w.D;
        const uint32_t row = segments[3 * segment];
        wide sum = 0;
        for (uint32_t k = segments[3 * segment + 1]; k < segments[3 * segment + 2]; k++) {
            sum += rel((wide)rows_shares[k] * (wide)dx[(uint64_t)rows_sites[k] * w.D + i], FACE_BITS);
        }
        if (sum != 0) {
            add_wide(g + base + (uint64_t)row * w.D + i, sum);
        }
    }
}

// [definition; agent-inferred, November 14, the ring record §4] **The mark's return at its sites** (the host's `Constitution::opening_return` at a site
// `Constitution::law_mark` holds), one thread a marked site `marked[k]` and a coordinate `i`. For each encoding `b` the site's row enters (its own opening
// at `t = s`; `before` at the next site's, `t = s + 1`, and `after` at the site's before it, `t = s − 1`, each within the site's region), with
// `dx_i` the covector at that opening: `a = release(α_b dx_i, 24)` is kept for the rows' return (`adx[b][k][i]`, `field_mark_rows`; zero where the
// row enters no opening), and the strength takes `dx_i Δ_(s,b,i)`, the raw product the outer sum accumulates. `a` is held in one 64-bit word and
// refused past it (`|α| < 2^31`: a covector word under `2^56` always fits). Each thread's three partials are summed over its warp and added by the
// ring's atomic step, any order the same 128 bits.
extern "C" __global__ void field_mark_back(FieldWords w, wide *g, const int64_t *dx, const uint32_t *marked, uint32_t count, int64_t *adx) {
    const uint64_t cells = (uint64_t)count * w.D;
    wide part[3] = {0, 0, 0};
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t k = c / w.D, i = c % w.D;
        const uint64_t s = marked[k];
        for (uint32_t b = 0; b < 3; b++) {
            const bool enters = b == 0 || (b == 1 ? s + 1 < w.T && w.site_pos[s + 1] > 0 : w.site_pos[s] > 0);
            int64_t a = 0;
            if (enters) {
                const uint64_t t = b == 0 ? s : (b == 1 ? s + 1 : s - 1);
                const uint64_t base = b == 0 ? w.enc : (b == 1 ? w.enc_before : w.enc_after);
                const int64_t d = dx[t * w.D + i];
                a = fit64(rel((wide)w.theta[w.mark_at + b] * (wide)d, MATERIAL_BITS), w.status);
                part[b] += (wide)d * (wide)mark_delta(w, base, s, i);
            }
            adx[((uint64_t)b * count + k) * w.D + i] = a;
        }
    }
    const uint32_t lane = threadIdx.x & 31;
    for (uint32_t b = 0; b < 3; b++) {
        const wide v = warp_sum(part[b]);
        if (lane == 0 && v != 0) {
            add_wide(g + w.mark_at + b, v);
        }
    }
}

// [definition; agent-inferred, November 14, the ring record §4] **The mark's return into the encodings' rows**: each class row
// `g[E_b(c)_i] += Σ_k release(w_(s_k, c) a_(b,k,i), 16)` (each term released before the integer sum, the host's order-free bits), and the open row
// `g[E_b(∗)_i] −= Σ_k a_(b,k,i)`: `field_encoding` gives the open row `dx_i` at each of these sites (its share `2^16`), so it takes `dx − a`, the
// host's one term. One thread an encoding, a row (the `A` class rows and the open row), a coordinate and a tile of 64 marked sites, as
// `field_tied_back_e`.
extern "C" __global__ void field_mark_rows(FieldWords w, wide *g, const uint32_t *marked, uint32_t count, const int64_t *adx) {
    const uint64_t entries = (uint64_t)(w.A + 1) * w.D;
    const uint64_t tiles = ((uint64_t)count + 63) / 64;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < 3 * entries * tiles; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t entry = c % entries, rest = c / entries;
        const uint64_t b = rest % 3, tile = rest / 3;
        const uint64_t row = entry / w.D, i = entry % w.D;
        const uint64_t from = tile * 64;
        const uint64_t to = from + 64 < count ? from + 64 : count;
        wide sum = 0;
        for (uint64_t k = from; k < to; k++) {
            const int64_t a = adx[(b * count + k) * w.D + i];
            if (a == 0) {
                continue;
            }
            if (row == w.A) {
                sum -= (wide)a;
            } else {
                const uint32_t share = w.mark_share[(uint64_t)marked[k] * w.A + row];
                if (share != 0) {
                    sum += rel((wide)share * (wide)a, FACE_BITS);
                }
            }
        }
        if (sum != 0) {
            const uint64_t base = b == 0 ? w.enc : (b == 1 ? w.enc_before : w.enc_after);
            add_wide(g + base + entry, sum);
        }
    }
}

// [realization; agent-inferred, November 14, G180] **One return's covector taken `times` times into the covector**: `g_i += src_i` repeated, the
// host's integer sum of that many equal returns (the opening's comparison, which each of a field's two reads returns with the same bits, formed
// once on the card). One thread an entry; the stream orders it after every kernel that wrote `src` or `g`.
extern "C" __global__ void field_wide_add(wide *g, const wide *src, uint64_t count, uint32_t times) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < count; c += (uint64_t)gridDim.x * blockDim.x) {
        wide v = g[c];
        for (uint32_t k = 0; k < times; k++) {
            v += src[c];
        }
        g[c] = v;
    }
}

// -------------------------------------------------------------------------------------------
// the turned heads' own clocks (§16, Law 1)

// The head of pace index `p` (the inverse of `paced_index`).
__device__ __forceinline__ uint32_t paced_head(const FieldWords &w, uint32_t p) {
    const uint32_t per = w.frames - w.still;
    return (p / per) * w.frames + w.still + p % per;
}

// A turned slot's rate of turn `b = 2π/n` on `2^(−30)` (the host's `Constitution::turn_rate`).
__device__ __forceinline__ wide turn_rate_dev(const FieldWords &w, uint32_t slot) {
    const wide pi = (wide)(((uwide)w.pi_hi << 64) | (uwide)w.pi_lo);
    return rel(div_nearest(2 * pi, (wide)w.ring_n[slot]), FACE_BITS);
}

// `release(b (a_i z_r − a_r z_i), 46)`: the turn's covector (the host's `turned_back`).
__device__ __forceinline__ wide turned_back_dev(const FieldWords &w, wide b, wide ar, wide ai, wide zr, wide zi) {
    wide x = 0, y = 0, cross = 0, out = 0;
    if (!mul_fits(ai, zr, &x) || !mul_fits(ar, zi, &y)) {
        atomicOr(w.status, REFUSED_CARRIER);
    }
    cross = x - y;
    if (!mul_fits(b, cross, &out)) {
        atomicOr(w.status, REFUSED_CARRIER);
    }
    return rel(out, MOVE_BITS + FACE_BITS);
}

// The skin's covector on the variation, `release(release(release(E D, 30) b, 30), 16)` (the host's `skin_back`).
__device__ __forceinline__ wide skin_back_dev(const FieldWords &w, wide b, wide decay, wide e) {
    wide x = 0, y = 0;
    if (!mul_fits(e, decay, &x)) {
        atomicOr(w.status, REFUSED_CARRIER);
    }
    if (!mul_fits(rel(x, MOVE_BITS), b, &y)) {
        atomicOr(w.status, REFUSED_CARRIER);
    }
    return rel(rel(y, MOVE_BITS), 16);
}

// [definition; theory, November 13, P55 step 5] **The skin's covector on the words its bounds prove** (`skin_back_dev`'s integers, every bit kept):
// `release(release(release(E D, 30) b, 30), 16)` with plain products. In the skin's return `E` is a value plus a lock, each a release by 63 of a
// product `mul_fits` admitted (under `2^127`, or zero where it refused), so `|E| ≤ 2^65`; a skin `D ≤ 2^30` (`skin_word` refuses past it, a decay is
// at most one); a turn rate `|b| = release(2π/n, 16) < 2^33` (π on `2^(−46)`). So `|E D| ≤ 2^95` and `|release(E D, 30) b| < 2^98`: neither of
// `skin_back_dev`'s checks can refuse, and the plain products are its integers.
__device__ __forceinline__ wide skin_back_proved(wide b, wide decay, wide e) {
    return rel(rel(rel(e * decay, MOVE_BITS) * b, MOVE_BITS), 16);
}

// A site's rate on paced head `p`'s class sheet (§16.16, the host's `Constitution::paces`): its own class's entry (zero at a
// silent open site, §16.28), or its carried shares' mixture `release(Σ_a w_a c_p[a], 16)`.
__device__ __forceinline__ wide pace_rate(const FieldWords &w, uint32_t p, uint64_t s) {
    const uint64_t base = w.pace_at + (uint64_t)p * (w.A + 1);
    const uint32_t from = w.mix_off[s], to = w.mix_off[s + 1];
    if (from == to) {
        if (w.unresolved[s]) {
            // A depth ring takes no blank face: a silent site runs at rate zero every tick.
            return w.blank_rate && !depth_head(w, paced_head(w, p)) ? (wide)w.blank_rate[(uint64_t)p * w.T + s] : 0;
        }
        return (wide)w.theta[base + row_of(w, s)];
    }
    wide sum = 0;
    for (uint32_t k = from; k < to; k++) {
        sum += (wide)w.mix_share[k] * (wide)w.theta[base + w.mix_class[k]];
    }
    return rel(sum, FACE_BITS);
}

// [the lead, November 25] A site's fade rate on paced head `p` (the host's `Constitution::paces_with` where the classes fade at their own
// rates): its class's entry of the fade row, a carried face's mixture `release(Σ_a w_a ρ_p[a], 16)`, zero at a silent site (whose fade is
// the turn's) and where the classes do not fade at their own rates.
__device__ __forceinline__ wide fade_rate_dev(const FieldWords &w, uint32_t p, uint64_t s) {
    if (w.fade_rate_at == UINT64_MAX) {
        return 0;
    }
    const uint64_t base = w.fade_rate_at + (uint64_t)p * (w.A + 1);
    const uint32_t from = w.mix_off[s], to = w.mix_off[s + 1];
    if (from == to) {
        return w.unresolved[s] ? (wide)0 : (wide)w.theta[base + row_of(w, s)];
    }
    wide sum = 0;
    for (uint32_t k = from; k < to; k++) {
        sum += (wide)w.mix_share[k] * (wide)w.theta[base + w.mix_class[k]];
    }
    return rel(sum, FACE_BITS);
}

// A blank's share of class `a` in the face it was read from (the host's `shares`): `⌊(m_a 2^16 + T/2) / T⌋`, zero where
// the face has no mass.
__device__ __forceinline__ uwide blank_share(const FieldWords &w, uint64_t s, uint32_t a) {
    const uwide total = w.blank_totals[s];
    return total == 0 ? 0 : (((uwide)w.blank_masses[s * w.A + a] << FACE_BITS) + total / 2) / total;
}

// [definition; agent-inferred, November 5, §16.44] **A blank's clock returns through its face** (the host's
// `Constitution::blank_return`): at a silent open site `δz_b 2^30 = Σ_p rel(δκ_p · u_{p,b} · ln 2, 24)` with
// `u_{p,b} = ⌊m_b (c_p[b] − ⌊Σ_a m_a c_p[a] / T⌉) / T⌉`, the face's masses `m` and total `T` its clock read; zero elsewhere.
// [realization; November 15, the engine audit's finding 5] One block a site: the mean `⌊Σ_a m_a c_p[a] / T⌉`, which no class `b` changes, is
// the block's integer sum once a paced head, where every class had formed it again; then one thread a class, its heads in order. The
// sums are integer sums, so the bits are the one-thread-a-class form's. Launched with `BLANK_DZ_THREADS` threads a block.
// [realization; November 16, the blank covector's nonzero share] Each site is also marked live (`live_at[s] = 1`) where any class's `δz`
// is nonzero: on 48 returns of lap 54's sections 0.140 of the sites the face's sums walked carried a nonzero term
// (`field_blank_live_scan` lists them).
#define BLANK_DZ_THREADS 256
#define BLANK_DZ_PACED 8
extern "C" __global__ void __launch_bounds__(BLANK_DZ_THREADS) field_blank_dz(FieldWords w, const wide *dkappa, wide *dz, uint8_t *live_at) {
    __shared__ wide red[BLANK_DZ_THREADS];
    __shared__ wide mean_s[BLANK_DZ_PACED];
    const uint32_t tid = threadIdx.x, nt = blockDim.x;
    const wide ln2 = ln2_of(w);
    if (w.paced > BLANK_DZ_PACED) {
        if (blockIdx.x == 0 && tid == 0) {
            atomicOr(w.status, REFUSED_CARRIER);
        }
        return;
    }
    for (uint64_t s = blockIdx.x; s < w.T; s += gridDim.x) {
        if (!w.unresolved[s] || w.mix_off[s] != w.mix_off[s + 1] || w.blank_totals[s] == 0) {
            for (uint32_t b = tid; b < w.A; b += nt) {
                dz[s * w.A + b] = 0;
            }
            if (tid == 0) {
                live_at[s] = 0;
            }
            continue;
        }
        const wide total = (wide)w.blank_totals[s];
        for (uint32_t p = 0; p < w.paced; p++) {
            const wide dk = dkappa[(uint64_t)p * w.T + s];
            if (dk == 0 || depth_head(w, paced_head(w, p))) {
                continue;
            }
            const uint64_t base = w.pace_at + (uint64_t)p * (w.A + 1);
            wide part = 0;
            for (uint32_t a = tid; a < w.A; a += nt) {
                part += (wide)w.blank_masses[s * w.A + a] * (wide)w.theta[base + a];
            }
            red[tid] = part;
            __syncthreads();
            for (uint32_t half = nt / 2; half > 0; half >>= 1) {
                if (tid < half) {
                    red[tid] += red[tid + half];
                }
                __syncthreads();
            }
            if (tid == 0) {
                mean_s[p] = div_nearest(red[0], total);
            }
            __syncthreads();
        }
        bool nonzero = false;
        for (uint32_t b = tid; b < w.A; b += nt) {
            wide out = 0;
            for (uint32_t p = 0; p < w.paced; p++) {
                const wide dk = dkappa[(uint64_t)p * w.T + s];
                if (dk == 0 || depth_head(w, paced_head(w, p))) {
                    continue;
                }
                const uint64_t base = w.pace_at + (uint64_t)p * (w.A + 1);
                const wide u = div_nearest((wide)w.blank_masses[s * w.A + b] * ((wide)w.theta[base + b] - mean_s[p]), total);
                wide x = 0, y = 0;
                if (!mul_fits(dk, u, &x) || !mul_fits(x, ln2, &y)) {
                    atomicOr(w.status, REFUSED_CARRIER);
                }
                out += rel(y, PACE_BITS);
            }
            dz[s * w.A + b] = out;
            nonzero |= out != 0;
        }
        const bool any = __syncthreads_or(nonzero);
        if (tid == 0) {
            live_at[s] = any ? 1 : 0;
        }
    }
}

// [realization; November 16, the theory thread's 08:01 UTC note] **The live sites in ascending order**: one block, each thread a
// contiguous run of the batch's sites, its count of live sites scanned across the block, then its live sites written at its offset,
// so the list is the same on every schedule and neighbouring threads of its readers read neighbouring sites. `*nlive` is the count.
#define BLANK_SCAN_THREADS 1024
extern "C" __global__ void __launch_bounds__(BLANK_SCAN_THREADS) field_blank_live_scan(FieldWords w, const uint8_t *live_at, uint32_t *live, uint32_t *nlive) {
    __shared__ uint32_t part[BLANK_SCAN_THREADS];
    const uint32_t tid = threadIdx.x, nt = blockDim.x;
    const uint64_t run = ((uint64_t)w.T + nt - 1) / nt;
    const uint64_t lo = (uint64_t)tid * run < w.T ? (uint64_t)tid * run : w.T;
    const uint64_t hi = lo + run < w.T ? lo + run : w.T;
    uint32_t count = 0;
    for (uint64_t t = lo; t < hi; t++) {
        count += live_at[t];
    }
    part[tid] = count;
    __syncthreads();
    for (uint32_t off = 1; off < nt; off <<= 1) {
        const uint32_t v = tid >= off ? part[tid - off] : 0;
        __syncthreads();
        part[tid] += v;
        __syncthreads();
    }
    uint32_t at = part[tid] - count;
    for (uint64_t t = lo; t < hi; t++) {
        if (live_at[t]) {
            live[at++] = (uint32_t)t;
        }
    }
    if (tid == nt - 1) {
        *nlive = part[nt - 1];
    }
}

// [realization; November 16, the theory thread's 08:01 UTC note] The live sites a thread of a blank's outer sums walks. The tiles are as
// many as `entries` threads a tile fit in `want`, the entry's resident threads on the card (its multiprocessors times the blocks of the
// entry each holds, as the driver reads its occupancy), and the tile covers the `n` live sites in that many: so every thread walks one
// tile and the launch stands one tile long. [realization; November 16, 08:50 UTC] The tile was first the fewest sites that let the cells
// cover `want`, and the ceiling on the tiles then put up to `entries − 1` cells past `want`, whose threads walked a second, shorter tile
// while the rest had finished (warps active 58 to 60% where 40 of 48 stand). Each term is released before it enters the sum, and the
// partials meet in integer adds, so the tile changes no bit.
__device__ __forceinline__ uint64_t blank_live_tile(uint64_t entries, uint64_t n, uint64_t want) {
    const uint64_t tiles = entries > 0 && want / entries > 0 ? want / entries : 1;
    const uint64_t tile = (n + tiles - 1) / tiles;
    return tile > 0 ? tile : 1;
}

// The encoding's bias and rows from a blank's face covector (held `2^30` finer): `δc_b += Σ_t rel(δz_b, 30)`,
// `δE(b)_i += Σ_t rel(δz_b y_i, 46)` over the silent sites, one thread an entry and a tile of the live sites (a site whose `δz` is zero in
// every class adds nothing). [realization; November 16] A zero term adds zero, so the walk reads four sites' operands before it forms
// their four terms, with no test of each: the loads of a step no longer wait on the one before.
extern "C" __global__ void field_blank_bias_enc(FieldWords w, wide *g, uint64_t enc, uint64_t bias, const wide *dz, const int64_t *y, const uint32_t *live, const uint32_t *nlive, uint64_t want) {
    const uint64_t entries = (uint64_t)w.A * (w.D + 1);
    const uint64_t n = *nlive;
    const uint64_t span = blank_live_tile(entries, n, want);
    const uint64_t tiles = (n + span - 1) / span;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < entries * tiles; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t entry = c % entries, tile = c / entries;
        const uint64_t b = entry / (w.D + 1), i = entry % (w.D + 1);
        const uint64_t from = tile * span;
        const uint64_t to = from + span < n ? from + span : n;
        wide sum = 0;
        uint64_t k = from;
        if (i == w.D) {
            for (; k + 4 <= to; k += 4) {
                const wide d0 = dz[(uint64_t)live[k] * w.A + b], d1 = dz[(uint64_t)live[k + 1] * w.A + b];
                const wide d2 = dz[(uint64_t)live[k + 2] * w.A + b], d3 = dz[(uint64_t)live[k + 3] * w.A + b];
                sum += rel(d0, 30) + rel(d1, 30) + rel(d2, 30) + rel(d3, 30);
            }
            for (; k < to; k++) {
                sum += rel(dz[(uint64_t)live[k] * w.A + b], 30);
            }
        } else {
            for (; k + 4 <= to; k += 4) {
                const uint64_t t0 = live[k], t1 = live[k + 1], t2 = live[k + 2], t3 = live[k + 3];
                const wide d0 = dz[t0 * w.A + b], d1 = dz[t1 * w.A + b], d2 = dz[t2 * w.A + b], d3 = dz[t3 * w.A + b];
                const int64_t y0 = y[t0 * w.D + i], y1 = y[t1 * w.D + i], y2 = y[t2 * w.D + i], y3 = y[t3 * w.D + i];
                sum += rel(d0 * (wide)y0, FACE_BITS + 30) + rel(d1 * (wide)y1, FACE_BITS + 30) + rel(d2 * (wide)y2, FACE_BITS + 30) + rel(d3 * (wide)y3, FACE_BITS + 30);
            }
            for (; k < to; k++) {
                const uint64_t t = live[k];
                sum += rel(dz[t * w.A + b] * (wide)y[t * w.D + i], FACE_BITS + 30);
            }
        }
        if (sum != 0) {
            add_wide(g + (i == w.D ? bias + b : enc + b * w.D + i), sum);
        }
    }
}

// The lift's covector from a blank's face covector, held `2^16` finer: `δy_i = rel(Σ_b δz_b E(b)_i, 30)` at a silent
// site, zero elsewhere.
// [realization; November 16] A site whose `δz` is zero in every class (`live_at[t] = 0`) has `δy = 0` with no walk of its classes.
extern "C" __global__ void field_blank_dy(FieldWords w, uint64_t enc, const wide *dz, int64_t *dy, const uint8_t *live_at) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, i = c % w.D;
        if (!live_at[t]) {
            dy[c] = 0;
            continue;
        }
        wide sum = 0;
        for (uint32_t b = 0; b < w.A; b++) {
            const wide d = dz[t * w.A + b];
            if (d != 0) {
                wide x = 0;
                // [realization; November 16, the next kernels' source counters] The weight is a 32-bit word, so the checked product is
                // formed 64 by 128 (`mul_fits_w64`) with no count of either operand's bits (`wide_bits` and `mul_fits` held 0.20 of this
                // kernel's instructions): the same product where it fits and the same refusal where it does not.
                const int32_t e = w.theta[enc + (uint64_t)b * w.D + i];
                if (!mul_fits_w64(mag64((int64_t)e), e < 0, d, &x)) {
                    atomicOr(w.status, REFUSED_CARRIER);
                }
                sum += x;
            }
        }
        dy[c] = fit64(rel(sum, 30), w.status);
    }
}

// The lift's bias and the read matrix from a blank's lift covector (held `2^16` finer): `δb_i += Σ_t rel(δy_i, 16)`,
// `δR_(i,j) += Σ_t rel(δy_i r̂_j, 16)`, one thread an entry and a tile of the live sites (`δy` is zero at every other site), four sites'
// operands read before their four terms (a zero term adds zero).
extern "C" __global__ void field_blank_lift_read(FieldWords w, wide *g, uint64_t read, uint64_t bias, const int64_t *dy, const int32_t *r, const uint32_t *live, const uint32_t *nlive, uint64_t want) {
    const uint64_t entries = (uint64_t)w.D * (w.D + 1);
    const uint64_t n = *nlive;
    const uint64_t span = blank_live_tile(entries, n, want);
    const uint64_t tiles = (n + span - 1) / span;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < entries * tiles; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t entry = c % entries, tile = c / entries;
        const uint64_t i = entry / (w.D + 1), j = entry % (w.D + 1);
        const uint64_t from = tile * span;
        const uint64_t to = from + span < n ? from + span : n;
        wide sum = 0;
        uint64_t k = from;
        if (j == w.D) {
            for (; k + 4 <= to; k += 4) {
                const int64_t d0 = dy[(uint64_t)live[k] * w.D + i], d1 = dy[(uint64_t)live[k + 1] * w.D + i];
                const int64_t d2 = dy[(uint64_t)live[k + 2] * w.D + i], d3 = dy[(uint64_t)live[k + 3] * w.D + i];
                sum += rel((wide)d0, FACE_BITS) + rel((wide)d1, FACE_BITS) + rel((wide)d2, FACE_BITS) + rel((wide)d3, FACE_BITS);
            }
            for (; k < to; k++) {
                sum += rel((wide)dy[(uint64_t)live[k] * w.D + i], FACE_BITS);
            }
        } else {
            for (; k + 4 <= to; k += 4) {
                const uint64_t t0 = live[k], t1 = live[k + 1], t2 = live[k + 2], t3 = live[k + 3];
                const int64_t d0 = dy[t0 * w.D + i], d1 = dy[t1 * w.D + i], d2 = dy[t2 * w.D + i], d3 = dy[t3 * w.D + i];
                const int32_t r0 = r[t0 * w.D + j], r1 = r[t1 * w.D + j], r2 = r[t2 * w.D + j], r3 = r[t3 * w.D + j];
                sum += rel((wide)d0 * (wide)r0, FACE_BITS) + rel((wide)d1 * (wide)r1, FACE_BITS) + rel((wide)d2 * (wide)r2, FACE_BITS) + rel((wide)d3 * (wide)r3, FACE_BITS);
            }
            for (; k < to; k++) {
                const uint64_t t = live[k];
                sum += rel((wide)dy[t * w.D + i] * (wide)r[t * w.D + j], FACE_BITS);
            }
        }
        if (sum != 0) {
            add_wide(g + (j == w.D ? bias + i : read + i * w.D + j), sum);
        }
    }
}

// The state's covector at a silent site takes the blank's return, released from its `2^16` finer hold: `dx += rel(back, 16)`.
extern "C" __global__ void field_blank_dx(FieldWords w, const int64_t *back, int64_t *dx) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D;
        if (!w.unresolved[t] || w.mix_off[t] != w.mix_off[t + 1]) {
            continue;
        }
        dx[c] = fit64((wide)dx[c] + rel((wide)back[c], FACE_BITS), w.status);
    }
}

// [definition; agent-inferred, November 4, §16.44] **A blank place's expected duration** (the host's `Constitution::paces_with`),
// one thread a paced head and a site: at a silent open site (unresolved, no carried mixture) `rel(Σ_a w_a c_p[a], 16)` with
// `w_a` the shares of the face the tick before read there, the rate its clock runs it at less one; zero elsewhere.
extern "C" __global__ void field_blank_rates(FieldWords w, int64_t *rates) {
    const uint64_t cells = (uint64_t)w.paced * w.T;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t p = c / w.T;
        const uint64_t s = c % w.T;
        if (!w.unresolved[s] || w.mix_off[s] != w.mix_off[s + 1]) {
            rates[c] = 0;
            continue;
        }
        const uint64_t base = w.pace_at + (uint64_t)p * (w.A + 1);
        wide sum = 0;
        for (uint32_t a = 0; a < w.A; a++) {
            sum += (wide)blank_share(w, s, a) * (wide)w.theta[base + a];
        }
        rates[c] = fit64(rel(sum, FACE_BITS), w.status);
    }
}

// A silent open site (§16.28, the host's `Constitution::silent`): unresolved, with no carried mixture.
__device__ __forceinline__ bool silent_at(const FieldWords &w, uint64_t s) {
    return w.unresolved[s] && w.mix_off[s] == w.mix_off[s + 1];
}

// [§16.47] A region's silent stretch past its last arrival (the host's `Constitution::silent_stretch`): the first silent place
// past its last site that is not silent, zero where every site is silent, the region's length where the last is not.
__device__ __forceinline__ uint32_t silent_stretch(const FieldWords &w, uint64_t first, uint32_t sites) {
    for (uint32_t t = sites; t-- > 0;) {
        if (!silent_at(w, first + t)) {
            return t + 1;
        }
    }
    return 0;
}

// [definition; agent-inferred, November 2] **The turned heads' clocks over each region** (the host's `Constitution::paces`): on the
// class sheet `κ = 2^24 + c_p[u_t]` (§16.16), `τ`, `σ` the exact prefix sums from zero at the region's first site, and whether every
// rate is one (`plain`). Past the region's last arrival every place runs at the first silent place's rate (§16.47, one passage).
// [realization; November 15, Brandon 15:19 "40 minutes a lap is a lot"] One block a paced head and region: each thread forms its site's
// rate, which never reads the clock, and `τ` and `σ` are the block's inclusive scans of the rates past the first site, in tiles of the
// block carried from one to the next. They are integer sums, so any order gives the bits the one-thread walk gave. Launched with
// `PACE_SCAN_THREADS` threads a block.
#define PACE_SCAN_THREADS 256
extern "C" __global__ void __launch_bounds__(PACE_SCAN_THREADS) field_paces(FieldWords w) {
    __shared__ wide sc[PACE_SCAN_THREADS], sv[PACE_SCAN_THREADS];
    __shared__ uint32_t stretch_s;
    __shared__ int plain_s;
    const uint32_t tid = threadIdx.x, nt = blockDim.x;
    const uint64_t cells = (uint64_t)w.paced * w.R;
    for (uint64_t c = blockIdx.x; c < cells; c += gridDim.x) {
        const uint32_t p = c / w.R, r = c % w.R;
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        if (tid == 0) {
            stretch_s = w.per_blank ? sites : silent_stretch(w, first, sites);
            plain_s = 1;
        }
        __syncthreads();
        const uint32_t stretch = stretch_s;
        // A depth ring's rate is its located increment alone (base zero).
        const wide one = depth_head(w, paced_head(w, p)) ? (wide)0 : (wide)1 << PACE_BITS;
        wide carry_c = 0, carry_v = 0;
        for (uint32_t base = 0; base < sites; base += nt) {
            const uint32_t t = base + tid;
            wide k = 0, kc = 0, kv = 0;
            if (t < sites) {
                k = one + pace_rate(w, p, first + (t > stretch && !w.bare_stretch ? stretch : t));
                // [the lead, November 25] The skin clock's step `κ + ρ` where the classes fade at their own rates (zero at a silent site, and
                // every site past the stretch is silent).
                const wide ks = k + fade_rate_dev(w, p, first + t);
                if (t > 0) {
                    kc = k;
                    kv = ks < 0 ? -ks : ks;
                }
                if (k != one || ks != k) {
                    plain_s = 0;
                }
            }
            sc[tid] = kc;
            sv[tid] = kv;
            __syncthreads();
            for (uint32_t off = 1; off < nt; off <<= 1) {
                const wide ac = tid >= off ? sc[tid - off] : (wide)0, av = tid >= off ? sv[tid - off] : (wide)0;
                __syncthreads();
                sc[tid] += ac;
                sv[tid] += av;
                __syncthreads();
            }
            if (t < sites) {
                const uint64_t at = (uint64_t)p * w.T + first + t;
                w.kappa[at] = fit64(k, w.status);
                w.tau[at] = fit64(carry_c + sc[tid], w.status);
                w.sigma[at] = fit64(carry_v + sv[tid], w.status);
            }
            carry_c += sc[nt - 1];
            carry_v += sv[nt - 1];
            __syncthreads();
        }
        if (tid == 0) {
            w.plain[(uint64_t)p * w.R + r] = plain_s ? 1 : 0;
        }
        __syncthreads();
    }
}

// [definition; theory, November 11 06:02 UTC, step S on its own grid; a realization only, every bit kept] **The skin's site addresses**, one
// cell a (paced head `p`, mode `l`, site `g`), launched directly after `field_paces`: `2π σ = q k + r` with `0 ≤ r < k`, `k` the slot's
// `skin_k`, three words at `saddr[3 ((p n + l) T + g)]` (`q` through `fit64`, then `r`'s low and high 64 bits). `σ` is read as `field_paces`
// stored it; where the status is clean the stored `σ` is the variation itself, so `q` and `r` are the integers step S wrote inside
// `field_paces`, where `n` divisions of 128 bits a site ran in one thread a paced head and region over its sites in order. The sites are
// `[region_off[0], region_off[R])`, the union of the regions `[region_off[r], region_off[r + 1])` that `field_paces` walks (its offsets are a
// prefix, so the union is that one interval): no cell is written, and no status raised, at a site no region holds.
extern "C" __global__ void field_skin_addresses(FieldWords w) {
    const uint64_t first = w.region_off[0];
    const uint64_t span = (uint64_t)w.region_off[w.R] - first;
    const uint64_t cells = (uint64_t)w.paced * w.n * span;
    const wide pi = (wide)(((uwide)w.pi_hi << 64) | (uwide)w.pi_lo);
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = first + c % span;
        const uint32_t l = (uint32_t)((c / span) % w.n);
        const uint32_t p = (uint32_t)(c / (span * w.n));
        const uint32_t hrel = paced_head(w, p) % w.frames - w.still;
        const wide k = skin_k(w, l * (w.frames - w.still) + hrel);
        if (k <= 0) {
            continue;
        }
        const wide x = 2 * pi * (wide)w.sigma[(uint64_t)p * w.T + g];
        const wide q = x / k, r = x - q * k;
        const uint64_t a = 3 * (((uint64_t)p * w.n + l) * w.T + g);
        w.saddr[a] = fit64(q, w.status);
        w.saddr[a + 1] = (int64_t)(uint64_t)((uwide)r);
        w.saddr[a + 2] = (int64_t)(uint64_t)((uwide)r >> 64);
    }
}

// Each paced head's frames at its clock `[p][t][n]` (`turn_dev`), where its pace is not plain over the region.
extern "C" __global__ void field_pframes(FieldWords w) {
    const uint64_t cells = (uint64_t)w.paced * w.T * w.n;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t l = c % w.n;
        const uint64_t g = (c / w.n) % w.T;
        const uint32_t p = c / ((uint64_t)w.n * w.T);
        const uint32_t h = paced_head(w, p);
        if (w.plain[(uint64_t)p * w.R + w.site_region[g]] && !depth_head(w, h)) {
            continue;
        }
        const uint32_t slot = l * (w.frames - w.still) + h % w.frames - w.still;
        wide re, im;
        turn_dev(w, slot, (wide)w.tau[(uint64_t)p * w.T + g], &re, &im);
        w.pframe[2 * c] = (int64_t)re;
        w.pframe[2 * c + 1] = (int64_t)im;
    }
}

// A moment mode's view of a region (§16): its pace index, slot, the frames' column, and whether the region's pace is
// plain (the byte place, the resident ring).
struct PacedMode {
    int32_t p;
    uint32_t slot, l;
    bool plain;
};

__device__ __forceinline__ PacedMode paced_mode(const FieldWords &w, uint32_t cm, uint32_t r) {
    PacedMode pm;
    // A depth ring's mode (the map's top bit) is read as a plain one; its moment is discarded and its covector zero.
    const bool dead = cm >> 31;
    cm &= 0x7FFFFFFFu;
    const uint32_t h = cm / w.n;
    pm.l = cm % w.n;
    pm.p = paced_index(w, h);
    pm.slot = pm.l * (w.frames - w.still) + h % w.frames - w.still;
    pm.plain = pm.p < 0 || dead || w.plain[(uint64_t)pm.p * w.R + r] != 0;
    return pm;
}

// `ζ^(τ_g)`: the paced frame (the resident ring at the byte place where plain).
__device__ __forceinline__ MomentGauss paced_absolute(const FieldWords &w, const MomentWords &mw, const PacedMode &pm, uint64_t g) {
    if (pm.plain) {
        return moment_absolute(mw.ring, mw.n, w.site_pos[g]);
    }
    const uint64_t at = ((uint64_t)pm.p * w.T + g) * w.n + pm.l;
    return mg_make((wide)w.pframe[2 * at], (wide)w.pframe[2 * at + 1]);
}

// `ζ^(τ_k − τ_t)` (`Law::phase`, paced).
__device__ __forceinline__ MomentGauss paced_phase(const FieldWords &w, const PacedMode &pm, uint64_t gt, uint64_t gk) {
    wide re, im;
    turn_dev(w, pm.slot, (wide)w.tau[(uint64_t)pm.p * w.T + gk] - (wide)w.tau[(uint64_t)pm.p * w.T + gt], &re, &im);
    return mg_make(re, im);
}

// `e^(−2π|σ_t − σ_k|/n)` (`Law::between`, paced).
__device__ __forceinline__ wide paced_between(const FieldWords &w, const PacedMode &pm, uint64_t gt, uint64_t gk) {
    return skin_pair(w, pm.slot, pm.l, pm.p, gt, gk);
}

// [definition; theory, November 12, P50 step 2 (G116 b)] **A clock's phases and skins are formed once where its moments are read.** A moment
// mode's near phase `ζ^(τ_(g+d) − τ_g)` and skin across `d` places, and its far skins to the places `2^ℓ` away, depend on the mode, the site,
// the offset and the clock alone (`paced_phase`, `paced_between`), so `field_clock_fill` forms each once for the clock (where its forward moments
// are read, and again at each tick's return for that tick's clock) and the moments, their return, the skinned prefixes and the clocks' covector
// read them: the same integers. The offset zero is the resident ring's and the resident decay's first entry, read where it stands. Width: a phase's
// parts are a unit Gaussian's on `2^(−30)`, read through the resident ring (at most `2^30`) or summed by the series to the face's grain (the exact
// value at most `2^30`, each of its at most 23 steps released once and divided once to the nearest, the rounding carried forward by at most
// `π/k`, so `|re|, |im| < 2^30 + 2^10`): two 32-bit words hold it, the fill refusing one past them (`REFUSED_WORD32`), and `INT32_MIN` is the
// word no fill formed (`PHASE_UNFILLED`, the test build's fill before each clock's). A skin is at most `2^30` (step 1).
#define PHASE_UNFILLED ((int32_t)0x80000000)
#define CLOCK_NEAR (2 * (NEAR - 1))

// A near offset's slot: `d = −1..−5` at `0..4`, `d = 1..5` at `5..9`.
__device__ __forceinline__ uint32_t near_slot(int32_t d) {
    return d < 0 ? (uint32_t)(-d - 1) : (uint32_t)(NEAR - 2 + d);
}

__device__ __forceinline__ uint64_t clock_at(const FieldWords &fw, uint32_t u, uint64_t g, int32_t d) {
    return ((uint64_t)u * fw.T + g) * CLOCK_NEAR + near_slot(d);
}

// `ζ^(τ_(g+d) − τ_g)` of moment mode `u` at site `g` (`paced_phase(g, g + d)`), the clock's.
__device__ __forceinline__ MomentGauss clock_phase(const FieldWords &fw, const PacedMode &pm, uint32_t u, uint64_t g, int32_t d) {
    if (d == 0) {
        const uint64_t at = fw.ring_off[pm.slot];
        return mg_make((wide)fw.phasor[2 * at], (wide)fw.phasor[2 * at + 1]);
    }
    if (fw.mphase == nullptr) {
        atomicOr(fw.status, REFUSED_UNFILLED);
        return mg_make(0, 0);
    }
    const int32_t *v = fw.mphase + 2 * clock_at(fw, u, g, d);
    if (v[0] == PHASE_UNFILLED || v[1] == PHASE_UNFILLED) {
        atomicOr(fw.status, REFUSED_UNFILLED);
        return mg_make(0, 0);
    }
    return mg_make((wide)v[0], (wide)v[1]);
}

// `e^(−2π|σ_g − σ_(g+d)|/n)` of moment mode `u` at site `g` (`paced_between(g, g + d)`), the clock's.
__device__ __forceinline__ wide clock_skin(const FieldWords &fw, const PacedMode &pm, uint32_t u, uint64_t g, int32_t d) {
    if (d == 0) {
        return (wide)fw.decay[(uint64_t)pm.slot * fw.dreach];
    }
    if (fw.mskin == nullptr) {
        atomicOr(fw.status, REFUSED_UNFILLED);
        return 0;
    }
    return skin_word(fw, fw.mskin[clock_at(fw, u, g, d)]);
}

// The skin from site `g` to the place `2^level` away on its side (`paced_between(g, g ± 2^level)`), the clock's, from the crowd edges' store.
__device__ __forceinline__ wide clock_far(const FieldWords &fw, const PacedMode &pm, uint64_t g, uint32_t level, bool right) {
    return crowd_skin_word(fw, pm.p, g, level, right, pm.l);
}

// [definition; theory, November 12, P50 step 2] **The clock's phases and skins, formed once** (`field_clock_fill`): one thread a site and moment mode of
// a paced head (every region, plain or not: the clocks' covector reads the paced law on both), its near offsets' phases and skins within its region,
// and its far skins to the places `2^ℓ` away on each side where `2^ℓ` is within the region (the skinned prefixes' rule, which holds the crowd
// edges' at every level), each the integer `paced_phase` and `paced_between` form. A depth ring's mode carries no moment and forms none.
extern "C" __global__ void field_clock_fill(FieldWords fw) {
    const uint32_t u = blockIdx.y;
    const uint32_t cm = fw.mcmap[u];
    for (uint64_t g = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; g < fw.T; g += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t r = fw.site_region[g], t = fw.site_pos[g];
        PacedMode pm = paced_mode(fw, cm, r);
        if (pm.p < 0 || (cm >> 31) != 0) {
            continue;
        }
        const uint64_t first = fw.region_off[r];
        const uint32_t sites = fw.region_off[r + 1] - (uint32_t)first;
        for (int32_t d = -(int32_t)(NEAR - 1); d <= (int32_t)(NEAR - 1); ++d) {
            if (d == 0 || (int64_t)t + d < 0 || (int64_t)t + d >= (int64_t)sites) {
                continue;
            }
            const uint64_t gk = (uint64_t)((int64_t)g + d);
            const MomentGauss ph = paced_phase(fw, pm, g, gk);
            const uint64_t at = clock_at(fw, u, g, d);
            if (ph.re <= (wide)INT32_MIN || ph.re > (wide)INT32_MAX || ph.im <= (wide)INT32_MIN || ph.im > (wide)INT32_MAX) {
                atomicOr(fw.status, REFUSED_WORD32);
                fw.mphase[2 * at] = PHASE_UNFILLED;
                fw.mphase[2 * at + 1] = PHASE_UNFILLED;
            } else {
                fw.mphase[2 * at] = (int32_t)ph.re;
                fw.mphase[2 * at + 1] = (int32_t)ph.im;
            }
            fw.mskin[at] = (uint32_t)paced_between(fw, pm, g, gk);
        }
        for (uint32_t level = 2; ((uint64_t)1 << level) < sites; ++level) {
            const uint32_t pow = (uint32_t)1 << level;
            for (uint32_t side = 0; side < 2; side++) {
                const bool right = side == 1;
                if (right ? t + pow >= sites : t < pow) {
                    continue;
                }
                const uint64_t edge = right ? g + pow : g - pow;
                fw.cskin[(((uint64_t)pm.p * fw.T + g) * fw.slots + crowd_slot_of(level, right)) * fw.n + pm.l] = (uint32_t)paced_between(fw, pm, g, edge);
            }
        }
    }
}

// The paced region's admission (`Law::new` with a pace): the forward's or the return's certificate with the faces'
// l1 at least `2^31` (`PACED_L1`); a plain region's is the slot's own. Grid `(regions, modes)`, dynamic shared
// memory `3 · blockDim.x · 16`.
extern "C" __global__ void field_moment_admit_paced_all(const MomentWords *ws, const uint32_t *cmap, FieldWords fw, const int64_t *xs, const int64_t *ys, uint64_t stride, uint32_t returning) {
    extern __shared__ __align__(16) unsigned char paced_shared[];
    uwide *peak = (uwide *)paced_shared;
    const uint32_t u = blockIdx.y;
    const MomentWords &w = ws[u];
    const int64_t *x = xs + (uint64_t)u * stride;
    const int64_t *y = ys ? ys + (uint64_t)u * stride : nullptr;
    const uint32_t B = blockDim.x;
    for (uint32_t r = blockIdx.x; r < w.R; r += gridDim.x) {
        const PacedMode pm = paced_mode(fw, cmap[u], r);
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const bool shape = w.n != 0 && w.ring_len >= (w.n < sites ? w.n : (uint64_t)sites) && w.dreach >= sites;
        uwide input = 0, decay_max = 0, ring_l1 = 0;
        if (shape) {
            for (uint32_t k = threadIdx.x; k < sites; k += B) {
                input = moment_max(input, moment_l1(x[2 * (first + k)], x[2 * (first + k) + 1]));
                if (y != nullptr) {
                    input = moment_max(input, moment_l1(y[2 * (first + k)], y[2 * (first + k) + 1]));
                }
                decay_max = moment_max(decay_max, (uwide)mag64(w.decay[k]));
            }
            const uint64_t resident = w.ring_len < w.n ? w.ring_len : w.n;
            for (uint64_t m = threadIdx.x; m < resident; m += B) {
                ring_l1 = moment_max(ring_l1, moment_l1(w.ring[2 * m], w.ring[2 * m + 1]));
            }
        }
        peak[threadIdx.x] = input;
        peak[B + threadIdx.x] = decay_max;
        peak[2 * B + threadIdx.x] = ring_l1;
        __syncthreads();
        for (uint32_t s = B >> 1; s > 0; s >>= 1) {
            if (threadIdx.x < s) {
                for (uint32_t q = 0; q < 3; ++q) {
                    peak[q * B + threadIdx.x] = moment_max(peak[q * B + threadIdx.x], peak[q * B + threadIdx.x + s]);
                }
            }
            __syncthreads();
        }
        if (threadIdx.x == 0) {
            const uwide l1 = pm.plain ? peak[2 * B] : moment_max(peak[2 * B], (uwide)1 << 31);
            const bool admitted = shape && (returning ? moment_return_certificate(sites, l1, peak[B], peak[0]) : moment_certificate(sites, l1, peak[B], peak[0]));
            w.ok[r] = admitted ? 1 : 0;
            if (!shape) {
                atomicOr(w.status, MOMENT_REFUSED_SHAPE);
            } else if (!admitted) {
                atomicOr(w.status, REFUSED_CARRIER);
            }
        }
        __syncthreads();
    }
}

// The paced prefix sums `P[j] = Σ_(k<j) ζ^(τ_k) x_k` (`released`: `Q[j] = Σ_(k<j) rel(ζ^(τ_k) x_k, 30)`), region by
// region, a chunk a thread and the chunks' totals offset (integer sums). Grid `(regions, modes)`, dynamic shared
// memory `blockDim.x · 32`.
extern "C" __global__ void field_moment_prefix_paced_all(const MomentWords *ws, const uint32_t *cmap, FieldWords fw, const int64_t *xs, wide *pres, uint64_t stride, uint64_t pre_stride, uint32_t released) {
    extern __shared__ __align__(16) unsigned char paced_shared[];
    MomentGauss *totals = (MomentGauss *)paced_shared;
    const uint32_t u = blockIdx.y;
    const MomentWords &w = ws[u];
    const int64_t *x = xs + (uint64_t)u * stride;
    wide *pre = pres + (uint64_t)u * pre_stride;
    const uint32_t B = blockDim.x;
    for (uint32_t r = blockIdx.x; r < w.R; r += gridDim.x) {
        if (!w.ok[r]) {
            continue;
        }
        const PacedMode pm = paced_mode(fw, cmap[u], r);
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        wide *out = pre + 2 * (first + r);
        const uint32_t length = (sites + B - 1) / B;
        const uint32_t lo = threadIdx.x * length < sites ? threadIdx.x * length : sites;
        const uint32_t hi = lo + length < sites ? lo + length : sites;
        if (threadIdx.x == 0) {
            out[0] = 0;
            out[1] = 0;
        }
        MomentGauss running = mg_make(0, 0);
        for (uint32_t k = lo; k < hi; ++k) {
            const MomentGauss turned = mg_mul(paced_absolute(fw, w, pm, first + k), mg_load(x, first + k));
            running = mg_add(running, released ? mg_make(rel(turned.re, MOVE_BITS), rel(turned.im, MOVE_BITS)) : turned);
            out[2 * (uint64_t)(k + 1)] = running.re;
            out[2 * (uint64_t)(k + 1) + 1] = running.im;
        }
        totals[threadIdx.x] = running;
        __syncthreads();
        if (threadIdx.x == 0) {
            MomentGauss sum = mg_make(0, 0);
            for (uint32_t c = 0; c < B; ++c) {
                const MomentGauss t = totals[c];
                totals[c] = sum;
                sum = mg_add(sum, t);
            }
        }
        __syncthreads();
        moment_offset_chunk(lo, hi, totals[threadIdx.x], out);
        __syncthreads();
    }
}

// The paced moment of site `g` (place `t`) on `2^(−106)` (`moment_exact` with a pace): near `ζ^(τ_k − τ_t) D(σ)`, far
// `conj(ζ^(τ_t))` at the receiver's skin to the place `2^ℓ` away on each side.
__device__ MomentGauss moment_site_paced(const FieldWords &fw, const PacedMode &pm, uint32_t u, const int64_t *before, const int64_t *after, const wide *up, const wide *down, uint64_t first, uint32_t sites, uint32_t t, const MomentWords &w) {
    MomentGauss s = mg_make(0, 0);
    const uint64_t gt = first + t;
    const uint32_t forward = t + 1 < (uint32_t)NEAR ? t + 1 : (uint32_t)NEAR;
    for (uint32_t d = 0; d < forward; ++d) {
        const uint64_t gk = gt - d;
        s = mg_add(s, moment_near(clock_phase(fw, pm, u, gt, -(int32_t)d), clock_skin(fw, pm, u, gt, -(int32_t)d), mg_load(before, gk)));
    }
    const uint32_t backward = sites - t < (uint32_t)NEAR ? sites - t : (uint32_t)NEAR;
    for (uint32_t d = 0; d < backward; ++d) {
        const uint64_t gk = gt + d;
        s = mg_add(s, moment_near(clock_phase(fw, pm, u, gt, (int32_t)d), clock_skin(fw, pm, u, gt, (int32_t)d), mg_load(after, gk)));
    }
    const MomentGauss home = mg_conj(paced_absolute(fw, w, pm, gt));
    for (uint32_t level = 2; ((uint64_t)1 << level) < sites; ++level) {
        uint32_t lo, hi;
        if (moment_octave(t, sites, level, false, &lo, &hi)) {
            const MomentGauss sum = mg_sub(mg_load_wide(up, hi + 1), mg_load_wide(up, lo));
            s = mg_add(s, mg_scale(mg_mul(home, sum), clock_far(fw, pm, gt, level, false)));
        }
        if (moment_octave(t, sites, level, true, &lo, &hi)) {
            const MomentGauss sum = mg_sub(mg_load_wide(down, hi + 1), mg_load_wide(down, lo));
            s = mg_add(s, mg_scale(mg_mul(home, sum), clock_far(fw, pm, gt, level, true)));
        }
    }
    return s;
}

// Every moment mode's moments on a paced field (the paced regions by `moment_site_paced`).
extern "C" __global__ void field_moment_paced_all(const MomentWords *ws, const uint32_t *cmap, FieldWords fw, const int64_t *before, const int64_t *after, const wide *up, const wide *down, int64_t *s, uint64_t stride, uint64_t pre_stride) {
    const uint32_t u = blockIdx.y;
    const MomentWords &w = ws[u];
    before += (uint64_t)u * stride;
    after += (uint64_t)u * stride;
    s += (uint64_t)u * stride;
    up += (uint64_t)u * pre_stride;
    down += (uint64_t)u * pre_stride;
    for (uint64_t g = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; g < w.T; g += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t r = w.site_region[g], t = w.site_pos[g];
        // [the strand's two streams] An open place reads no standing moment (its own is the retarded cavity moment of its place,
        // `field_twin_moment`): none is formed there.
        if (!w.ok[r] || twin_site(fw, g)) {
            s[2 * g] = 0;
            s[2 * g + 1] = 0;
            continue;
        }
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const PacedMode pm = paced_mode(fw, cmap[u], r);
        MomentGauss v;
        if (pm.plain) {
            if (!moment_site_exact(before + 2 * first, after + 2 * first, up + 2 * (first + r), down + 2 * (first + r), w.ring, w.n, w.ring_len, w.decay, sites, t, &v)) {
                atomicOr(w.status, MOMENT_REFUSED_SHAPE);
            }
        } else {
            v = moment_site_paced(fw, pm, u, before, after, up + 2 * (first + r), down + 2 * (first + r), first, sites, t, w);
        }
        s[2 * g] = fit64(rel(v.re, MOMENT_COEFFICIENT_BITS), w.status);
        s[2 * g + 1] = fit64(rel(v.im, MOMENT_COEFFICIENT_BITS), w.status);
    }
}

// [agent-inferred, November 2] **The paced far return's prefixes** (the host's `skinned`): for each moment mode, region
// whose pace is not plain, octave level `ℓ` and side, `sk[2(ℓ − 2) + left][j] = Σ_(t<j, t reads its octave on that side)
// D_(t,ℓ,side) release(ζ^(τ_t) δs_t, 30)` on `2^(−54)`, `left` the receivers that read their octave on the left. `sk` is
// `[u][row][T + R][2]`. [realization; November 15] One block a mode, region and row: each thread forms its site's term (each released
// before it enters the sum), and the prefixes are the block's scans in tiles carried from one to the next; integer sums, so the bits are
// the one-thread walk's. Launched with `PACE_SCAN_THREADS` threads a block.
extern "C" __global__ void __launch_bounds__(PACE_SCAN_THREADS) field_moment_skinned_all(const MomentWords *ws, const uint32_t *cmap, FieldWords fw, const int64_t *dss, wide *sks, uint64_t stride, uint64_t sk_stride, uint32_t levels, uint32_t tm) {
    __shared__ wide sr[PACE_SCAN_THREADS], si[PACE_SCAN_THREADS];
    const uint32_t tid = threadIdx.x, nt = blockDim.x;
    const uint64_t cells = (uint64_t)tm * fw.R * 2 * levels;
    for (uint64_t c = blockIdx.x; c < cells; c += gridDim.x) {
        const uint32_t row = c % (2 * levels);
        const uint32_t r = (c / (2 * levels)) % fw.R;
        const uint32_t u = c / ((uint64_t)2 * levels * fw.R);
        const MomentWords &w = ws[u];
        const PacedMode pm = paced_mode(fw, cmap[u], r);
        if (!w.ok[r] || pm.plain) {
            continue;
        }
        const uint32_t level = 2 + row / 2;
        const bool left = row % 2 == 1;
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const int64_t *ds = dss + (uint64_t)u * stride;
        wide *out = sks + (uint64_t)u * sk_stride + ((uint64_t)row * (fw.T + fw.R) + first + r) * 2;
        if (tid == 0) {
            out[0] = 0;
            out[1] = 0;
        }
        wide carry_re = 0, carry_im = 0;
        for (uint32_t base = 0; base < sites; base += nt) {
            const uint32_t t = base + tid;
            wide tre = 0, tim = 0;
            if (t < sites) {
                const uint64_t gt = first + t;
                const bool reads = ((uint64_t)1 << level) < sites && (left ? t >= ((uint32_t)1 << level) : (uint64_t)t + ((uint64_t)1 << level) < sites);
                if (reads) {
                    const MomentGauss turned = mg_mul(paced_absolute(fw, w, pm, gt), mg_load(ds, gt));
                    const MomentGauss term = mg_scale(mg_make(rel(turned.re, MOVE_BITS), rel(turned.im, MOVE_BITS)), clock_far(fw, pm, gt, level, !left));
                    tre = term.re;
                    tim = term.im;
                }
            }
            sr[tid] = tre;
            si[tid] = tim;
            __syncthreads();
            for (uint32_t off = 1; off < nt; off <<= 1) {
                const wide ar = tid >= off ? sr[tid - off] : (wide)0, ai = tid >= off ? si[tid - off] : (wide)0;
                __syncthreads();
                sr[tid] += ar;
                si[tid] += ai;
                __syncthreads();
            }
            if (t < sites) {
                out[2 * (uint64_t)(t + 1)] = carry_re + sr[tid];
                out[2 * (uint64_t)(t + 1) + 1] = carry_im + si[tid];
            }
            carry_re += sr[nt - 1];
            carry_im += si[nt - 1];
            __syncthreads();
        }
    }
}

// Every moment mode's return on a paced field (the paced regions by the paced law: the near
// terms at `ζ^(τ_k − τ_t) D(σ)`, the far ones from the skinned prefixes).
extern "C" __global__ void field_moment_return_paced_all(const MomentWords *ws, const uint32_t *cmap, FieldWords fw, const int64_t *dss, const wide *qs, const wide *sks, wide *d_before, wide *d_after, uint64_t stride, uint64_t pre_stride, uint64_t sk_stride) {
    const uint32_t u = blockIdx.y;
    const MomentWords &w = ws[u];
    const int64_t *ds = dss + (uint64_t)u * stride;
    d_before += (uint64_t)u * stride;
    d_after += (uint64_t)u * stride;
    const wide *q = qs + (uint64_t)u * pre_stride;
    const wide *sk = sks + (uint64_t)u * sk_stride;
    for (uint64_t g = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; g < w.T; g += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t r = w.site_region[g], k = w.site_pos[g];
        if (!w.ok[r]) {
            d_before[2 * g] = d_before[2 * g + 1] = d_after[2 * g] = d_after[2 * g + 1] = 0;
            continue;
        }
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const PacedMode pm = paced_mode(fw, cmap[u], r);
        MomentGauss plus = mg_make(0, 0), minus = mg_make(0, 0);
        if (pm.plain) {
            if (!moment_return_site(ds + 2 * first, q + 2 * (first + r), w.ring, w.n, w.ring_len, w.decay, sites, k, &plus, &minus)) {
                atomicOr(w.status, MOMENT_REFUSED_SHAPE);
            }
        } else {
            const uint32_t forward = sites - k < (uint32_t)NEAR ? sites - k : (uint32_t)NEAR;
            for (uint32_t d = 0; d < forward; ++d) {
                plus = mg_add(plus, moment_near_back(clock_phase(fw, pm, u, g + d, -(int32_t)d), clock_skin(fw, pm, u, g + d, -(int32_t)d), mg_load(ds, g + d)));
            }
            const uint32_t backward = k + 1 < (uint32_t)NEAR ? k + 1 : (uint32_t)NEAR;
            for (uint32_t d = 0; d < backward; ++d) {
                minus = mg_add(minus, moment_near_back(clock_phase(fw, pm, u, g - d, (int32_t)d), clock_skin(fw, pm, u, g - d, (int32_t)d), mg_load(ds, g - d)));
            }
            const MomentGauss home = mg_conj(paced_absolute(fw, w, pm, g));
            for (uint32_t level = 2; ((uint64_t)1 << level) < sites; ++level) {
                uint32_t lo, hi;
                for (uint32_t side = 0; side < 2; side++) {
                    const bool right = side == 1;
                    if (!moment_octave(k, sites, level, right, &lo, &hi)) {
                        continue;
                    }
                    // The receivers right of `k` read it on their left (row `left`), those left of it on their right.
                    const uint32_t row = 2 * (level - 2) + (right ? 1 : 0);
                    const wide *pre = sk + ((uint64_t)row * (fw.T + fw.R) + first + r) * 2;
                    const MomentGauss far = mg_mul(home, mg_sub(mg_load_wide(pre, hi + 1), mg_load_wide(pre, lo)));
                    if (right) {
                        plus = mg_add(plus, far);
                    } else {
                        minus = mg_add(minus, far);
                    }
                }
            }
        }
        d_before[2 * g] = rel(plus.re, MOMENT_RETURN_RELEASE_BITS);
        d_before[2 * g + 1] = rel(plus.im, MOMENT_RETURN_RELEASE_BITS);
        d_after[2 * g] = rel(minus.re, MOMENT_RETURN_RELEASE_BITS);
        d_after[2 * g + 1] = rel(minus.im, MOMENT_RETURN_RELEASE_BITS);
    }
}

// `Re(conj(a) z)` for a covector pair `a` and a Gaussian `z`.
__device__ __forceinline__ wide re_pair(const FieldWords &w, wide ar, wide ai, MomentGauss z) {
    wide x = 0, y = 0;
    if (!mul_fits(ar, z.re, &x) || !mul_fits(ai, z.im, &y)) {
        atomicOr(w.status, REFUSED_CARRIER);
    }
    return x + y;
}

// One skin term of the moments' clock covector (the host's `pace_return`'s `skin`): `at = release(release(release(inner
// D, 30) b, 30), 46)`, `δσ_t −= sgn at`, `δσ_k += sgn at`, `sgn = sgn(σ_t − σ_k)`.
__device__ __forceinline__ void moment_skin_back(const FieldWords &w, const PacedMode &pm, uint64_t gt, uint64_t gk, wide decay, wide inner, wide b, wide *own = nullptr, wide *fade = nullptr) {
    const wide st = (wide)w.sigma[(uint64_t)pm.p * w.T + gt], sk = (wide)w.sigma[(uint64_t)pm.p * w.T + gk];
    if (st == sk) {
        return;
    }
    wide x = 0, y = 0;
    if (!mul_fits(inner, decay, &x) || !mul_fits(rel(x, MOVE_BITS), b, &y)) {
        atomicOr(w.status, REFUSED_CARRIER);
    }
    const wide at = rel(rel(y, MOVE_BITS), MOVE_BITS + FACE_BITS);
    // [the lead, November 24] The pair's share of the ring's fade, summed on the thread ([`fade_term_dev`]).
    if (fade != nullptr) {
        *fade += fade_term_dev(w, st - sk, at);
    }
    const wide signed_at = st > sk ? at : -at;
    // [realization; November 15] With `own`, the receiver's own end is summed on the thread and added once a site (a ring sum on
    // `Z/2^128`: the same bits), so each term costs one atomic step where it cost two.
    if (own != nullptr) {
        *own -= signed_at;
    } else {
        add_wide(w.gsig + (uint64_t)pm.p * w.T + gt, -signed_at);
    }
    add_wide(w.gsig + (uint64_t)pm.p * w.T + gk, signed_at);
}

// [definition; agent-inferred, November 2] **The moments' clock covector** (the host's `moment::pace_return`), one thread
// a site and a moment mode of a paced head, every region (plain or not: the founding's covector reaches its pace),
// added into `gtau` and `gsig` (integer sums).
extern "C" __global__ void field_moment_pace_back_all(const MomentWords *ws, const uint32_t *cmap, FieldWords fw, const int64_t *befores, const int64_t *afters, const int64_t *dss, const wide *d_befores, const wide *d_afters, const wide *ups, const wide *downs, uint64_t stride, uint64_t pre_stride) {
    const uint32_t u = blockIdx.y;
    const MomentWords &w = ws[u];
    const int64_t *before = befores + (uint64_t)u * stride, *after = afters + (uint64_t)u * stride, *ds = dss + (uint64_t)u * stride;
    const wide *db = d_befores + (uint64_t)u * stride, *da = d_afters + (uint64_t)u * stride;
    const wide *up = ups + (uint64_t)u * pre_stride, *down = downs + (uint64_t)u * pre_stride;
    const bool dead = cmap[u] >> 31;
    const uint32_t cm = cmap[u] & 0x7FFFFFFFu;
    for (uint64_t g = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; g < w.T; g += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t r = w.site_region[g], t = w.site_pos[g];
        PacedMode pm = paced_mode(fw, cm, r);
        if (pm.p < 0 || dead || !w.ok[r]) {
            continue;
        }
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const wide b = turn_rate_dev(fw, pm.slot), bs = fw.skin_b[pm.slot];
        const wide sr = (wide)fw.moment[g * fw.M2 + cm], si = (wide)fw.moment[g * fw.M2 + fw.M + cm];
        const wide dr = (wide)ds[2 * g], di = (wide)ds[2 * g + 1];
        wide dtau = -turned_back_dev(fw, b, dr, di, sr, si);
        wide cb = 0, ca = 0, x = 0, y = 0;
        if (!mul_fits(db[2 * g + 1], (wide)before[2 * g], &x) || !mul_fits(db[2 * g], (wide)before[2 * g + 1], &y)) {
            atomicOr(fw.status, REFUSED_CARRIER);
        }
        cb = x - y;
        if (!mul_fits(da[2 * g + 1], (wide)after[2 * g], &x) || !mul_fits(da[2 * g], (wide)after[2 * g + 1], &y)) {
            atomicOr(fw.status, REFUSED_CARRIER);
        }
        ca = x - y;
        wide both = 0;
        if (!mul_fits(cb + ca, b, &both)) {
            atomicOr(fw.status, REFUSED_CARRIER);
        }
        dtau += rel(both, MOVE_BITS + FACE_BITS);
        add_wide(fw.gtau + (uint64_t)pm.p * fw.T + g, dtau);
        // The skins: the plain region's are the same law at whole variations.
        pm.plain = false;
        wide own_sig = 0, own_fade = 0;
        wide *fade = fw.gfade != nullptr ? &own_fade : nullptr;
        const uint32_t forward = t + 1 < (uint32_t)NEAR ? t + 1 : (uint32_t)NEAR;
        for (uint32_t d = 0; d < forward; ++d) {
            const uint64_t gk = g - d;
            moment_skin_back(fw, pm, g, gk, clock_skin(fw, pm, u, g, -(int32_t)d), re_pair(fw, dr, di, mg_mul(clock_phase(fw, pm, u, g, -(int32_t)d), mg_load(before, gk))), bs, &own_sig, fade);
        }
        const uint32_t backward = sites - t < (uint32_t)NEAR ? sites - t : (uint32_t)NEAR;
        for (uint32_t d = 0; d < backward; ++d) {
            const uint64_t gk = g + d;
            moment_skin_back(fw, pm, g, gk, clock_skin(fw, pm, u, g, (int32_t)d), re_pair(fw, dr, di, mg_mul(clock_phase(fw, pm, u, g, (int32_t)d), mg_load(after, gk))), bs, &own_sig, fade);
        }
        PacedMode own = paced_mode(fw, cm, r);
        const MomentGauss home = mg_conj(paced_absolute(fw, w, own, g));
        for (uint32_t level = 2; ((uint64_t)1 << level) < sites; ++level) {
            uint32_t lo, hi;
            for (uint32_t side = 0; side < 2; side++) {
                const bool right = side == 1;
                if (!moment_octave(t, sites, level, right, &lo, &hi)) {
                    continue;
                }
                const wide *pre = (right ? down : up) + 2 * (first + r);
                const MomentGauss f = mg_mul(home, mg_sub(mg_load_wide(pre, hi + 1), mg_load_wide(pre, lo)));
                const MomentGauss face = mg_make(rel(f.re, MOVE_BITS), rel(f.im, MOVE_BITS));
                const uint64_t edge = right ? g + ((uint64_t)1 << level) : g - ((uint64_t)1 << level);
                moment_skin_back(fw, pm, g, edge, clock_far(fw, pm, g, level, right), re_pair(fw, dr, di, face), bs, &own_sig, fade);
            }
        }
        if (own_sig != 0) {
            add_wide(fw.gsig + (uint64_t)pm.p * fw.T + g, own_sig);
        }
        if (own_fade != 0) {
            add_wide(fw.gfade + pm.slot, own_fade);
        }
    }
}

// [definition; agent-inferred, November 2] **The current's return to a paced receiver's frame turns by its clock**
// (the host's `δτ_i −= b Re(conj(δy) i y)`): one thread a paced head and a site, over its modes.
extern "C" __global__ void field_pace_current_back(FieldWords w, const int64_t *dy, const int64_t *y) {
    const uint64_t cells = (uint64_t)w.paced * w.T;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = c % w.T;
        const uint32_t p = c / w.T, h = paced_head(w, p);
        wide acc = 0;
        for (uint32_t l = 0; l < w.n; l++) {
            const uint32_t m = h * w.n + l, slot = l * (w.frames - w.still) + h % w.frames - w.still;
            acc -= turned_back_dev(w, turn_rate_dev(w, slot), dy[g * w.M2 + m], dy[g * w.M2 + w.M + m], y[g * w.M2 + m], y[g * w.M2 + w.M + m]);
        }
        w.gtau[(uint64_t)p * w.T + g] += acc;
    }
}

// [definition; agent-inferred, November 2] **A paced head's frames turn its word, value and probe by its clock** (the
// host's `δτ_t += b Re(conj(δw) i w)` on the unframed charts): one thread a paced head and a site. `qkv` holds the
// unframed word and value (the moment added), `pr` the unframed probe.
extern "C" __global__ void field_pace_frame_back(FieldWords w, const int64_t *dq, const int64_t *dv, const int64_t *dp, const int64_t *qkv, const int64_t *pr) {
    const uint64_t cells = (uint64_t)w.paced * w.T;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = c % w.T;
        const uint32_t p = c / w.T, h = paced_head(w, p);
        wide acc = 0;
        for (uint32_t l = 0; l < w.n; l++) {
            const uint32_t m = h * w.n + l, slot = l * (w.frames - w.still) + h % w.frames - w.still;
            const wide b = turn_rate_dev(w, slot);
            const int64_t *q = qkv + g * 2 * w.M2;
            acc += turned_back_dev(w, b, dq[g * w.M2 + m], dq[g * w.M2 + w.M + m], q[m], q[w.M + m]);
            acc += turned_back_dev(w, b, dv[g * w.M2 + m], dv[g * w.M2 + w.M + m], q[w.M2 + m], q[w.M2 + w.M + m]);
            acc += turned_back_dev(w, b, dp[g * w.M2 + m], dp[g * w.M2 + w.M + m], pr[g * w.M2 + m], pr[g * w.M2 + w.M + m]);
        }
        w.gtau[(uint64_t)p * w.T + g] += acc;
    }
}

// [definition; agent-inferred, November 2] **A paced head's skins return to its variation** (the host's pair and crowd
// skin terms): one warp a receiver of head `h` (paced), a lane a support entry: `E = 2^40 ∂/∂D` from the value
// (`release(p Re(conj(δỹ_i) ṽ_j), 63)`) and the lock (`release(δs (2 (w·k) 2^g − 2 D |k|²), 63)`), then
// `δσ_i −= sgn at`, `δσ_j += sgn at`, `at = skin_back(b, D, E)`; a crowd's alike at the place `2^ℓ` away on its side
// (its value `release(p_C Re(conj(δỹ) V), 63)/|C|`, its lock bracket over `|C|²`).
// [realization; theory, November 16 07:11 UTC] Five blocks a multiprocessor: the one-shift release left this entry at 104 registers a lane, four
// blocks of four warps (13,312 registers a block of 65,536), where 96 had held five; the bound holds it at 96.
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32, 5) field_pace_skin_back(FieldWords w, uint32_t h, const int64_t *dyh, const int64_t *ds) {
    __shared__ RowCls rcs[CONTACT_ROWS];
    // [theory, November 13, P55 step 5] Each mode's turn rate `b_l = release(2π/n_l, 16)` read once a block (`turn_rate_dev`): the quotient is the
    // head's and the mode's, the same at every pair and crowd of every row (at most 16 modes: the card's span is at most 32 entries).
    __shared__ wide turn_b[16];
    // [the lead, November 24] Each mode's share of its ring's fade over the block's rows ([`fade_term_dev`]), summed in shared words and added
    // once a block where the rings hold their fades.
    __shared__ wide fade_b[16];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n, classes = w.nclasses;
    const int32_t p = paced_index(w, h);
    if (p < 0) {
        return;
    }
    const HeadSkin hs = head_skin(w, h);
    for (uint32_t l = threadIdx.x; l < n; l += blockDim.x) {
        turn_b[l] = w.skin_b[l * (w.frames - w.still) + h % w.frames - w.still];
        fade_b[l] = 0;
    }
    __syncthreads();
    const bool fading = w.gfade != nullptr;
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    for (uint64_t g = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; g < w.T; g += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint64_t hg = (uint64_t)h * w.T + g;
        // [E] A row the cut room did not compute met no source: its skins return nothing.
        if (skipped_row(w, g)) {
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        // [the strand's two streams] The receiver's place and the sites it can hear (its position and every site where the batch holds no strand).
        const uint32_t ip = place_of(w, g), heard = heard_of(w, r, sites);
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const uint64_t *e = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        const int64_t *dsr = ds + w.region_eoff[r] + (uint64_t)i * sites;
        const int64_t *dyi = dyh + hg * S;
        const int64_t *values = w.vf + ((uint64_t)h * w.T + first) * S;
        const int64_t *words = w.qf + ((uint64_t)h * w.T + first) * S;
        const int64_t *wi = w.pq + hg * S;
        const int64_t *sigma = w.sigma + (uint64_t)p * w.T;
        // The row's support entries' addresses (the clock's skins stand there).
        const uint64_t srow = support_row(w, r, i);
        const uint64_t prow0 = (uint64_t)h * rows1 + first + r;
        const wide *swp = w.sw + prow0 * S;
        const wide *svp = w.sv + prow0 * S;
        const uint64_t *scp = w.sc + prow0;
        const uint32_t nslots = rcs[warp].open && rcs[warp].stretch == 0 ? 0 : crowd_slots(heard);
        // [realization; November 16, the return's source counters] Whether the head's skins read its clock over the receiver's region is the
        // row's (`paced_at(w, h, g)`), so it is read once a row, not at every pair's every mode; the skins are the same words.
        const bool pg = paced_hs(w, hs, g);
        wide own = 0;
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], ip, heard, k);
            if (j == UINT32_MAX) {
                continue;
            }
            const uint64_t gj = first + j;
            const wide sgn = sigma[g] > sigma[gj] ? 1 : sigma[g] < sigma[gj] ? -1 : 0;
            if (sgn == 0) {
                continue;
            }
            const uint32_t gap = j > ip ? j - ip : ip - j;
            wide at = 0;
            // [P55 step 5] The modes' sums to the source's covector, added on the lane and summed once (a ring sum on `Z/2^128`: the same bits).
            uwide to_source = 0;
            for (uint32_t l = 0; l < n; l++) {
                const wide dec = pg ? pair_skin_word(w, p, srow + k, l) : decay_hs(w, hs, l, gap);
                // [P54 step 4] `Re(conj(δỹ) ṽ)` as two 64 by 64 products (each under `2^126`, their sum under `2^127`).
                const wide inner = mul64_128(dyi[l], values[(uint64_t)j * S + l]) + mul64_128(dyi[n + l], values[(uint64_t)j * S + n + l]);
                wide value = 0;
                if (!mul_fits_w64(e[j], false, inner, &value)) {
                    atomicOr(w.status, REFUSED_CARRIER);
                }
                value = rel(value, SHARE_BITS);
                // [P54 step 4] The lock's pairing `w·k` and power `|k|²` from 32-bit products (unit words), `2 D |k|²` as 64 by 64 unsigned.
                const int64_t kr = words[(uint64_t)j * S + l], ki = words[(uint64_t)j * S + n + l];
                const wide pairing = (wide)mul32(wi[l], kr) + (wide)mul32(wi[n + l], ki);
                const uint64_t power = (uint64_t)mul32(kr, kr) + (uint64_t)mul32(ki, ki);
                const wide bracket = (pairing << (MOVE_BITS + 1)) - (wide)mulu64(power, 2 * (uint64_t)dec);
                wide lock = 0;
                if (!mul_fits_w64(mag64(dsr[j]), dsr[j] < 0, bracket, &lock)) {
                    atomicOr(w.status, REFUSED_KEY);
                }
                lock = rel(lock, 2 * FACE_BITS + 1 + 2 * MOVE_BITS - MOVE_BITS);
                at = skin_back_proved(turn_b[l], dec, value + lock);
                own -= sgn * at;
                to_source += (uwide)(sgn * at);
                if (fading) {
                    add_wide(&fade_b[l], fade_term_dev(w, (wide)sigma[g] - (wide)sigma[gj], at));
                }
            }
            add_wide(w.gsig + (uint64_t)p * w.T + gj, (wide)to_source);
        }
        if (lane < nslots) {
            uint32_t lo, hi_, lv;
            if (crowd_at(w, ip, heard, lane, &lo, &hi_, &lv, rcs[warp].stretch)) {
                const uint64_t count = scp[hi_ + 1] - scp[lo];
                const bool right = lo > ip;
                const uint64_t ge = octave_edge(g, lv, right);
                const wide sgn = sigma[g] > sigma[ge] ? 1 : sigma[g] < sigma[ge] ? -1 : 0;
                if (count != 0 && sgn != 0) {
                    const wide cnt = (wide)count;
                    // [P55 step 5] The quotients by the count and its square (a mode's value and bracket) by divisors read once a crowd
                    // (`div_nearest_by`, the same integer: `⌊(|x| + ⌊k/2⌋)/k⌋` either way; `count < 2^32`, so `count² < 2^64`), and the modes' sums to
                    // the edge's covector added on the lane and summed once.
                    const Divisor qc = divisor_of(count), qc2 = divisor_of(count * count);
                    uwide to_edge = 0;
                    for (uint32_t l = 0; l < n; l++) {
                        const wide dec = pg ? crowd_skin_word(w, p, g, lv, right, l) : decay_hs(w, hs, l, (uint32_t)1 << lv);
                        const wide vr = svp[(uint64_t)(hi_ + 1) * S + l] - svp[(uint64_t)lo * S + l], vi = svp[(uint64_t)(hi_ + 1) * S + n + l] - svp[(uint64_t)lo * S + n + l];
                        wide x = 0, y = 0, value = 0;
                        if (!mul_fits_w64(mag64(dyi[l]), dyi[l] < 0, vr, &x) || !mul_fits_w64(mag64(dyi[n + l]), dyi[n + l] < 0, vi, &y) || !mul_fits_w64(w.ce[hg * w.slots + lane], false, x + y, &value)) {
                            atomicOr(w.status, REFUSED_CARRIER);
                        }
                        value = div_nearest_by(rel(value, SHARE_BITS), qc);
                        const wide wr = wi[l], wim = wi[n + l];
                        const wide mr = swp[(uint64_t)(hi_ + 1) * S + l] - swp[(uint64_t)lo * S + l], mi = swp[(uint64_t)(hi_ + 1) * S + n + l] - swp[(uint64_t)lo * S + n + l];
                        // [P54 step 4] Where the crowd's summed words are under `2^31`: its pairing and power from 32-bit products (sums under
                        // `2^63`), their products by `2|C|` and `2D` as 64 by 64; otherwise the wide forms.
                        int32_t mr32, mi32;
                        wide bracket;
                        if (narrow31(mr, &mr32) & narrow31(mi, &mi32)) {
                            const int64_t pairing = mul32(wi[l], mr32) + mul32(wi[n + l], mi32);
                            const int64_t power = mul32(mr32, mr32) + mul32(mi32, mi32);
                            bracket = div_nearest_by((mul64_128(pairing, 2 * (int64_t)count) << MOVE_BITS) - mul64_128(power, 2 * (int64_t)dec), qc2);
                        } else {
                            bracket = div_nearest_by(((2 * cnt * (wr * mr + wim * mi)) << MOVE_BITS) - 2 * dec * (mr * mr + mi * mi), qc2);
                        }
                        wide lock = 0;
                        if (!mul_fits_w64(mag64(w.cds[hg * w.slots + lane]), w.cds[hg * w.slots + lane] < 0, bracket, &lock)) {
                            atomicOr(w.status, REFUSED_KEY);
                        }
                        lock = rel(lock, 2 * FACE_BITS + 1 + MOVE_BITS);
                        const wide at = skin_back_proved(turn_b[l], dec, value + lock);
                        own -= sgn * at;
                        to_edge += (uwide)(sgn * at);
                        if (fading) {
                            add_wide(&fade_b[l], fade_term_dev(w, (wide)sigma[g] - (wide)sigma[ge], at));
                        }
                    }
                    add_wide(w.gsig + (uint64_t)p * w.T + ge, (wide)to_edge);
                }
            }
        }
        own = warp_sum(own);
        if (lane == 0 && own != 0) {
            add_wide(w.gsig + (uint64_t)p * w.T + g, own);
        }
    }
    if (fading) {
        __syncthreads();
        for (uint32_t l = threadIdx.x; l < n; l += blockDim.x) {
            if (fade_b[l] != 0) {
                add_wide(w.gfade + l * (w.frames - w.still) + h % w.frames - w.still, fade_b[l]);
            }
        }
    }
}

// [definition; agent-inferred, November 2] **The clocks return to their paces** (the host's tail of `returned`), a paced head and a
// region over its sites from the last: `δκ_k = Σ_(t≥k) δτ_t + sgn(κ_k) Σ_(t≥k) δσ_t` (zero at the region's first site, whose rate ticks
// no step), into `dkappa[p][t]`; past the last arrival the places' covectors return to the first silent place, whose rate they ran at
// (§16.47). [realization; November 15] One block a paced head and region: the suffix sums are the block's scans in tiles taken from the
// region's end, each carried to the next, and the folded covectors past the stretch the block's sum; integer sums, so the bits are the
// one-thread walk's. Launched with `PACE_SCAN_THREADS` threads a block.
extern "C" __global__ void __launch_bounds__(PACE_SCAN_THREADS) field_pace_kappa_back(FieldWords w, wide *dkappa, wide *dfade) {
    __shared__ wide st[PACE_SCAN_THREADS], ss[PACE_SCAN_THREADS];
    __shared__ wide folded_s;
    __shared__ uint32_t stretch_s;
    const uint32_t tid = threadIdx.x, nt = blockDim.x;
    const uint64_t cells = (uint64_t)w.paced * w.R;
    for (uint64_t c = blockIdx.x; c < cells; c += gridDim.x) {
        const uint32_t p = c / w.R, r = c % w.R;
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        if (tid == 0) {
            stretch_s = w.per_blank ? sites : silent_stretch(w, first, sites);
            folded_s = 0;
        }
        __syncthreads();
        const int64_t stretch = stretch_s;
        const bool fold = !w.bare_stretch;
        wide carry_t = 0, carry_s = 0;
        for (int64_t end = sites; end > 0; end -= nt) {
            const int64_t t = end - 1 - (int64_t)tid;
            const uint64_t at = (uint64_t)p * w.T + first + (t >= 0 ? (uint64_t)t : 0);
            const wide gt = t > 0 ? w.gtau[at] : (wide)0, gs = t > 0 ? w.gsig[at] : (wide)0;
            st[tid] = gt;
            ss[tid] = gs;
            __syncthreads();
            for (uint32_t off = 1; off < nt; off <<= 1) {
                const wide at_ = tid >= off ? st[tid - off] : (wide)0, as_ = tid >= off ? ss[tid - off] : (wide)0;
                __syncthreads();
                st[tid] += at_;
                ss[tid] += as_;
                __syncthreads();
            }
            wide own = 0, own_f = 0;
            if (t > 0) {
                const wide tau = carry_t + st[tid], sig = carry_s + ss[tid];
                // [the lead, November 25] The skin clock's step is `κ + ρ` where the classes fade at their own rates: its sign takes `σ`'s
                // covector to the turn's row and alone to the fade's (`dfade`, the host's `dfs`).
                const wide ks = (wide)w.kappa[at] + fade_rate_dev(w, p, first + (uint64_t)t);
                const wide signed_sig = ks > 0 ? sig : ks < 0 ? -sig : (wide)0;
                own = tau + signed_sig;
                own_f = signed_sig;
            }
            if (dfade != nullptr && t >= 0) {
                dfade[at] = own_f;
            }
            const wide tile_t = st[nt - 1], tile_s = ss[nt - 1];
            __syncthreads();
            st[tid] = (t >= 0 && fold && t > stretch) ? own : (wide)0;
            __syncthreads();
            for (uint32_t half = nt / 2; half > 0; half >>= 1) {
                if (tid < half) {
                    st[tid] += st[tid + half];
                }
                __syncthreads();
            }
            if (tid == 0) {
                folded_s += st[0];
            }
            __syncthreads();
            if (t >= 0) {
                if (fold && t > stretch) {
                    dkappa[at] = 0;
                } else {
                    dkappa[at] = own + (fold && t == stretch ? folded_s : (wide)0);
                }
            }
            carry_t += tile_t;
            carry_s += tile_s;
            __syncthreads();
        }
    }
}

// `δc_p[u] += Σ_(t: u_t = u) δκ_p(t)` on the class sheet (§16.16; the material's covector grain, a whole class's share
// `2^16`, a carried face's classes by their shares), one thread a paced head and a site, the sums exact in any order.
extern "C" __global__ void field_pace_c_back(FieldWords w, const wide *dkappa, wide *g) {
    const uint64_t cells = (uint64_t)w.paced * w.T;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t p = c / w.T;
        const uint64_t t = c % w.T;
        const wide dk = dkappa[(uint64_t)p * w.T + t];
        if (dk == 0) {
            continue;
        }
        const uint64_t base = w.pace_at + (uint64_t)p * (w.A + 1);
        const uint32_t from = w.mix_off[t], to = w.mix_off[t + 1];
        if (from == to) {
            if (!w.unresolved[t]) {
                add_wide(g + base + row_of(w, t), dk << FACE_BITS);
            } else if (w.blank_rate && !depth_head(w, paced_head(w, p)) && (w.blank_read == nullptr || w.blank_read[t])) {
                // [§16.44] A blank's rate by the shares of the face its clock read, an operand of that clock (a place that
                // read no face, past the last arrival under the bare stretch, ran at the bare rate and returns nothing).
                for (uint32_t a = 0; a < w.A; a++) {
                    const uwide share = blank_share(w, t, a);
                    if (share != 0) {
                        add_wide(g + base + a, dk * (wide)share);
                    }
                }
            }
        } else {
            for (uint32_t k = from; k < to; k++) {
                add_wide(g + base + w.mix_class[k], dk * (wide)w.mix_share[k]);
            }
        }
    }
}

// [the lead, November 25] `δρ_p[u] += Σ_(t: u_t = u) δρ_p(t)` on the fade rows where the classes fade at their own rates (the host's region and
// strand folds of `dfs`): a written site's class, a carried face's classes by their shares; a silent site's fade is the turn's and takes
// nothing. One thread a paced head and a site, the sums exact in any order.
extern "C" __global__ void field_pace_fade_back(FieldWords w, const wide *dfade, wide *g) {
    const uint64_t cells = (uint64_t)w.paced * w.T;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t p = c / w.T;
        const uint64_t t = c % w.T;
        const wide df = dfade[(uint64_t)p * w.T + t];
        if (df == 0) {
            continue;
        }
        const uint64_t base = w.fade_rate_at + (uint64_t)p * (w.A + 1);
        const uint32_t from = w.mix_off[t], to = w.mix_off[t + 1];
        if (from == to) {
            if (!w.unresolved[t]) {
                add_wide(g + base + row_of(w, t), df << FACE_BITS);
            }
        } else {
            for (uint32_t k = from; k < to; k++) {
                add_wide(g + base + w.mix_class[k], df * (wide)w.mix_share[k]);
            }
        }
    }
}

// -------------------------------------------------------------------------------------------
// the level above (the host's `field::scale`; the design record of November 13, §4.9)

// A class's code `−log₂(mass/total)` on `2^(−20)` bits (the host's `face_code`; the same integers as `tower.cu`'s): `p = mass 2^62 /
// total`, at least one grain, its whole part from its width and twenty binary digits of its mantissa's logarithm by squaring.
__device__ int64_t level_face_code(uint64_t mass, uwide total) {
    uwide p = ((uwide)mass << UNIT_BITS) / total;
    if (p == 0) {
        p = 1;
    }
    const uint64_t lo = (uint64_t)p;
    const int64_t width = 64 - __clzll((long long)lo);
    const int64_t whole = width - 1 - UNIT_BITS;
    uwide mantissa = (uwide)lo << (uint32_t)(UNIT_BITS + 1 - width);
    int64_t fraction = 0;
    for (uint32_t i = 0; i < 20; i++) {
        mantissa = (mantissa * mantissa) >> UNIT_BITS;
        fraction <<= 1;
        if (mantissa >= ((uwide)2 << UNIT_BITS)) {
            fraction |= 1;
            mantissa >>= 1;
        }
    }
    return -(whole * ((int64_t)1 << 20) + fraction);
}

// [definition; theory, November 13, the design record §4.9] **Each place's news** (the host's `Constitution::level_news`) from the opening's
// face `masses[t][a]` and `totals[t]`: at a definite place the code of its class, elsewhere the face's expected code
// `div_nearest(Σ_a mass_a code_a, total)`. One warp a place; the class sum is an integer sum, so any order gives the host's bits.
extern "C" __global__ void field_level_news(FieldWords w, const uint64_t *masses, const wide *totals, int64_t *news) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        const uwide total = (uwide)totals[t];
        const uint64_t *m = masses + t * w.A;
        if (w.definite[t]) {
            if (lane == 0) {
                news[t] = level_face_code(m[w.classes[t]], total);
            }
            continue;
        }
        wide sum = 0;
        for (uint32_t a = lane; a < w.A; a += 32) {
            sum += (wide)m[a] * (wide)level_face_code(m[a], total);
        }
        for (int o = 16; o > 0; o >>= 1) {
            const uwide u = (uwide)sum;
            const uint64_t lo = __shfl_down_sync(0xffffffffu, (uint64_t)u, o);
            const uint64_t hi = __shfl_down_sync(0xffffffffu, (uint64_t)(u >> 64), o);
            sum += (wide)(((uwide)hi << 64) | lo);
        }
        if (lane == 0) {
            news[t] = fit64(div_nearest(sum, (wide)total), w.status);
        }
    }
}

// [definition; the lead, November 18, the record of the two streams §11] **A strand's news** (the host's `Constitution::strand_news`):
// at each known site of a passage read by two streams, from the retarded opening's face of its place (`masses[t][a]`, `totals[t]`),
// the code of its class (`news[t]`) and the face's expected code (`expected[t]`, the news of the open place at that place). An open
// place's own row of the face is not formed (the opening is compared at the known sites), so nothing is read there and both words
// are written zero. One warp a site.
extern "C" __global__ void field_level_news_strand(FieldWords w, const uint64_t *masses, const wide *totals, int64_t *news, int64_t *expected) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        if (twin_site(w, t)) {
            if (lane == 0) {
                news[t] = 0;
                expected[t] = 0;
            }
            continue;
        }
        const uwide total = (uwide)totals[t];
        const uint64_t *m = masses + t * w.A;
        wide sum = 0;
        for (uint32_t a = lane; a < w.A; a += 32) {
            sum += (wide)m[a] * (wide)level_face_code(m[a], total);
        }
        for (int o = 16; o > 0; o >>= 1) {
            const uwide u = (uwide)sum;
            const uint64_t lo = __shfl_down_sync(0xffffffffu, (uint64_t)u, o);
            const uint64_t hi = __shfl_down_sync(0xffffffffu, (uint64_t)(u >> 64), o);
            sum += (wide)(((uwide)hi << 64) | lo);
        }
        if (lane == 0) {
            news[t] = level_face_code(m[w.classes[t]], total);
            expected[t] = fit64(div_nearest(sum, (wide)total), w.status);
        }
    }
}

// [definition; the formal thread, November 28 10:58 UTC] **Her face's expectation of the rise store's mean news** (the host's
// `rise_expect`): at each place `t`, from the opening's face `masses[t][a]`, the pair `(Σ_x m_t(x) V[p][x], Σ_x m_t(x))` over the next
// classes `x` the table has met (`V[p][x] ≥ 0`), `p` the class at `t − 1` in the place's own region (the table's last row at a region's
// first place, at an open place, whose class is its comparison's target, or where it lies outside the alphabet); `table` is `[(A + 1) A]`. At a strand's open place both are zero. One warp a place;
// the sums are integer sums, so any order gives the host's bits.
extern "C" __global__ void field_level_rise_expect(FieldWords w, const uint64_t *masses, const int64_t *table, wide *num, wide *den) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        if (twin_site(w, t)) {
            if (lane == 0) {
                num[t] = 0;
                den[t] = 0;
            }
            continue;
        }
        const uint32_t prev = (w.site_pos[t] > 0 && w.definite[t - 1] && w.classes[t - 1] < w.A) ? w.classes[t - 1] : w.A;
        const int64_t *row = table + (uint64_t)prev * w.A;
        const uint64_t *m = masses + t * w.A;
        wide sn = 0, sd = 0;
        for (uint32_t a = lane; a < w.A; a += 32) {
            if (row[a] >= 0) {
                sn += (wide)m[a] * (wide)row[a];
                sd += (wide)m[a];
            }
        }
        for (int o = 16; o > 0; o >>= 1) {
            sn += (wide)shfl_wide((uwide)sn, o);
            sd += (wide)shfl_wide((uwide)sd, o);
        }
        if (lane == 0) {
            num[t] = sn;
            den[t] = sd;
        }
    }
}

// [definition; theory, November 13, the design record §4.9] **An epoch's harmonics of its places' rows** (the host's `charted`):
// `out[e][k W + c] = release(Σ_(t∈e) h[t][k] rows[t][c], 30)`, epoch `e`'s places `off[e]..off[e + 1]` of the fine strand, `h` each
// place's `H` harmonics on `2^(−30)`. One thread an entry.
template <typename V>
__device__ void level_chart(const V *rows, const int64_t *h, const uint32_t *off, uint64_t epochs, uint32_t H, uint32_t width, int64_t *out, uint32_t *status) {
    const uint64_t per = (uint64_t)H * width;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < epochs * per; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t e = c / per, kc = c % per;
        const uint32_t k = kc / width, i = kc % width;
        wide sum = 0;
        for (uint32_t t = off[e]; t < off[e + 1]; t++) {
            sum += (wide)h[(uint64_t)t * H + k] * (wide)rows[(uint64_t)t * width + i];
        }
        out[c] = fit64(rel(sum, MOVE_BITS), status);
    }
}

extern "C" __global__ void field_level_chart32(FieldWords w, const int32_t *rows, const int64_t *h, const uint32_t *off, uint64_t epochs, uint32_t H, uint32_t width, int64_t *out) {
    level_chart<int32_t>(rows, h, off, epochs, H, width, out, w.status);
}

extern "C" __global__ void field_level_chart64(FieldWords w, const int64_t *rows, const int64_t *h, const uint32_t *off, uint64_t epochs, uint32_t H, uint32_t width, int64_t *out) {
    level_chart<int64_t>(rows, h, off, epochs, H, width, out, w.status);
}

// [definition; the lead, November 18, the record of the two streams §11] **An epoch's harmonics of the rows of two runs of sites** (the host's
// `scale_forward_before` and `scale_return_before`): `out[e][k W + c] = release(Σ_t h[t][k] rows[t][c], 30)` over the sites `lo[e]..hi[e]` and,
// where `lo2` is given, `lo2[e]..hi2[e]`. In a passage read by two streams an epoch's known sites are one run (the restriction), and the
// sites that read an epoch are two (the known sites of the epoch after it and the open places that stand in that epoch). An integer
// sum released once, so the runs' order is free. One thread an entry.
template <typename V>
__device__ void level_chart_spans(const V *rows, const int64_t *h, const uint32_t *lo, const uint32_t *hi, const uint32_t *lo2, const uint32_t *hi2, uint64_t epochs, uint32_t H, uint32_t width, int64_t *out, uint32_t *status) {
    const uint64_t per = (uint64_t)H * width;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < epochs * per; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t e = c / per, kc = c % per;
        const uint32_t k = kc / width, i = kc % width;
        wide sum = 0;
        for (uint32_t t = lo[e]; t < hi[e]; t++) {
            sum += (wide)h[(uint64_t)t * H + k] * (wide)rows[(uint64_t)t * width + i];
        }
        if (lo2) {
            for (uint32_t t = lo2[e]; t < hi2[e]; t++) {
                sum += (wide)h[(uint64_t)t * H + k] * (wide)rows[(uint64_t)t * width + i];
            }
        }
        out[c] = fit64(rel(sum, MOVE_BITS), status);
    }
}

extern "C" __global__ void field_level_chart32_spans(FieldWords w, const int32_t *rows, const int64_t *h, const uint32_t *lo, const uint32_t *hi, const uint32_t *lo2, const uint32_t *hi2, uint64_t epochs, uint32_t H, uint32_t width, int64_t *out) {
    level_chart_spans<int32_t>(rows, h, lo, hi, lo2, hi2, epochs, H, width, out, w.status);
}

extern "C" __global__ void field_level_chart64_spans(FieldWords w, const int64_t *rows, const int64_t *h, const uint32_t *lo, const uint32_t *hi, const uint32_t *lo2, const uint32_t *hi2, uint64_t epochs, uint32_t H, uint32_t width, int64_t *out) {
    level_chart_spans<int64_t>(rows, h, lo, hi, lo2, hi2, epochs, H, width, out, w.status);
}

// [definition; theory, November 13, the design record §4.9] **Each place's row from its epoch's harmonic blocks** (the host's
// `uncharted`): `release(Σ_k h[t][k] v[e(t)][k W + c], 30)`, added into `dst[t][c]` (`add`) or written there. One thread an entry.
// [the record of the two streams §11] A site that reads no epoch (`LEVEL_NONE`: in a passage read by two streams, a site of the first
// epoch, or an open place whose epoch is the first) takes nothing: its row is left as it stands (`add`) or written zero.
#define LEVEL_NONE 0xFFFFFFFFu
extern "C" __global__ void field_level_unchart(FieldWords w, const int64_t *v, const int64_t *h, const uint32_t *epoch, uint32_t H, uint32_t width, int64_t *dst, uint32_t add) {
    const uint64_t cells = (uint64_t)w.T * width;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / width;
        const uint32_t i = c % width;
        if (epoch[t] == LEVEL_NONE) {
            if (!add) {
                dst[c] = 0;
            }
            continue;
        }
        const int64_t *vt = v + (uint64_t)epoch[t] * H * width;
        wide sum = 0;
        for (uint32_t k = 0; k < H; k++) {
            sum += (wide)h[t * H + k] * (wide)vt[(uint64_t)k * width + i];
        }
        const int64_t r = fit64(rel(sum, MOVE_BITS), w.status);
        dst[c] = add ? fit64((wide)dst[c] + (wide)r, w.status) : r;
    }
}

// [definition; the formal thread, November 27 08:51 UTC; the lead's build] **The level's slow store** (the host's `bank_scan`):
// `m_q(j) = rel(rot_q(j) ⊗ m_q(j − 1), 30) + x¹_j` over the batch's epochs in order, each region's first epoch's turn zero, so each region
// opens empty; `bank[j][q][re D₁, im D₁]`. One thread a ring and coordinate, the epochs in sequence.
extern "C" __global__ void field_level_bank_scan(FieldWords w, const int64_t *rot, const int64_t *x1, uint32_t R, uint32_t D1, uint64_t epochs, int64_t *bank) {
    const uint64_t cells = (uint64_t)R * D1;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t q = c / D1;
        const uint32_t i = c % D1;
        wide pre = 0, pim = 0;
        for (uint64_t j = 0; j < epochs; j++) {
            const wide rr = rot[(j * R + q) * 2];
            const wide ri = rot[(j * R + q) * 2 + 1];
            const int64_t re = fit64(rel(rr * pre - ri * pim, MOVE_BITS) + (wide)x1[j * D1 + i], w.status);
            const int64_t im = fit64(rel(rr * pim + ri * pre, MOVE_BITS), w.status);
            bank[(j * R + q) * 2 * D1 + i] = re;
            bank[(j * R + q) * 2 * D1 + D1 + i] = im;
            pre = re;
            pim = im;
        }
    }
}

// The slow store's reverse (the host's `bank_return`): from each epoch's bank covector, `δm_q(j) = δbank_q(j) + rot_q(j + 1)ᵀ δm_q(j + 1)`
// (the carry released at `2^(−30)`), each ring's part of the restricted states' covector `Re δm_q(j)` written whole into `dq[q][j][D₁]`.
// One thread a ring and coordinate, the epochs in reverse.
extern "C" __global__ void field_level_bank_back(FieldWords w, const int64_t *rot, const int64_t *dbank, uint32_t R, uint32_t D1, uint64_t epochs, wide *dq) {
    const uint64_t cells = (uint64_t)R * D1;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t q = c / D1;
        const uint32_t i = c % D1;
        wide cre = 0, cim = 0;
        for (uint64_t jj = epochs; jj > 0; jj--) {
            const uint64_t j = jj - 1;
            const wide re = cre + (wide)dbank[(j * R + q) * 2 * D1 + i];
            const wide im = cim + (wide)dbank[(j * R + q) * 2 * D1 + D1 + i];
            dq[((uint64_t)q * epochs + j) * D1 + i] = re;
            const wide rr = rot[(j * R + q) * 2];
            const wide ri = rot[(j * R + q) * 2 + 1];
            cre = rel(rr * re + ri * im, MOVE_BITS);
            cim = rel(rr * im - ri * re, MOVE_BITS);
        }
    }
}

// The restricted states' covector from the slow store, `δx¹_j = Σ_q dq[q][j]`, summed whole and added into `dx` (`[j][D₁]`).
extern "C" __global__ void field_level_bank_sum(FieldWords w, const wide *dq, uint32_t R, uint32_t D1, uint64_t epochs, int64_t *dx) {
    const uint64_t cells = epochs * D1;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        wide sum = 0;
        for (uint32_t q = 0; q < R; q++) {
            sum += dq[(uint64_t)q * cells + c];
        }
        dx[c] = fit64((wide)dx[c] + (wide)fit64(sum, w.status), w.status);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// [measurement; theory, November 12, P50 step 0b] **The card's yardsticks**: two readings of the card itself, no law and no
// state (the engine's record, §2 and §6 step 0). They replace the published ceilings in the count of a site's arithmetic.
//
// Narrow products: a site's map at its shape (64 outputs by 64 inputs) held in a block's shared memory, `table[i][o]`, each
// product two 32-bit words into a 64-bit sum (`mad.wide.u32`). The block's 64 sites' inputs `x[i][s]` stand beside it; after
// each pass over the inputs every sum's low word becomes the next pass's input (the map iterated), so no pass can be read
// from the one before. `cell`: one thread a cell (site, output), the shape of `affine_tiled` (4 sites a block of 256).
// `tile`: one thread four outputs of four sites (64 sites a block), each pair of words read once for sixteen products.
#define YARD_N 64
extern "C" __global__ void field_yard_products_cell(const uint32_t *table, const uint32_t *input, uint64_t *out, uint32_t passes) {
    __shared__ uint32_t t[YARD_N * YARD_N];
    __shared__ uint32_t x[YARD_N * 4];
    for (uint32_t c = threadIdx.x; c < YARD_N * YARD_N; c += blockDim.x) {
        t[c] = table[c];
    }
    const uint32_t o = threadIdx.x % YARD_N, s = threadIdx.x / YARD_N;
    for (uint32_t c = threadIdx.x; c < YARD_N * 4; c += blockDim.x) {
        x[c] = input[((uint64_t)blockIdx.x * YARD_N * 4 + c) % (YARD_N * YARD_N)] ^ blockIdx.x;
    }
    __syncthreads();
    uint64_t acc = 0;
    for (uint32_t pass = 0; pass < passes; ++pass) {
#pragma unroll 16
        for (uint32_t i = 0; i < YARD_N; ++i) {
            acc += (uint64_t)t[i * YARD_N + o] * (uint64_t)x[i * 4 + s];
        }
        __syncthreads();
        x[o * 4 + s] = (uint32_t)acc;
        __syncthreads();
    }
    out[(uint64_t)blockIdx.x * blockDim.x + threadIdx.x] = acc;
}

extern "C" __global__ void field_yard_products_tile(const uint32_t *table, const uint32_t *input, uint64_t *out, uint32_t passes) {
    __shared__ __align__(16) uint32_t t[YARD_N * YARD_N];
    __shared__ __align__(16) uint32_t x[YARD_N * YARD_N];
    for (uint32_t c = threadIdx.x; c < YARD_N * YARD_N; c += blockDim.x) {
        t[c] = table[c];
        x[c] = input[c] ^ blockIdx.x;
    }
    __syncthreads();
    const uint32_t to = threadIdx.x % 16, ts = threadIdx.x / 16;
    uint64_t acc[4][4] = {};
    for (uint32_t pass = 0; pass < passes; ++pass) {
#pragma unroll 4
        for (uint32_t i = 0; i < YARD_N; ++i) {
            const uint4 tv = *reinterpret_cast<const uint4 *>(&t[i * YARD_N + 4 * to]);
            const uint4 xv = *reinterpret_cast<const uint4 *>(&x[i * YARD_N + 4 * ts]);
            const uint32_t ta[4] = {tv.x, tv.y, tv.z, tv.w}, xa[4] = {xv.x, xv.y, xv.z, xv.w};
#pragma unroll
            for (int a = 0; a < 4; ++a) {
#pragma unroll
                for (int b = 0; b < 4; ++b) {
                    acc[a][b] += (uint64_t)ta[a] * (uint64_t)xa[b];
                }
            }
        }
        __syncthreads();
#pragma unroll
        for (int a = 0; a < 4; ++a) {
#pragma unroll
            for (int b = 0; b < 4; ++b) {
                x[(4 * to + a) * YARD_N + 4 * ts + b] = (uint32_t)acc[a][b];
            }
        }
        __syncthreads();
    }
    uint64_t sum = 0;
#pragma unroll
    for (int a = 0; a < 4; ++a) {
#pragma unroll
        for (int b = 0; b < 4; ++b) {
            sum ^= acc[a][b];
        }
    }
    out[(uint64_t)blockIdx.x * blockDim.x + threadIdx.x] = sum;
}

// Octets: a store of 32-bit words read in order (sixteen octets a thread a step, the grid striding the store), written in order,
// and gathered eight words at a time at a random entry of a random row (rows of `entries` entries of eight words, the shape of a
// skin row: a pair's eight modes), each gather thirty-two octets at their own sector. The sums are written so no read is idle.
extern "C" __global__ void field_yard_read(const uint4 *store, uint64_t quads, uint64_t *out) {
    uint32_t acc = 0;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < quads; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint4 v = store[c];
        acc ^= v.x ^ v.y ^ v.z ^ v.w;
    }
    out[(uint64_t)blockIdx.x * blockDim.x + threadIdx.x] = acc;
}

extern "C" __global__ void field_yard_write(uint4 *store, uint64_t quads, uint32_t seed) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < quads; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t v = (uint32_t)c ^ seed;
        store[c] = make_uint4(v, v + 1, v + 2, v + 3);
    }
}

extern "C" __global__ void field_yard_gather(const uint4 *store, uint32_t rows, uint32_t entries, uint32_t gathers, uint32_t seed, uint64_t *out) {
    const uint64_t thread = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint64_t state = (thread + 1) * 0x9E3779B97F4A7C15ull ^ seed;
    uint32_t acc = 0;
    for (uint32_t k = 0; k < gathers; ++k) {
        state = state * 6364136223846793005ull + 1442695040888963407ull;
        const uint32_t hi = (uint32_t)(state >> 32), lo = (uint32_t)state;
        const uint32_t row = __umulhi(hi, rows), col = __umulhi(lo, entries);
        const uint64_t quad = ((uint64_t)row * entries + col) * 2;
        const uint4 a = store[quad], b = store[quad + 1];
        acc ^= a.x ^ a.y ^ a.z ^ a.w ^ b.x ^ b.y ^ b.z ^ b.w;
    }
    out[thread] = acc;
}

// [measurement; theory, November 12, P53 item 1 (G120)] **The rows' memory without their arithmetic** (a ruler; only the ruler build of the
// profile example launches it): `field_contact_rows` with every load, store and atomic at its offset and in its order, and every product, release,
// quotient and the sums between them replaced by an exclusive-or of the loaded words into the word each store writes, so no load is dropped.
// Its stores and atomics go to scratch arrays of the layouts the entry writes (`dp`, `dq`, `ds`, the block covector `dpb`, `cds`, the difference
// arrays `cw`, `cv`, and the material covector's temperature words), so the state's bytes are the law's. It runs immediately before the entry at
// each launch, reading what the entry reads (and its own scratch `dpb` where the entry reads its own). The covector's near and far magnitudes,
// a reading, are left out as the entry leaves them out in a learner's run.
__device__ __forceinline__ uint64_t xw(wide v) {
    return (uint64_t)v ^ (uint64_t)((uwide)v >> 64);
}

extern "C" __global__ void __launch_bounds__(REV_ROWS * 32, 6) field_yard_rows(FieldWords w, uint32_t h, const int64_t *dyh, int64_t *ds, int64_t *dq, int64_t *dps, wide *dpbs, int64_t *cdss, wide *cws, wide *cvs, wide *gcovs) {
    __shared__ uint32_t stj[REV_ROWS][32], stk[REV_ROWS][32];
    __shared__ int64_t dss[REV_ROWS][32];
    __shared__ uint64_t dpcs[REV_ROWS][MAX_CROWD_SLOTS];
    __shared__ int64_t dsks[REV_ROWS][MAX_CROWD_SLOTS];
    __shared__ uint64_t cnts[REV_ROWS][32];
    __shared__ uint32_t crlo[REV_ROWS][32], crhi[REV_ROWS][32], crlv[REV_ROWS][32];
    __shared__ RowCls rcs[REV_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n, classes = w.nclasses;
    const uint32_t parts = span_parts(S);
    const bool active = lane < S * parts;
    const uint32_t entry = lane % S, part = lane / S, m = entry % n;
    const bool still = skinless(w, h);
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    for (uint64_t g = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; g < w.T; g += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint64_t hg = (uint64_t)h * w.T + g;
        if (skipped_row(w, g)) {
            if (lane < S) {
                const uint32_t mc = h * n + lane % n;
                const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
                dps[slot] = 0;
                dq[slot] = 0;
            }
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint32_t i = w.site_pos[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        // [the strand's two streams] The receiver's place and the sites it can hear (its position and every site where the batch holds no strand).
        const uint32_t ip = place_of(w, g), heard = heard_of(w, r, sites);
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const uint64_t *e = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        int64_t *dsr = ds + w.region_eoff[r] + (uint64_t)i * sites;
        wide *dpr = dpbs + w.region_eoff[r] + (uint64_t)i * sites;
        const uint64_t srow = support_row(w, r, i);
        const int64_t *dyi = dyh + hg * S;
        const int64_t *values = w.vf + ((uint64_t)h * w.T + first) * S;
        const int64_t *words = w.qf + ((uint64_t)h * w.T + first) * S;
        const uint64_t prow0 = (uint64_t)h * rows1 + first + r;
        const wide *swp = w.sw + prow0 * S;
        const wide *svp = w.sv + prow0 * S;
        const uint64_t *scp = w.sc + prow0;
        const uint32_t nslots = rcs[warp].open && rcs[warp].stretch == 0 ? 0 : crowd_slots(heard);
        const int64_t *sbr = w.sb + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        const bool still_h = skinless(w, h), paced_h = paced_at(w, h, g);
        // The pair's value row and its skins (pair_dp8's loads), folded.
        const auto pair_dp8 = [&](uint32_t j, uint32_t k, uint32_t gap) -> uint64_t {
            const longlong2 *v2 = reinterpret_cast<const longlong2 *>(values + (uint64_t)j * S);
            uint64_t x = 0;
            if (!still_h) {
                if (paced_h) {
                    uint32_t dec[8];
                    pair_skins8(w, paced_index(w, h), srow + k, dec);
#pragma unroll
                    for (int l = 0; l < 8; l++) {
                        x ^= dec[l];
                    }
                } else {
                    const uint4 *d4 = reinterpret_cast<const uint4 *>(w.decay_t + ((uint64_t)h * w.dreach + gap) * 8);
                    const uint4 d0 = d4[0], d1 = d4[1];
                    x ^= d0.x ^ d0.y ^ d0.z ^ d0.w ^ d1.x ^ d1.y ^ d1.z ^ d1.w;
                }
            }
#pragma unroll
            for (int q = 0; q < 8; q++) {
                const longlong2 t = v2[q];
                x ^= (uint64_t)dyi[2 * q] ^ (uint64_t)t.x ^ (uint64_t)dyi[2 * q + 1] ^ (uint64_t)t.y;
            }
            return x;
        };
        {
            uint64_t count = 0;
            uint32_t lo = 0, hi_ = 0, lv = 0;
            if (lane < nslots && crowd_at(w, ip, heard, lane, &lo, &hi_, &lv, rcs[warp].stretch)) {
                count = scp[hi_ + 1] ^ scp[lo];
            }
            cnts[warp][lane] = count;
            crlo[warp][lane] = lo;
            crhi[warp][lane] = hi_;
            crlv[warp][lane] = lv;
        }
        __syncwarp();
        // Pass A.
        uint64_t weighted = 0;
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], ip, heard, k);
            if (j == UINT32_MAX) {
                continue;
            }
            const uint64_t p = e[j];
            const uint32_t gap = j > ip ? j - ip : ip - j;
            const uint64_t dpj = pair_dp8(j, k, gap);
            dpr[j] = (wide)(dpj ^ p);
            weighted ^= p ^ dpj;
        }
        if (cnts[warp][lane] != 0) {
            const uint32_t lo = crlo[warp][lane], hi_ = crhi[warp][lane], lv = crlv[warp][lane];
            uint64_t x = 0;
            for (uint32_t s = 0; s < S; s++) {
                const wide d = still_h ? (wide)1 : crowd_skin_ij(w, h, s % n, g, lv, lo > ip);
                x ^= (uint64_t)dyi[s] ^ xw(svp[(uint64_t)(hi_ + 1) * S + s]) ^ xw(svp[(uint64_t)lo * S + s]) ^ (uint64_t)d;
            }
            dpcs[warp][lane] = x;
            weighted ^= w.ce[hg * w.slots + lane] ^ x;
        }
        uint64_t mean = weighted;
        for (int o = 16; o > 0; o >>= 1) {
            mean ^= __shfl_xor_sync(0xFFFFFFFFu, mean, o);
        }
        // Pass B.
        uint64_t sum = 0, tacc = 0;
        for (uint32_t k0 = 0; k0 < K; k0 += 32) {
            const uint32_t k = k0 + lane;
            const uint32_t j = k < K ? support_at(members, off, rcs[warp], ip, heard, k) : UINT32_MAX;
            int64_t dsv = 0;
            if (j != UINT32_MAX) {
                const uint64_t x = e[j] ^ xw(dpr[j]) ^ mean;
                tacc ^= x ^ (uint64_t)sbr[j];
                dsv = (int64_t)x;
                dsr[j] = dsv;
            }
            dss[warp][lane] = dsv;
            stj[warp][lane] = j;
            stk[warp][lane] = k;
            __syncwarp();
            if (active) {
                for (uint32_t jj = part; jj < 32; jj += parts) {
                    const uint32_t jx = stj[warp][jj];
                    if (jx != UINT32_MAX) {
                        sum ^= (uint64_t)dss[warp][jj] ^ (uint64_t)skin_raw_at(w, h, m, g, srow + stk[warp][jj], jx > ip ? jx - ip : ip - jx) ^ (uint64_t)words[(uint64_t)jx * S + entry];
                    }
                }
            }
            __syncwarp();
        }
        // The crowds' lock and dz.
        if (cnts[warp][lane] != 0) {
            const uint32_t clo = crlo[warp][lane], chi = crhi[warp][lane], clv = crlv[warp][lane];
            const int64_t *wi = w.pq + ((uint64_t)h * w.T + g) * S;
            uint64_t x = w.ce[hg * w.slots + lane] ^ dpcs[warp][lane];
            for (uint32_t l = 0; l < n; l++) {
                x ^= (uint64_t)wi[l] ^ (uint64_t)wi[n + l] ^ xw(swp[(uint64_t)(chi + 1) * S + l]) ^ xw(swp[(uint64_t)clo * S + l]) ^ xw(swp[(uint64_t)(chi + 1) * S + n + l]) ^ xw(swp[(uint64_t)clo * S + n + l]) ^ (uint64_t)crowd_skin_raw(w, h, l, g, clv, clo > ip);
            }
            tacc ^= x;
            dsks[warp][lane] = (int64_t)x;
            if (w.cds != nullptr) {
                cdss[hg * w.slots + lane] = (int64_t)x;
            }
        }
        for (int o = 16; o > 0; o >>= 1) {
            tacc ^= __shfl_xor_sync(0xFFFFFFFFu, tacc, o);
        }
        if (lane == 0 && tacc != 0) {
            add_wide(gcovs + w.temper_at + 2 * h + (rcs[warp].open ? 1 : 0), (wide)tacc);
        }
        __syncwarp();
        if (active) {
            for (uint32_t jj = part; jj < nslots; jj += parts) {
                const uint64_t count = cnts[warp][jj];
                if (count == 0) {
                    continue;
                }
                const uint32_t lo = crlo[warp][jj], hi_ = crhi[warp][jj], lv = crlv[warp][jj];
                const uint64_t d = (uint64_t)crowd_skin_raw(w, h, m, g, lv, lo > ip);
                const uint64_t wsum = xw(swp[(uint64_t)(hi_ + 1) * S + entry]) ^ xw(swp[(uint64_t)lo * S + entry]);
                const uint64_t pw = (uint64_t)dsks[warp][jj] ^ d ^ wsum ^ (uint64_t)w.pq[((uint64_t)h * w.T + g) * S + entry] ^ count;
                sum ^= pw;
                add_wide(cws + (first + r + lo) * S + entry, (wide)pw);
                add_wide(cws + (first + r + hi_ + 1) * S + entry, -(wide)pw);
                const uint64_t pv = w.ce[hg * w.slots + jj] ^ (still ? (uint64_t)dyi[entry] : (uint64_t)crowd_carried_ij(w, h, m, g, lv, lo > ip, dyi[entry]));
                add_wide(cvs + (first + r + lo) * S + entry, (wide)pv);
                add_wide(cvs + (first + r + hi_ + 1) * S + entry, -(wide)pv);
            }
        }
        uint64_t folded = active ? sum : 0;
        for (uint32_t o = S; parts > 1 && o < 32; o <<= 1) {
            folded ^= __shfl_xor_sync(0xFFFFFFFFu, folded, (int)o);
        }
        if (lane < S) {
            const uint32_t mc = h * n + lane % n;
            const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
            dps[slot] = (int64_t)folded;
            dq[slot] = 0;
        }
        __syncwarp();
    }
}

// [measurement; theory, November 12, P54 item 1] **The words' occupied bits** (a ruler; only the ruler build of the profile example, feature
// `ruler-bits`, launches these): a histogram of each word's magnitude's binary length (0 for the zero word, to 128) by array and clock, over the
// pairs a receiver's support meets (the region block's words, the clock's skins by mode, a crowd's share at its live slots) or over a batch's
// rows. They read the law's arrays and write only their histograms.
#define BITS_BINS 129
__device__ __forceinline__ uint32_t bits_of_wide(wide v) {
    const uwide m = (uwide)(v < 0 ? -v : v);
    const uint64_t hi = (uint64_t)(m >> 64), lo = (uint64_t)m;
    return hi ? 128 - (uint32_t)__clzll((long long)hi) : lo ? 64 - (uint32_t)__clzll((long long)lo) : 0;
}

// `kind`: 0 the score or share e (u64, a head's block), 1 the lock sb (i64, a head's block), 2 ds (i64, one head's block), 3 dpb (128 bits, one head's
// block), 4 the clock's skin of mode `mode` (u32, the support stride; a paced head where its pace is not plain), 5 a crowd's share ce at its live slots;
// 6 the share e as kind 0, the definite rows' into `hist` and the open rows' into `hist + mode` (P56 item 1, by the receiver's kind).
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32) field_yard_bits_pairs(FieldWords w, uint32_t h, uint32_t kind, uint32_t mode, const void *arr, unsigned long long *hist) {
    __shared__ uint32_t local[2 * BITS_BINS];
    __shared__ RowCls rcs[CONTACT_ROWS];
    for (uint32_t c = threadIdx.x; c < 2 * BITS_BINS; c += blockDim.x) {
        local[c] = 0;
    }
    __syncthreads();
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t classes = w.nclasses;
    for (uint64_t g = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; g < w.T; g += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        if (skipped_row(w, g)) {
            continue;
        }
        const uint64_t hg = (uint64_t)h * w.T + g;
        const uint32_t r = w.site_region[g], i = w.site_pos[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        // [the strand's two streams] The receiver's place and the sites it can hear (its position and every site where the batch holds no strand).
        const uint32_t ip = place_of(w, g), heard = heard_of(w, r, sites);
        const uint32_t *members = w.members + (uint64_t)h * w.T + first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        if (kind == 5) {
            const uint32_t nslots = rcs[warp].open && rcs[warp].stretch == 0 ? 0 : crowd_slots(heard);
            uint32_t lo, hi_, lv;
            if (lane < nslots && crowd_at(w, ip, heard, lane, &lo, &hi_, &lv, rcs[warp].stretch)) {
                const uint64_t v = ((const uint64_t *)arr)[hg * w.slots + lane];
                atomicAdd(&local[v ? 64 - __clzll((long long)v) : 0], 1u);
            }
            continue;
        }
        if (kind == 4 && !paced_at(w, h, g)) {
            continue;
        }
        const uint64_t at = w.region_eoff[r] + (uint64_t)i * sites;
        const uint64_t srow = support_row(w, r, i);
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], ip, heard, k);
            if (j == UINT32_MAX) {
                continue;
            }
            uint32_t b = 0;
            if (kind == 0 || kind == 6) {
                const uint64_t v = ((const uint64_t *)arr)[(uint64_t)h * w.E + at + j];
                b = v ? 64 - (uint32_t)__clzll((long long)v) : 0;
                if (kind == 6 && rcs[warp].open) {
                    b += BITS_BINS;
                }
            } else if (kind == 1) {
                b = bits_of_wide((wide)((const int64_t *)arr)[(uint64_t)h * w.E + at + j]);
            } else if (kind == 2) {
                b = bits_of_wide((wide)((const int64_t *)arr)[at + j]);
            } else if (kind == 3) {
                b = bits_of_wide(((const wide *)arr)[at + j]);
            } else {
                const uint32_t v = ((const uint32_t *)arr)[((uint64_t)paced_index(w, h) * w.E2 + srow + k) * w.n + mode];
                b = v ? 32 - (uint32_t)__clz((int)v) : 0;
            }
            atomicAdd(&local[b], 1u);
        }
    }
    __syncthreads();
    for (uint32_t c = threadIdx.x; c < BITS_BINS; c += blockDim.x) {
        if (local[c]) {
            atomicAdd(&hist[c], (unsigned long long)local[c]);
        }
        if (kind == 6 && local[BITS_BINS + c]) {
            atomicAdd(&hist[mode + c], (unsigned long long)local[BITS_BINS + c]);
        }
    }
}

// A batch's rows: `kind` 0 a 64-bit signed word, 1 a 32-bit signed word, 2 a 128-bit word, 3 a 64-bit count.
extern "C" __global__ void field_yard_bits_words(const void *arr, uint32_t kind, uint64_t count, unsigned long long *hist) {
    __shared__ uint32_t local[BITS_BINS];
    for (uint32_t c = threadIdx.x; c < BITS_BINS; c += blockDim.x) {
        local[c] = 0;
    }
    __syncthreads();
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < count; c += (uint64_t)gridDim.x * blockDim.x) {
        uint32_t b;
        if (kind == 0) {
            b = bits_of_wide((wide)((const int64_t *)arr)[c]);
        } else if (kind == 1) {
            b = bits_of_wide((wide)((const int32_t *)arr)[c]);
        } else if (kind == 2) {
            b = bits_of_wide(((const wide *)arr)[c]);
        } else {
            const uint64_t v = ((const uint64_t *)arr)[c];
            b = v ? 64 - (uint32_t)__clzll((long long)v) : 0;
        }
        atomicAdd(&local[b], 1u);
    }
    __syncthreads();
    for (uint32_t c = threadIdx.x; c < BITS_BINS; c += blockDim.x) {
        if (local[c]) {
            atomicAdd(&hist[c], (unsigned long long)local[c]);
        }
    }
}

// -------------------------------------------------------------------------------------------
// the opening's comparison at every place (P60, the design record of November 13 §4.4a)

#include "field_cavity.cuh"

// [measurement; theory, November 13, P61 item 3] The bits ruler a row: `out[r] = max_i |a[r·stride + i]|` over `width` words of 32 or 64 bits
// (`kind`), one thread a row. A reading of the site maps' operands; nothing the field computes reads it.
extern "C" __global__ void field_yard_rows_max(const void *a, uint32_t kind, uint64_t n, uint64_t stride, uint32_t width, uint64_t *out) {
    for (uint64_t r = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; r < n; r += (uint64_t)gridDim.x * blockDim.x) {
        uint64_t m = 0;
        for (uint32_t i = 0; i < width; i++) {
            const int64_t v = kind == 64 ? ((const int64_t *)a)[r * stride + i] : (int64_t)((const int32_t *)a)[r * stride + i];
            const uint64_t g = mag64(v);
            m = g > m ? g : m;
        }
        out[r] = m;
    }
}

// [definition; the lead, November 30, the run-time thread's ruling of 10:56 UTC] **The heard rows' bins** (`crate::field::heard`, the host's
// strand pass): after tick `tick`'s contact, each open place `g`'s share on each symbol over head `h`'s row, `π[g][u] = Σ_(j : u_j = u) p_j`, the
// row's entries at its region's sites as `contact_body` wrote them in the block `e` (zeroed before the tick, so an entry off the row's support
// reads zero), each source's symbol its class (a definite site's alone; an open place is no source). One thread a site; the shares are words
// on `2^(−SHARE_BITS)` and a row's sum is one, so a bin stands in 64 bits. A site that is not an open place, or a row skipped, reads zero.
extern "C" __global__ void field_heard_bins(FieldWords w, const uint64_t *e, uint32_t h, uint64_t *bins) {
    for (uint64_t g = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; g < w.T; g += (uint64_t)gridDim.x * blockDim.x) {
        uint64_t *row = bins + g * w.A;
        for (uint32_t u = 0; u < w.A; u++) {
            row[u] = 0;
        }
        if (!w.unresolved[g] || skipped_row(w, g)) {
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        const uint64_t *erow = e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        for (uint32_t j = 0; j < sites; j++) {
            const uint64_t p = erow[j];
            if (p == 0 || !definite_site(w, first + j)) {
                continue;
            }
            const uint32_t u = w.classes[first + j];
            if (u < w.A) {
                row[u] += p;
            }
        }
    }
}

// [definition; the lead, November 30] **The heard rows' gate** at each open place: `g_t = rel(Σ_i a_i r̂_t[i], MATERIAL_BITS) + b`, `a` the
// material's `D` words at `gate` and `b` the one after them (on the faces' grain), `r̂_t` the face's read of the place (`read`, `[t][D]`).
// One thread a site; zero where the site is no open place.
extern "C" __global__ void field_heard_gate(FieldWords w, const int32_t *gate, const int32_t *read, int64_t *gt) {
    for (uint64_t g = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; g < w.T; g += (uint64_t)gridDim.x * blockDim.x) {
        if (!w.unresolved[g] || skipped_row(w, g)) {
            gt[g] = 0;
            continue;
        }
        wide sum = 0;
        for (uint32_t i = 0; i < w.D; i++) {
            sum += (wide)gate[i] * (wide)read[g * w.D + i];
        }
        gt[g] = fit64(rel(sum, MATERIAL_BITS) + (wide)gate[w.D], w.status);
    }
}

// [definition; the lead, November 30] **The heard rows in the lift**: at each open place, `v[i] = rel(Σ_u π[u] E[u][i], SHARE_BITS)` (the
// encoding rows at `enc`) and `y[i] += rel(g_t v[i], 16)`, the lift the tied face then reads. One thread a site and coordinate. The bins'
// sum regroups the host's sum over the row's sources by their symbols, with no release between, so the two give the same integers.
extern "C" __global__ void field_heard_lift(FieldWords w, const uint64_t *bins, const int64_t *gt, uint64_t enc, int64_t *lift) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = c / w.D;
        const uint32_t i = c % w.D;
        if (!w.unresolved[g] || skipped_row(w, g) || gt[g] == 0) {
            continue;
        }
        const uint64_t *row = bins + g * w.A;
        wide sum = 0;
        for (uint32_t u = 0; u < w.A; u++) {
            if (row[u] != 0) {
                sum += (wide)row[u] * (wide)w.theta[enc + (uint64_t)u * w.D + i];
            }
        }
        const wide v = rel(sum, SHARE_BITS);
        lift[c] = fit64((wide)lift[c] + rel((wide)gt[g] * v, 16), w.status);
    }
}

// [definition; the lead, November 30] **The heard rows' return, the gate's covector at each open place**: `v` again from the bins, then
// `dg_t = rel(Σ_i dy_i v_i, 16)` from the lift's covector `dy` (on `2^(−24)`). One thread a site; zero where the site is no open place.
extern "C" __global__ void field_heard_back_dg(FieldWords w, const uint64_t *bins, uint64_t enc, const int64_t *dy, wide *dg) {
    for (uint64_t g = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; g < w.T; g += (uint64_t)gridDim.x * blockDim.x) {
        dg[g] = 0;
        if (!w.unresolved[g] || skipped_row(w, g)) {
            continue;
        }
        const uint64_t *row = bins + g * w.A;
        wide total = 0;
        for (uint32_t i = 0; i < w.D; i++) {
            wide sum = 0;
            for (uint32_t u = 0; u < w.A; u++) {
                if (row[u] != 0) {
                    sum += (wide)row[u] * (wide)w.theta[enc + (uint64_t)u * w.D + i];
                }
            }
            total += (wide)dy[g * w.D + i] * rel(sum, SHARE_BITS);
        }
        dg[g] = rel(total, 16);
    }
}

// [definition; the lead, November 30] **The heard rows' return through the place**: `dv_i = rel(dy_i g_t, 16)` kept for the encodings and
// the bins, and the read's covector `dr̂_t[i] += rel(dg_t a_i, MATERIAL_BITS)` (added after `Rᵀ dy`, before the chart's adjoint). One thread a
// site and coordinate.
extern "C" __global__ void field_heard_back_dv(FieldWords w, const int32_t *gate, const int64_t *gt, const wide *dg, const int64_t *dy, int64_t *dv, int64_t *dr) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = c / w.D;
        const uint32_t i = c % w.D;
        if (!w.unresolved[g] || skipped_row(w, g)) {
            dv[c] = 0;
            continue;
        }
        dv[c] = fit64(rel((wide)dy[c] * (wide)gt[g], 16), w.status);
        dr[c] = fit64((wide)dr[c] + rel(dg[g] * (wide)gate[i], MATERIAL_BITS), w.status);
    }
}

// [definition; the lead, November 30] **The gate's own covector**: `a_i`'s `Σ_t dg_t r̂_t[i]` (the material family's `2^(−40)`) and `b`'s
// `Σ_t dg_t` (the faces', `2^(−24)`), one thread an entry, the sites summed in order. Written whole to `gc` (`D + 1` words).
extern "C" __global__ void field_heard_back_gate(FieldWords w, const wide *dg, const int32_t *read, wide *gc) {
    for (uint32_t i = blockIdx.x * blockDim.x + threadIdx.x; i <= w.D; i += gridDim.x * blockDim.x) {
        wide sum = 0;
        for (uint64_t g = 0; g < w.T; g++) {
            if (dg[g] != 0) {
                sum += i < w.D ? dg[g] * (wide)read[g * w.D + i] : dg[g];
            }
        }
        gc[i] = sum;
    }
}

// [definition; the lead, November 30] **The encodings' covector from the heard rows**: `δE(u)_i += Σ_t rel(π_t[u] dv_t[i], SHARE_BITS)` into
// the material's covector at `enc` (the tied back's grain), one thread an entry, the sites summed in order.
extern "C" __global__ void field_heard_back_e(FieldWords w, wide *gcov, uint64_t enc, const uint64_t *bins, const int64_t *dv) {
    const uint64_t cells = (uint64_t)w.A * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t u = c / w.D, i = c % w.D;
        wide sum = 0;
        for (uint64_t g = 0; g < w.T; g++) {
            const uint64_t p = bins[g * w.A + u];
            if (p != 0 && dv[g * w.D + i] != 0) {
                sum += rel((wide)p * (wide)dv[g * w.D + i], SHARE_BITS);
            }
        }
        gcov[enc + c] += sum;
    }
}

// [realization; the run-time thread's law of November 30 16:27 UTC (the two-receiver gate), the lead's card half] **The second face's
// share of the budget at a place**: the face of two receivers `[0, raw]` at temperature one through the field's own exponential, `B`, and
// `g = min(div_nearest(B(raw) 2^16, B's total), 2^16 − 1)` on `2^(−16)`: one half at a read of zero, zero far below it.
__device__ __forceinline__ wide heard_budget(const FieldWords &w, wide raw) {
    const wide one = (wide)1 << FACE_BITS;
    const wide peak = raw > 0 ? raw : 0;
    const uwide m0 = below_one_face(-peak, w.face, w.digits);
    const uwide m1 = below_one_face(raw - peak, w.face, w.digits);
    const wide g = div_nearest((wide)(m1 << FACE_BITS), (wide)(m0 + m1));
    return g < one - 1 ? g : one - 1;
}

// [realization; the run-time thread's law of November 30 (`Constitution::heard_mix`, `Constitution::heard_joined`), the lead's card half]
// **The heard shares joined with her face under one budget** (`HeardJoin::Shares`): at each open place whose row holds a symbol and whose
// gate stands above zero, `s[u] = rel(π[u], SHARE_BITS − COVECTOR_BITS)` from the bins, `σ = Σ_u s[u]`, `g` the two receivers' gate (`heard_budget`),
// `w = max(2^40 − g σ, 0)` and `J(a) = rel(w m(a) + g s[a] T, CONTACT_BITS + room)`, `room` the bit length of `A − 1`, written over her masses
// with their sum over her total. Her masses and total are copied first (`own_m`, `own_t`, every site), the face her covector reads. One warp a
// site; a place the gate holds at zero, or whose row holds no symbol, keeps her face bit for bit.
extern "C" __global__ void field_heard_join(FieldWords w, const uint64_t *bins, const int64_t *gt, uint64_t *masses, uwide *totals, uint64_t *own_m, uwide *own_t) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const wide one = (wide)1 << FACE_BITS;
    const unsigned room = w.A > 1 ? 32 - __clz(w.A - 1) : 0;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        uint64_t *mt = masses + t * w.A, *ot = own_m + t * w.A;
        const uwide total = totals[t];
        for (uint32_t c = lane; c < w.A; c += 32) {
            ot[c] = mt[c];
        }
        if (lane == 0) {
            own_t[t] = total;
        }
        if (!w.unresolved[t] || skipped_row(w, t)) {
            continue;
        }
        const uint64_t *row = bins + t * w.A;
        wide held = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            held += rel((wide)row[c], SHARE_BITS - COVECTOR_BITS);
        }
        held = warp_sum(held);
        const wide g = heard_budget(w, (wide)gt[t]);
        if (g == 0 || held == 0) {
            continue;
        }
        const wide budget = ((one << COVECTOR_BITS) - g * held) > 0 ? ((one << COVECTOR_BITS) - g * held) : 0;
        const wide tw = (wide)total;
        wide sum = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const wide j = rel(budget * (wide)mt[c] + g * rel((wide)row[c], SHARE_BITS - COVECTOR_BITS) * tw, CONTACT_BITS + room);
            mt[c] = (uint64_t)j;
            sum += j;
        }
        sum = warp_sum(sum);
        if (lane == 0) {
            totals[t] = (uwide)sum;
        }
    }
}

// [realization; the lead, December 2, the host's `Constitution::meet_terms`] **The two receivers' meet**: at each open place whose fovea's
// shares hold a symbol, her face `p` and the fovea's own face `f(u) = (s_u A + N)/(2^16 A)` (`s` the bins on `2^(−16)`, `N = 2^16 − Σ s`)
// pooled in the logarithm by their precisions: `z(u) = rel(div_nearest(−(H_f c_p(u) + H_p c_f(u)), H_p + H_f), 4)` (`c` the codes and
// `H` the entropies on `2^(−20)` bits, `level_face_code`), then her masses `2^(z − peak)` and their total written over hers; `α =
// div_nearest(H_f 2^16, S)`, `β = div_nearest(H_p 2^16, S)` kept in `ab` (`α = 2^16`, `β = 0` where no meet). Her masses and total are copied
// first (`own_m`, `own_t`). One warp a site; a skipped row or a place whose shares hold no symbol keeps her face.
extern "C" __global__ void field_meet_join(FieldWords w, const uint64_t *bins, uint64_t *masses, uwide *totals, uint64_t *own_m, uwide *own_t, wide *ab) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const wide one = (wide)1 << FACE_BITS;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        uint64_t *mt = masses + t * w.A, *ot = own_m + t * w.A;
        const uwide total = totals[t];
        for (uint32_t c = lane; c < w.A; c += 32) {
            ot[c] = mt[c];
        }
        if (lane == 0) {
            own_t[t] = total;
            ab[2 * t] = one;
            ab[2 * t + 1] = 0;
        }
        if (!w.unresolved[t] || skipped_row(w, t)) {
            continue;
        }
        const uint64_t *row = bins + t * w.A;
        wide held = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            held += (wide)(row[c] >> (SHARE_BITS - FACE_BITS));
        }
        held = warp_sum(held);
        if (held == 0) {
            continue;
        }
        const uwide rest = (uwide)(one > held ? one - held : 0);
        const uwide ftot = (uwide)one * w.A;
        wide hp = 0, hf = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const uwide fnum = (uwide)(row[c] >> (SHARE_BITS - FACE_BITS)) * w.A + rest;
            hp += (wide)ot[c] * (wide)level_face_code(ot[c], total);
            hf += (wide)fnum * (wide)level_face_code((uint64_t)fnum, ftot);
        }
        hp = warp_sum(hp) / (wide)total;
        hf = warp_sum(hf) / (wide)ftot;
        const wide both = hp + hf;
        const auto z_of = [&](uint32_t c) -> int64_t {
            const uwide fnum = (uwide)(row[c] >> (SHARE_BITS - FACE_BITS)) * w.A + rest;
            const wide cp = level_face_code(ot[c], total), cf = level_face_code((uint64_t)fnum, ftot);
            return (int64_t)rel(both == 0 ? -cp : div_nearest(-(hf * cp + hp * cf), both), READ_BITS - FACE_BITS);
        };
        int64_t peak = INT64_MIN;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const int64_t z = z_of(c);
            peak = z > peak ? z : peak;
        }
        peak = warp_max_signed(peak);
        wide sum = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const uint64_t m = below_one_face((wide)z_of(c) - (wide)peak, w.face, w.digits);
            mt[c] = m;
            sum += (wide)m;
        }
        sum = warp_sum(sum);
        if (lane == 0) {
            totals[t] = (uwide)sum;
            if (both != 0) {
                ab[2 * t] = div_nearest(hf << FACE_BITS, both);
                ab[2 * t + 1] = div_nearest(hp << FACE_BITS, both);
            }
        }
    }
}

// [the lead, December 2] Her logits' covector under the meet: `dz ← rel(α dz, 16)`, `dz` the meet's own (`m − e_x`, kept first in `cm`).
// One thread a site and symbol.
extern "C" __global__ void field_meet_scale(FieldWords w, int64_t *dz, int64_t *cm, const wide *ab) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.A;
        cm[c] = dz[c];
        dz[c] = fit64(rel(ab[2 * t] * (wide)dz[c], FACE_BITS), w.status);
    }
}

// [the lead, December 2, the host's `FoveaRows::meet_returned`] **Each kind's covector under the meet**: `rel(β Σ_u div_nearest(c(u) F_k(u) A,
// fnum(u)), 16)` for the held lags and the mirrors (their shares by class over the fovea's total), each centre's with its share; `c` the
// meet's covector, `fnum` the fovea's own face's numerators from the bins. `dbk` `[t][K]`. One thread a site.
extern "C" __global__ void field_meet_kinds_back(FieldWords w, const int64_t *cm, const uint64_t *bins, const uwide *weights, const uwide *wmir, const uwide *ftot, const uwide *pw, const uint32_t *pcls, const int64_t *ps, uint32_t H, uint32_t K, const wide *ab, wide *dbk) {
    const wide one = (wide)1 << FACE_BITS;
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        for (uint32_t k = 0; k < K; k++) {
            dbk[t * K + k] = 0;
        }
        if (!w.unresolved[t] || ftot[t] == 0) {
            continue;
        }
        const uint64_t *row = bins + t * w.A;
        wide held = 0;
        for (uint32_t c = 0; c < w.A; c++) {
            held += (wide)(row[c] >> (SHARE_BITS - FACE_BITS));
        }
        if (held == 0) {
            continue;
        }
        const uwide rest = (uwide)(one > held ? one - held : 0);
        const auto fnum = [&](uint32_t u) -> wide { return (wide)((uwide)(row[u] >> (SHARE_BITS - FACE_BITS)) * w.A + rest); };
        const auto term = [&](uint32_t u, int64_t f) -> wide { const wide fn_u = fnum(u); return fn_u == 0 ? 0 : div_nearest((wide)cm[t * w.A + u] * (wide)f * (wide)w.A, fn_u); };
        const uwide total = ftot[t];
        const wide beta = ab[2 * t + 1];
        wide dh = 0, dm = 0;
        for (uint32_t u = 0; u < w.A; u++) {
            const uwide all = weights[t * w.A + u];
            if (all == 0) {
                continue;
            }
            const uwide mir = wmir[t * w.A + u];
            uwide hl = all - mir;
            for (uint32_t h = 0; h < H; h++) {
                if (pw[t * H + h] != 0 && pcls[t * H + h] == u) {
                    hl -= pw[t * H + h];
                }
            }
            const int64_t fh = hl == 0 ? 0 : (int64_t)((hl << FACE_BITS) / total);
            const int64_t fm = mir == 0 ? 0 : (int64_t)((mir << FACE_BITS) / total);
            if (fh != 0) {
                dh += term(u, fh);
            }
            if (fm != 0) {
                dm += term(u, fm);
            }
        }
        dbk[t * K] = rel(beta * dh, FACE_BITS);
        dbk[t * K + 1] = rel(beta * dm, FACE_BITS);
        for (uint32_t h = 0; h < H && 2 + h < K; h++) {
            const int64_t sh = ps[t * H + h];
            if (sh != 0) {
                dbk[t * K + 2 + h] = rel(beta * term(pcls[t * H + h], sh), FACE_BITS);
            }
        }
    }
}

// [realization; the lead, December 2, the host's `FoveaRows::switch_logit` and `Constitution::switch_rho`] **The switch's ρ** at each open site:
// its log-odds `rel(⟨a′, q̄⟩, 24) + b` (the question's mean read inside an act, the bias alone outside), and `ρ = 2^ℓ/(1 + 2^ℓ)` on `2^(−16)`
// as the two-receiver face reads it. One thread a site.
// [the lead, December 2, the formal thread's G18] Under the running switch (`running` one) a site inside an act adds the act's evidence before
// it, `rel(Σ_(first ≤ s < t) ev[s], 4)` (`first` the site of the act's first place, `field_switch_evidence`).
// [the lead, December 2, the formal thread's G22] Where the bias is split (`split` one) a site outside every act reads the bias after the act's.
// [the lead, December 2, the formal thread's S1] Where the switch is read at each place (`placed` one, the host's `FoveaRows::placed`) a site
// inside an act also takes `rel(⟨a, r̂_t⟩, 24)` (`a` after the biases, `r̂_t` her read there, `fread`), and the running sum is heard through
// the gain after `a`, `rel(g Σ ev, 20)`.
extern "C" __global__ void field_switch_rho(FieldWords w, const int32_t *qbar, const uint32_t *sacts, const int32_t *sw, int64_t *rho, const int64_t *ev, const uint32_t *first, uint32_t running, uint32_t split, const int32_t *fread, uint32_t placed) {
    const uint32_t a0 = w.D + (split ? 2u : 1u);
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        wide l = 0;
        if (sacts[t] != 0xffffffffu) {
            for (uint32_t j = 0; j < w.D; j++) {
                l += (wide)sw[j] * (wide)qbar[t * w.D + j];
            }
            l = rel(l, MATERIAL_BITS);
            if (placed) {
                wide r = 0;
                for (uint32_t j = 0; j < w.D; j++) {
                    r += (wide)sw[a0 + j] * (wide)fread[t * w.D + j];
                }
                l += rel(r, MATERIAL_BITS);
            }
            if (running && first[t] != 0xffffffffu) {
                wide e = 0;
                for (uint64_t s = first[t]; s < t; s++) {
                    e += (wide)ev[s];
                }
                l += placed ? rel((wide)sw[a0 + w.D] * e, READ_BITS - FACE_BITS + FACE_BITS) : rel(e, READ_BITS - FACE_BITS);
            }
        }
        l += (wide)sw[(split && sacts[t] == 0xffffffffu) ? w.D + 1 : w.D];
        const wide peak = l > 0 ? l : 0;
        const wide m0 = (wide)below_one_face(-peak, w.face, w.digits), m1 = (wide)below_one_face(l - peak, w.face, w.digits);
        rho[t] = (int64_t)div_nearest(m1 << FACE_BITS, m0 + m1);
    }
}

// [realization; the lead, December 3, the walk's record §13.7] **Her bare face at the walk's symbols**: each site's shares
// `(m(c) << 62)/T` (the host's `walk_share`) at its region's class list (`lists[lo[t] .. lo[t] + n[t]]`, the region's distinct classes and the
// unit's mark), packed from `off[t]`; zero where the total is. The face is her face with the chart's term and before the fovea's map. One thread
// a site.
extern "C" __global__ void field_walk_gather(FieldWords w, const uint64_t *masses, const uwide *totals, const uint32_t *lists, const uint32_t *lo, const uint32_t *n, const uint64_t *off, uint64_t *out) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        const uwide total = totals[t];
        for (uint32_t j = 0; j < n[t]; j++) {
            const uint32_t c = lists[lo[t] + j];
            out[off[t] + j] = (total == 0 || c >= w.A) ? 0 : (uint64_t)(((uwide)masses[t * w.A + c] << UNIT_BITS) / total);
        }
    }
}

// [realization; the lead, December 3, the host's `Constitution::voted_terms`] **The voted join**: where the walkers' shares (`bins`, on
// `2^(−63)`, read on `2^(−16)`) hold a symbol, her face (kept in `own_m`, `own_t`) and the meet `p f/⟨p, f⟩` (`f` the walkers' numerators
// `s A + (2^16 − Σ s)`) at the walkers' mass `ρ`: `max(1, rel((2^16 − ρ) p + ρ m, 16))` a symbol on `2^(−62)`, `p = m 2^62/T`, the meet one
// quotient a symbol over the pairing rebased to 66 bits. Her face stands where they hold none. One warp a site.
extern "C" __global__ void field_vote_join(FieldWords w, const uint64_t *bins, uint64_t *masses, uwide *totals, uint64_t *own_m, uwide *own_t, const int64_t *rho) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uwide one = (uwide)1 << FACE_BITS;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        uint64_t *mt = masses + t * w.A, *ot = own_m + t * w.A;
        const uwide total = totals[t];
        for (uint32_t c = lane; c < w.A; c += 32) {
            ot[c] = mt[c];
        }
        if (lane == 0) {
            own_t[t] = total;
        }
        if (!w.unresolved[t] || skipped_row(w, t) || total == 0) {
            continue;
        }
        const uint64_t *row = bins + t * w.A;
        wide held = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            held += (wide)(row[c] >> (SHARE_BITS - FACE_BITS));
        }
        held = warp_sum(held);
        if (held == 0) {
            continue;
        }
        const uwide rest = (uwide)held < one ? one - (uwide)held : 0;
        uwide pairing = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            pairing += (uwide)ot[c] * ((uwide)(row[c] >> (SHARE_BITS - FACE_BITS)) * w.A + rest);
        }
        for (int o = 16; o > 0; o >>= 1) {
            pairing += shfl_wide(pairing, o);
        }
        if (pairing == 0) {
            continue;
        }
        unsigned bits = 0;
        for (uwide v = pairing; v != 0; v >>= 1) {
            bits++;
        }
        const unsigned rebase = bits > (128 - UNIT_BITS) ? bits - (128 - UNIT_BITS) : 0;
        const uwide pr = pairing >> rebase;
        const uwide r = rho[t] < 0 ? 0 : ((uwide)rho[t] > one ? one : (uwide)rho[t]);
        uwide sum = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const uwide term = (uwide)ot[c] * ((uwide)(row[c] >> (SHARE_BITS - FACE_BITS)) * w.A + rest);
            const uwide meet = ((term >> rebase) << UNIT_BITS) / pr;
            const uwide own = ((uwide)ot[c] << UNIT_BITS) / total;
            wide v = rel((wide)((one - r) * own + r * meet), FACE_BITS);
            const uint64_t m = (uint64_t)(v < 1 ? 1 : v);
            mt[c] = m;
            sum += m;
        }
        for (int o = 16; o > 0; o >>= 1) {
            sum += shfl_wide(sum, o);
        }
        if (lane == 0) {
            totals[t] = sum;
        }
    }
}

// [realization; the lead, December 3, the host's `Vote::returned`] **The voted join's return** at each compared site whose vote stood: with
// `β = ρ m(x)/((2^16 − ρ) p(x) + ρ m(x))` on `2^(−24)` (one nearest quotient, held at one), her logits' covector `dz(u) = rel((2^24 − β) p(u)
// + β m(u), 62) − [u = x] 2^24` (overwriting the face's), the switch's `ρ 2^8 − β`, and each listed symbol's share's `β (m(c) − [c = x] 2^62)
// 2^16 A/(f(c) 2^62)` (nearest; zero where `f(c)` is), packed as the gather's. `stood[t]` one where the vote stood. One thread a site.
extern "C" __global__ void field_vote_back(FieldWords w, const uint64_t *own_m, const uwide *own_t, const uint64_t *bins, const int64_t *rho, int64_t *dz, int64_t *dsw, uint32_t *stood, const uint32_t *lists, const uint32_t *lo, const uint32_t *n, const uint64_t *off, int64_t *by_share) {
    const wide one = (wide)1 << FACE_BITS, unit = (wide)1 << COVECTOR_BITS;
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        stood[t] = 0;
        dsw[t] = 0;
        for (uint32_t j = 0; j < n[t]; j++) {
            by_share[off[t] + j] = 0;
        }
        const uint32_t x = w.classes[t];
        const uwide total = own_t[t];
        if (!w.unresolved[t] || skipped_row(w, t) || total == 0 || x >= w.A) {
            continue;
        }
        const uint64_t *row = bins + t * w.A, *ot = own_m + t * w.A;
        uwide held = 0;
        for (uint32_t c = 0; c < w.A; c++) {
            held += (uwide)(row[c] >> (SHARE_BITS - FACE_BITS));
        }
        if (held == 0) {
            continue;
        }
        const uwide rest = held < (uwide)one ? (uwide)one - held : 0;
        const auto fnum = [&](uint32_t c) -> uwide { return (uwide)(row[c] >> (SHARE_BITS - FACE_BITS)) * w.A + rest; };
        uwide pairing = 0;
        for (uint32_t c = 0; c < w.A; c++) {
            pairing += (uwide)ot[c] * fnum(c);
        }
        if (pairing == 0) {
            continue;
        }
        unsigned bits = 0;
        for (uwide v = pairing; v != 0; v >>= 1) {
            bits++;
        }
        const unsigned rebase = bits > (128 - UNIT_BITS) ? bits - (128 - UNIT_BITS) : 0;
        const uwide pr = pairing >> rebase;
        const auto meet = [&](uint32_t c) -> wide { return (wide)((((uwide)ot[c] * fnum(c)) >> rebase << UNIT_BITS) / pr); };
        const auto own = [&](uint32_t c) -> wide { return (wide)(((uwide)ot[c] << UNIT_BITS) / total); };
        const wide r = rho[t] < 0 ? 0 : (rho[t] > one ? one : (wide)rho[t]);
        const wide theirs = r * meet(x);
        wide den = (one - r) * own(x) + theirs;
        den = den > 1 ? den : 1;
        wide beta = div_nearest(theirs << COVECTOR_BITS, den);
        beta = beta < unit ? beta : unit;
        for (uint32_t u = 0; u < w.A; u++) {
            dz[t * w.A + u] = (int64_t)(rel((unit - beta) * own(u) + beta * meet(u), UNIT_BITS) - (u == x ? unit : 0));
        }
        dsw[t] = (int64_t)((r << (COVECTOR_BITS - FACE_BITS)) - beta);
        stood[t] = 1;
        for (uint32_t j = 0; j < n[t]; j++) {
            const uint32_t c = lists[lo[t] + j];
            if (c >= w.A || fnum(c) == 0) {
                continue;
            }
            const wide num = beta * (meet(c) - (c == x ? ((wide)1 << UNIT_BITS) : 0)) * (one * (wide)w.A);
            by_share[off[t] + j] = (int64_t)div_nearest(num, (wide)(fnum(c) << UNIT_BITS));
        }
    }
}

// [realization; the lead, December 2, the host's `Constitution::switch_evidence`] **A written place's evidence for the fovea** (the running
// switch): `level_face_code(mean, 2^16 A) − level_face_code(fnum(x), 2^16 A)`, `mean` the nearest quotient of `Σ_u m(u) fnum(u)` by her
// total (her own face, before the join), `fnum(u) = s_u A + N` the fovea's own numerators, `x` the site's class; zero at a skipped row or
// a place whose shares hold no symbol. One warp a site.
extern "C" __global__ void field_switch_evidence(FieldWords w, const uint64_t *bins, const uint64_t *masses, const uwide *totals, int64_t *ev) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const wide one = (wide)1 << FACE_BITS;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        if (!w.unresolved[t] || skipped_row(w, t)) {
            if (lane == 0) {
                ev[t] = 0;
            }
            continue;
        }
        const uint64_t *row = bins + t * w.A;
        wide held = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            held += (wide)(row[c] >> (SHARE_BITS - FACE_BITS));
        }
        held = warp_sum(held);
        const uint32_t x = w.classes[t];
        if (held == 0 || x >= w.A) {
            if (lane == 0) {
                ev[t] = 0;
            }
            continue;
        }
        const wide rest = one > held ? one - held : 0;
        wide sum = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            sum += (wide)masses[t * w.A + c] * ((wide)(row[c] >> (SHARE_BITS - FACE_BITS)) * w.A + rest);
        }
        sum = warp_sum(sum);
        if (lane == 0) {
            const wide mean = div_nearest(sum, (wide)totals[t]);
            const wide fx = (wide)(row[x] >> (SHARE_BITS - FACE_BITS)) * w.A + rest;
            const uwide den = (uwide)one * w.A;
            ev[t] = level_face_code((uint64_t)(mean > 0 ? mean : 1), den) - level_face_code((uint64_t)(fx > 0 ? fx : 1), den);
        }
    }
}

// [realization; the lead, December 2, the host's `Constitution::switched_terms`] **The switched series**: at each open place whose fovea's
// shares hold a symbol, `f′ = (1 − ρ) u + ρ f` (numerators `(2^16 − ρ) 2^16 + ρ (s_u A + N)` over `2^32 A`) joined with her face as evidence
// added, `z(u) = rel(−(c_p(u) + c_f′(u)), 4)`, her masses `2^(z − peak)` and their total written over hers. Her masses and total are copied
// first. One warp a site; a skipped row or a place whose shares hold no symbol keeps her face.
extern "C" __global__ void field_switch_join(FieldWords w, const uint64_t *bins, uint64_t *masses, uwide *totals, uint64_t *own_m, uwide *own_t, const int64_t *rho) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const wide one = (wide)1 << FACE_BITS;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        uint64_t *mt = masses + t * w.A, *ot = own_m + t * w.A;
        const uwide total = totals[t];
        for (uint32_t c = lane; c < w.A; c += 32) {
            ot[c] = mt[c];
        }
        if (lane == 0) {
            own_t[t] = total;
        }
        if (!w.unresolved[t] || skipped_row(w, t)) {
            continue;
        }
        const uint64_t *row = bins + t * w.A;
        wide held = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            held += (wide)(row[c] >> (SHARE_BITS - FACE_BITS));
        }
        held = warp_sum(held);
        if (held == 0) {
            continue;
        }
        const uwide rest = (uwide)(one > held ? one - held : 0);
        const wide r = rho[t] < 0 ? 0 : (rho[t] > one ? one : rho[t]);
        const uwide ftot = (uwide)one * (uwide)one * w.A;
        const auto z_of = [&](uint32_t c) -> int64_t {
            const uwide fnum = (uwide)(row[c] >> (SHARE_BITS - FACE_BITS)) * w.A + rest;
            uwide fp = (uwide)(one - r) * (uwide)one + (uwide)r * fnum;
            fp = fp > 0 ? fp : 1;
            return (int64_t)rel(-((wide)level_face_code(ot[c], total) + (wide)level_face_code((uint64_t)fp, ftot)), READ_BITS - FACE_BITS);
        };
        int64_t peak = INT64_MIN;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const int64_t z = z_of(c);
            peak = z > peak ? z : peak;
        }
        peak = warp_max_signed(peak);
        wide sum = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const uint64_t m = below_one_face((wide)z_of(c) - (wide)peak, w.face, w.digits);
            mt[c] = m;
            sum += (wide)m;
        }
        sum = warp_sum(sum);
        if (lane == 0) {
            totals[t] = (uwide)sum;
        }
    }
}

// [the lead, December 2, the host's `FoveaRows::switch_returned`] **The kinds' and the switch's covectors under the switched series**, from
// the joined covector `c = m − e_x` (`dz`): with `fp(u) = (2^16 − ρ) 2^16 + ρ fnum(u)`, the ratios `f/f′ = fnum 2^32/fp`, `u/f′ = 2^48/fp`
// and `F/f′ = F 2^32 A/fp` on `2^(−16)`; a kind's `rel(ρ (Σ_u c F_k/f′ · 2^16 − W_k Σ_u c f/f′), 48)`, each centre's likewise, and the
// switch's `rel(ρ (2^16 − ρ) Σ_u c (f/f′ − u/f′), 48)`. `dbk` `[t][K]`, `dsw` `[t]`. One thread a site.
// [the formal thread's E1] where `runs` is one, the runs begun at an edge (`wrun`, by class) are the last kind, apart from the held lags.
extern "C" __global__ void field_switch_kinds_back(FieldWords w, const int64_t *dz, const uint64_t *bins, const uwide *weights, const uwide *wmir, const uwide *ftot, const uwide *pw, const uint32_t *pcls, const int64_t *ps, uint32_t H, uint32_t K, const int64_t *rho, wide *dbk, wide *dsw, const uwide *wrun, uint32_t runs, const uwide *wkey, uint32_t keys, const uwide *wslip, uint32_t slips, const uwide *wfig, uint32_t figs, uint32_t gb) {
    // [the formal thread's F2] where `figs` is one, the runs begun at a figure (`wfig`) are the last kind, and the last `FIG_ADDRESSES` slots of
    // `H` are the addresses, each one's covector at its three grades (from `gb`)
    const wide one = (wide)1 << FACE_BITS;
    const uint32_t HS = H - (figs ? FIG_ADDRESSES : 0u);
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        for (uint32_t k = 0; k < K; k++) {
            dbk[t * K + k] = 0;
        }
        dsw[t] = 0;
        if (!w.unresolved[t]) {
            continue;
        }
        const uint64_t *row = bins + t * w.A;
        wide held = 0;
        for (uint32_t c = 0; c < w.A; c++) {
            held += (wide)(row[c] >> (SHARE_BITS - FACE_BITS));
        }
        if (held == 0) {
            continue;
        }
        const wide rest = one > held ? one - held : 0;
        const wide r = rho[t] < 0 ? 0 : (rho[t] > one ? one : rho[t]);
        const int64_t *c = dz + t * w.A;
        const auto fnum = [&](uint32_t u) -> wide { return (wide)(row[u] >> (SHARE_BITS - FACE_BITS)) * w.A + rest; };
        const auto fp = [&](uint32_t u) -> wide { const wide v = (one - r) * one + r * fnum(u); return v > 0 ? v : 1; };
        const auto share = [&](uint32_t u, int64_t f) -> wide { return div_nearest((wide)f * one * one * (wide)w.A, fp(u)); };
        wide s2 = 0, sw = 0;
        for (uint32_t u = 0; u < w.A; u++) {
            const wide ratio = div_nearest(fnum(u) * one * one, fp(u));
            const wide uni = div_nearest(one * one * one, fp(u));
            s2 += (wide)c[u] * ratio;
            sw += (wide)c[u] * (ratio - uni);
        }
        dsw[t] = rel(r * (one - r) * sw, 3 * FACE_BITS);
        if (K == 0 || ftot[t] == 0) {
            continue;
        }
        const uwide total = ftot[t];
        wide s1h = 0, s1m = 0, wh = 0, wmk = 0, s1r = 0, wr = 0, s1k = 0, wky = 0, s1s = 0, wsl = 0, s1f = 0, wfg = 0;
        for (uint32_t u = 0; u < w.A; u++) {
            const uwide all = weights[t * w.A + u];
            if (all == 0) {
                continue;
            }
            const uwide mir = wmir[t * w.A + u];
            const uwide run = runs ? wrun[t * w.A + u] : 0;
            const uwide key = keys ? wkey[t * w.A + u] : 0;
            const uwide slp = slips ? wslip[t * w.A + u] : 0;
            const uwide fgr = figs ? wfig[t * w.A + u] : 0;
            uwide hl = all - mir - run - key - slp - fgr;
            for (uint32_t h = 0; h < H; h++) {
                if (pw[t * H + h] != 0 && pcls[t * H + h] == u) {
                    hl -= pw[t * H + h];
                }
            }
            const int64_t fh = hl == 0 ? 0 : (int64_t)((hl << FACE_BITS) / total);
            const int64_t fm = mir == 0 ? 0 : (int64_t)((mir << FACE_BITS) / total);
            const int64_t fr = run == 0 ? 0 : (int64_t)((run << FACE_BITS) / total);
            const int64_t fk = key == 0 ? 0 : (int64_t)((key << FACE_BITS) / total);
            if (fk != 0) {
                s1k += (wide)c[u] * share(u, fk);
                wky += fk;
            }
            const int64_t fs = slp == 0 ? 0 : (int64_t)((slp << FACE_BITS) / total);
            if (fs != 0) {
                s1s += (wide)c[u] * share(u, fs);
                wsl += fs;
            }
            const int64_t ff = fgr == 0 ? 0 : (int64_t)((fgr << FACE_BITS) / total);
            if (ff != 0) {
                s1f += (wide)c[u] * share(u, ff);
                wfg += ff;
            }
            if (fh != 0) {
                s1h += (wide)c[u] * share(u, fh);
                wh += fh;
            }
            if (fm != 0) {
                s1m += (wide)c[u] * share(u, fm);
                wmk += fm;
            }
            if (fr != 0) {
                s1r += (wide)c[u] * share(u, fr);
                wr += fr;
            }
        }
        dbk[t * K] = rel(r * (s1h * one - wh * s2), 3 * FACE_BITS);
        dbk[t * K + 1] = rel(r * (s1m * one - wmk * s2), 3 * FACE_BITS);
        // [the formal thread's V1] the runs begun at an edge the last kind, or the one before the keys where they stand
        // [the formal thread's F1] then the key's, then the slips' last, where each stands
        if (runs && K > 2 + keys + slips + figs) {
            dbk[t * K + K - 1 - keys - slips - figs] = rel(r * (s1r * one - wr * s2), 3 * FACE_BITS);
        }
        if (keys && K > 2 + slips + figs) {
            dbk[t * K + K - 1 - slips - figs] = rel(r * (s1k * one - wky * s2), 3 * FACE_BITS);
        }
        if (slips && K > 2 + figs) {
            dbk[t * K + K - 1 - figs] = rel(r * (s1s * one - wsl * s2), 3 * FACE_BITS);
        }
        if (figs && K > 2) {
            dbk[t * K + K - 1] = rel(r * (s1f * one - wfg * s2), 3 * FACE_BITS);
        }
        for (uint32_t h = 0; h < HS && 2 + h < K; h++) {
            const int64_t sh = ps[t * H + h];
            if (sh != 0) {
                const uint32_t u = pcls[t * H + h];
                dbk[t * K + 2 + h] = rel(r * ((wide)c[u] * share(u, sh) * one - (wide)sh * s2), 3 * FACE_BITS);
            }
        }
        // [the formal thread's F2] each address's, one quotient an address, at its three grades
        for (uint32_t j = 0; figs && j < FIG_ADDRESSES; j++) {
            const int64_t sh = ps[t * H + HS + j];
            if (sh != 0) {
                const uint32_t u = pcls[t * H + HS + j];
                const wide v = rel(r * ((wide)c[u] * share(u, sh) * one - (wide)sh * s2), 3 * FACE_BITS);
                const uint32_t uk = j / 2;
                dbk[t * K + gb + uk / FIG_DEPTH] += v;
                dbk[t * K + gb + UNIT_DEPTH + uk % FIG_DEPTH] += v;
                dbk[t * K + gb + UNIT_DEPTH + FIG_DEPTH + j % 2] += v;
            }
        }
    }
}

// [the lead, December 2, the formal thread's G22] **Each act's question for the key's gain**: row `r`'s question's mean read, the one its first
// site holds (`firsts[r]`), into `out` `[R][D]`. One thread an entry.
extern "C" __global__ void field_switch_row_questions(FieldWords w, const int32_t *qbar, const uint32_t *firsts, uint32_t R, int32_t *out) {
    for (uint64_t k = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; k < (uint64_t)R * w.D; k += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t r = k / w.D, j = k % w.D;
        out[k] = qbar[(uint64_t)firsts[r] * w.D + j];
    }
}

// [the lead, December 2, the formal thread's G29] **The fovea's own comparison under the switched series** (the host's
// `FoveaRows::hypotheses_own`, as `field_fovea_kinds_back` adds it under the budget): at each compared site whose fovea weighs
// hypotheses, every kind (`own` 1) or the centres alone (`own` 2) also take `(w_k 2^24)/T − (w_k(x) A 2^24)/(W_x A + N)`, `x` the site's
// symbol, into `dbk` `[t][K]` after `field_switch_kinds_back`. One thread a site.
extern "C" __global__ void field_switch_own(FieldWords w, const uint32_t *fn, const uwide *weights, const uwide *wmir, const uwide *ftot, const uwide *pw, const uint32_t *pcls, uint32_t H, uint32_t K, const uwide *none, uint32_t own, const uint64_t *wm, wide *dbk, const uwide *wrun, uint32_t runs, const uwide *wkey, uint32_t keys, const uwide *wslip, uint32_t slips, const uwide *wfig, uint32_t figs, uint32_t gb) {
    const uint32_t HS = H - (figs ? FIG_ADDRESSES : 0u);
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        if (!w.unresolved[t] || ftot[t] == 0) {
            continue;
        }
        const uwide total = ftot[t];
        const uint32_t x = w.classes[t];
        if (!(own && wm[t] != 0 && fn[t] > 0 && x < w.A)) {
            continue;
        }
        uwide tot_h = 0, tot_m = 0, on_h = 0, on_m = 0, tot_r = 0, on_r = 0, tot_k = 0, on_k = 0, tot_s = 0, on_s = 0, tot_f = 0, on_f = 0;
        for (uint32_t u = 0; u < w.A; u++) {
            const uwide all = weights[t * w.A + u];
            if (all == 0) {
                continue;
            }
            const uwide mir = wmir[t * w.A + u];
            const uwide run = runs ? wrun[t * w.A + u] : 0;
            const uwide key = keys ? wkey[t * w.A + u] : 0;
            const uwide slp = slips ? wslip[t * w.A + u] : 0;
            const uwide fgr = figs ? wfig[t * w.A + u] : 0;
            uwide held = all - mir - run - key - slp - fgr;
            for (uint32_t h = 0; h < H; h++) {
                if (pw[t * H + h] != 0 && pcls[t * H + h] == u) {
                    held -= pw[t * H + h];
                }
            }
            tot_h += held;
            tot_m += mir;
            tot_r += run;
            tot_k += key;
            tot_s += slp;
            tot_f += fgr;
            if (u == x) {
                on_h = held;
                on_m = mir;
                on_r = run;
                on_k = key;
                on_s = slp;
                on_f = fgr;
            }
        }
        const uwide den = weights[t * w.A + x] * (uwide)w.A + none[t];
        const auto part = [&](uwide tot, uwide on) -> wide { return (wide)((tot << COVECTOR_BITS) / total) - (den == 0 ? 0 : (wide)(((on * (uwide)w.A) << COVECTOR_BITS) / den)); };
        if (own == 1) {
            dbk[t * K] += part(tot_h, on_h);
            dbk[t * K + 1] += part(tot_m, on_m);
        }
        for (uint32_t h = 0; h < HS && 2 + h < K; h++) {
            const uwide ph = pw[t * H + h];
            dbk[t * K + 2 + h] += part(ph, pcls[t * H + h] == x ? ph : 0);
        }
        // [the formal thread's F2] the addresses' weights summed at each grade, then one quotient a grade
        if (figs) {
            uwide tg[FIG_GRADES], og[FIG_GRADES];
            for (uint32_t g = 0; g < FIG_GRADES; g++) {
                tg[g] = 0;
                og[g] = 0;
            }
            for (uint32_t j = 0; j < FIG_ADDRESSES; j++) {
                const uwide ph = pw[t * H + HS + j];
                if (ph == 0) {
                    continue;
                }
                const uint32_t uk = j / 2;
                const uint32_t gs[3] = {uk / FIG_DEPTH, UNIT_DEPTH + uk % FIG_DEPTH, UNIT_DEPTH + FIG_DEPTH + j % 2};
                for (uint32_t q = 0; q < 3; q++) {
                    tg[gs[q]] += ph;
                    if (pcls[t * H + HS + j] == x) {
                        og[gs[q]] += ph;
                    }
                }
            }
            for (uint32_t g = 0; g < FIG_GRADES; g++) {
                dbk[t * K + gb + g] += part(tg[g], og[g]);
            }
        }
        // [the formal thread's E1] the runs begun at an edge, the last kind ([the formal thread's V1] the one before the keys, the last,
        // where they stand)
        if (runs && K > 2 + keys + slips + figs) {
            dbk[t * K + K - 1 - keys - slips - figs] += part(tot_r, on_r);
        }
        if (keys && K > 2 + slips + figs) {
            dbk[t * K + K - 1 - slips - figs] += part(tot_k, on_k);
        }
        if (slips && K > 2 + figs) {
            dbk[t * K + K - 1 - figs] += part(tot_s, on_s);
        }
        if (figs && K > 2) {
            dbk[t * K + K - 1] += part(tot_f, on_f);
        }
    }
}

// And the switch's material covector: `δa′[j] = Σ_t δsw(t) q̄_t[j]` (on `2^(−40)`, unreleased), the bias's `Σ_t δsw(t)`, `out` `[D + 1]`.
// One block, its threads striding `j ≤ D`, each summing the sites in order.
// [the lead, December 2, the formal thread's S1] Where the switch is read at each place (`placed` one), `out` `[2D + 1]`: after them her
// read's slopes', `δa[j] = Σ_(t inside an act) δsw(t) r̂_t[j]` (`inside` one a site, `fread` her reads).
extern "C" __global__ void field_switch_sum(FieldWords w, const wide *dsw, const int32_t *qbar, uint32_t asked, wide *out, const int32_t *fread, const uint32_t *inside, uint32_t placed) {
    const uint32_t last = placed ? 2 * w.D : w.D;
    for (uint32_t j = threadIdx.x; j <= last; j += blockDim.x) {
        wide acc = 0;
        for (uint64_t t = 0; t < w.T; t++) {
            const wide v = dsw[t];
            if (v != 0) {
                if (j < w.D) {
                    acc += asked ? v * (wide)qbar[t * w.D + j] : 0;
                } else if (j == w.D) {
                    acc += v;
                } else if (inside[t]) {
                    acc += v * (wide)fread[t * w.D + (j - w.D - 1)];
                }
            }
        }
        out[j] = acc;
    }
}

// [realization; the lead, November 30] **Whether a level's join meets the second face**: `meets[0]` set to one where any of the `count` joined
// sites `at` holds a heard share (a nonzero bin), the place the host refuses. One thread a joined site.
extern "C" __global__ void field_heard_meets(FieldWords w, const uint64_t *bins, const uint32_t *at, uint64_t count, uint32_t *meets) {
    for (uint64_t k = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; k < count; k += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t *row = bins + (uint64_t)at[k] * w.A;
        for (uint32_t u = 0; u < w.A; u++) {
            if (row[u] != 0) {
                atomicOr(meets, 1u);
                break;
            }
        }
    }
}

// [realization; the run-time thread's law of November 30 (`Constitution::heard_second`), the lead's card half] **The second face's covector
// at each compared open place**, from her own face (`own_m`, `own_t`) and the covector `dz = p − [· = x]` already formed from it
// (`field_face_covector`, then weighed): her logits take `dz ← rel(ρ dz, 16)`, `ρ = div_nearest(w m(x) 2^16, w m(x) + g s[x] T)` (one where
// both are zero); with `p(x)` her face on `2^(−24)` and `q = max(rel(w p(x) + (g s[x]) 2^24, CONTACT_BITS), 1)`, the budget's covector `dg =
// clamp(rel(g (1 − g) v, 32), −2^24, 2^24)`, `v = div_nearest(σ p(x) − s[x] 2^24, q)` (16:31 UTC; `g` the two receivers' gate, `heard_budget`), and each symbol's share's `dπ[u] =
// bits(div_nearest(g (p(x) − [u = x] 2^24) 2^24, q))` on `2^(−40)`, `bits(v) = div_nearest(v 2^LN2_FACE_BITS, ln 2)`. A place not compared
// (its weight `wm` zero), not open, or whose row holds no source returns nothing here. One warp a site.
extern "C" __global__ void field_heard_second(FieldWords w, const uint64_t *own_m, const uwide *own_t, const uint64_t *bins, const int64_t *gt, const uint64_t *wm, const uint64_t *wk, int64_t *dz, wide *dg, wide *dpi) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const wide one = (wide)1 << FACE_BITS;
    const wide unit = (wide)1 << COVECTOR_BITS;
    const wide ln2 = ln2_of(w);
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        wide *dp = dpi + t * w.A;
        for (uint32_t c = lane; c < w.A; c += 32) {
            dp[c] = 0;
        }
        if (lane == 0) {
            dg[t] = 0;
        }
        const uint32_t x = w.classes[t];
        if (!w.unresolved[t] || skipped_row(w, t) || wm[t] == 0 || x >= w.A) {
            continue;
        }
        const uint64_t *row = bins + t * w.A;
        wide held = 0;
        bool any = false;
        for (uint32_t c = lane; c < w.A; c += 32) {
            held += rel((wide)row[c], SHARE_BITS - COVECTOR_BITS);
            any = any || row[c] != 0;
        }
        held = warp_sum(held);
        if (!__any_sync(0xffffffffu, any)) {
            continue;
        }
        const uwide total = own_t[t];
        const uint64_t mx = own_m[t * w.A + x];
        const wide px = (wide)((((uwide)mx << COVECTOR_BITS) + total / 2) / total);
        const wide sx = rel((wide)row[x], SHARE_BITS - COVECTOR_BITS);
        const wide g = heard_budget(w, (wide)gt[t]);
        const wide budget = ((one << COVECTOR_BITS) - g * held) > 0 ? ((one << COVECTOR_BITS) - g * held) : 0;
        const wide own = budget * (wide)mx;
        const wide all = own + g * sx * (wide)total;
        const wide rho = all == 0 ? one : div_nearest(own * one, all);
        int64_t *dzt = dz + t * w.A;
        for (uint32_t c = lane; c < w.A; c += 32) {
            dzt[c] = fit64(rel(rho * (wide)dzt[c], FACE_BITS), w.status);
        }
        wide q = rel(budget * px + ((g * sx) << COVECTOR_BITS), CONTACT_BITS);
        q = q > 1 ? q : 1;
        // the budget's covector, the two receivers' shares' difference held to one: `clamp(rel(g (1 − g) v, 32), −2^24, 2^24)`
        const wide v = div_nearest(held * px - (sx << COVECTOR_BITS), q);
        const wide dgv = rel(g * (one - g) * v, 2 * FACE_BITS);
        // [the lead, November 30] A place weighed `m/K` in the joint code (`Region::weight`) gives the gate and the shares its weight, as
        // `field_face_weigh` gave her logits theirs before the scale above; at weight one (every strand's open place) nothing changes.
        const bool weighed = wm[t] != wk[t];
        if (lane == 0) {
            const wide clamped = dgv > unit ? unit : (dgv < -unit ? -unit : dgv);
            dg[t] = weighed ? div_nearest(clamped * (wide)wm[t], (wide)wk[t]) : clamped;
        }
        for (uint32_t c = lane; c < w.A; c += 32) {
            const wide d = div_nearest(div_nearest((g * (px - (c == x ? unit : 0))) << COVECTOR_BITS, q) << LN2_FACE_BITS, ln2);
            dp[c] = weighed ? div_nearest(d * (wide)wm[t], (wide)wk[t]) : d;
        }
    }
}

// [definition; the lead, December 1] **The open site one period back**: at an open site of a strand's region, the open site `P` places before
// it in the same region (its place counted from the region's open stream), or none where the place is under `P` (the host's balance in
// `strand_pass`: the charge one period back is zero before the region).
__device__ __forceinline__ bool period_back(const FieldWords &w, uint64_t t, uint32_t p, uint64_t *back) {
    const uint32_t r = w.site_region[t];
    const uint64_t first = w.region_off[r], all = w.region_off[r + 1] - first;
    const uint64_t heard = heard_of(w, r, (uint32_t)all);
    const uint64_t place = t - first - heard;
    if (t < first + heard || place < p) {
        return false;
    }
    *back = t - p;
    return true;
}

// The balance's difference `ΔQm_k(t) = Qm_k(t) − Qm_k(t − P_k)` at an open site, part `part` (the host's in `strand_pass`).
__device__ __forceinline__ wide balance_diff(const FieldWords &w, const int32_t *pqm, uint64_t C, uint32_t B, const uint32_t *periods, uint64_t t, uint32_t k, uint32_t part) {
    const uint64_t col = (part ? C : 0) + (C - B + k);
    uint64_t b;
    const wide back = period_back(w, t, periods[k], &b) ? (wide)pqm[b * 2 * C + col] : 0;
    return (wide)pqm[t * 2 * C + col] - back;
}

// [definition; the lead, November 30, #1314] **The chart's read at each open place** (the host's `ChartRows::read`): `s_j = Σ_(k<B)
// rel(w_kjr Re Qm_k + w_kji Im Qm_k, 16)` from the last tick's charges of the field's last `B` circles (`pqm`, `[t][2C]`), on `2^(−16)`;
// zero at a site that is no open place. One thread a site.
extern "C" __global__ void field_chart_s(FieldWords w, const int32_t *pqm, uint32_t C, uint32_t B, uint32_t J, const int32_t *cw, int64_t *s, const uint32_t *periods, const int32_t *cb) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        for (uint32_t j = 0; j < J; j++) {
            wide sum = 0;
            if (w.unresolved[t] && !skipped_row(w, t)) {
                for (uint32_t k = 0; k < B; k++) {
                    const wide qr = pqm[t * 2 * C + (C - B + k)], qi = pqm[t * 2 * C + C + (C - B + k)];
                    sum += rel((wide)cw[(k * 2) * J + j] * qr + (wide)cw[(k * 2 + 1) * J + j] * qi, FACE_BITS);
                    // [the lead, December 1] the balance, where the chart reads one
                    if (periods) {
                        const wide dr = balance_diff(w, pqm, C, B, periods, t, k, 0), di = balance_diff(w, pqm, C, B, periods, t, k, 1);
                        sum += rel((wide)cb[(k * 2) * J + j] * dr + (wide)cb[(k * 2 + 1) * J + j] * di, FACE_BITS);
                    }
                }
            }
            s[t * J + j] = (int64_t)sum;
        }
    }
}

// [definition; the lead, November 30, #1314] **The chart's term on the logits** (the host's `Constitution::chart_join`): `z(a) +=
// rel(Σ_j χ_j(a) s_j, 16)` at each open place, before the face is formed. One thread a site and symbol.
extern "C" __global__ void field_chart_logits(FieldWords w, uint32_t J, const int32_t *chi, const int64_t *s, int64_t *z) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.A;
        const uint32_t a = c % w.A;
        if (!w.unresolved[t] || skipped_row(w, t)) {
            continue;
        }
        wide sum = 0;
        for (uint32_t j = 0; j < J; j++) {
            sum += (wide)chi[a * J + j] * (wide)s[t * J + j];
        }
        z[c] = fit64((wide)z[c] + rel(sum, FACE_BITS), w.status);
    }
}

// [definition; the lead, November 30, #1314] **The chart's read covector at each open place** (the host's `ChartRows::returned`):
// `g_j = rel(Σ_a δz(a) χ_j(a), 16)`, zero at a site that is no open place. One thread a site and chart column. [realization; the lead,
// December 1] formed once a place, where the columns' covector had formed it again for every column part.
extern "C" __global__ void field_chart_g(FieldWords w, uint32_t J, const int32_t *chi, const int64_t *dz, int64_t *g) {
    const uint64_t cells = (uint64_t)w.T * J;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / J;
        const uint32_t j = c % J;
        wide sum = 0;
        if (w.unresolved[t] && !skipped_row(w, t)) {
            for (uint32_t a = 0; a < w.A; a++) {
                sum += (wide)dz[t * w.A + a] * (wide)chi[a * J + j];
            }
            sum = rel(sum, FACE_BITS);
        }
        g[c] = (int64_t)sum;
    }
}

// [definition; the lead, November 30, #1314] **The chart's columns' covector** (the host's `ChartRows::returned`): `δw_kjp = Σ_t
// rel(g_j Qm_k part, 16)` over the open places. [realization; the lead, December 1] One warp an entry, its lanes striding the sites
// and joined by the warp's ring sum: each term is released before the sum, so any order gives the host's bits (`radix.release-quotient-
// or-section`), where one thread an entry walked every site of the batch alone.
extern "C" __global__ void field_chart_back(FieldWords w, const int32_t *pqm, uint32_t C, uint32_t B, uint32_t J, const int64_t *g, wide *dw) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint64_t entries = (uint64_t)B * 2 * J;
    for (uint64_t e = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; e < entries; e += warps) {
        const uint32_t j = e % J, part = (e / J) % 2, k = e / (2 * J);
        wide sum = 0;
        for (uint64_t t = lane; t < w.T; t += 32) {
            if (!w.unresolved[t] || skipped_row(w, t)) {
                continue;
            }
            const wide q = pqm[t * 2 * C + (part ? C : 0) + (C - B + k)];
            sum += rel((wide)g[t * J + j] * q, FACE_BITS);
        }
        sum = warp_sum(sum);
        if (lane == 0) {
            dw[e] = sum;
        }
    }
}

// [definition; the lead, December 1] **The balance's columns' covector** (the host's `ChartRows::returned`): `δb_kjp = Σ_t rel(g_j ΔQm_k part,
// 16)` over the open places. One warp an entry.
extern "C" __global__ void field_chart_bal_back(FieldWords w, const int32_t *pqm, uint32_t C, uint32_t B, uint32_t J, const uint32_t *periods, const int64_t *g, wide *db) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint64_t entries = (uint64_t)B * 2 * J;
    for (uint64_t e = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; e < entries; e += warps) {
        const uint32_t j = e % J, part = (e / J) % 2, k = e / (2 * J);
        wide sum = 0;
        for (uint64_t t = lane; t < w.T; t += 32) {
            if (!w.unresolved[t] || skipped_row(w, t)) {
                continue;
            }
            sum += rel((wide)g[t * J + j] * balance_diff(w, pqm, C, B, periods, t, k, part), FACE_BITS);
        }
        sum = warp_sum(sum);
        if (lane == 0) {
            db[e] = sum;
        }
    }
}

// [definition; the lead, December 1, Brandon's message of 00:58 UTC] **The chart's symbols' side's covector** (the host's
// `ChartRows::returned`): `δχ_j(a) = Σ_t rel(δz(a) s_j, 16)` over the open places, `s` the chart's read there (`field_chart_s`'s). One
// warp an entry, its lanes striding the sites, joined by the warp's ring sum.
extern "C" __global__ void field_chart_chi_back(FieldWords w, uint32_t J, const int64_t *s, const int64_t *dz, wide *dchi) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint64_t entries = (uint64_t)w.A * J;
    for (uint64_t e = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; e < entries; e += warps) {
        const uint32_t a = e / J, j = e % J;
        wide sum = 0;
        for (uint64_t t = lane; t < w.T; t += 32) {
            if (!w.unresolved[t] || skipped_row(w, t)) {
                continue;
            }
            sum += rel((wide)dz[t * w.A + a] * (wide)s[t * J + j], FACE_BITS);
        }
        sum = warp_sum(sum);
        if (lane == 0) {
            dchi[e] = sum;
        }
    }
}

// [definition; the lead, December 1, Brandon's message of 00:58 UTC] **The facets drive the circles they read** (the host's
// `ChartRows::drive` in `Constitution::tick`): at a known site its symbol's facets add `rel(Σ_j w_kpj χ_j(a), 16)` to the chart's circle
// `k`'s drive `b` (part `p`), the chart's circles the field's last `B`. One thread a site and chart circle.
extern "C" __global__ void field_facet_drive(FieldWords w, uint32_t B, uint32_t J, const int32_t *chi, const int32_t *cw, int64_t *pb) {
    const uint32_t half = w.f / 2;
    const uint64_t C = w.carry, first = half - C + (C - B);
    const uint64_t cells = (uint64_t)w.T * B;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / B, k = c % B;
        if (w.unresolved[t] || !w.definite[t]) {
            continue;
        }
        const uint32_t a = w.classes[t];
        wide dr = 0, di = 0;
        for (uint32_t j = 0; j < J; j++) {
            dr += (wide)cw[(k * 2) * J + j] * (wide)chi[a * J + j];
            di += (wide)cw[(k * 2 + 1) * J + j] * (wide)chi[a * J + j];
        }
        const uint64_t re = t * w.f + first + k, im = re + half;
        pb[re] = fit64((wide)pb[re] + rel(dr, FACE_BITS), w.status);
        pb[im] = fit64((wide)pb[im] + rel(di, FACE_BITS), w.status);
    }
}

// [definition; the lead, December 1] **The facets' drive returned** (the host's `ChartRows::drive_returned` in `tick_return`): from the
// circles' drive covector `δb` at the known sites, the columns' `δw_kpj += Σ_t rel(δb_kp(t) χ_j(a_t), 16)` into `dw` (`[B][2][J]`) and the
// symbols' side's `δχ_j(a) += Σ_(t: a_t = a) Σ_kp rel(δb_kp(t) w_kpj, 16)` into `dchi` (`[A][J]`), summed across the ticks. One warp an
// entry, its lanes striding the sites, joined by the warp's ring sum.
extern "C" __global__ void field_facet_drive_back(FieldWords w, uint32_t B, uint32_t J, const int32_t *chi, const int32_t *cw, const int64_t *db, wide *dw, wide *dchi) {
    const uint32_t lane = threadIdx.x & 31, half = w.f / 2;
    const uint64_t C = w.carry, first = half - C + (C - B);
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint64_t cols = (uint64_t)B * 2 * J, entries = cols + (uint64_t)w.A * J;
    for (uint64_t e = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; e < entries; e += warps) {
        wide sum = 0;
        if (e < cols) {
            const uint32_t j = e % J, part = (e / J) % 2, k = e / (2 * J);
            for (uint64_t t = lane; t < w.T; t += 32) {
                if (w.unresolved[t] || !w.definite[t]) {
                    continue;
                }
                const wide d = db[t * w.f + (part ? half : 0) + first + k];
                sum += rel(d * (wide)chi[w.classes[t] * J + j], FACE_BITS);
            }
        } else {
            const uint64_t x = e - cols;
            const uint32_t a = x / J, j = x % J;
            for (uint64_t t = lane; t < w.T; t += 32) {
                if (w.unresolved[t] || !w.definite[t] || w.classes[t] != a) {
                    continue;
                }
                for (uint32_t k = 0; k < B; k++) {
                    const uint64_t re = t * w.f + first + k;
                    sum += rel((wide)db[re] * (wide)cw[(k * 2) * J + j], FACE_BITS) + rel((wide)db[re + half] * (wide)cw[(k * 2 + 1) * J + j], FACE_BITS);
                }
            }
        }
        sum = warp_sum(sum);
        if (lane == 0) {
            if (e < cols) {
                dw[e] += sum;
            } else {
                dchi[e - cols] += sum;
            }
        }
    }
}

// [definition; the lead, December 1] **The chart's covector of the charges it read** (the host's `ChartRows::charges_returned`, joined
// to the open place's term of `Qm`'s covector in `tick_return`): at each open place `δQm_kp = Σ_j rel(g_j w_kpj, 16)` (`g` the chart's
// read covector, `field_chart_g`'s), added to the pair's part `h` at that place (`field_pair_scan_pre`'s) for the chart's circles, so the
// chain carries it back. The last tick's alone (the tick whose charges the chart read). One thread a site and chart circle.
extern "C" __global__ void field_chart_dq(FieldWords w, uint32_t B, uint32_t J, const int32_t *cw, const int64_t *g, int64_t *dh, const uint32_t *periods, const int32_t *cb) {
    const uint64_t C = w.carry, c2 = 2 * C;
    const uint64_t cells = (uint64_t)w.T * B;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / B, k = c % B;
        if (!w.unresolved[t] || skipped_row(w, t)) {
            continue;
        }
        wide dr = 0, di = 0;
        for (uint32_t j = 0; j < J; j++) {
            dr += rel((wide)g[t * J + j] * (wide)cw[(k * 2) * J + j], FACE_BITS);
            di += rel((wide)g[t * J + j] * (wide)cw[(k * 2 + 1) * J + j], FACE_BITS);
        }
        // [the lead, December 1] the balance's difference returns to the charge now, and (field_chart_dq_back) negated one period back
        if (periods) {
            for (uint32_t j = 0; j < J; j++) {
                dr += rel((wide)g[t * J + j] * (wide)cb[(k * 2) * J + j], FACE_BITS);
                di += rel((wide)g[t * J + j] * (wide)cb[(k * 2 + 1) * J + j], FACE_BITS);
            }
        }
        const uint64_t gr = t * c2 + (C - B) + k;
        dh[gr] = fit64((wide)dh[gr] + dr, w.status);
        dh[gr + C] = fit64((wide)dh[gr + C] + di, w.status);
    }
}

// [definition; the lead, December 1] **The balance's difference returned one period back**: at each open site, minus the difference's
// covector of the open site one period after it (`Σ_j rel(g_j b_kj part, 16)` read there), so each site writes its own slot alone. After
// `field_chart_dq`. One thread a site and chart circle.
extern "C" __global__ void field_chart_dq_back(FieldWords w, uint32_t B, uint32_t J, const int64_t *g, int64_t *dh, const uint32_t *periods, const int32_t *cb) {
    const uint64_t C = w.carry, c2 = 2 * C;
    const uint64_t cells = (uint64_t)w.T * B;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / B, k = c % B;
        if (!w.unresolved[t]) {
            continue;
        }
        const uint64_t ahead = t + periods[k];
        uint64_t b;
        if (ahead >= w.T || !w.unresolved[ahead] || skipped_row(w, ahead) || !period_back(w, ahead, periods[k], &b) || b != t) {
            continue;
        }
        wide dr = 0, di = 0;
        for (uint32_t j = 0; j < J; j++) {
            dr += rel((wide)g[ahead * J + j] * (wide)cb[(k * 2) * J + j], FACE_BITS);
            di += rel((wide)g[ahead * J + j] * (wide)cb[(k * 2 + 1) * J + j], FACE_BITS);
        }
        const uint64_t gr = t * c2 + (C - B) + k;
        dh[gr] = fit64((wide)dh[gr] - dr, w.status);
        dh[gr + C] = fit64((wide)dh[gr + C] - di, w.status);
    }
}

// [definition; the lead, December 1, Brandon's message of 05:43 UTC] **The fovea** (the host's `field::fovea` in the strand's pass). First
// the code the face before it gave each open place's symbol (zero at a region's first place), on `2^(−20)` bits. One thread a site.
extern "C" __global__ void field_fovea_codes(FieldWords w, const uint64_t *masses, const uwide *totals, int64_t *codes) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        int64_t code = 0;
        if (w.unresolved[t]) {
            const uint32_t r = w.site_region[t];
            const uint64_t first = w.region_off[r], heard = heard_of(w, r, (uint32_t)(w.region_off[r + 1] - first));
            // the place's own symbol, the known site's at the same place (an open site's class is its target, a mark where it is not
            // compared)
            if (t > first + heard) {
                code = level_face_code(masses[t * w.A + w.classes[first + (t - first - heard)]], totals[t]);
            }
        }
        codes[t] = code;
    }
}

// Then each open place's weight a class (`[t][A]` on `2^(−62)`, zero first): each lag's evidence, the codes of the places that agree back
// from the place, its weight `2^(E − top)` read through the exponential's resident face and added to the class one lag back; and the
// weight of no source, `2^(−top)`, beside them in `none`. One thread a site, its own row alone.
// [the lead, December 2] With the prior relative to her act (`H` centres, `prior` their log-weights on `2^(−16)` bits, `acts` each site's
// act's first place or `0xffffffff`): each centre `c = 2a − h − 2` still ahead of the place stands whatever its agreement, its evidence the
// mirror's plus `π_h`, its weight kept in `pw` and the class it reads in `pcls` (`[t][H]`, zero where it does not stand); the plain mirror's
// loop leaves it to the prior (the host's `FoveaRows::hypotheses`).
// [the lead, December 2] Where her state weighs the hypotheses (`K` kinds, `kt` `[t][K]` each kind's log-weight on `2^(−16)` bits from
// `field_fovea_kind_terms`; `K = 0` otherwise): each hypothesis's evidence takes its kind's, the kind of the first hypothesis carrying the
// top evidence is kept in `tkind` (`0xffffffff` where the top is held at zero), and the mirrors' weights by class in `wmir`.
// [the lead, December 2, the formal thread's G31 to G33] Where the acts' edges stand (`edged` one; the host's `FoveaRows::edged`): `H` counts
// the centres and the close after them (its slot `H − 1`), `spans` `[t][3]` each act site's question's first place, head's end and
// operand's end. Inside an act a hypothesis reads only the operand's places; the run that mapped the act's first place onto the operand's
// opposite edge (a held lag reading the operand's end that read the head's end at `a`, a mirror or a centre reading the place before the
// head's end that read the operand's last place) reads instead the place before the question, its evidence its own with the close's
// log-weight in place of its kind's, its weight summed into the close's slot. The hypotheses are read in the host's order (held lags, the
// mirrors, the centres), each close at its source's turn.
// [the lead, December 2, the formal thread's G53] With `hedge` (the host's `FoveaRows::head_edge`): `H` counts the centres, the close and the
// run from the head edge after it (its slot `H − 1`, the close's `H − 2`), the run reading `end + (i − a)` at each act site inside the
// operand, standing whatever its agreement (the held lag `i − at`'s), its kind the last; it takes that held lag's place, read first.
extern "C" __global__ void field_fovea_weights(FieldWords w, const int64_t *codes, uwide *weights, uwide *none, int64_t *tops, uwide *weights2, uint32_t preview, uint32_t mirrors, const uint32_t *acts, const int32_t *prior, uint32_t H, uwide *pw, uint32_t *pcls, const int64_t *kt, uint32_t K, uint32_t *tkind, uwide *wmir, uint32_t edged, const uint32_t *spans, uint32_t hedge, uint32_t opening, uint32_t umark, uint32_t ub, uwide *wrun, uint32_t keyed, uwide *wkey, uint32_t ground, uwide *wslip, uint32_t fground, uwide *wfig) {
    // [the lead, December 3, the formal thread's F2] `fground` the chart's ground where the figures stand (`0xffffffff` where they do not,
    // the host's `FoveaRows::figured`), `wfig` the runs begun at a figure's weights by class; the addresses' slots the last `FIG_ADDRESSES`
    // of `H`, after the units' edges'
    // [the formal thread's F1] `ground` the chart's ground (`0xffffffff` where no slip stands, the host's `FoveaRows::ground`), `wslip` the
    // slips' weights by class
    // [the lead, December 2, the formal thread's E1] `umark` the unit mark's class (`0xffffffff` where the units do not stand), `ub` the
    // first unit kind (`K` where they do not), `wrun` the runs begun at an edge's weights by class (the host's `FoveaRows::units`)
    // [the formal thread's V1] `keyed` whether the keys stand (the host's `FoveaRows::keyed`), `wkey` their weights by class
    const bool units = umark != 0xffffffffu;
    const bool figs = units && fground != 0xffffffffu;
    const uint32_t extra = (edged ? 1u : 0u) + (edged && hedge ? 1u : 0u) + (units ? 2u * UNIT_DEPTH : 0u) + (figs ? FIG_ADDRESSES : 0u);
    const uint32_t FS = H - (figs ? FIG_ADDRESSES : 0u);
    const uint32_t HC = H >= extra ? H - extra : 0;
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        none[t] = 0;
        tops[t] = 0;
        if (K > 0) {
            tkind[t] = 0xffffffffu;
        }
        for (uint32_t h = 0; h < H; h++) {
            pw[t * H + h] = 0;
            pcls[t * H + h] = 0;
        }
        if (!w.unresolved[t]) {
            continue;
        }
        const uint32_t r = w.site_region[t];
        const uint64_t first = w.region_off[r], heard = heard_of(w, r, (uint32_t)(w.region_off[r + 1] - first));
        if (t < first + heard) {
            continue;
        }
        const uint64_t i = t - first - heard;
        const auto cls = [&](uint64_t q) -> uint32_t { return w.classes[first + q]; };
        const auto code = [&](uint64_t q) -> int64_t { return codes[first + heard + q]; };
        const auto evidence = [&](uint64_t d, bool *met) -> wide {
            wide e = 0;
            uint64_t k = 1;
            while (k + d <= i && cls(i - k) == cls(i - k - d)) {
                e += code(i - k);
                k += 1;
            }
            *met = k > 1;
            return e;
        };
        const auto at_face = [&](wide e) -> wide { return rel(e, READ_BITS - FACE_BITS); };
        // a kind's log-weight from her state, on the evidence's grain
        const auto term = [&](uint32_t k) -> wide { return k < K ? (wide)kt[t * K + k] << (READ_BITS - FACE_BITS) : 0; };
        // [the lead, December 1 23:00 UTC] a lag that grows by two a place: the mirror about `c`, at one bit under a held lag
        const auto mirror = [&](uint64_t c, bool *met) -> wide {
            wide e = 0;
            uint64_t k = 1;
            while (k <= i && c - (i - k) < i - k && cls(i - k) == cls(c - (i - k))) {
                e += code(i - k);
                k += 1;
            }
            *met = k > 1;
            return e - ((wide)1 << READ_BITS);
        };
        // the prior's act at this place: its centres stand from the act's first place on
        const uint64_t a = acts[t];
        const bool acted = mirrors && HC > 0 && acts[t] != 0xffffffffu && i >= a;
        const auto of_prior = [&](uint64_t c) -> bool { return acted && c + 2 <= 2 * a && 2 * a - c - 2 < HC; };
        const auto centre = [&](uint32_t h, uint64_t *c) -> bool {
            if (!acted || 2 * a < (uint64_t)h + 2) {
                return false;
            }
            *c = 2 * a - h - 2;
            return *c >= i;
        };
        const auto prior_raw = [&](uint32_t h, uint64_t c) -> wide {
            bool met;
            return mirror(c, &met) + ((wide)prior[h] << (READ_BITS - FACE_BITS));
        };
        // the act's edges at this place
        const bool spanned = edged && acts[t] != 0xffffffffu && i >= a;
        const uint64_t q0 = spanned ? spans[t * 3] : 0, end = spanned ? spans[t * 3 + 1] : 0, tail = spanned ? spans[t * 3 + 2] : 0;
        const uint64_t off = spanned ? i - a : 0;
        const auto inside = [&](uint64_t at) -> bool { return !spanned || (end <= at && at < tail); };
        // [the formal thread's G61] a question that opens the passage closes on the opening unit the boundary chart declares (`opening`,
        // `0xffffffff` where none is declared; the host's `FoveaRows::opening`)
        const bool closable = q0 >= 1 || opening != 0xffffffffu;
        const uint32_t close_cls = q0 >= 1 ? cls(q0 - 1) : opening;
        const auto held_closes = [&](uint64_t at) -> bool { return spanned && closable && at == tail && at >= off && at - off == end; };
        const auto mirror_closes = [&](uint64_t at) -> bool { return spanned && closable && at + 1 == end && at + off + 1 == tail; };
        const uint32_t ek = ub > 0 ? ub - 1 : 0;
        const uint32_t ck = ub > 1 && hedge ? ub - 2 : (ub > 0 ? ub - 1 : 0);
        // [the formal thread's E1] the units' edges behind a place `p` (the host's `unit_edges`): the last `UNIT_DEPTH + 1` marks before it,
        // `m[0]` the nearest, and how many stand
        const bool unit_on = units && spanned;
        const auto marks_before = [&](uint64_t p, uint64_t *m) -> uint32_t {
            uint32_t n = 0;
            for (uint64_t q = p; q > 0 && n < UNIT_DEPTH + 1; q--) {
                if (cls(q - 1) == umark) {
                    m[n++] = q - 1;
                }
            }
            return n;
        };
        // whether a source place `s` is an edge of a unit behind `p`
        const auto is_edge = [&](uint64_t p, uint64_t s) -> bool {
            uint64_t m[UNIT_DEPTH + 1];
            const uint32_t n = marks_before(p, m);
            for (uint32_t u = 1; u <= UNIT_DEPTH && u <= n; u++) {
                const uint64_t close = m[u - 1], open = u < n ? m[u] + 1 : 0;
                if (open < close && (s == open || s == close - 1)) {
                    return true;
                }
            }
            return false;
        };
        // a held lag's run begun at an edge: its first place `i + 1 − k` read the edge `i + 1 − k − d`
        const auto edge_run = [&](uint64_t d) -> bool {
            if (!unit_on) {
                return false;
            }
            uint64_t k = 1;
            while (k + d <= i && cls(i - k) == cls(i - k - d)) {
                k += 1;
            }
            return k > 1 && is_edge(i + 1 - k, i + 1 - k - d);
        };
        // [the formal thread's V1] her unit's first place (the place after the nearest mark before hers), the code of her unit's places
        // before hers, and whether keys stand here (a place of her unit written)
        uint64_t near_m[UNIT_DEPTH + 1];
        const uint32_t near_n = unit_on && keyed ? marks_before(i, near_m) : 0;
        const uint64_t own_open = near_n > 0 ? near_m[0] + 1 : 0;
        const bool keys_on = unit_on && keyed && own_open < i;
        wide key_code = 0;
        for (uint64_t q = own_open; keys_on && q < i; q++) {
            key_code += code(q);
        }
        // a held lag's run that has agreed from her unit's first place, whose source there is an earlier unit's first place: the key's
        const auto key_run = [&](uint64_t d) -> bool {
            if (!keys_on || d > own_open) {
                return false;
            }
            uint64_t k = 1;
            while (k + d <= i && cls(i - k) == cls(i - k - d)) {
                k += 1;
            }
            return k > 1 && i + 1 - k <= own_open && (own_open == d || cls(own_open - d - 1) == umark);
        };
        // [the formal thread's F1] a run of lag `d` slipped past a figure's last place: the run of lag `d + 1` that agreed up to the place
        // before the lag-`d` run's first place `p` would read there a figure's last place `p − d − 1` (the ground after it); its agreement
        // in `e0` (the host's `FoveaRows::lags_of`)
        const bool slip_on = unit_on && ground != 0xffffffffu;
        const auto slip_run = [&](uint64_t d, wide *e0) -> bool {
            if (!slip_on) {
                return false;
            }
            uint64_t k = 1;
            while (k + d <= i && cls(i - k) == cls(i - k - d)) {
                k += 1;
            }
            const uint64_t p = i + 1 - k;
            if (!(p >= d + 2 && cls(p - d) == ground && cls(p - d - 1) != ground && cls(p - 1) == cls(p - d - 2))) {
                return false;
            }
            wide e = 0;
            uint64_t k0 = 1;
            while (k0 + d + 1 <= p && cls(p - k0) == cls(p - k0 - d - 1)) {
                e += code(p - k0);
                k0 += 1;
            }
            *e0 = e;
            return true;
        };
        // [the formal thread's F2] the figures' addresses behind a place `p` (the host's `fig_addresses`): for each unit behind it, its
        // figures (runs of places that are not the ground) counted from its end, each one's first place then its last, `at[j]`
        // (`0xffffffffffffffff` where no address stands)
        const bool fig_on = unit_on && figs;
        const auto fig_addresses = [&](uint64_t p, uint64_t *at) {
            for (uint32_t j = 0; j < FIG_ADDRESSES; j++) {
                at[j] = ~(uint64_t)0;
            }
            uint64_t m[UNIT_DEPTH + 1];
            const uint32_t n = marks_before(p, m);
            for (uint32_t u = 1; u <= UNIT_DEPTH && u <= n; u++) {
                const uint64_t close = m[u - 1], open = u < n ? m[u] + 1 : 0;
                uint64_t q = close;
                for (uint32_t k = 0; q > open && k < FIG_DEPTH; k++) {
                    while (q > open && cls(q - 1) == fground) {
                        q -= 1;
                    }
                    if (q == open) {
                        break;
                    }
                    const uint64_t last = q - 1;
                    while (q > open && cls(q - 1) != fground) {
                        q -= 1;
                    }
                    const uint32_t base = ((u - 1) * FIG_DEPTH + k) * 2;
                    at[base] = q;
                    at[base + 1] = last;
                }
            }
        };
        // a held lag's run begun at a figure's address: its first place `i + 1 − k` read an address of that place
        const auto fig_run = [&](uint64_t d) -> bool {
            if (!fig_on) {
                return false;
            }
            uint64_t k = 1;
            while (k + d <= i && cls(i - k) == cls(i - k - d)) {
                k += 1;
            }
            if (k <= 1) {
                return false;
            }
            uint64_t at[FIG_ADDRESSES];
            fig_addresses(i + 1 - k, at);
            for (uint32_t j = 0; j < FIG_ADDRESSES; j++) {
                if (at[j] == i + 1 - k - d) {
                    return true;
                }
            }
            return false;
        };
        // [the formal thread's G53] the run from the head edge at this place, where it stands: its read place and its held lag
        const bool edge_on = spanned && hedge && end + off < tail && end + off < i;
        const uint64_t edge_at = edge_on ? end + off : 0, edge_d = edge_on ? i - edge_at : 0;
        // [the formal thread's G35] a source read whole is spent: where a close stands no hypothesis reads the operand (the host's
        // `FoveaRows::lags_of`), so whether one stands is read first
        bool closing = false;
        if (spanned && closable) {
            for (uint64_t d = 1; d < i && !closing; d++) {
                bool met;
                evidence(d, &met);
                wide e0_;
                closing = met && !key_run(d) && !slip_run(d, &e0_) && !fig_run(d) && !edge_run(d) && held_closes(i - d);
            }
            for (uint64_t c = i; mirrors && c + 2 < 2 * i && !closing; c++) {
                if (of_prior(c)) {
                    continue;
                }
                bool met;
                mirror(c, &met);
                closing = met && mirror_closes(c - i);
            }
            for (uint32_t h = 0; h < HC && !closing; h++) {
                uint64_t c;
                closing = centre(h, &c) && mirror_closes(c - i);
            }
        }
        // [the formal thread's G59] and a source read whole is spent whether or not a close stands: from the place her act has written as
        // many places as the operand holds, no hypothesis reads the operand (the host's `FoveaRows::lags_of`)
        const bool spent = closing || (spanned && off >= (tail > end ? tail - end : 0));
        const auto read_in = [&](uint64_t at) -> bool { return inside(at) && !spent; };
        wide top = 0;
        bool any = false;
        uint32_t tk = 0xffffffffu;
        const auto see = [&](wide e, uint32_t kind) {
            if (!any || e > top) {
                top = e;
                tk = kind;
            }
            any = true;
        };
        if (edge_on && !closing) {
            bool met;
            see(at_face(evidence(edge_d, &met) + term(ek)), ek);
        }
        for (uint64_t d = 1; d < i; d++) {
            if (edge_on && d == edge_d) {
                continue;
            }
            bool met;
            const wide raw = evidence(d, &met);
            wide e0_;
            if (!met || key_run(d) || slip_run(d, &e0_) || fig_run(d) || edge_run(d)) {
                continue;
            }
            if (read_in(i - d)) {
                see(at_face(raw + term(0)), 0);
            } else if (held_closes(i - d)) {
                see(at_face(raw + term(ck)), ck);
            }
        }
        for (uint64_t c = i; mirrors && c + 2 < 2 * i; c++) {
            if (of_prior(c)) {
                continue;
            }
            bool met;
            const wide raw = mirror(c, &met);
            if (!met) {
                continue;
            }
            if (read_in(c - i)) {
                see(at_face(raw + term(1)), 1);
            } else if (mirror_closes(c - i)) {
                see(at_face(raw + term(ck)), ck);
            }
        }
        for (uint32_t h = 0; h < HC; h++) {
            uint64_t c;
            if (centre(h, &c)) {
                const wide raw = prior_raw(h, c);
                if (read_in(c - i)) {
                    see(at_face(raw + term(2 + h)), 2 + h);
                } else if (mirror_closes(c - i)) {
                    see(at_face(raw + term(ck)), ck);
                }
            }
        }
        // [the formal thread's E1] then the runs begun at an edge (their own kind, `ub + 2 UNIT_DEPTH`), and each unit's edges, `Begin(u)`
        // then `End(u)` for `u = 1..UNIT_DEPTH`, each whatever its agreement, apart from the operand's filter and the spent source (the
        // host's order)
        // [the formal thread's V1] the keys (their own kind, `ub + 2 UNIT_DEPTH + 1`) among the runs, in the lags' order
        // [the formal thread's F1] and the slips (their own kind, after the key's where it stands)
        // [the formal thread's F2] where the figures stand their grades come after the units' edges (`ub + 2 UNIT_DEPTH + g`) and the runs'
        // kinds after them, the run begun at a figure the last
        const uint32_t gb = ub + 2 * UNIT_DEPTH;
        const uint32_t rk = gb + (figs ? FIG_GRADES : 0u), kk_ = rk + 1, sk = rk + 1 + (keyed ? 1u : 0u), fk = sk + (ground != 0xffffffffu ? 1u : 0u);
        uint64_t fat[FIG_ADDRESSES];
        if (fig_on) {
            fig_addresses(i, fat);
        }
        // an address's log-weight: its three grades' terms
        const auto fig_term = [&](uint32_t j) -> wide {
            const uint32_t e = j % 2, uk = j / 2;
            return term(gb + uk / FIG_DEPTH) + term(gb + UNIT_DEPTH + uk % FIG_DEPTH) + term(gb + UNIT_DEPTH + FIG_DEPTH + e);
        };
        uint64_t um[UNIT_DEPTH + 1];
        const uint32_t un = unit_on ? marks_before(i, um) : 0;
        if (unit_on) {
            for (uint64_t d = 1; d < i; d++) {
                if (edge_on && d == edge_d) {
                    continue;
                }
                bool met;
                const wide raw = evidence(d, &met);
                wide e0 = 0;
                if (met && key_run(d)) {
                    see(at_face(key_code + term(kk_)), kk_);
                } else if (slip_run(d, &e0)) {
                    see(at_face(raw + e0 + term(sk)), sk);
                } else if (met && fig_run(d)) {
                    see(at_face(raw + term(fk)), fk);
                } else if (met && edge_run(d)) {
                    see(at_face(raw + term(rk)), rk);
                }
            }
            for (uint32_t u = 1; u <= UNIT_DEPTH && u <= un; u++) {
                const uint64_t close = um[u - 1], open = u < un ? um[u] + 1 : 0;
                if (open < close) {
                    see(at_face(term(ub + u - 1)), ub + u - 1);
                    see(at_face(term(ub + UNIT_DEPTH + u - 1)), ub + UNIT_DEPTH + u - 1);
                }
            }
            // [the formal thread's F2] the addresses, each indexed by its unit's grade
            for (uint32_t j = 0; fig_on && j < FIG_ADDRESSES; j++) {
                if (fat[j] != ~(uint64_t)0) {
                    see(at_face(fig_term(j)), gb + (j / 2) / FIG_DEPTH);
                }
            }
        }
        if (!any) {
            continue;
        }
        if (K > 0 && top > 0) {
            tkind[t] = tk;
        }
        top = top > 0 ? top : 0;
        tops[t] = (int64_t)top;
        // the close's weight, summed over the runs that close at the place, and the class it reads
        const auto close_add = [&](wide e) {
            const uwide wv = (uwide)below_one_face(e - top, w.face, w.digits);
            weights[t * w.A + close_cls] += wv;
            pw[t * H + HC] += wv;
            pcls[t * H + HC] = close_cls;
        };
        if (edge_on && !closing) {
            bool met;
            const uwide wv = (uwide)below_one_face(at_face(evidence(edge_d, &met) + term(ek)) - top, w.face, w.digits);
            weights[t * w.A + cls(edge_at)] += wv;
            // (its parafovea read as the host reads every kind after the mirrors', the place before)
            if (preview && edge_at >= 1) {
                weights2[t * w.A + cls(edge_at - 1)] += wv;
            }
            pw[t * H + HC + 1] = wv;
            pcls[t * H + HC + 1] = cls(edge_at);
        }
        for (uint64_t d = 1; d < i; d++) {
            if (edge_on && d == edge_d) {
                continue;
            }
            bool met;
            const wide raw = evidence(d, &met);
            wide e0_;
            if (!met || key_run(d) || slip_run(d, &e0_) || fig_run(d) || edge_run(d)) {
                continue;
            }
            if (read_in(i - d)) {
                const uwide wv = (uwide)below_one_face(at_face(raw + term(0)) - top, w.face, w.digits);
                weights[t * w.A + cls(i - d)] += wv;
                // [the lead, December 1] the parafovea: the source's next place, at the same weight (a lag past one)
                if (preview && d >= 2) {
                    weights2[t * w.A + cls(i - d + 1)] += wv;
                }
            } else if (held_closes(i - d)) {
                close_add(at_face(raw + term(ck)));
            }
        }
        for (uint64_t c = i; mirrors && c + 2 < 2 * i; c++) {
            if (of_prior(c)) {
                continue;
            }
            bool met;
            const wide raw = mirror(c, &met);
            if (!met) {
                continue;
            }
            if (read_in(c - i)) {
                const uwide wv = (uwide)below_one_face(at_face(raw + term(1)) - top, w.face, w.digits);
                weights[t * w.A + cls(c - i)] += wv;
                if (K > 0) {
                    wmir[t * w.A + cls(c - i)] += wv;
                }
                if (preview && c - i >= 1) {
                    weights2[t * w.A + cls(c - i - 1)] += wv;
                }
            } else if (mirror_closes(c - i)) {
                close_add(at_face(raw + term(ck)));
            }
        }
        for (uint32_t h = 0; h < HC; h++) {
            uint64_t c;
            if (centre(h, &c)) {
                const wide raw = prior_raw(h, c);
                if (read_in(c - i)) {
                    const uwide wv = (uwide)below_one_face(at_face(raw + term(2 + h)) - top, w.face, w.digits);
                    weights[t * w.A + cls(c - i)] += wv;
                    if (preview && c - i >= 1) {
                        weights2[t * w.A + cls(c - i - 1)] += wv;
                    }
                    pw[t * H + h] = wv;
                    pcls[t * H + h] = cls(c - i);
                } else if (mirror_closes(c - i)) {
                    close_add(at_face(raw + term(ck)));
                }
            }
        }
        if (unit_on) {
            for (uint64_t d = 1; d < i; d++) {
                if (edge_on && d == edge_d) {
                    continue;
                }
                bool met;
                const wide raw = evidence(d, &met);
                wide e0 = 0;
                if (met && key_run(d)) {
                    const uwide wv = (uwide)below_one_face(at_face(key_code + term(kk_)) - top, w.face, w.digits);
                    weights[t * w.A + cls(i - d)] += wv;
                    wkey[t * w.A + cls(i - d)] += wv;
                } else if (slip_run(d, &e0)) {
                    const uwide wv = (uwide)below_one_face(at_face(raw + e0 + term(sk)) - top, w.face, w.digits);
                    weights[t * w.A + cls(i - d)] += wv;
                    wslip[t * w.A + cls(i - d)] += wv;
                } else if (met && fig_run(d)) {
                    const uwide wv = (uwide)below_one_face(at_face(raw + term(fk)) - top, w.face, w.digits);
                    weights[t * w.A + cls(i - d)] += wv;
                    wfig[t * w.A + cls(i - d)] += wv;
                } else if (met && edge_run(d)) {
                    const uwide wv = (uwide)below_one_face(at_face(raw + term(rk)) - top, w.face, w.digits);
                    weights[t * w.A + cls(i - d)] += wv;
                    wrun[t * w.A + cls(i - d)] += wv;
                }
            }
            for (uint32_t u = 1; u <= UNIT_DEPTH && u <= un; u++) {
                const uint64_t close = um[u - 1], open = u < un ? um[u] + 1 : 0;
                if (open < close) {
                    const uint32_t hb_ = ub + u - 1 - 2, he_ = ub + UNIT_DEPTH + u - 1 - 2;
                    const uwide wb = (uwide)below_one_face(at_face(term(ub + u - 1)) - top, w.face, w.digits);
                    weights[t * w.A + cls(open)] += wb;
                    pw[t * H + hb_] = wb;
                    pcls[t * H + hb_] = cls(open);
                    const uwide we = (uwide)below_one_face(at_face(term(ub + UNIT_DEPTH + u - 1)) - top, w.face, w.digits);
                    weights[t * w.A + cls(close - 1)] += we;
                    pw[t * H + he_] = we;
                    pcls[t * H + he_] = cls(close - 1);
                }
            }
            for (uint32_t j = 0; fig_on && j < FIG_ADDRESSES; j++) {
                if (fat[j] != ~(uint64_t)0) {
                    const uwide wv = (uwide)below_one_face(at_face(fig_term(j)) - top, w.face, w.digits);
                    weights[t * w.A + cls(fat[j])] += wv;
                    pw[t * H + FS + j] = wv;
                    pcls[t * H + FS + j] = cls(fat[j]);
                }
            }
        }
        none[t] = (uwide)below_one_face(-top, w.face, w.digits);
    }
}

// Then each place's shares, compacted: `share = (weight 2^16) / (none + Σ weight)` at each class whose share stands, in class order, with
// their count. One thread a site.
// [the lead, December 2] and each centre of the prior's share over the same total, `ps` `[t][H]` (zero where it does not stand).
// [the lead, December 2] and each place's total in `ftot` (zero where the fovea reads nothing), for the kinds' return.
extern "C" __global__ void field_fovea_shares(FieldWords w, const uwide *weights, const uwide *none, uint32_t *fcls, int64_t *fval, uint32_t *fn, const uwide *weights2, uint32_t *fcls2, int64_t *fval2, uint32_t *fn2, uint32_t preview, const uwide *pw, uint32_t H, int64_t *ps, uwide *ftot) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        uint32_t n = 0, n2 = 0;
        for (uint32_t h = 0; h < H; h++) {
            ps[t * H + h] = 0;
        }
        ftot[t] = 0;
        if (w.unresolved[t] && none[t] != 0) {
            uwide total = none[t];
            for (uint32_t c = 0; c < w.A; c++) {
                total += weights[t * w.A + c];
            }
            ftot[t] = total;
            for (uint32_t h = 0; h < H; h++) {
                const uwide wh = pw[t * H + h];
                ps[t * H + h] = wh == 0 ? 0 : (int64_t)((wh << FACE_BITS) / total);
            }
            for (uint32_t c = 0; c < w.A; c++) {
                const uwide wc = weights[t * w.A + c];
                const int64_t share = wc == 0 ? 0 : (int64_t)((wc << FACE_BITS) / total);
                if (share > 0) {
                    fcls[t * w.A + n] = c;
                    fval[t * w.A + n] = share;
                    n += 1;
                }
            }
            // the parafovea's shares over the same total
            if (preview) {
                for (uint32_t c = 0; c < w.A; c++) {
                    const uwide wc = weights2[t * w.A + c];
                    const int64_t share = wc == 0 ? 0 : (int64_t)((wc << FACE_BITS) / total);
                    if (share > 0) {
                        fcls2[t * w.A + n2] = c;
                        fval2[t * w.A + n2] = share;
                        n2 += 1;
                    }
                }
            }
        }
        fn[t] = n;
        if (preview) {
            fn2[t] = n2;
        }
    }
}

// Then the fovea's term on the logits: `z(a) += rel(Σ_j M_(a c_j) f_j, 16)`. One thread a site and symbol.
// [the lead, December 1 12:40 UTC] The fovea's term over the read symbol's word (the host's `FoveaRows::logits`): at each open site with
// shares, the read `r = rel(Σ_j f_j E(c_j), 16)`, the lift `y = rel(K r, 16)` and `z(a) += rel(⟨E(a), y⟩, 16)`. One block a site, the read
// and the lift in shared memory (`2D` words), its threads striding the width and the alphabet.
extern "C" __global__ void field_fovea_logits(FieldWords w, const int32_t *k, const uint32_t *fcls, const int64_t *fval, const uint32_t *fn, int64_t *z, const uint32_t *fcls2, const int64_t *fval2, const uint32_t *fn2, uint32_t preview) {
    extern __shared__ int64_t ry[];
    int64_t *r = ry;
    int64_t *y = ry + w.D;
    int64_t *r2 = ry + 2 * w.D;
    const uint64_t dd = (uint64_t)w.D * w.D;
    for (uint64_t t = blockIdx.x; t < w.T; t += gridDim.x) {
        if (!w.unresolved[t] || fn[t] == 0) {
            continue;
        }
        for (uint32_t i = threadIdx.x; i < w.D; i += blockDim.x) {
            wide sum = 0;
            for (uint32_t j = 0; j < fn[t]; j++) {
                sum += (wide)w.theta[w.enc + (uint64_t)fcls[t * w.A + j] * w.D + i] * (wide)fval[t * w.A + j];
            }
            r[i] = (int64_t)rel(sum, FACE_BITS);
            if (preview) {
                wide s2 = 0;
                for (uint32_t j = 0; j < fn2[t]; j++) {
                    s2 += (wide)w.theta[w.enc + (uint64_t)fcls2[t * w.A + j] * w.D + i] * (wide)fval2[t * w.A + j];
                }
                r2[i] = (int64_t)rel(s2, FACE_BITS);
            }
        }
        __syncthreads();
        for (uint32_t x = threadIdx.x; x < w.D; x += blockDim.x) {
            wide sum = 0;
            for (uint32_t i = 0; i < w.D; i++) {
                sum += (wide)k[(uint64_t)x * w.D + i] * (wide)r[i];
            }
            if (preview) {
                for (uint32_t i = 0; i < w.D; i++) {
                    sum += (wide)k[dd + (uint64_t)x * w.D + i] * (wide)r2[i];
                }
            }
            y[x] = (int64_t)rel(sum, FACE_BITS);
        }
        __syncthreads();
        for (uint32_t a = threadIdx.x; a < w.A; a += blockDim.x) {
            wide sum = 0;
            for (uint32_t x = 0; x < w.D; x++) {
                sum += (wide)w.theta[w.enc + (uint64_t)a * w.D + x] * (wide)y[x];
            }
            z[t * w.A + a] = fit64((wide)z[t * w.A + a] + rel(sum, FACE_BITS), w.status);
        }
        __syncthreads();
    }
}

// [the lead, December 1] Under the fovea's budget (`HeardJoin::Fovea`) its shares are the second face's bins, `[t][A]` on `2^(−63)` (the
// host's `out.shares` from `out.fovea`): each read symbol's share on `2^(−16)` carried to the bins' grain, every other symbol's zero.
extern "C" __global__ void field_fovea_bins(FieldWords w, const uint32_t *fcls, const int64_t *fval, const uint32_t *fn, uint64_t *bins) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        if (!w.unresolved[t]) {
            continue;
        }
        for (uint32_t j = 0; j < fn[t]; j++) {
            const int64_t s = fval[t * w.A + j];
            bins[t * w.A + fcls[t * w.A + j]] = s > 0 ? (uint64_t)s << (SHARE_BITS - FACE_BITS) : 0;
        }
    }
}

// [the lead, December 1] The fovea's budget's gate reads the fovea's own evidence (the host's `Constitution::heard_mix_with`):
// `ℓ += rel(κ E, 16)`, `κ` the gate's entry after its bias, `E` the top lag's evidence on `2^(−16)` bits.
extern "C" __global__ void field_fovea_gate_top(FieldWords w, const int32_t *gate, const int64_t *tops, int64_t *gt) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        if (!w.unresolved[t] || tops[t] == 0) {
            continue;
        }
        gt[t] = fit64((wide)gt[t] + rel((wide)gate[w.D + 1] * (wide)tops[t], FACE_BITS), w.status);
    }
}

// And its weight's covector, `δκ = Σ_t δℓ_t E_t`: one block, its threads striding the sites, each term added into one ring sum (a
// two's complement word: any order gives the host's bits while the total stands inside the word, as the fovea's map's sums do).
extern "C" __global__ void field_fovea_gate_top_back(FieldWords w, const wide *dg, const int64_t *tops, wide *out) {
    __shared__ unsigned long long acc;
    if (threadIdx.x == 0) {
        acc = 0;
    }
    __syncthreads();
    for (uint64_t t = threadIdx.x; t < w.T; t += blockDim.x) {
        if (!w.unresolved[t] || tops[t] == 0) {
            continue;
        }
        atomicAdd(&acc, (unsigned long long)(int64_t)(dg[t] * (wide)tops[t]));
    }
    __syncthreads();
    if (threadIdx.x == 0) {
        out[0] = (wide)(int64_t)acc;
    }
}

// And its return, first each site's read and its lift's covector (the host's `FoveaRows::returned`): `r` as above and
// `δy[x] = rel(Σ_a δz(a) E(a)[x], 16)`, each `[T][D]`, zero at a site the fovea does not read.
extern "C" __global__ void field_fovea_dyr(FieldWords w, const uint32_t *fcls, const int64_t *fval, const uint32_t *fn, const int64_t *dz, int64_t *dy, int64_t *r, const uint32_t *fcls2, const int64_t *fval2, const uint32_t *fn2, int64_t *r2, uint32_t preview) {
    for (uint64_t t = blockIdx.x; t < w.T; t += gridDim.x) {
        const bool reads = w.unresolved[t] && fn[t] > 0;
        for (uint32_t i = threadIdx.x; i < w.D; i += blockDim.x) {
            wide rs = 0, ds = 0, r2s = 0;
            if (reads) {
                for (uint32_t j = 0; j < fn[t]; j++) {
                    rs += (wide)w.theta[w.enc + (uint64_t)fcls[t * w.A + j] * w.D + i] * (wide)fval[t * w.A + j];
                }
                if (preview) {
                    for (uint32_t j = 0; j < fn2[t]; j++) {
                        r2s += (wide)w.theta[w.enc + (uint64_t)fcls2[t * w.A + j] * w.D + i] * (wide)fval2[t * w.A + j];
                    }
                }
                for (uint32_t a = 0; a < w.A; a++) {
                    ds += (wide)dz[t * w.A + a] * (wide)w.theta[w.enc + (uint64_t)a * w.D + i];
                }
            }
            r[t * w.D + i] = reads ? (int64_t)rel(rs, FACE_BITS) : 0;
            if (preview) {
                r2[t * w.D + i] = reads ? (int64_t)rel(r2s, FACE_BITS) : 0;
            }
            dy[t * w.D + i] = reads ? (int64_t)rel(ds, FACE_BITS) : 0;
        }
    }
}

// Then the map's covector, `δK[x][y] = Σ_t rel(δy_t[x] r_t[y], 16)`: one block a row `x`, a thread a column, each summing the sites in
// order (integers: any partition gives the host's bits).
extern "C" __global__ void field_fovea_kback(FieldWords w, const int64_t *dy, const int64_t *r, wide *dk) {
    for (uint32_t x = blockIdx.x; x < w.D; x += gridDim.x) {
        for (uint32_t yy = threadIdx.x; yy < w.D; yy += blockDim.x) {
            wide acc = 0;
            for (uint64_t t = 0; t < w.T; t++) {
                const int64_t d = dy[t * w.D + x];
                if (d != 0) {
                    acc += rel((wide)d * (wide)r[t * w.D + yy], FACE_BITS);
                }
            }
            dk[(uint64_t)x * w.D + yy] = acc;
        }
    }
}

// [definition; the lead, December 2] **The prior's covector** under the fovea's budget (the host's `FoveaRows::prior_returned`): at each
// site, `S = Σ_j f_j δπ[c_j]` over the fovea's read shares, and each standing centre's `rel(ln 2 · rel(s_h (δπ[u_h] 2^16 − S), 48), LN2)`,
// `δπ` the budget's covector of each symbol's share (`field_heard_second`'s, on `2^(−40)`). One block a centre, its threads striding the
// sites, their terms summed exactly in a wide word (any partition gives the host's bits).
extern "C" __global__ void field_fovea_prior_back(FieldWords w, const uint32_t *fcls, const int64_t *fval, const uint32_t *fn, const uint32_t *pcls, const int64_t *ps, uint32_t H, const wide *dpi, wide *out) {
    __shared__ wide part[32];
    const wide ln2 = ln2_of(w);
    for (uint32_t h = blockIdx.x; h < H; h += gridDim.x) {
        wide acc = 0;
        for (uint64_t t = threadIdx.x; t < w.T; t += blockDim.x) {
            const int64_t s = ps[t * H + h];
            if (!w.unresolved[t] || s == 0) {
                continue;
            }
            wide sum = 0;
            for (uint32_t j = 0; j < fn[t]; j++) {
                sum += (wide)fval[t * w.A + j] * dpi[t * w.A + fcls[t * w.A + j]];
            }
            const wide diff = (dpi[t * w.A + pcls[t * H + h]] << FACE_BITS) - sum;
            acc += rel(ln2 * rel((wide)s * diff, 3 * FACE_BITS), LN2_FACE_BITS);
        }
        acc = warp_sum(acc);
        if ((threadIdx.x & 31) == 0) {
            part[threadIdx.x >> 5] = acc;
        }
        __syncthreads();
        if (threadIdx.x == 0) {
            wide total = 0;
            for (uint32_t k = 0; k < (blockDim.x + 31) / 32; k++) {
                total += part[k];
            }
            out[h] = total;
        }
        __syncthreads();
    }
}

// [definition; the lead, December 2] **Each kind's log-weight from her state** (the host's `FoveaRows::kind_terms`): at each open site
// `kt[t][k] = rel(⟨a_k, r̂_t⟩, 24)`, with the held lags' and the mirrors' biases (`k < 2`); `weigh` the slopes `[K][D]` then the two biases.
// One thread a site.
// [the lead, December 2] Where the kinds read the question (`SW = 2D`), a site inside an act adds `⟨a'_k, q̄_t⟩` in the same release, `q̄`
// from `field_fovea_question`; `SW = D` otherwise. The biases stand after the slopes, `weigh[K SW + k]`.
// [the lead, December 2, the formal thread's G53] `he` the run from the head edge's kind (`0xffffffff` where none), its bias the weighing's
// third.
// [the lead, December 2, the formal thread's E1] `ub` the first unit kind (`K` where the units do not stand), `hb` whether the run from the
// head edge's bias stands before the unit kinds' biases (the host's `FoveaRows::kind_terms`).
extern "C" __global__ void field_fovea_kind_terms(FieldWords w, const int32_t *fread, const int32_t *weigh, uint32_t K, int64_t *kt, uint32_t SW, const int32_t *qbar, const uint32_t *sacts, uint32_t he, uint32_t ub, uint32_t hb) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        const bool asked = SW > w.D && sacts[t] != 0xffffffffu;
        for (uint32_t k = 0; k < K; k++) {
            wide sum = 0;
            for (uint32_t j = 0; j < w.D; j++) {
                sum += (wide)weigh[(uint64_t)k * SW + j] * (wide)fread[t * w.D + j];
            }
            if (asked) {
                for (uint32_t j = 0; j < w.D; j++) {
                    sum += (wide)weigh[(uint64_t)k * SW + w.D + j] * (wide)qbar[t * w.D + j];
                }
            }
            const int64_t bias = k < 2 ? (int64_t)weigh[(uint64_t)K * SW + k] : (k == he ? (int64_t)weigh[(uint64_t)K * SW + 2] : (k >= ub ? (int64_t)weigh[(uint64_t)K * SW + 2 + hb + (k - ub)] : 0));
            kt[t * K + k] = (int64_t)rel(sum, MATERIAL_BITS) + bias;
        }
    }
}

// [definition; the lead, December 2] **The question's mean read** at each open site inside an act (the host's `FoveaRows::question_mean`):
// her reads at the open places strictly between the question's first place and her act's, in the site's own region, summed and divided to
// the nearest; zero outside every act. One thread a site and coordinate.
extern "C" __global__ void field_fovea_question(FieldWords w, const int32_t *fread, const uint32_t *sacts, const uint32_t *squest, int32_t *qbar) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, j = c % w.D;
        qbar[c] = 0;
        if (!w.unresolved[t] || sacts[t] == 0xffffffffu) {
            continue;
        }
        const uint32_t r = w.site_region[t];
        const uint64_t first = w.region_off[r], all = w.region_off[r + 1] - first, heard = heard_of(w, r, (uint32_t)all);
        const uint64_t a = sacts[t], q = squest[t];
        wide sum = 0, places = 0;
        for (uint64_t p = q + 1; p < a && heard + p < all; p++) {
            sum += (wide)fread[(first + heard + p) * w.D + j];
            places += 1;
        }
        qbar[c] = places == 0 ? 0 : (int32_t)div_nearest(sum, places);
    }
}

// [definition; the lead, December 2] **Each kind's covector at each site** under the fovea's budget (the host's `FoveaRows::kinds_returned`
// and the top's path): `S = Σ_j f_j δπ[c_j]`; the held lags' and the mirrors' `rel(ln 2 · rel(Σ_u F_k(u)(δπ[u] 2^16 − S), 48), LN2)`, `F_k(u)`
// the kind's share of class `u` over the place's total (the held lags' weights the class's less the mirrors' and the centres'); each
// centre's as `field_fovea_prior_back` forms it; and the kind carrying the top evidence `rel(δℓ κ, 16)`. `dbk` `[t][K]`. One thread a site.
// [the lead, December 2] With `own` (the fovea's own comparison, the host's `FoveaRows::hypotheses_own`), at each compared site (`wm`
// nonzero, the fovea's shares standing) every kind also takes `(w_k 2^24)/T − (w_k(x) A 2^24)/(W_x A + N)`, `x` the site's symbol.
// `own`: 0 none, 1 every kind, 2 the centres alone (`own-centres`).
extern "C" __global__ void field_fovea_kinds_back(FieldWords w, const uint32_t *fcls, const int64_t *fval, const uint32_t *fn, const uwide *weights, const uwide *wmir, const uwide *ftot, const uwide *pw, const uint32_t *pcls, const int64_t *ps, uint32_t H, uint32_t K, const uint32_t *tkind, const wide *dg, const int32_t *gate, const wide *dpi, wide *dbk, const uwide *none, uint32_t own, const uint64_t *wm) {
    const wide ln2 = ln2_of(w);
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        for (uint32_t k = 0; k < K; k++) {
            dbk[t * K + k] = 0;
        }
        if (!w.unresolved[t] || ftot[t] == 0) {
            continue;
        }
        const uwide total = ftot[t];
        wide sum = 0;
        for (uint32_t j = 0; j < fn[t]; j++) {
            sum += (wide)fval[t * w.A + j] * dpi[t * w.A + fcls[t * w.A + j]];
        }
        wide dh = 0, dm = 0;
        for (uint32_t u = 0; u < w.A; u++) {
            const uwide all = weights[t * w.A + u];
            if (all == 0) {
                continue;
            }
            const uwide mir = wmir[t * w.A + u];
            uwide held = all - mir;
            for (uint32_t h = 0; h < H; h++) {
                if (pw[t * H + h] != 0 && pcls[t * H + h] == u) {
                    held -= pw[t * H + h];
                }
            }
            const wide diff = (dpi[t * w.A + u] << FACE_BITS) - sum;
            const int64_t fh = held == 0 ? 0 : (int64_t)((held << FACE_BITS) / total);
            const int64_t fm = mir == 0 ? 0 : (int64_t)((mir << FACE_BITS) / total);
            dh += (wide)fh * diff;
            dm += (wide)fm * diff;
        }
        dbk[t * K] = rel(ln2 * rel(dh, 3 * FACE_BITS), LN2_FACE_BITS);
        dbk[t * K + 1] = rel(ln2 * rel(dm, 3 * FACE_BITS), LN2_FACE_BITS);
        for (uint32_t h = 0; h < H && 2 + h < K; h++) {
            const int64_t sh = ps[t * H + h];
            if (sh != 0) {
                const wide diff = (dpi[t * w.A + pcls[t * H + h]] << FACE_BITS) - sum;
                dbk[t * K + 2 + h] = rel(ln2 * rel((wide)sh * diff, 3 * FACE_BITS), LN2_FACE_BITS);
            }
        }
        if (tkind[t] < K) {
            dbk[t * K + tkind[t]] += rel(dg[t] * (wide)gate[w.D + 1], FACE_BITS);
        }
        const uint32_t x = w.classes[t];
        if (own && wm[t] != 0 && fn[t] > 0 && x < w.A) {
            uwide tot_h = 0, tot_m = 0, on_h = 0, on_m = 0;
            for (uint32_t u = 0; u < w.A; u++) {
                const uwide all = weights[t * w.A + u];
                if (all == 0) {
                    continue;
                }
                const uwide mir = wmir[t * w.A + u];
                uwide held = all - mir;
                for (uint32_t h = 0; h < H; h++) {
                    if (pw[t * H + h] != 0 && pcls[t * H + h] == u) {
                        held -= pw[t * H + h];
                    }
                }
                tot_h += held;
                tot_m += mir;
                if (u == x) {
                    on_h = held;
                    on_m = mir;
                }
            }
            const uwide den = weights[t * w.A + x] * (uwide)w.A + none[t];
            const auto part = [&](uwide tot, uwide on) -> wide { return (wide)((tot << COVECTOR_BITS) / total) - (den == 0 ? 0 : (wide)(((on * (uwide)w.A) << COVECTOR_BITS) / den)); };
            if (own == 1) {
                dbk[t * K] += part(tot_h, on_h);
                dbk[t * K + 1] += part(tot_m, on_m);
            }
            for (uint32_t h = 0; h < H && 2 + h < K; h++) {
                const uwide ph = pw[t * H + h];
                dbk[t * K + 2 + h] += part(ph, pcls[t * H + h] == x ? ph : 0);
            }
        }
    }
}

// Then the kinds' material covector: `δa_k[j] = Σ_t δb_k(t) r̂_t[j]` (on `2^(−40)`, unreleased as a material family's is) and the bias's
// `Σ_t δb_k(t)`, `out` `[K][D + 1]`. One block a kind, its threads striding `j ≤ D`, each summing the sites in order.
// [the lead, December 2] Where the kinds read the question (`SW = 2D`), the slopes past `D` take `δb_k(t) q̄_t` (`out` `[K][SW + 1]`).
extern "C" __global__ void field_fovea_kinds_sum(FieldWords w, const wide *dbk, const int32_t *fread, uint32_t K, wide *out, uint32_t SW, const int32_t *qbar) {
    for (uint32_t k = blockIdx.x; k < K; k += gridDim.x) {
        for (uint32_t j = threadIdx.x; j <= SW; j += blockDim.x) {
            wide acc = 0;
            for (uint64_t t = 0; t < w.T; t++) {
                const wide v = dbk[t * K + k];
                if (v != 0) {
                    acc += j < w.D ? v * (wide)fread[t * w.D + j] : (j < SW ? v * (wide)qbar[t * w.D + (j - w.D)] : v);
                }
            }
            out[(uint64_t)k * (SW + 1) + j] = acc;
        }
    }
}

// And her read's covector through the kinds' slopes: `δr̂_t[j] += Σ_k rel(δb_k(t) a_k[j], 24)`. One thread a site and coordinate.
extern "C" __global__ void field_fovea_kinds_dr(FieldWords w, const wide *dbk, const int32_t *weigh, uint32_t K, int64_t *dr, uint32_t SW) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, j = c % w.D;
        wide add = 0;
        bool any = false;
        for (uint32_t k = 0; k < K; k++) {
            const wide v = dbk[t * K + k];
            if (v != 0) {
                add += rel(v * (wide)weigh[(uint64_t)k * SW + j], MATERIAL_BITS);
                any = true;
            }
        }
        if (any) {
            dr[c] = fit64((wide)dr[c] + add, w.status);
        }
    }
}

// [definition; the lead, November 30, Brandon's lens of 18:33 UTC] **A woven string's logarithm at one symbol** (the host's
// `crate::field::heard::woven_joint`): `ℓ_k[u] = log2_grain(max(s_k[u], 2^(−16))) − 24·2^16`, the string's share on `2^(−24)` floored at
// the faces' grain, on `2^(−16)` bits.
__device__ __forceinline__ int64_t woven_log(uint64_t bin) {
    const wide floor = (wide)1 << (COVECTOR_BITS - FACE_BITS);
    const wide s = rel((wide)bin, SHARE_BITS - COVECTOR_BITS);
    return loud_log2_grain(s > floor ? s : floor) - ((int64_t)COVECTOR_BITS << FACE_BITS);
}

// The joint's logit at symbol `u`: `L[u] = Σ_k rel(w_k ℓ_k[u], 16)`.
__device__ __forceinline__ int64_t woven_logit(const FieldWords &w, const uint64_t *strings, uint32_t K, const int32_t *grips, uint64_t t, uint32_t u) {
    int64_t L = 0;
    for (uint32_t k = 0; k < K; k++) {
        L += (int64_t)rel((wide)grips[k] * (wide)woven_log(strings[((uint64_t)k * w.T + t) * w.A + u]), FACE_BITS);
    }
    return L;
}

// [definition; the lead, November 30] **The woven joint at each open place** (the host's `woven_joint` in the strand's pass): the strings'
// rows `strings[k][t][A]` (each `field_heard_bins`' at its own tick and head, the block's own first), the joint `π ∝ 2^(L)` under the
// field's exponential at temperature one, its shares `(m 2^24 + T/2) / T` written as a row's bins on `2^(−63)`, the row the second face
// reads. Zero where the block's own string met no source. One warp a site.
extern "C" __global__ void field_heard_woven(FieldWords w, const uint64_t *strings, uint32_t K, const int32_t *grips, uint64_t *joint) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uwide unit = (uwide)1 << COVECTOR_BITS;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        uint64_t *jt = joint + t * w.A;
        for (uint32_t c = lane; c < w.A; c += 32) {
            jt[c] = 0;
        }
        if (!w.unresolved[t] || skipped_row(w, t)) {
            continue;
        }
        bool any = false;
        for (uint32_t c = lane; c < w.A; c += 32) {
            any = any || strings[t * w.A + c] != 0;
        }
        if (!__any_sync(0xffffffffu, any)) {
            continue;
        }
        int64_t peak = INT64_MIN;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const int64_t L = woven_logit(w, strings, K, grips, t, c);
            peak = L > peak ? L : peak;
        }
        peak = warp_max_signed(peak);
        wide total = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            total += (wide)below_one_face((wide)woven_logit(w, strings, K, grips, t, c) - (wide)peak, w.face, w.digits);
        }
        total = warp_sum(total);
        const uwide tot = total > 1 ? (uwide)total : (uwide)1;
        for (uint32_t c = lane; c < w.A; c += 32) {
            const uwide m = below_one_face((wide)woven_logit(w, strings, K, grips, t, c) - (wide)peak, w.face, w.digits);
            jt[c] = (uint64_t)(((m * unit + (uwide)total / 2) / tot) << (SHARE_BITS - COVECTOR_BITS));
        }
    }
}

// [definition; the lead, November 30] **The woven return at each open place** (the host's `Constitution::woven_return`): from the joint's
// shares `π` (`joint`, the second face's row) and their covector `δπ` (`dpi`, `field_heard_second`'s, on the pair covector's grain),
// `m = rel(Σ π δπ, 24)`, `δL[u] = rel(ln2 rel(π[u](δπ[u] − m), 24), LN2)`; each grip's `δw_k = Σ_u rel(δL[u] ℓ_k[u], 32)` (`wg[t][k]`) and
// each string's shares' `δs_k[u] = bits(δL[u] w_k 2^8 / s_k[u])` above the floor, zero at it (`wdp[k][t][u]`). Where the second face formed
// no covector (`field_heard_second`'s skips) both are zero. One warp a site.
extern "C" __global__ void field_heard_woven_back(FieldWords w, const uint64_t *strings, uint32_t K, const int32_t *grips, const uint64_t *joint, const wide *dpi, const uint64_t *wm, wide *wdp, wide *wg) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const wide ln2 = ln2_of(w);
    const wide floor = (wide)1 << (COVECTOR_BITS - FACE_BITS);
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        for (uint32_t k = 0; k < K; k++) {
            for (uint32_t c = lane; c < w.A; c += 32) {
                wdp[((uint64_t)k * w.T + t) * w.A + c] = 0;
            }
            if (lane == 0) {
                wg[t * K + k] = 0;
            }
        }
        const uint32_t x = w.classes[t];
        if (!w.unresolved[t] || skipped_row(w, t) || wm[t] == 0 || x >= w.A) {
            continue;
        }
        const uint64_t *jt = joint + t * w.A;
        const wide *dp = dpi + t * w.A;
        bool any = false;
        wide mean = 0;
        for (uint32_t c = lane; c < w.A; c += 32) {
            any = any || jt[c] != 0;
            mean += rel((wide)jt[c], SHARE_BITS - COVECTOR_BITS) * dp[c];
        }
        if (!__any_sync(0xffffffffu, any)) {
            continue;
        }
        mean = rel(warp_sum(mean), COVECTOR_BITS);
        for (uint32_t k = 0; k < K; k++) {
            wide gk = 0;
            for (uint32_t c = lane; c < w.A; c += 32) {
                const wide pi = rel((wide)jt[c], SHARE_BITS - COVECTOR_BITS);
                const wide dl = rel(ln2 * rel(pi * (dp[c] - mean), COVECTOR_BITS), LN2_FACE_BITS);
                const uint64_t bin = strings[((uint64_t)k * w.T + t) * w.A + c];
                gk += rel(dl * (wide)woven_log(bin), 2 * FACE_BITS);
                const wide sk = rel((wide)bin, SHARE_BITS - COVECTOR_BITS);
                wdp[((uint64_t)k * w.T + t) * w.A + c] = sk > floor ? div_nearest(div_nearest((dl * (wide)grips[k]) << (COVECTOR_BITS - FACE_BITS), sk) << LN2_FACE_BITS, ln2) : 0;
            }
            gk = warp_sum(gk);
            if (lane == 0) {
                wg[t * K + k] = gk;
            }
        }
    }
}

// [definition; the lead, November 30] **The grips' covector**: `gc[k] = Σ_t wg[t][k]`, the sites summed in order. One thread a grip.
extern "C" __global__ void field_heard_woven_grips(FieldWords w, uint32_t K, const wide *wg, wide *gc) {
    for (uint32_t k = blockIdx.x * blockDim.x + threadIdx.x; k < K; k += gridDim.x * blockDim.x) {
        wide sum = 0;
        for (uint64_t t = 0; t < w.T; t++) {
            sum += wg[t * K + k];
        }
        gc[k] = sum;
    }
}

// [realization; the run-time thread's law of November 30, the lead's card half] **The second face's gate into the place's read**:
// `dr̂_t[i] += rel(dg_t a_i, MATERIAL_BITS)` at each open place (added after `Rᵀ dy`, before the chart's adjoint), as the heard rows' gate
// adds its own (`field_heard_back_dv`). One thread a site and coordinate.
extern "C" __global__ void field_heard_second_dr(FieldWords w, const int32_t *gate, const wide *dg, int64_t *dr) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = c / w.D;
        const uint32_t i = c % w.D;
        if (!w.unresolved[g] || skipped_row(w, g) || dg[g] == 0) {
            continue;
        }
        dr[c] = fit64((wide)dr[c] + rel(dg[g] * (wide)gate[i], MATERIAL_BITS), w.status);
    }
}

// [definition; the lead, November 30] **The bins' covector**: `dπ_t[u] = Σ_i E(u)_i dv_t[i]` on `2^(−40)`, the grain of a pair's `⟨δỹ, Dṽ⟩`,
// which the heard head's rows add to each definite source's pair covector at the heard tick (`field_contact_rows`). One thread a site and
// symbol.
extern "C" __global__ void field_heard_back_dpi(FieldWords w, uint64_t enc, const int64_t *dv, wide *dpi) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t g = c / w.A;
        const uint32_t u = c % w.A;
        if (!w.unresolved[g] || skipped_row(w, g)) {
            dpi[c] = 0;
            continue;
        }
        wide sum = 0;
        for (uint32_t i = 0; i < w.D; i++) {
            sum += (wide)w.theta[enc + (uint64_t)u * w.D + i] * (wide)dv[g * w.D + i];
        }
        dpi[c] = sum;
    }
}
