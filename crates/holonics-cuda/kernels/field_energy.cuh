// The energy field's card realization (`holonics::hnn::tower::field::energy`, the unified-theory reading of November 6,
// 22:52): **the faces are one stored energy's forces**, read on the card bit for bit the host's `Field::energy_pass`.
//
// [definition; agent-inferred, November 6] The energy of a region's state `x` and letters `u`, on one support (the host's
// module doc): each receiver's lock partition `−log₂ Σ_j μ_j 2^(z_ij)` a head (`field_energy_rows_l*`, its mass the exact
// series the contact sums, its logarithm read from the mass's leading bits as `log2_big` reads them), the strand pair's
// `−Re⟨c, a_t · b_(s(t))⟩` (`field_energy_pair_phi`) and each letter's rows against the sites they reach
// (`field_energy_letters_phi`), each summed per region as exact integers (any order, the same bits). The force on each
// site's chart read `−∂Φ/∂r̂`: the locks' shares as their scores' covector (`field_energy_rows_back` with the reverse's
// columns and spread), the pair's and the letters' (held: `field_energy_letter_force`). The tick's step
// (`field_energy_step`) and its certification are the host loop's (`CardField::energy_run`), which reads each region's
// energy back. The face at an open site is the energy's total derivative on its letter (the unified-theory reading of
// November 7, 00:02): its partial at the last state with the reverse's letters' covectors through the ticks and the
// opening (`field_energy_dm`, `field_energy_face` after the encoding's tied face; the reverse's kernels below).
//
// Included by `field.cu` after every helper it reads.

// The energy's grain (`ENERGY_BITS`): `Φ` on `2^(−32)` bits, each lock row's logarithm to `2^(−32)`.
#define ENERGY_BITS 32
// A row's term `face · μ · 2^(a − 123)` (`log_row`): the face and the multiplier each on `2^(−62)`, the face's fraction
// `2^(f − 1)`, so the mass `Σ face μ 2^(a − a₀)` stands at `2^(a₀ − 123)`.
#define TERM_EXPONENT 123

// A region's energy sums (`[r][ENERGY_SUMS]`, 128 bits each): the locks', the letters' and the pair's (the pair's on
// `2^(−40)`, the others on `2^(−32)`), the logarithms read, the site pairs met, whether a step moved the region, and `Φ`.
#define ENERGY_SUMS 8
#define ENERGY_LOCK 0
#define ENERGY_LETTERS 1
#define ENERGY_PAIR 2
#define ENERGY_LOGS 3
#define ENERGY_PAIRS 4
#define ENERGY_MOVED 5
#define ENERGY_PHI 6

// The block's ring sum (`Z/2^128`), held by its first thread; every thread of the block calls it.
__device__ __forceinline__ wide energy_block_sum(wide v, wide *scratch) {
    v = warp_sum(v);
    const uint32_t lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
    __syncthreads();
    if (lane == 0) {
        scratch[warp] = v;
    }
    __syncthreads();
    wide total = 0;
    if (threadIdx.x == 0) {
        for (uint32_t k = 0; k < blockDim.x / 32; k++) {
            total += scratch[k];
        }
    }
    return total;
}

// [definition; agent-inferred, November 6] **A lock row's `log₂ Z` on `2^(−32)` bits** (the host's `log_row` and
// `log2_big`): the mass's binary length and its leading 63 bits (the bits `log2_reading_at` reads, whatever the mass's
// width), the mantissa's binary digits by squaring released at `2^(−62)`, and the mass's exponent `a₀ − 123`.
template <int L>
__device__ __forceinline__ wide energy_log2(const Big<L> &M, int64_t a0) {
    const uint32_t width = big_bits(M);
    uint64_t mantissa;
    if (width > 63) {
        const uint32_t shift = width - 63, q = shift >> 6, b = shift & 63;
        uint64_t lo = 0, hi = 0;
#pragma unroll
        for (int k = 0; k < L; k++) {
            lo = (uint32_t)k == q ? M.v[k] : lo;
            hi = (uint32_t)k == q + 1 ? M.v[k] : hi;
        }
        mantissa = b == 0 ? lo : (lo >> b) | (hi << (64 - b));
    } else {
        mantissa = M.v[0] << (63 - width);
    }
    uwide m = (uwide)mantissa;
    wide fraction = 0;
    for (uint32_t d = 0; d < ENERGY_BITS; d++) {
        m = (m * m) >> 62;
        fraction <<= 1;
        if (m >= ((uwide)1 << 63)) {
            fraction |= 1;
            m >>= 1;
        }
    }
    return ((wide)(width - 1) << ENERGY_BITS) + fraction + ((wide)(a0 - TERM_EXPONENT) << ENERGY_BITS);
}

// [definition; theory, November 9 15:57] **A still head's term multiplier** on `2^(−62)` (the host's `still_multiplier`):
// `Σ_c w_i(c) w_j(c)/max(n_c, 1)` over source `hj`'s classes (`scls`, its own first; the sum of nearest quotients is the
// host's in any order), the receiver's weight `w_i(c)` from its probe bands `rb` (`2^62` where `rb` is null: the near field
// and an open receiver's listen-to-all), `counts` the head's and region's soft counts.
__device__ __forceinline__ uwide still_mult(const FieldWords &w, const uwide *counts, const uint64_t *rb, const uint64_t *sb, uint64_t hj) {
    const uint32_t b = w.ctrits;
    const uwide one = (uwide)1 << UNIT_BITS;
    const uint32_t *sc = w.scls + hj * probe_stride(w);
    uwide mu = 0;
    for (uint32_t k = 0; k < w.sn[hj]; k++) {
        const uint32_t c = sc[k];
        const uwide wj = class_weight(sb, c, b);
        const uwide wi = rb != nullptr ? (uwide)class_weight(rb, c, b) : one;
        const uwide np = counts[c] > one ? counts[c] : one;
        mu += (wi * wj + np / 2) / np;
    }
    return mu;
}

// [definition; theory, November 9 15:56 and 15:57] **A lock row's entry's multiplier** (the host's `OpeningGate::mults`):
// under the sharp map `2^62`; at a still head the soft count's share (`still_mult`, the receiver reading no class in the near
// field, `k < NEAR_SLOTS`, and on an open receiver's listen-to-all); at a turned head `2^62` there and past the near field of a
// definite receiver the pair's gate (`pair_gate`) of the receiver's probe bands against the source's key bands, read at the
// opening (`kband`, `pband`).
__device__ __forceinline__ uwide row_mult(const FieldWords &w, uint32_t h, uint32_t r, uint64_t gi, uint64_t gj, uint32_t k, bool open) {
    const uwide one = (uwide)1 << UNIT_BITS;
    if (w.banded == 0) {
        return one;
    }
    const uint32_t b = w.ctrits;
    const bool far = !open && k >= NEAR_SLOTS;
    const uint64_t hi = (uint64_t)h * w.T + gi, hj = (uint64_t)h * w.T + gj;
    const uint64_t *rb = w.pband + hi * b * BAND_WORDS, *sb = w.kband + hj * b * BAND_WORDS;
    if (still_head(w, h)) {
        return still_mult(w, w.scnt + ((uint64_t)h * w.R + r) * w.nclasses, far ? rb : nullptr, sb, hj);
    }
    return far ? (uwide)pair_gate(rb, sb, b) : one;
}

// One limb of a row's quotient: `⌊xn/mn⌋` for a dividend `xn` at the divisor's shift (`xn < mn 2^64`), its remainder (at the
// same shift) left in `xn` (Knuth's algorithm D, one digit, as `rowdiv_nearest` reads it).
template <int L>
__device__ __forceinline__ uint64_t rowdiv_limb(Big<L + 1> &xn, const RowDiv<L> &d) {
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
    xn = t;
    return qh;
}

// [definition; theory, November 9 15:57] `⌊(x + ⌊M/2⌋)/M⌋` to two limbs (a bare share, which passes one where a gated term
// outweighs the rest of its row): the high limb `⌊X_hi/M⌋` of `X = x + ⌊M/2⌋`, then the low over the remainder beside `X`'s
// low limb; false past `2^128`.
template <int L>
__device__ bool rowdiv_nearest_wide(Big<L> x, const RowDiv<L> &d, uwide *quotient) {
    big_add(x, d.half);
    const uint32_t xb = big_bits(x);
    if (xb < d.mbits) {
        *quotient = 0;
        return true;
    }
    if (xb > d.mbits + 127) {
        return false;
    }
    Big<L> hi = big_zero<L>(), lo = big_zero<L>();
#pragma unroll
    for (int k = 1; k < L; k++) {
        hi.v[k - 1] = x.v[k];
    }
    lo.v[0] = x.v[0];
    Big<L + 1> hn = big_shl(big_embed<L, L + 1>(hi), d.sh);
    const uint64_t qh = rowdiv_limb<L>(hn, d);
    Big<L + 1> ln = big_zero<L + 1>();
#pragma unroll
    for (int k = 1; k < L + 1; k++) {
        ln.v[k] = hn.v[k - 1];
    }
    big_add(ln, big_shl(big_embed<L, L + 1>(lo), d.sh));
    const uint64_t ql = rowdiv_limb<L>(ln, d);
    *quotient = ((uwide)qh << 64) | (uwide)ql;
    return true;
}

// [definition; agent-inferred, November 6] **Each receiver's lock partition over the held supports** (the host's
// `energy_cell`), one warp a head and a receiving site, the carrier `L` limbs the exposure chose: the terms the exposure
// scored (a support entry's at the region block's dense address, a crowd's at its count), summed whole into the row's mass
// as the contact sums it; the row's `log₂ Z` into `rowlog[h][t]` and its negative into the region's locks' sum, one
// logarithm counted; each term's share of the mass on `2^(−63)` over its score (a crowd's at `ce[h][t][slot]`); the
// site pairs met counted (the region's, and the card's over every read). A row whose mass is zero reads no logarithm and
// its terms' shares are zero. [definition; theory, November 9 15:56 and 15:57] Each pair's term carries its multiplier
// (`row_mult`): `μ` on `2^(−62)` in place of the sharp map's `2^62`, never its exponent; and each pair's bare share (its term
// at the unit multiplier over the gated mass, `eb`, on `2^(−63)` to two limbs) is kept beside its share.
template <int L>
__device__ void energy_rows_body(const FieldWords &w, wide *rowlog, wide *esum) {
    __shared__ RowCls rcs[CONTACT_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t S = w.span, classes = w.nclasses;
    const uint64_t rows = (uint64_t)w.H * w.T;
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    for (uint64_t hg = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hg < rows; hg += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        if (skipped_row(w, g)) {
            if (lane == 0) {
                rowlog[hg] = 0;
            }
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        const uint32_t *members = members_of(w, h, first);
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const int64_t *wi = w.pq + ((uint64_t)h * w.T + g) * S;
        const uint64_t prow0 = (uint64_t)h * rows1 + first + r;
        const wide *swp = w.sw + prow0 * S;
        const uint64_t *scp = w.sc + prow0;
        const uint32_t nslots = rcs[warp].open ? 0 : crowd_slots(sites);
        const wide temper = temper_of(w, h, rcs[warp].open != 0);
        const int64_t amin = w.amin[hg];
        uint64_t *erow = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        uwide *ebrow = w.eb + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        Big<L> M = big_zero<L>();
        uint64_t met = 0;
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], i, sites, k);
            if (j == UINT32_MAX) {
                continue;
            }
            int64_t a;
            uint64_t face;
            term_of(w, (int64_t)erow[j], &a, &face);
            const int64_t sh = a - amin;
            uint32_t s = 0;
            if (sh >= (int64_t)(64 * L)) {
                atomicOr(w.status, REFUSED_CARRIER);
            } else {
                s = (uint32_t)sh;
            }
            big_add(M, big_shl(big_of<L>(coef_of(face, row_mult(w, h, r, g, first + j, k, rcs[warp].open != 0))), s));
            met += 1;
        }
        uint32_t lo = 0, hi_ = 0, lv = 0;
        uint64_t count = 0;
        if (lane < nslots && crowd_at(i, sites, lane, &lo, &hi_, &lv)) {
            count = scp[hi_ + 1] - scp[lo];
        }
        int64_t ca = 0;
        uint64_t cface = 0;
        if (count != 0) {
            term_of(w, crowd_score(w, h, wi, swp + (uint64_t)lo * S, swp + (uint64_t)(hi_ + 1) * S, count, lv, temper, g, lo > i), &ca, &cface);
            const int64_t sh = ca - amin;
            uint32_t s = 0;
            if (sh >= (int64_t)(64 * L)) {
                atomicOr(w.status, REFUSED_CARRIER);
            } else {
                s = (uint32_t)sh;
            }
            big_add(M, big_shl(big_of<L>(coef_of(cface, (uwide)count << WEIGHT_BITS)), s));
        }
        for (int o = 16; o > 0; o >>= 1) {
            const Big<L> om = shfl_big(M, o);
            big_add(M, om);
        }
        met = warp_sum_u64(met);
        const uint32_t mbits = big_bits(M);
        if (lane == 0) {
            atomicAdd(w.met, (unsigned long long)met);
            add_wide(esum + (uint64_t)ENERGY_SUMS * r + ENERGY_PAIRS, (wide)met);
            if (mbits != 0) {
                const wide log = energy_log2<L>(M, amin);
                rowlog[hg] = log;
                add_wide(esum + (uint64_t)ENERGY_SUMS * r + ENERGY_LOCK, -log);
                add_wide(esum + (uint64_t)ENERGY_SUMS * r + ENERGY_LOGS, 1);
            } else {
                rowlog[hg] = 0;
            }
        }
        if (mbits == 0) {
            // Every term gated out (or none): the row's entries hold no share.
            for (uint32_t k = lane; k < K; k += 32) {
                const uint32_t j = support_at(members, off, rcs[warp], i, sites, k);
                if (j != UINT32_MAX) {
                    erow[j] = 0;
                    ebrow[j] = 0;
                }
            }
            if (lane < nslots) {
                w.ce[hg * w.slots + lane] = 0;
            }
            __syncwarp();
            continue;
        }
        // Each term's share of the row's mass, once, a lane a term (the contact's pass three).
        const RowDiv<L> rd = rowdiv_of(M);
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], i, sites, k);
            if (j == UINT32_MAX) {
                continue;
            }
            int64_t a;
            uint64_t face;
            term_of(w, (int64_t)erow[j], &a, &face);
            const Big<L> x = big_shl(big_of<L>(coef_of(face, row_mult(w, h, r, g, first + j, k, rcs[warp].open != 0))), (uint32_t)(a - amin) + SHARE_BITS);
            uint64_t p = 0;
            if (!rowdiv_nearest(x, rd, &p)) {
                p = UINT64_MAX;
            }
            // [definition; theory, November 9 15:57] Its bare share: the term at the unit multiplier over the gated mass.
            const Big<L> xb = big_shl(big_of<L>(coef_of(face, (uwide)1 << UNIT_BITS)), (uint32_t)(a - amin) + SHARE_BITS);
            uwide pb = 0;
            if (!rowdiv_nearest_wide(xb, rd, &pb)) {
                pb = ~(uwide)0;
            }
            erow[j] = p;
            ebrow[j] = pb;
        }
        if (lane < nslots) {
            uint64_t p = 0;
            if (count != 0) {
                const Big<L> x = big_shl(big_of<L>(coef_of(cface, (uwide)count << WEIGHT_BITS)), (uint32_t)(ca - amin) + SHARE_BITS);
                if (!rowdiv_nearest(x, rd, &p)) {
                    p = UINT64_MAX;
                }
            }
            w.ce[hg * w.slots + lane] = p;
        }
        __syncwarp();
    }
}

#define ENERGY_ROWS_ENTRY(LL) \
    extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32, CONTACT_MIN_BLOCKS) field_energy_rows_l##LL(FieldWords w, wide *rowlog, wide *esum) { energy_rows_body<LL>(w, rowlog, esum); }
ENERGY_ROWS_ENTRY(5)
ENERGY_ROWS_ENTRY(6)
ENERGY_ROWS_ENTRY(7)
ENERGY_ROWS_ENTRY(8)
ENERGY_ROWS_ENTRY(9)
ENERGY_ROWS_ENTRY(10)
ENERGY_ROWS_ENTRY(11)
ENERGY_ROWS_ENTRY(12)
ENERGY_ROWS_ENTRY(13)
ENERGY_ROWS_ENTRY(14)
ENERGY_ROWS_ENTRY(15)
ENERGY_ROWS_ENTRY(16)
ENERGY_ROWS_ENTRY(17)
ENERGY_ROWS_ENTRY(18)
ENERGY_ROWS_ENTRY(19)
ENERGY_ROWS_ENTRY(20)

// [definition; agent-inferred, November 6] **Each site's letter in the energy** (the host's `energy_letters`): its rows of
// the encoding and of its two strand contacts (its class's, its carried face's mixture, or the unresolved row, as the
// opening reads them, `opening_term`) on `2^(−16)`, and its class bias (a carried face's mixture `release(Σ_a w_a c_a, 16)`,
// zero at an unresolved site carrying none). Held through the ticks.
extern "C" __global__ void field_energy_letters(FieldWords w, int64_t *own, int64_t *before, int64_t *after, int64_t *bias) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, i = c % w.D;
        own[c] = opening_term(w, w.enc, t, i);
        before[c] = opening_term(w, w.enc_before, t, i);
        after[c] = opening_term(w, w.enc_after, t, i);
        if (i == 0) {
            const uint32_t from = w.mix_off[t], to = w.mix_off[t + 1];
            int64_t b;
            if (from != to) {
                wide sum = 0;
                for (uint32_t k = from; k < to; k++) {
                    sum += (wide)w.mix_share[k] * (wide)w.theta[w.read_bias + w.mix_class[k]];
                }
                b = (int64_t)rel(sum, FACE_BITS);
            } else {
                b = w.unresolved[t] ? 0 : (int64_t)w.theta[w.read_bias + w.classes[t]];
            }
            bias[t] = b;
        }
    }
}

// [definition; agent-inferred, November 6] **The letters' force, held** (the host's `energy_force`, its last part): at fixed
// letters it does not move with the state, `release(Rᵀ E(u_t), 16) + (C s_t + b) 2^8 + E₋(u_(t−1)) 2^8 + E₊(u_(t+1)) 2^8` on
// `2^(−24)`, the strand neighbours within the site's region.
extern "C" __global__ void field_energy_letter_force(FieldWords w, const int64_t *own, const int64_t *before, const int64_t *after, const int64_t *mterm, int64_t *lf) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    const uint32_t up = COVECTOR_BITS - FACE_BITS;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, i = c % w.D;
        wide sum = 0;
        for (uint32_t o = 0; o < w.D; o++) {
            sum += (wide)w.theta[w.read + (uint64_t)o * w.D + i] * (wide)own[t * w.D + o];
        }
        wide v = (wide)fit64(rel(sum, FACE_BITS), w.status) + ((wide)mterm[c] << up);
        if (w.site_pos[t] > 0) {
            v += (wide)before[(t - 1) * w.D + i] << up;
        }
        if (t + 1 < w.T && w.site_pos[t + 1] > 0) {
            v += (wide)after[(t + 1) * w.D + i] << up;
        }
        lf[c] = fit64(v, w.status);
    }
}

// [measurement; theory, November 9, the class reading] **A held row's classes and support** (the host's
// `Field::energy_held_classes`, read by `CardField::energy_held_class_reads`): one warp a requested row `rows[k]` (`h·T + g`),
// its class as a source `cls[h][g]`, its own probed class (its row's first, or `UINT32_MAX` for an open receiver, which keeps
// none), and its support as every lock row walks it (`row_prepare`, `support_at`): each entry that meets a site, in the
// row's order, compacted across the warp's lanes into its block `support[blocks[k]..blocks[k + 1])`, and their count. A
// skipped row (outside its region's computed window) reads no support. Nothing is written but the row's own outputs.
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32) field_energy_held_rows(FieldWords w, const uint64_t *rows, uint64_t count, const uint64_t *blocks, uint32_t *head, uint32_t *support) {
    __shared__ RowCls rcs[CONTACT_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t classes = w.nclasses;
    for (uint64_t k = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; k < count; k += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint64_t hg = rows[k];
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        const uint32_t r = w.site_region[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        const uint32_t *members = members_of(w, h, first);
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = skipped_row(w, g) ? 0u : row_prepare(w, hg, off, rcs[warp], lane);
        const uint64_t cap = blocks[k + 1] - blocks[k];
        uint32_t *dst = support + blocks[k];
        uint32_t written = 0;
        for (uint32_t e0 = 0; e0 < K; e0 += 32) {
            const uint32_t e = e0 + lane;
            const uint32_t j = e < K ? support_at(members, off, rcs[warp], i, sites, e) : UINT32_MAX;
            const uint32_t met = __ballot_sync(0xFFFFFFFFu, j != UINT32_MAX);
            const uint32_t at = written + __popc(met & ((1u << lane) - 1u));
            if (j != UINT32_MAX && at < cap) {
                dst[at] = j;
            }
            written += __popc(met);
        }
        if (lane == 0) {
            head[3 * k] = w.cls[hg];
            head[3 * k + 1] = (K > 0 && rcs[warp].open == 0 && rcs[warp].nc > 0) ? rcs[warp].cl[0] : UINT32_MAX;
            head[3 * k + 2] = written;
        }
        __syncwarp();
    }
}

// [definition; agent-inferred, November 6] **The letters' energy** of each region (the host's `energy_cell`, its last part):
// `−Σ_t [⟨E(u_t), R r̂_t + b_R⟩ + c_(u_t) 2^16 + ⟨C s_t + b, r̂_t⟩ + ⟨E₋(u_t), r̂_(t+1)⟩ + ⟨E₊(u_t), r̂_(t−1)⟩]` on `2^(−32)`, one
// block a region, its sites over the block's threads, summed as exact integers.
extern "C" __global__ void field_energy_letters_phi(FieldWords w, const int32_t *read, const int64_t *lift, const int64_t *own, const int64_t *before, const int64_t *after, const int64_t *bias, const int64_t *mterm, wide *esum) {
    __shared__ wide scratch[32];
    for (uint32_t r = blockIdx.x; r < w.R; r += gridDim.x) {
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        wide acc = 0;
        for (uint32_t t = threadIdx.x; t < sites; t += blockDim.x) {
            const uint64_t g = first + t;
            const uint64_t at = g * w.D;
            wide s = (wide)bias[g] << FACE_BITS;
            for (uint32_t i = 0; i < w.D; i++) {
                s += (wide)own[at + i] * (wide)lift[at + i] + (wide)mterm[at + i] * (wide)read[at + i];
            }
            if (t + 1 < sites) {
                for (uint32_t i = 0; i < w.D; i++) {
                    s += (wide)before[at + i] * (wide)read[at + w.D + i];
                }
            }
            if (t > 0) {
                for (uint32_t i = 0; i < w.D; i++) {
                    s += (wide)after[at + i] * (wide)read[at - w.D + i];
                }
            }
            acc -= s;
        }
        acc = energy_block_sum(acc, scratch);
        if (threadIdx.x == 0) {
            add_wide(esum + (uint64_t)ENERGY_SUMS * r + ENERGY_LETTERS, acc);
        }
    }
}

// [definition; agent-inferred, November 6] **The strand pair's energy** of each region (the host's `energy_cell`):
// `−Σ_t Σ_(e<f/2) [c_re release(a_re b_re − a_im b_im, 16) + c_im release(a_re b_im + a_im b_re, 16)]` with `b` the strand
// mate's (§16.34), on `2^(−40)`, one block a region; the sum is released once to `2^(−32)` with the region's `Φ`.
extern "C" __global__ void field_energy_pair_phi(FieldWords w, uint64_t pair_c, wide *esum) {
    __shared__ wide scratch[32];
    const uint32_t half = w.f / 2;
    for (uint32_t r = blockIdx.x; r < w.R; r += gridDim.x) {
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        wide acc = 0;
        for (uint64_t c = threadIdx.x; c < (uint64_t)sites * half; c += blockDim.x) {
            const uint64_t g = first + c / half, e = c % half;
            const uint64_t s = strand_mate(w, g, e);
            if (s == UINT64_MAX) {
                continue;
            }
            const wide ar = w.pa[g * w.f + e], ai = w.pa[g * w.f + half + e];
            const wide br = w.pb[s * w.f + e], bi = w.pb[s * w.f + half + e];
            const wide pr = rel(ar * br - ai * bi, FACE_BITS), pi = rel(ar * bi + ai * br, FACE_BITS);
            acc -= (wide)w.theta[pair_c + e] * pr + (wide)w.theta[pair_c + half + e] * pi;
        }
        acc = energy_block_sum(acc, scratch);
        if (threadIdx.x == 0) {
            add_wide(esum + (uint64_t)ENERGY_SUMS * r + ENERGY_PAIR, acc);
        }
    }
}

// Each region's energy `Φ = locks + letters + release(pair, 40 − 32)` on `2^(−32)` bits, one thread a region.
extern "C" __global__ void field_energy_phi(FieldWords w, wide *esum) {
    for (uint64_t r = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; r < w.R; r += (uint64_t)gridDim.x * blockDim.x) {
        wide *s = esum + ENERGY_SUMS * r;
        s[ENERGY_PHI] = s[ENERGY_LOCK] + s[ENERGY_LETTERS] + rel(s[ENERGY_PAIR], MATERIAL_BITS + FACE_BITS - ENERGY_BITS);
    }
}

// The lock force's score covector from a share (the host's `energy_force`): `release(T · release(p, 63 − 40), 24)`, the
// share read as `−∂Φ/∂z` on `2^(−40)` through the receiver's temperature.
__device__ __forceinline__ int64_t energy_ds(const FieldWords &w, wide temper, uint64_t p) {
    return fit64(rel(temper * rel((wide)p, SHARE_BITS - CONTACT_BITS), MATERIAL_BITS), w.status);
}

// [definition; agent-inferred, November 6] **The locks' force over one head's rows** (the host's `energy_force`), one warp
// a receiving site `i`: each met source's score covector `δs_ij` from its share (`energy_ds`) held at the region block's
// dense address `[i][j]` for the columns (the key role, `field_contact_columns`); the probe role `release(Σ δs D ŵ_j +
// Σ_C div_nearest(δs_C D W_C, |C|), 32 + g)` written to the probe chart's framed slot, the key chart's slot zeroed for the
// columns; a crowd's key role `δs_C (D p̃_i |C| 2^g − D² W_C) / |C|²` spread over its members by the difference array `cw`
// (`field_spread`). The training's `field_contact_rows` with the share in the comparison's place, and no values.
extern "C" __global__ void __launch_bounds__(REV_ROWS * 32, 6) field_energy_rows_back(FieldWords w, uint32_t h, int64_t *ds, int64_t *dq) {
    __shared__ uint32_t stj[REV_ROWS][32];
    __shared__ int64_t dss[REV_ROWS][32];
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
    const bool still = skinless(w, h);
    const uint32_t g0 = still ? 0 : MOVE_BITS;
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    const uint64_t plane = difference_plane(w);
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
        const uint32_t *members = members_of(w, h, first);
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const uint64_t *e = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        int64_t *dsr = ds + w.region_eoff[r] + (uint64_t)i * sites;
        const int64_t *words = w.qf + ((uint64_t)h * w.T + first) * S;
        const uint64_t prow0 = (uint64_t)h * rows1 + first + r;
        const wide *swp = w.sw + prow0 * S;
        const uint64_t *scp = w.sc + prow0;
        const uint32_t nslots = rcs[warp].open ? 0 : crowd_slots(sites);
        const wide temper = temper_of(w, h, rcs[warp].open != 0);
        {
            uint64_t count = 0;
            uint32_t lo = 0, hi_ = 0, lv = 0;
            if (lane < nslots && crowd_at(i, sites, lane, &lo, &hi_, &lv)) {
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
        // The pairs' δs, in chunks of 32 into the warp's shared chunk, whose sum over the word is read with the lanes over
        // the span's entries (the probe role: `δs D ŵ_j`).
        wide sum = 0;
        for (uint32_t k0 = 0; k0 < K; k0 += 32) {
            const uint32_t k = k0 + lane;
            const uint32_t j = k < K ? support_at(members, off, rcs[warp], i, sites, k) : UINT32_MAX;
            int64_t dsv = 0;
            if (j != UINT32_MAX) {
                dsv = energy_ds(w, temper, e[j]);
                dsr[j] = dsv;
            }
            dss[warp][lane] = dsv;
            stj[warp][lane] = j;
            __syncwarp();
            if (active) {
                for (uint32_t jj = part; jj < 32; jj += parts) {
                    const uint32_t jx = stj[warp][jj];
                    if (jx != UINT32_MAX) {
                        sum += (wide)dss[warp][jj] * skin_raw(w, h, m, g, first + jx, jx > i ? jx - i : i - jx) * (wide)words[(uint64_t)jx * S + entry];
                    }
                }
            }
            __syncwarp();
        }
        if (cnts[warp][lane] != 0) {
            dsks[warp][lane] = energy_ds(w, temper, w.ce[hg * w.slots + lane]);
        }
        __syncwarp();
        if (active) {
            for (uint32_t jj = part; jj < nslots; jj += parts) {
                const uint64_t count = cnts[warp][jj];
                if (count == 0) {
                    continue;
                }
                const uint32_t lo = crlo[warp][jj], hi_ = crhi[warp][jj], lv = crlv[warp][jj];
                const wide d = skin_raw(w, h, m, g, octave_edge(g, lv, lo > i), (uint32_t)1 << lv);
                const wide dsk = dsks[warp][jj];
                const wide wsum = swp[(uint64_t)(hi_ + 1) * S + entry] - swp[(uint64_t)lo * S + entry];
                sum += div_nearest_by(dsk * d * wsum, cdiv[warp][jj]);
                // The key's bracket released by the skin's bits once, its product by the covector checked.
                const wide bracket = rel(((d * (wide)w.pq[((uint64_t)h * w.T + g) * S + entry] * (wide)count) << g0) - d * d * wsum, g0);
                wide prod = 0;
                if (!mul_fits(dsk, bracket, &prod)) {
                    atomicOr(w.status, REFUSED_KEY);
                }
                const wide pw = div_nearest_by(prod, cdiv2[warp][jj]);
                add_difference(w.cw + (first + r + lo) * S + entry, w.cw + (first + r + hi_ + 1) * S + entry, plane, pw);
            }
        }
        sum = parts_sum(active ? sum : 0, S, parts);
        if (lane < S) {
            const uint32_t mc = h * n + lane % n;
            const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
            w.dp[slot] = fit64(rel(sum, CONTACT_BACK + g0), w.status);
            dq[slot] = 0;
        }
        __syncwarp();
    }
}

// The force's letters part added (`fit64`, the host's addition).
extern "C" __global__ void field_energy_force_add(FieldWords w, const int64_t *lf, int64_t *force) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        force[c] = fit64((wide)force[c] + (wide)lf[c], w.status);
    }
}

// The pair's contraction `c` at every site's contacts (`[t][f]`): the pair's force is the complex product's return
// (`field_pair_back`) of the covector `c` at each site.
extern "C" __global__ void field_energy_pair_c(FieldWords w, uint64_t pair_c, int64_t *dc) {
    const uint64_t cells = (uint64_t)w.T * w.f;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        dc[c] = w.theta[pair_c + c % w.f];
    }
}

// [definition; agent-inferred, November 6] **One descent step** (the host's `energy_step`): each site's lanes moved by
// `2^(−h)` of their own scale a unit of force, `x + release(‖x‖_rms F, 24 + h)`, `h` the region's halvings
// (`UINT32_MAX`: the region rests this round and its state is copied); whether the step moved each region is raised into
// its sums.
extern "C" __global__ void field_energy_step(FieldWords w, const int64_t *x, const wide *scale, const int64_t *force, const uint32_t *halvings, int64_t *next, wide *esum) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    const uint32_t lw = w.D / w.lanes;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, i = c % w.D;
        const uint32_t r = w.site_region[t];
        const uint32_t h = halvings[r];
        if (h == UINT32_MAX) {
            next[c] = x[c];
            continue;
        }
        const wide s = scale[t * w.lanes + i / lw];
        const int64_t v = fit64((wide)x[c] + rel(s * (wide)force[c], COVECTOR_BITS + h), w.status);
        next[c] = v;
        if (v != x[c]) {
            esum[(uint64_t)ENERGY_SUMS * r + ENERGY_MOVED] = 1;
        }
    }
}

// A certified step taken: the regions it certified copy the stepped state.
extern "C" __global__ void field_energy_accept(FieldWords w, const int64_t *next, int64_t *x, const uint8_t *accept) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        if (accept[w.site_region[c / w.D]]) {
            x[c] = next[c];
        }
    }
}

// The moment's covector of the face (the host's `energy_faces`): `dm = release(Cᵀ r̂_t, 16) + δp_t − m_t` (`[t][2M]`, held on
// 128 bits for the moments' return), `C` the moment's chart into the face, `δp` the probes' share of the force and `m` the
// reverse's moment covector (the opening's and the ticks', `field_energy_reverse_letters`, `field_energy_opening_letters`).
extern "C" __global__ void field_energy_dm(FieldWords w, uint64_t mface, const int32_t *read, const int64_t *dp, const int64_t *total, wide *dm) {
    const uint64_t cells = (uint64_t)w.T * w.M2;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.M2, k = c % w.M2;
        wide sum = 0;
        for (uint32_t o = 0; o < w.D; o++) {
            sum += (wide)w.theta[mface + (uint64_t)o * w.M2 + k] * (wide)read[t * w.D + o];
        }
        const int64_t back = fit64(rel(sum, FACE_BITS), w.status);
        dm[c] = fit64((wide)back + (wide)dp[c] - (wide)total[c], w.status);
    }
}

// [definition; the unified-theory reading of November 7, 00:02] **The face is the total derivative of the energy at the last
// state** (the host's `energy_faces`): at each unresolved site, onto the encoding's tied face `z(a)`, the strand rows against
// the sites they reach, `release(⟨E₋(a), r̂_(t+1)⟩ + ⟨E₊(a), r̂_(t−1)⟩, 16)`, and `release(μ − θ, 24)`: the moment's part `μ = Σ_k
// E⁻_m(a)_k δb_t[k] + E⁺_m(a)_k δa_t[k]` through the moment's return (`d_before`, `d_after`, `[u][t]` pairs on 128 bits) and the
// opening's and the ticks' part `θ = ⟨E(a), λ_own⟩ + ⟨E₋(a), λ_before⟩ + ⟨E₊(a), λ_after⟩` on the letters' covectors (`[t][D]` on
// `2^(−24)`, the reverse's); then at the field's one temperature, `release(z · (1/T), 24)`.
extern "C" __global__ void field_energy_face(FieldWords w, const int32_t *read, const wide *dbefore, const wide *dafter, uint32_t tm, uint64_t mbefore, uint64_t mafter, const int64_t *own, const int64_t *before, const int64_t *after, uint64_t face_temper, int64_t *z) {
    const uint64_t cells = (uint64_t)w.T * w.A;
    // The letters read the energy at the field's one temperature, `z = −(1/T) dG/de` (the unified-theory reading of November 7,
    // 01:37): `1/T` read at `−log₂ T`.
    const wide inverse = temper_log(w, -(wide)w.theta[face_temper]);
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.A, a = c % w.A;
        if (!w.unresolved[t]) {
            continue;
        }
        wide strand = 0;
        if (t + 1 < w.T && w.site_pos[t + 1] > 0) {
            for (uint32_t i = 0; i < w.D; i++) {
                strand += (wide)w.theta[w.enc_before + a * w.D + i] * (wide)read[(t + 1) * w.D + i];
            }
        }
        if (w.site_pos[t] > 0) {
            for (uint32_t i = 0; i < w.D; i++) {
                strand += (wide)w.theta[w.enc_after + a * w.D + i] * (wide)read[(t - 1) * w.D + i];
            }
        }
        wide through = 0;
        for (uint32_t i = 0; i < w.D; i++) {
            through += (wide)w.theta[w.enc + a * w.D + i] * (wide)own[t * w.D + i] + (wide)w.theta[w.enc_before + a * w.D + i] * (wide)before[t * w.D + i] + (wide)w.theta[w.enc_after + a * w.D + i] * (wide)after[t * w.D + i];
        }
        wide part = 0;
        for (uint32_t k = 0; k < 2 * tm; k++) {
            const uint32_t u = k < tm ? k : k - tm;
            const uint64_t at = (uint64_t)u * 2 * w.T + 2 * t + (k < tm ? 0 : 1);
            part += (wide)w.theta[mbefore + a * 2 * tm + k] * dbefore[at] + (wide)w.theta[mafter + a * 2 * tm + k] * dafter[at];
        }
        const int64_t raw = fit64((wide)z[c] + rel(strand, FACE_BITS) + rel(part - through, COVECTOR_BITS), w.status);
        z[c] = fit64(rel((wide)raw * inverse, MATERIAL_BITS), w.status);
    }
}

// -------------------------------------------------------------------------------------------
// the force's tangent and the reverse through the ticks (the unified-theory reading of November 7, 00:02)
//
// [definition; agent-inferred, November 7] **The force's tangent** `δF = −Hess Φ · v` (the host's `energy_tangent` and
// `lock_words` with a tangent), launch for launch: the words' tangents through the charts with no bias
// (`field_affine_*` at `NO_BIAS`) and the frame (`field_frame_probe`), through the unit power (`field_energy_unit_tangent`),
// their prefix sums (`field_sums`), the locks' scores', shares' and brackets' tangents beside the force on the words
// (`field_energy_tangent_rows`, `field_energy_tangent_columns`, `field_energy_spread`), the unit power's return differentiated
// (`field_energy_unit_tangent_back`), the frame's and the charts' transposes, and the pair's (`field_energy_pair_tangent`).
// **The reverse** (the host's `energy_reverse`): from `λ^K = −J F^K` back over each tick that stood at its halvings `h`,
// `w = s ⊙ λ'` (`field_energy_scaled`), the tick's letters (`field_energy_reverse_letters`), and `λ = λ' + 2^(−h) (r̂⟨λ', F⟩/W
// + J δF(w))` (`field_energy_lambda`); then the opening's (`field_energy_opening_letters`).

// A pair's score tangent on `2^(−40)` (the host's `lock_words`): `Σ_m [D (δp̂·k̂ + p̂·δk̂) 2^g − D² k̂·δk̂]`, each product
// checked as the host's, released `2g` and through the receiver's temperature.
__device__ __forceinline__ wide energy_pair_dz(const FieldWords &w, uint32_t h, const int64_t *pi, const int64_t *tpi, const int64_t *qj, const int64_t *tkj, uint64_t gi, uint64_t gj, uint32_t gap, wide temper) {
    const uint32_t g = skinless(w, h) ? 0 : MOVE_BITS;
    wide acc = 0;
    for (uint32_t l = 0; l < w.n; l++) {
        const wide dec = skin_raw(w, h, l, gi, gj, gap);
        wide pair = 0, power = 0;
        for (uint32_t r = l; r < w.span; r += w.n) {
            pair += (wide)tpi[r] * (wide)qj[r] + (wide)pi[r] * (wide)tkj[r];
            power += (wide)qj[r] * (wide)tkj[r];
        }
        wide lifted, next;
        if (!mul_fits(dec * pair, (wide)1 << g, &lifted) || !add_fits(acc, lifted - dec * dec * power, &next)) {
            atomicOr(w.status, REFUSED_KEY);
            return 0;
        }
        acc = next;
    }
    return rel(temper * rel(acc, 2 * g), MATERIAL_BITS);
}

// [definition; agent-inferred, November 8] **Each crowd's score tangent on `2^(−40)`** (the host's `lock_words`), the row's
// crowds at once, one warp a row: a crowd is read at its mean word `m = W/|C|` and its tangent `δm = δW/|C|` (each to the
// nearest, by the reciprocal of `|C|` the row holds, `cdiv`: `div_nearest`'s bits), as a source at the mean, `Σ_l [D_l (δp̂·m +
// p̂·δm)_l 2^g − D_l² (m·δm)_l]` over the modes `l`, released `2g` and through the temperature (the count's square never
// multiplies a tangent: a writer state's crowds passed the carrier so). The row's crowds (those holding a count) are taken in
// slot order, a lane each; mode `l`'s entries `l + kn` of every crowd are formed at once across the lanes (two lanes a crowd,
// one entry each, where the crowds fill half the warp; else one lane all of them), their products summed on `Z/2^128` (any
// order, the same bits); and each crowd's checked chain over its modes runs in order on its own lane, every product and
// partial sum checked as the host's, so the refusal (`REFUSED_KEY`) is raised by the same check of the same crowd, and a
// refused crowd's tangent is zero. Each tangent is held at its slot in `held` (the row's pass two reads it there and
// overwrites it with the share's tangent), and the lane's part of `Σ p δz` over the crowds is returned.
__device__ __forceinline__ wide energy_crowds_dz(const FieldWords &w, uint32_t h, uint64_t hg, const int64_t *pi, const int64_t *tpi, const wide *swp, const wide *tswp, const uint64_t *cnt, const uint32_t *clo, const uint32_t *chi, const uint32_t *clv, const Divisor *cdv, uint64_t gi, uint32_t i, wide temper, wide *held, uint32_t lane) {
    const uint32_t S = w.span, n = w.n;
    const uint32_t g = skinless(w, h) ? 0 : MOVE_BITS;
    const uint32_t present = __ballot_sync(0xffffffffu, cnt[lane] != 0);
    const uint32_t crowds = __popc(present);
    if (crowds == 0) {
        return 0;
    }
    // The entries a mode holds, and the lanes a crowd's mode takes.
    const uint32_t per = (S + n - 1) / n;
    const uint32_t spread = per == 2 && 2 * crowds <= 32 ? 2 : 1;
    const uint32_t width = 32 / spread;
    const uint32_t q = lane % width, k0 = lane / width;
    const bool live = q < crowds;
    uint32_t slot = 0;
    if (live) {
        uint32_t rest = present;
        for (uint32_t t = 0; t < q; t++) {
            rest &= rest - 1;
        }
        slot = __ffs(rest) - 1;
    }
    const uint32_t lo = clo[slot], lv = clv[slot];
    const uint64_t hi1 = (uint64_t)chi[slot] + 1;
    const wide *wlo = swp + (uint64_t)lo * S, *whi = swp + hi1 * S, *tlo = tswp + (uint64_t)lo * S, *thi = tswp + hi1 * S;
    wide acc = 0;
    bool refused = false;
    for (uint32_t l = 0; l < n; l++) {
        wide pair = 0, power = 0;
        if (live) {
            for (uint32_t r = l + k0 * n; r < S; r += spread * n) {
                const wide W = div_nearest_by(whi[r] - wlo[r], cdv[slot]), dW = div_nearest_by(thi[r] - tlo[r], cdv[slot]);
                pair += (wide)tpi[r] * W + (wide)pi[r] * dW;
                power += W * dW;
            }
        }
        if (spread == 2) {
            pair = (wide)((uwide)pair + shfl_wide((uwide)pair, (int)width));
            power = (wide)((uwide)power + shfl_wide((uwide)power, (int)width));
        }
        if (live && k0 == 0 && !refused) {
            const wide dec = skin_raw(w, h, l, gi, octave_edge(gi, lv, lo > i), (uint32_t)1 << lv);
            wide lifted, next;
            if (!mul_fits(dec * pair, (wide)1 << g, &lifted) || !add_fits(acc, lifted - dec * dec * power, &next)) {
                atomicOr(w.status, REFUSED_KEY);
                refused = true;
            } else {
                acc = next;
            }
        }
    }
    wide weighted = 0;
    if (live && k0 == 0) {
        const wide dz = refused ? 0 : rel(temper * rel(acc, 2 * g), MATERIAL_BITS);
        held[slot] = dz;
        weighted = (wide)w.ce[hg * w.slots + slot] * dz;
    }
    __syncwarp();
    return weighted;
}

// [measurement] **A crowd's score tangent walked on one lane** (the chain `field_energy_tangent_rows` read before November 8,
// kept as `field_crowds_check`'s reference): the crowd's span on its own lane, each mean word by `div_nearest` by its count.
__device__ __forceinline__ wide energy_crowd_dz(const FieldWords &w, uint32_t h, const int64_t *pi, const int64_t *tpi, const wide *swlo, const wide *swhi, const wide *tswlo, const wide *tswhi, uint64_t count, uint32_t level, uint64_t gi, bool right, wide temper, uint32_t *status) {
    const uint32_t g = skinless(w, h) ? 0 : MOVE_BITS;
    wide acc = 0;
    for (uint32_t l = 0; l < w.n; l++) {
        const wide dec = skin_raw(w, h, l, gi, octave_edge(gi, level, right), (uint32_t)1 << level);
        wide pair = 0, power = 0;
        for (uint32_t r = l; r < w.span; r += w.n) {
            const wide W = div_nearest(swhi[r] - swlo[r], (wide)count), dW = div_nearest(tswhi[r] - tswlo[r], (wide)count);
            pair += (wide)tpi[r] * W + (wide)pi[r] * dW;
            power += W * dW;
        }
        wide lifted, next;
        if (!mul_fits(dec * pair, (wide)1 << g, &lifted) || !add_fits(acc, lifted - dec * dec * power, &next)) {
            atomicOr(status, REFUSED_KEY);
            return 0;
        }
        acc = next;
    }
    return rel(temper * rel(acc, 2 * g), MATERIAL_BITS);
}

// A share's tangent on `2^(−63)`, `ln 2 · p (δz − Σ p δz)` (the host's `lock_words`, its `shares`).
__device__ __forceinline__ wide energy_dp(const FieldWords &w, uint64_t p, wide dz, wide mean) {
    const wide ln2 = (wide)(((uwide)w.ln2_hi << 64) | (uwide)w.ln2_lo);
    return rel(ln2 * rel((wide)p * (dz - mean), CONTACT_BITS), MOVE_BITS);
}

// The 256-bit magnitude of `a · b` as two 128-bit halves (`mul_fits`'s product).
__device__ __forceinline__ void mul256(uwide ua, uwide ub, uwide *hi, uwide *lo) {
    const uint64_t a0 = (uint64_t)ua, a1 = (uint64_t)(ua >> 64), b0 = (uint64_t)ub, b1 = (uint64_t)(ub >> 64);
    const uwide p00 = (uwide)a0 * b0, p01 = (uwide)a0 * b1, p10 = (uwide)a1 * b0, p11 = (uwide)a1 * b1;
    const uwide mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    *lo = (uwide)(uint64_t)p00 | (mid << 64);
    *hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}

// [definition; theory, November 9 15:57] `release(a · b, bits)` with the product formed in 256 bits (the host's
// `mul_release`, `1 ≤ bits < 128`): false only where the released value passes the 128-bit carrier.
__device__ __forceinline__ bool mul_rel(wide a, wide b, uint32_t bits, wide *r) {
    wide p = 0;
    if (mul_fits(a, b, &p)) {
        *r = rel(p, bits);
        return true;
    }
    const bool neg = (a < 0) != (b < 0);
    uwide hi, lo;
    mul256((uwide)(a < 0 ? -a : a), (uwide)(b < 0 ? -b : b), &hi, &lo);
    const uwide lo2 = lo + ((uwide)1 << (bits - 1));
    const uwide hi2 = hi + (lo2 < lo ? 1 : 0);
    const uwide q = (lo2 >> bits) | (hi2 << (128 - bits));
    if ((hi2 >> bits) != 0 || q > (((uwide)1 << 127) - 1)) {
        return false;
    }
    *r = neg ? -(wide)q : (wide)q;
    return true;
}

// [definition; theory, November 9 15:57] `div_nearest(a · b, d)` (`d > 0`) with the product formed in 256 bits (the host's
// `mul_div_nearest`): a bit a step over the low half once the high half's remainder is read; false only where the quotient
// passes the 128-bit carrier.
__device__ __forceinline__ bool muldiv_nearest(wide a, wide b, wide d, wide *r) {
    wide p = 0;
    if (mul_fits(a, b, &p)) {
        *r = div_nearest(p, d);
        return true;
    }
    const bool neg = (a < 0) != (b < 0);
    uwide hi, lo;
    mul256((uwide)(a < 0 ? -a : a), (uwide)(b < 0 ? -b : b), &hi, &lo);
    const uwide ud = (uwide)d;
    const uwide lo2 = lo + ud / 2;
    const uwide hi2 = hi + (lo2 < lo ? 1 : 0);
    if (hi2 >= ud) {
        return false;
    }
    uwide rem = hi2, q = 0;
    for (int k = 127; k >= 0; k--) {
        const bool top = (rem >> 127) != 0;
        rem = (rem << 1) | ((lo2 >> k) & 1);
        q <<= 1;
        if (top || rem >= ud) {
            rem -= ud;
            q |= 1;
        }
    }
    if (q > (((uwide)1 << 127) - 1)) {
        return false;
    }
    *r = neg ? -(wide)q : (wide)q;
    return true;
}

// [definition; theory, November 9 15:57] A bare share's tangent on `2^(−63)`, `ln 2 · p̃ (δz − Σ p δz)` (the host's
// `lock_words`, its `shares`; the class map's covector reads it), each product checked (`REFUSED_KEY` past the carrier, a
// bare share past `2^127` among them).
__device__ __forceinline__ wide energy_dp_bare(const FieldWords &w, uwide pb, wide dz, wide mean) {
    const wide ln2 = (wide)(((uwide)w.ln2_hi << 64) | (uwide)w.ln2_lo);
    wide prod = 0, out = 0;
    if (pb > (uwide)(((uwide)1 << 127) - 1) || !mul_rel((wide)pb, dz - mean, CONTACT_BITS, &prod) || !mul_rel(prod, ln2, MOVE_BITS, &out)) {
        atomicOr(w.status, REFUSED_KEY);
        return 0;
    }
    return out;
}

// A share's tangent carried to the score covector as a share is (`energy_ds`'s law).
__device__ __forceinline__ wide energy_tds(const FieldWords &w, wide temper, uint64_t p, wide dz, wide mean) {
    return rel(temper * rel(energy_dp(w, p, dz, mean), SHARE_BITS - CONTACT_BITS), MATERIAL_BITS);
}

// The unit power's return (`ratio_adjoint`) of a framed word's covector over each head's span, `[h][t][2n]` both: the words'
// tangents through the unit power. One warp a head and a site.
extern "C" __global__ void field_energy_unit_tangent(FieldWords w, const int64_t *unit, const wide *scale, const int64_t *framed, int64_t *out) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint64_t rows = (uint64_t)w.H * w.T;
    for (uint64_t hs = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hs < rows; hs += warps) {
        const wide s = scale[hs];
        const int64_t *u = unit + hs * w.span;
        const int64_t *f = framed + hs * w.span;
        wide dot = 0;
        for (uint32_t c = lane; c < w.span; c += 32) {
            dot += (wide)u[c] * (wide)f[c];
        }
        dot = warp_sum(dot);
        const wide mean = div_nearest(dot, (wide)w.span);
        for (uint32_t c = lane; c < w.span; c += 32) {
            out[hs * w.span + c] = s == 0 ? 0 : fit64(div_nearest(((wide)f[c] - rel(mean * (wide)u[c], 2 * FACE_BITS)) << FACE_BITS, s), w.status);
        }
    }
}

// [definition; agent-inferred, November 7] **The locks' force on the words and its tangent over one head's rows** (the host's
// `lock_words` with a tangent `(δk̂, δp̂)` = `(uq, up)`, `[h][t][2n]` on `2^(−24)`, their definite prefix sums `tsw`), one warp a
// receiving site `i`: each met source's score covector `δs` from its share and its tangent `δs'` from the share's tangent
// (two passes over the support: `Σ p δz`, then each term), held at the region block's dense address for the columns; the
// probe role `release(Σ δs D k̂_j + crowds, 32 + g)` into `w.dp` and its tangent `release(Σ (δs' D k̂_j 2^8 + δs D δk̂_j) +
// crowds, 40 + g)` into `tp`, the key slots zeroed for the columns (`dq`, `tq`); each crowd's key role and its tangent spread
// by the difference arrays `w.cw`, `tcw`. A crowd's tangents read it at its mean word, as a source at the mean (its score's,
// its probe part `δs'_C D m 2^8 + δs_C D δm`, its key part `div_nearest(δs'_C β_m 2^8 + δs_C δβ, |C|)`).
//
// [agent-inferred, November 7] **A pair's score tangent is formed once**: pass one forms each pair's `δz` (`energy_pair_dz`)
// and keeps it at the pair's dense address in `tds`, and pass two, whose lane takes the same support entry, reads it there and
// overwrites it with the share's tangent (a formation is the pair's modes of checked 128-bit products and skins; keeping it is
// one 128-bit store and load at the pair's own address). [measurement, November 7, the line's training read on the RTX 4080
// SUPER, the card's clock] The kernel at the turned heads 2.94 s and 2.88 s against 2.58 s and 2.54 s formed once, at the
// skinless heads (scalar) 2.34 s and 2.27 s against 2.15 s and 2.09 s; the first 140 sections 44.11 s against 41.23 s, their
// receipts identical. With `blocked` (a skinless head whose class blocks' score tangents the tensor cores
// formed, `field_energy_still_dz_k*`), a definite row's pairs past the near field read their `δz` from `tds` in pass one too.
//
// [agent-inferred, November 8] **A crowd's score tangent is formed once, its entries across the lanes** (the theory lead's
// reading of the kernel at 1ec795150): pass one walked each crowd's span on one lane, two divisions an entry by a divisor
// the row already held as its reciprocal (`cdiv`); `energy_crowds_dz` forms mode `l`'s entries of every crowd at once by
// that reciprocal and keeps each crowd's mode chain in order on one lane, and holds the tangent at its slot (`tdsks`) for
// pass two, as a pair's is held in `tds`. Pass two still reads each crowd's mean words through `cdiv` (a lane an entry and
// a part of the crowds): holding them for it would take `crowds · span` pairs of 128-bit words a warp (9 KiB at the
// line's 18 crowds and span 16), past the shared memory that keeps four blocks an SM. The crowds' key roles go to the
// difference arrays as limbs by atomics that return nothing (`add_difference`).
//
// [definition; theory, November 9 15:57] Where `dpg` is given (the reverse through the ticks, the class map's covector), each
// pair's bare share tangent `δp̃` (`energy_dp_bare`, on `2^(−63)`) is held at its dense address there for
// `field_energy_gate_back`.
extern "C" __global__ void __launch_bounds__(REV_ROWS * 32, 4) field_energy_tangent_rows(FieldWords w, uint32_t h, const int64_t *uq, const int64_t *up, const wide *tsw, int64_t *ds, wide *tds, int64_t *dq, int64_t *tq, int64_t *tp, uint64_t *tcw, uint32_t blocked, wide *dpg) {
    __shared__ uint32_t stj[REV_ROWS][32];
    __shared__ int64_t dss[REV_ROWS][32];
    __shared__ wide tdss[REV_ROWS][32];
    __shared__ int64_t dsks[REV_ROWS][MAX_CROWD_SLOTS];
    __shared__ wide tdsks[REV_ROWS][MAX_CROWD_SLOTS];
    __shared__ uint64_t cnts[REV_ROWS][32];
    __shared__ uint32_t crlo[REV_ROWS][32], crhi[REV_ROWS][32], crlv[REV_ROWS][32];
    __shared__ Divisor cdiv[REV_ROWS][32], cdiv2[REV_ROWS][32];
    __shared__ RowCls rcs[REV_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n, classes = w.nclasses;
    const uint32_t parts = span_parts(S);
    const bool active = lane < S * parts;
    const uint32_t entry = lane % S, part = lane / S, m = entry % n;
    const bool still = skinless(w, h);
    const uint32_t g0 = still ? 0 : MOVE_BITS;
    const uint64_t rows1 = (uint64_t)w.T + w.R;
    const uint64_t plane = difference_plane(w);
    for (uint64_t g = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; g < w.T; g += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint64_t hg = (uint64_t)h * w.T + g;
        if (lane < S) {
            const uint32_t mc = h * n + lane % n;
            const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
            dq[slot] = 0;
            tq[slot] = 0;
            if (skipped_row(w, g)) {
                w.dp[slot] = 0;
                tp[slot] = 0;
            }
        }
        if (skipped_row(w, g)) {
            continue;
        }
        const uint32_t r = w.site_region[g];
        const uint32_t i = w.site_pos[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const uint32_t *members = members_of(w, h, first);
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const uint64_t *e = w.e + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        int64_t *dsr = ds + w.region_eoff[r] + (uint64_t)i * sites;
        wide *tdsr = tds + w.region_eoff[r] + (uint64_t)i * sites;
        const int64_t *words = w.qf + ((uint64_t)h * w.T + first) * S;
        const int64_t *twords = uq + ((uint64_t)h * w.T + first) * S;
        const int64_t *pi = w.pq + hg * S;
        const int64_t *tpi = up + hg * S;
        const uint64_t prow0 = (uint64_t)h * rows1 + first + r;
        const wide *swp = w.sw + prow0 * S;
        const wide *tswp = tsw + prow0 * S;
        const uint64_t *scp = w.sc + prow0;
        const uint32_t nslots = rcs[warp].open ? 0 : crowd_slots(sites);
        const wide temper = temper_of(w, h, rcs[warp].open != 0);
        {
            uint64_t count = 0;
            uint32_t lo = 0, hi_ = 0, lv = 0;
            if (lane < nslots && crowd_at(i, sites, lane, &lo, &hi_, &lv)) {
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
        // The class runs' score tangents were formed on the tensor cores (a skinless head's definite row).
        const bool formed = blocked != 0 && skinless(w, h) && !rcs[warp].open;
        // Pass one: `Σ p δz` over the row's terms, the pairs' (a lane an entry) and the crowds' (`energy_crowds_dz`).
        wide weighted = 0;
        for (uint32_t k = lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], i, sites, k);
            if (j == UINT32_MAX) {
                continue;
            }
            wide dz;
            if (formed && k >= NEAR_SLOTS) {
                dz = tdsr[j];
            } else {
                dz = energy_pair_dz(w, h, pi, tpi, words + (uint64_t)j * S, twords + (uint64_t)j * S, g, first + j, j > i ? j - i : i - j, temper);
                tdsr[j] = dz;
            }
            weighted += (wide)e[j] * dz;
        }
        // The crowds' score tangents, each held at its slot in `tdsks` for pass two (as a pair's is in `tds`).
        weighted += energy_crowds_dz(w, h, hg, pi, tpi, swp, tswp, cnts[warp], crlo[warp], crhi[warp], crlv[warp], cdiv[warp], g, i, temper, tdsks[warp], lane);
        const wide mean = rel(warp_sum(weighted), SHARE_BITS);
        // Pass two: each pair's δs and δs', in chunks of 32 staged for the probe role and its tangent over the span's entries.
        wide sum = 0, tsum = 0;
        for (uint32_t k0 = 0; k0 < K; k0 += 32) {
            const uint32_t k = k0 + lane;
            const uint32_t j = k < K ? support_at(members, off, rcs[warp], i, sites, k) : UINT32_MAX;
            int64_t dsv = 0;
            wide tdsv = 0;
            if (j != UINT32_MAX) {
                dsv = energy_ds(w, temper, e[j]);
                const wide dz = tdsr[j];
                const wide dpv = energy_dp(w, e[j], dz, mean);
                tdsv = rel(temper * rel(dpv, SHARE_BITS - CONTACT_BITS), MATERIAL_BITS);
                dsr[j] = dsv;
                tdsr[j] = tdsv;
                if (dpg != nullptr) {
                    dpg[w.region_eoff[r] + (uint64_t)i * sites + j] = energy_dp_bare(w, w.eb[(uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites + j], dz, mean);
                }
            }
            dss[warp][lane] = dsv;
            tdss[warp][lane] = tdsv;
            stj[warp][lane] = j;
            __syncwarp();
            if (active) {
                for (uint32_t jj = part; jj < 32; jj += parts) {
                    const uint32_t jx = stj[warp][jj];
                    if (jx != UINT32_MAX) {
                        const wide dec = skin_raw(w, h, m, g, first + jx, jx > i ? jx - i : i - jx);
                        const wide q = (wide)words[(uint64_t)jx * S + entry], tk = (wide)twords[(uint64_t)jx * S + entry];
                        sum += (wide)dss[warp][jj] * dec * q;
                        tsum += ((tdss[warp][jj] * dec * q) << 8) + (wide)dss[warp][jj] * dec * tk;
                    }
                }
            }
            __syncwarp();
        }
        if (cnts[warp][lane] != 0) {
            const uint64_t p = w.ce[hg * w.slots + lane];
            dsks[warp][lane] = energy_ds(w, temper, p);
            tdsks[warp][lane] = energy_tds(w, temper, p, tdsks[warp][lane], mean);
        }
        __syncwarp();
        if (active) {
            for (uint32_t jj = part; jj < nslots; jj += parts) {
                const uint64_t count = cnts[warp][jj];
                if (count == 0) {
                    continue;
                }
                const uint32_t lo = crlo[warp][jj], hi_ = crhi[warp][jj], lv = crlv[warp][jj];
                const wide d = skin_raw(w, h, m, g, octave_edge(g, lv, lo > i), (uint32_t)1 << lv);
                const wide dsk = dsks[warp][jj], tdsk = tdsks[warp][jj];
                const wide wsum = swp[(uint64_t)(hi_ + 1) * S + entry] - swp[(uint64_t)lo * S + entry];
                const wide twsum = tswp[(uint64_t)(hi_ + 1) * S + entry] - tswp[(uint64_t)lo * S + entry];
                // The tangents at the crowd's mean word, as its score's tangent reads it.
                const wide mw = div_nearest_by(wsum, cdiv[warp][jj]), tmw = div_nearest_by(twsum, cdiv[warp][jj]);
                sum += div_nearest_by(dsk * d * wsum, cdiv[warp][jj]);
                tsum += ((tdsk * d * mw) << 8) + dsk * d * tmw;
                const wide bracket = rel(((d * (wide)pi[entry] * (wide)count) << g0) - d * d * wsum, g0);
                const wide bracket_m = rel(((d * (wide)pi[entry]) << g0) - d * d * mw, g0);
                const wide tbracket = rel(((d * (wide)tpi[entry]) << g0) - d * d * tmw, g0);
                wide prod = 0, tprod = 0, tlift = 0, tother = 0;
                if (!mul_fits(dsk, bracket, &prod) || !mul_fits(tdsk, bracket_m, &tprod) || !mul_fits(tprod, (wide)1 << 8, &tlift) || !mul_fits(dsk, tbracket, &tother)) {
                    atomicOr(w.status, REFUSED_KEY);
                }
                const wide pw = div_nearest_by(prod, cdiv2[warp][jj]);
                add_difference(w.cw + (first + r + lo) * S + entry, w.cw + (first + r + hi_ + 1) * S + entry, plane, pw);
                const wide tpw = div_nearest_by(tlift + tother, cdiv[warp][jj]);
                add_difference(tcw + (first + r + lo) * S + entry, tcw + (first + r + hi_ + 1) * S + entry, plane, tpw);
            }
        }
        sum = parts_sum(active ? sum : 0, S, parts);
        tsum = parts_sum(active ? tsum : 0, S, parts);
        if (lane < S) {
            const uint32_t mc = h * n + lane % n;
            const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
            w.dp[slot] = fit64(rel(sum, CONTACT_BACK + g0), w.status);
            tp[slot] = fit64(rel(tsum, CONTACT_BACK + 8 + g0), w.status);
        }
        __syncwarp();
    }
}

// [definition; agent-inferred, November 7] **The key's column return and its tangent over one head** (the host's
// `lock_words`), one warp a source site `j` over its receivers: `δk̃_j += release(Σ_i δs_ij ((D p̂_i) 2^g − D² k̂_j), 32 + g)`
// and its tangent `release(Σ_i [δs'_ij β_ij 2^8 + δs_ij ((D δp̂_i) 2^g − D² δk̂_j)], 40 + g)`, `β_ij` the bracket released by
// the skin's bits, each product checked as the host's.
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32) field_energy_tangent_columns(FieldWords w, uint32_t h, const int64_t *uq, const int64_t *up, const int64_t *ds, const wide *tds, int64_t *dq, int64_t *tq) {
    const uint32_t lane = threadIdx.x & 31;
    const uint32_t S = w.span, n = w.n, classes = w.nclasses;
    const uint32_t parts = span_parts(S);
    const uint32_t entry = lane % S, part = lane / S;
    const uint32_t m = entry % n;
    const bool still = skinless(w, h);
    const uint32_t g0 = still ? 0 : MOVE_BITS;
    for (uint64_t g = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; g < w.T; g += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint32_t r = w.site_region[g];
        const uint32_t j = w.site_pos[g];
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const uint32_t *poff = w.poff + ((uint64_t)h * w.R + r) * (classes + 1);
        const uint32_t *pmem = w.pmem + ((uint64_t)h * w.T + first) * probe_stride(w);
        const uint32_t *olist = w.olist + w.ostart[r];
        const uint32_t K = keyed_site(w, g) ? receiver_len(w, h, g, poff, w.ostart[r + 1] - w.ostart[r], definite_site(w, g)) : 0;
        const int64_t *dsc = ds + w.region_eoff[r] + j;
        const wide *tdsc = tds + w.region_eoff[r] + j;
        const wide qj = (wide)w.qf[((uint64_t)h * w.T + g) * S + entry], tkj = (wide)uq[((uint64_t)h * w.T + g) * S + entry];
        wide sk = 0, tsk = 0;
        if (part < parts) {
            for (uint32_t k = part; k < K; k += parts) {
                const uint32_t i = receiver_at(w, h, g, first, pmem, poff, olist, j, sites, k);
                if (i == UINT32_MAX || skipped_row(w, first + i)) {
                    continue;
                }
                const uint64_t at = (uint64_t)i * sites;
                const uint32_t gap = j > i ? j - i : i - j;
                const wide dec = skin_raw(w, h, m, first + i, g, gap);
                const uint64_t ri = ((uint64_t)h * w.T + first + i) * S + entry;
                const wide bracket = rel(((dec * (wide)w.pq[ri]) << g0) - dec * dec * qj, g0);
                const wide tbracket = rel(((dec * (wide)up[ri]) << g0) - dec * dec * tkj, g0);
                wide prod = 0, tprod = 0, tlift = 0, tother = 0;
                if (!mul_fits((wide)dsc[at], bracket, &prod) || !mul_fits(tdsc[at], bracket, &tprod) || !mul_fits(tprod, (wide)1 << 8, &tlift) || !mul_fits((wide)dsc[at], tbracket, &tother)) {
                    atomicOr(w.status, REFUSED_KEY);
                }
                sk += prod;
                tsk += tlift + tother;
            }
        }
        sk = parts_sum(part < parts ? sk : 0, S, parts);
        tsk = parts_sum(part < parts ? tsk : 0, S, parts);
        if (lane < S) {
            const uint32_t mc = h * n + lane % n;
            const uint64_t slot = g * w.M2 + (lane < n ? mc : w.M + mc);
            dq[slot] = fit64((wide)dq[slot] + rel(sk, CONTACT_BACK + g0), w.status);
            tq[slot] = fit64((wide)tq[slot] + rel(tsk, CONTACT_BACK + 8 + g0), w.status);
        }
    }
}

// A crowds' difference array `cw` summed over the places and added at the definite sites (the host's `spread_w`),
// `dq = fit64(dq + release(Σ cw, 32 + extra + g))`; one block a region, as `field_spread`, each cell's limbs released into its
// 128 bits where it is read (`limbs_at`).
extern "C" __global__ void field_energy_spread(FieldWords w, uint32_t h, const uint64_t *cw, uint32_t extra, int64_t *dq) {
    __shared__ wide psw[SPREAD_THREADS];
    const bool still = skinless(w, h);
    const uint32_t g0 = still ? 0 : MOVE_BITS;
    const uint32_t S = w.span;
    const uint64_t plane = difference_plane(w);
    const uint32_t nchunk = blockDim.x / S;
    const uint32_t x = threadIdx.x % S, ck = threadIdx.x / S;
    const bool live = ck < nchunk;
    for (uint32_t r = blockIdx.x; r < w.R; r += gridDim.x) {
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const uint32_t len = (sites + nchunk - 1) / nchunk;
        const uint32_t lo = ck * len, hi = min(sites, lo + len);
        wide sw = 0;
        if (live) {
            for (uint32_t t = lo; t < hi; t++) {
                sw += limbs_at(cw + (first + r + t) * S + x, plane);
            }
            psw[threadIdx.x] = sw;
        }
        __syncthreads();
        if (live) {
            wide run = 0;
            for (uint32_t c = 0; c < ck; c++) {
                run += psw[c * S + x];
            }
            for (uint32_t t = lo; t < hi; t++) {
                run += limbs_at(cw + (first + r + t) * S + x, plane);
                if (definite_site(w, first + t)) {
                    const uint32_t m = h * w.n + x % w.n;
                    const uint64_t slot = (first + t) * w.M2 + (x < w.n ? m : w.M + m);
                    dq[slot] = fit64((wide)dq[slot] + rel(run, CONTACT_BACK + extra + g0), w.status);
                }
            }
        }
        __syncthreads();
    }
}

// [definition; agent-inferred, November 7] **The unit power's return differentiated** (the host's `energy_tangent`): at each
// head and site of a word `ŵ` at power `‖w̃‖` (its framed tangent `δw̃`, its unit tangent `δŵ`, the force `f` on it and the
// force's tangent `δf`, `[t][2M]`), `J δf − release(div_nearest(−(δŵ⟨ŵ, f⟩ + ŵ⟨δŵ, f⟩) 2^16, 2n‖w̃‖), 40) −
// release(div_nearest(−(J f)⟨ŵ, δw̃⟩ 2^16, 2n‖w̃‖), 40)` into its framed chart slot, zero at a word of no power. One warp a
// head and a site.
extern "C" __global__ void field_energy_unit_tangent_back(FieldWords w, const int64_t *unit, const wide *scale, const int64_t *du, const int64_t *dwt, const int64_t *force, const int64_t *tforce, int64_t *out) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint64_t rows = (uint64_t)w.H * w.T;
    const uint32_t S = w.span;
    for (uint64_t hs = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; hs < rows; hs += warps) {
        const uint32_t h = hs / w.T;
        const uint64_t t = hs % w.T;
        const wide s = scale[hs];
        const bool live = lane < S;
        const uint64_t slot = t * w.M2 + (lane < w.n ? h * w.n + lane : w.M + h * w.n + lane - w.n);
        if (s == 0) {
            if (live) {
                out[slot] = 0;
            }
            continue;
        }
        const wide u = live ? (wide)unit[hs * S + lane] : 0;
        const wide fv = live ? (wide)force[slot] : 0, tv = live ? (wide)tforce[slot] : 0;
        const wide d_u = live ? (wide)du[hs * S + lane] : 0, dw_ = live ? (wide)dwt[hs * S + lane] : 0;
        const wide a_wf = warp_sum(u * fv), b_df = warp_sum(d_u * fv), c_wd = warp_sum(u * dw_), dot_t = warp_sum(u * tv);
        const wide mean_f = div_nearest(a_wf, (wide)S), mean_t = div_nearest(dot_t, (wide)S);
        if (!live) {
            continue;
        }
        const wide jf = fit64(div_nearest((fv - rel(mean_f * u, 2 * FACE_BITS)) << FACE_BITS, s), w.status);
        const wide base = fit64(div_nearest((tv - rel(mean_t * u, 2 * FACE_BITS)) << FACE_BITS, s), w.status);
        const wide den = (wide)S * s;
        const wide s1 = d_u * a_wf + u * b_df;
        const wide corr = rel(div_nearest(-(s1 << FACE_BITS), den), 2 * FACE_BITS + 8) + rel(div_nearest(-((jf * c_wd) << FACE_BITS), den), 2 * FACE_BITS + 8);
        out[slot] = fit64(base + corr, w.status);
    }
}

// The pair's force tangent (the host's `energy_tangent`): each drive's force linear in the other's tangent drive, `δa_t = c ⊙
// δb_s` and `δb_s = c ⊙ δa_t` along the strand (§16.34), released to `2^(−24)`. One thread a site and a pair of contacts.
extern "C" __global__ void field_energy_pair_tangent(FieldWords w, uint64_t pair_c, const int64_t *ta, const int64_t *tb, int64_t *da, int64_t *db) {
    const uint32_t half = w.f / 2;
    const uint64_t cells = (uint64_t)w.T * half;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / half, e = c % half;
        const uint64_t re = t * w.f + e, im = re + half;
        const wide cr = w.theta[pair_c + e], ci = w.theta[pair_c + half + e];
        const uint64_t s = strand_mate(w, t, e);
        if (s == UINT64_MAX) {
            da[re] = 0;
            da[im] = 0;
        } else {
            const wide br = tb[s * w.f + e], bi = tb[s * w.f + half + e];
            da[re] = fit64(rel(cr * br + ci * bi, MATERIAL_BITS), w.status);
            da[im] = fit64(rel(ci * br - cr * bi, MATERIAL_BITS), w.status);
        }
        const uint64_t p = strand_mate(w, t, e ^ 1);
        if (p == UINT64_MAX) {
            db[re] = 0;
            db[im] = 0;
        } else {
            const wide ar = ta[p * w.f + e], ai = ta[p * w.f + half + e];
            db[re] = fit64(rel(cr * ar + ci * ai, MATERIAL_BITS), w.status);
            db[im] = fit64(rel(ci * ar - cr * ai, MATERIAL_BITS), w.status);
        }
    }
}

// `w = s ⊙ λ` on `2^(−24)` (`release(s λ, 16)`, `s` each lane's scale) at the regions whose tick stood (`halvings[r]`), zero
// at the rest.
extern "C" __global__ void field_energy_scaled(FieldWords w, const wide *scale, const int64_t *lambda, const uint32_t *halvings, int64_t *wv) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    const uint32_t lw = w.D / w.lanes;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, i = c % w.D;
        wv[c] = halvings[w.site_region[t]] == UINT32_MAX ? 0 : fit64(rel(scale[t * w.lanes + i / lw] * (wide)lambda[c], FACE_BITS), w.status);
    }
}

// A tick's letters' covectors (the host's `energy_reverse`): at the regions whose tick stood at `h` halvings, `own +=
// release(R w, h)`, `before_t += release(w_(t+1), h)`, `after_t += release(w_(t−1), h)` (within the region) and `moment +=
// release(Cᵀ w + δp', h)`, each addition checked.
extern "C" __global__ void field_energy_reverse_letters(FieldWords w, const int64_t *wv, const int64_t *lift, const int64_t *chart, const int64_t *probe, const uint32_t *halvings, int64_t *own, int64_t *before, int64_t *after, int64_t *moment) {
    const uint64_t rows = (uint64_t)w.T * w.D;
    const uint64_t cells = rows + (uint64_t)w.T * w.M2;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        if (c < rows) {
            const uint64_t t = c / w.D, i = c % w.D;
            const uint32_t h = halvings[w.site_region[t]];
            if (h == UINT32_MAX) {
                continue;
            }
            own[c] = fit64((wide)own[c] + rel((wide)lift[c], h), w.status);
            if (t + 1 < w.T && w.site_pos[t + 1] > 0) {
                before[c] = fit64((wide)before[c] + rel((wide)wv[(t + 1) * w.D + i], h), w.status);
            }
            if (w.site_pos[t] > 0) {
                after[c] = fit64((wide)after[c] + rel((wide)wv[(t - 1) * w.D + i], h), w.status);
            }
        } else {
            const uint64_t k = c - rows;
            const uint32_t h = halvings[w.site_region[k / w.M2]];
            if (h == UINT32_MAX) {
                continue;
            }
            moment[k] = fit64((wide)moment[k] + rel((wide)chart[k] + (wide)probe[k], h), w.status);
        }
    }
}

// `λ = λ' + 2^(−h) (r̂ ⟨λ', F⟩/W + J δF)` in place (the host's `energy_reverse`), each lane's at the regions whose tick stood:
// `release(release(r̂ div_nearest(⟨λ', F⟩, W), 40) + (J δF), h)` added, checked. One warp a site.
extern "C" __global__ void field_energy_lambda(FieldWords w, const int32_t *read, const int64_t *force, const int64_t *jt, const uint32_t *halvings, int64_t *lambda) {
    const uint32_t lane = threadIdx.x & 31;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint32_t lw = w.D / w.lanes;
    for (uint64_t t = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; t < w.T; t += warps) {
        const uint32_t h = halvings[w.site_region[t]];
        if (h == UINT32_MAX) {
            continue;
        }
        for (uint32_t k = 0; k < w.lanes; k++) {
            const uint64_t at = t * w.D + k * lw;
            wide dot = 0;
            for (uint32_t i = lane; i < lw; i += 32) {
                dot += (wide)lambda[at + i] * (wide)force[at + i];
            }
            dot = warp_sum(dot);
            const wide mean = div_nearest(dot, (wide)lw);
            for (uint32_t i = lane; i < lw; i += 32) {
                const wide radial = rel((wide)read[at + i] * mean, 2 * FACE_BITS + 8);
                lambda[at + i] = fit64((wide)lambda[at + i] + rel(radial + (wide)jt[at + i], h), w.status);
            }
        }
    }
}

// The opening's letters' covectors (the host's `energy_reverse`): `own += λ⁰`, `before_t += λ⁰_(t+1)`, `after_t += λ⁰_(t−1)`
// (within the region) and `moment += Cᵀ λ⁰` (`chart`), each addition checked.
extern "C" __global__ void field_energy_opening_letters(FieldWords w, const int64_t *lambda, const int64_t *chart, int64_t *own, int64_t *before, int64_t *after, int64_t *moment) {
    const uint64_t rows = (uint64_t)w.T * w.D;
    const uint64_t cells = rows + (uint64_t)w.T * w.M2;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        if (c < rows) {
            const uint64_t t = c / w.D, i = c % w.D;
            own[c] = fit64((wide)own[c] + (wide)lambda[c], w.status);
            if (t + 1 < w.T && w.site_pos[t + 1] > 0) {
                before[c] = fit64((wide)before[c] + (wide)lambda[(t + 1) * w.D + i], w.status);
            }
            if (w.site_pos[t] > 0) {
                after[c] = fit64((wide)after[c] + (wide)lambda[(t - 1) * w.D + i], w.status);
            }
        } else {
            const uint64_t k = c - rows;
            moment[k] = fit64((wide)moment[k] + (wide)chart[k], w.status);
        }
    }
}

// -------------------------------------------------------------------------------------------
// the class map (theory, November 9 08:13, 14:17, 14:26, 15:56 and 15:57: the band-edge law)
//
// [definition; theory, November 9 15:56 and 15:57] The class map is read at the opening and held through the ticks (the host's
// `OpeningGate`): each head's key and probe words' bands (`field_energy_bands`), each still head's faces' soft counts
// (`field_energy_counts`), each lock row's pair's multiplier formed from them where the row reads it (`row_mult`). Its
// covector (the host's `gate_last`, `gate_tick`, `gate_finish`): `χ̃ = ln 2 · ∂G/∂μ` from each pair's bare share (the last
// state's `−p̃`, each stood tick's `2^(−h) δp̃`), times the multiplier's partials in each mode's across weight and that
// weight's slope (`field_energy_gate_back`, into `Θ`, a still head's faces' counts into `A`, spread onto their members' key
// modes by `field_energy_gate_spread`), then to the opening's unframed words (`field_energy_gate_words`), through the key
// and probe charts' transposes and each lane's chart onto `x⁰`, the probes' also onto the moments.

// The opening's bands `[h][t][b][BAND_WORDS]` of the key words (`qkv`) and the probe words (`pr`, its moment read), one thread
// a head, site and class mode (the host's `energy_gates`).
extern "C" __global__ void field_energy_bands(FieldWords w, const int64_t *qkv, const int64_t *pr, uint64_t *kband, uint64_t *pband) {
    const uint32_t b = w.ctrits;
    const uint64_t cells = (uint64_t)w.H * w.T * b;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t l = c % b;
        const uint64_t hg = c / b;
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        const int64_t *key = qkv + g * 2 * w.M2 + (uint64_t)h * w.n;
        const int64_t *probe = pr + g * w.M2 + (uint64_t)h * w.n;
        band_of(key[l], key[w.M + l], w.band, kband + c * BAND_WORDS);
        band_of(probe[l], probe[w.M + l], w.band, pband + c * BAND_WORDS);
    }
}

// [definition; theory, November 9 15:57] **A still head's faces' soft counts** (the host's `soft_counts`), one thread a head,
// region and class `c`: `n_c = Σ_l w_l(c)` over the region's definite sites `l` listing `c` among their classes (`scls`) at
// their key bands, in place order; zero at a turned head (which reads none).
extern "C" __global__ void field_energy_counts(FieldWords w, uwide *scnt) {
    const uint32_t classes = w.nclasses, b = w.ctrits, pstride = probe_stride(w);
    const uint64_t cells = (uint64_t)w.H * w.R * classes;
    for (uint64_t u = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; u < cells; u += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t c = u % classes;
        const uint64_t hr = u / classes;
        const uint32_t h = hr / w.R, r = hr % w.R;
        uwide n = 0;
        if (still_head(w, h)) {
            for (uint64_t g = w.region_off[r]; g < w.region_off[r + 1]; g++) {
                if (!definite_site(w, g)) {
                    continue;
                }
                const uint64_t hg = (uint64_t)h * w.T + g;
                for (uint32_t k = 0; k < w.sn[hg]; k++) {
                    if (w.scls[hg * pstride + k] == c) {
                        n += class_weight(w.kband + hg * b * BAND_WORDS, c, b);
                    }
                }
            }
        }
        scnt[u] = n;
    }
}

// `χ̃ · m · slope` into a mode's covector slot (the host's `gate_slot`): `χ̃` on `2^(−63)`, `m` (the multiplier's partial in the
// mode's weight) on `2^(−62)`, the slope on `2^(−30)` (`m · slope` released to `2^(−30)`), the slot on `2^(−40)` (`Z/2^128`),
// each product checked (`REFUSED_KEY` past the carrier).
#define GATE_COVECTOR_BITS 40
__device__ __forceinline__ void gate_slot(const FieldWords &w, wide *slot, wide x, wide m, int64_t slope) {
    if (x == 0 || m == 0 || slope == 0) {
        return;
    }
    wide ms = 0, xf = 0;
    if (!mul_fits(m, (wide)slope, &ms) || !mul_rel(x, rel(ms, UNIT_BITS), SHARE_BITS + SLOPE_BITS - GATE_COVECTOR_BITS, &xf)) {
        atomicOr(w.status, REFUSED_KEY);
        return;
    }
    add_wide(slot, xf);
}

// [definition; theory, November 9 15:57] **A class weight's covector in its word's modes** (the host's `weight_covector`):
// `χ̃ · e · ∂w(c)/∂θ_l` into each mode `l` whose digit in class `c` is the word's across digit within the band (`∂w(c)/∂u_l` the
// word's weight in `c` but mode `l`'s), `e` the multiplier's partial in `w(c)` on `2^(−62)`.
__device__ __forceinline__ void weight_covector(const FieldWords &w, const uint64_t *bands, uint32_t c, wide x, wide e, wide *slots) {
    if (x == 0 || e == 0) {
        return;
    }
    const uint32_t b = w.ctrits;
    uint32_t rest = c;
    for (uint32_t l = 0; l < b; l++) {
        const uint32_t digit = rest % 3, d = (uint32_t)bands[BAND_WORDS * l + 2];
        rest /= 3;
        const int64_t slope = (int64_t)bands[BAND_WORDS * l + 1];
        if (((d >> 4) & 1u) == 0 || slope == 0 || digit != ((d >> 2) & 3u)) {
            continue;
        }
        wide em = 0;
        if (!mul_fits(e, (wide)class_weight(bands, c, b, l), &em)) {
            atomicOr(w.status, REFUSED_KEY);
            continue;
        }
        gate_slot(w, slots + l, x, rel(em, UNIT_BITS), slope);
    }
}

// [definition; theory, November 9 15:56 and 15:57] **The class map's covector over one head's rows** (the host's `gate_add`),
// one warp a receiving site `i`: each source `j` of its row, `χ̃` its `ln 2 · ∂G/∂μ` (the last state's `−p̃` from `w.eb` where
// `dpg` is null; else a stood tick's `release(δp̃, h_r)` at its region's halvings, none where the region did not stand there):
// - at a turned head, past the near field of a definite receiver, each mode `l` whose gate reads a role's weight adds
//   `χ̃ · (Π_(l'≠l) g_l') ∂g_l/∂u_ρ · slope_ρ` (`gate_slot`) at that role: the receiver's probe word's mode in `thp[h][i][l]`, the
//   source's key word's in `thq[h][j][l]`;
// - at a still head, for each class `c` of the source (`scls`): the receiver's probe modes (past the near field of a definite
//   receiver) `χ̃ · w_j/n'_c · ∂w_i(c)/∂θ`, the source's key modes `χ̃ · w_i/n'_c · ∂w_j(c)/∂θ` (`weight_covector`), and where
//   `n_c > 1` the face's count `A[h][r][c] −= χ̃ · w_i w_j/n_c²` (`sface`).
extern "C" __global__ void __launch_bounds__(CONTACT_ROWS * 32) field_energy_gate_back(FieldWords w, uint32_t h, const wide *dpg, const uint32_t *halvings, wide *thq, wide *thp, wide *sface) {
    __shared__ RowCls rcs[CONTACT_ROWS];
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const uint32_t classes = w.nclasses, b = w.ctrits, pstride = probe_stride(w);
    const bool still = still_head(w, h);
    const wide one = (wide)1 << UNIT_BITS;
    for (uint64_t g = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5; g < w.T; g += (uint64_t)gridDim.x * (blockDim.x >> 5)) {
        const uint64_t hg = (uint64_t)h * w.T + g;
        const uint32_t r = w.site_region[g];
        const uint32_t hr = halvings != nullptr ? halvings[r] : 0u;
        const bool open = !definite_site(w, g);
        if (skipped_row(w, g) || hr == UINT32_MAX || (open && !still)) {
            continue;
        }
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first, i = w.site_pos[g];
        const uint32_t *members = members_of(w, h, first);
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t K = row_prepare(w, hg, off, rcs[warp], lane);
        const uwide *eb = w.eb + (uint64_t)h * w.E + w.region_eoff[r] + (uint64_t)i * sites;
        const wide *dprow = dpg != nullptr ? dpg + w.region_eoff[r] + (uint64_t)i * sites : nullptr;
        const uint64_t *rb = w.pband + hg * b * BAND_WORDS;
        const uwide *counts = w.scnt + ((uint64_t)h * w.R + r) * classes;
        wide *faces = sface + ((uint64_t)h * w.R + r) * classes;
        for (uint32_t k = (still ? 0u : NEAR_SLOTS) + lane; k < K; k += 32) {
            const uint32_t j = support_at(members, off, rcs[warp], i, sites, k);
            if (j == UINT32_MAX) {
                continue;
            }
            wide chi;
            if (dprow != nullptr) {
                chi = rel(dprow[j], hr);
            } else if (eb[j] > (uwide)(((uwide)1 << 127) - 1)) {
                atomicOr(w.status, REFUSED_KEY);
                continue;
            } else {
                chi = -(wide)eb[j];
            }
            if (chi == 0) {
                continue;
            }
            const uint64_t hj = (uint64_t)h * w.T + first + j;
            const uint64_t *sb = w.kband + hj * b * BAND_WORDS;
            if (!still) {
                for (uint32_t l = 0; l < b; l++) {
                    uint64_t dr, ds;
                    mode_gate(rb + BAND_WORDS * l, sb + BAND_WORDS * l, &dr, &ds);
                    if (dr == 0 && ds == 0) {
                        continue;
                    }
                    const wide rest = (wide)pair_gate(rb, sb, b, l);
                    gate_slot(w, thp + hg * b + l, chi, rel(rest * (wide)dr, UNIT_BITS), (int64_t)rb[BAND_WORDS * l + 1]);
                    gate_slot(w, thq + hj * b + l, chi, rel(rest * (wide)ds, UNIT_BITS), (int64_t)sb[BAND_WORDS * l + 1]);
                }
                continue;
            }
            const bool far = !open && k >= NEAR_SLOTS;
            const uint32_t *sc = w.scls + hj * pstride;
            for (uint32_t q = 0; q < w.sn[hj]; q++) {
                const uint32_t c = sc[q];
                const wide wj = (wide)class_weight(sb, c, b);
                const wide wi = far ? (wide)class_weight(rb, c, b) : one;
                const wide nc = (wide)counts[c];
                const wide np = nc > one ? nc : one;
                if (far) {
                    weight_covector(w, rb, c, chi, div_nearest(wj << UNIT_BITS, np), thp + hg * b);
                }
                weight_covector(w, sb, c, chi, div_nearest(wi << UNIT_BITS, np), thq + hj * b);
                if (nc > one && wi > 0 && wj > 0) {
                    const wide a2 = div_nearest(div_nearest(wi * wj, nc) << UNIT_BITS, nc);
                    wide xa = 0;
                    if (!mul_rel(chi, a2, UNIT_BITS, &xa)) {
                        atomicOr(w.status, REFUSED_KEY);
                        continue;
                    }
                    add_wide(faces + c, -xa);
                }
            }
        }
    }
}

// [definition; theory, November 9 15:57] **A still head's faces' counts spread onto their members** (the host's
// `gate_finish`, its first part): one thread a head and a definite site `l` of a still head, each class `c` it is listed in
// (`scls`) taking `A[h][r][c]` (`∂n_c/∂w_l(c) = 1`) through its key word's weight in `c` (`weight_covector` at `e = 2^62`) into
// `thq[h][l]`.
extern "C" __global__ void field_energy_gate_spread(FieldWords w, const wide *sface, wide *thq) {
    const uint32_t classes = w.nclasses, b = w.ctrits, pstride = probe_stride(w);
    const uint64_t rows = (uint64_t)w.H * w.T;
    for (uint64_t hg = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; hg < rows; hg += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        if (!still_head(w, h) || !definite_site(w, g)) {
            continue;
        }
        const uint32_t r = w.site_region[g];
        const wide *faces = sface + ((uint64_t)h * w.R + r) * classes;
        for (uint32_t q = 0; q < w.sn[hg]; q++) {
            const uint32_t c = w.scls[hg * pstride + q];
            weight_covector(w, w.kband + hg * b * BAND_WORDS, c, faces[c], (wide)1 << UNIT_BITS, thq + hg * b);
        }
    }
}

// [definition; theory, November 9] **The gates' covector on the opening's unframed words** (the host's `gate_words`), one thread
// a head, site and class mode: `τ = div_nearest(Θ 2^30, ln 2)`, `∂G/∂re = −div_nearest(τ·im, P)` and `∂G/∂im = div_nearest(τ·re, P)`
// at the opening's word (`P = re² + im²`; a zero mode carries none), into `gq` (the key words', `[t][2M]`) and `gp` (the probe
// words'), which the caller zeroes; each product formed in 256 bits (`muldiv_nearest`, `REFUSED_KEY` where a quotient passes
// the carrier).
extern "C" __global__ void field_energy_gate_words(FieldWords w, const wide *thq, const wide *thp, const int64_t *qkv, const int64_t *pr, int64_t *gq, int64_t *gp) {
    const uint32_t b = w.ctrits;
    const uint64_t cells = (uint64_t)w.H * w.T * b;
    const wide ln2 = (wide)(((uwide)w.ln2_hi << 64) | (uwide)w.ln2_lo);
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t l = c % b;
        const uint64_t hg = c / b;
        const uint32_t h = hg / w.T;
        const uint64_t g = hg % w.T;
        for (uint32_t role = 0; role < 2; role++) {
            const wide th = role == 0 ? thq[c] : thp[c];
            const int64_t *word = role == 0 ? qkv + g * 2 * w.M2 + (uint64_t)h * w.n : pr + g * w.M2 + (uint64_t)h * w.n;
            int64_t *out = role == 0 ? gq : gp;
            const wide re = word[l], im = word[w.M + l];
            wide power = 0, pre = 0, pim = 0;
            if (!add_fits(re * re, im * im, &power)) {
                atomicOr(w.status, REFUSED_KEY);
                continue;
            }
            if (th == 0 || power == 0) {
                continue;
            }
            wide tau = 0;
            if (!muldiv_nearest(th, (wide)1 << LN2_FACE_BITS, ln2, &tau) || !muldiv_nearest(tau, im, power, &pim) || !muldiv_nearest(tau, re, power, &pre)) {
                atomicOr(w.status, REFUSED_KEY);
                continue;
            }
            const uint64_t slot = g * w.M2 + (uint64_t)h * w.n + l;
            out[slot] = fit64(-pim, w.status);
            out[slot + w.M] = fit64(pre, w.status);
        }
    }
}

// `dst = fit64(dst + src)` over `cells` entries (the host's carried additions).
extern "C" __global__ void field_energy_add(FieldWords w, const int64_t *src, int64_t *dst, uint64_t cells) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        dst[c] = fit64((wide)dst[c] + (wide)src[c], w.status);
    }
}

// `x = −x` (`λ^K = −J F^K`).
extern "C" __global__ void field_energy_negate(FieldWords w, int64_t *x, uint64_t cells) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        x[c] = -x[c];
    }
}

// -------------------------------------------------------------------------------------------
// the energy's material covector (the host's `Field::energy_material`)
//
// [definition; agent-inferred, November 7] **`∂G/∂θ` a region** (`G = Φ(x^K(θ); θ)` at the descent's halvings and supports): every
// family's covector per real unit of its entries on `2^(−40)`, one theta-long accumulator a region (`g + r L`). The explicit
// `∂Φ/∂θ` at the last state, each stood tick's `2^(−h) ⟨w, ∂F/∂θ⟩` (gathered a tick in `tick + r L`, released by the region's
// `h` entry by entry, `field_energy_tick_release`) and the opening's `(∂x⁰/∂θ)ᵀ λ⁰` are outer products of a covector with a
// read summed over the region's sites (`field_energy_outer_*`), a letter's rows by its weights (`field_energy_letter_rows_*`,
// `field_energy_letter_bias`), and the pair's contraction (`field_energy_pair_material`); the moments' covector returns through
// the strands (`field_energy_strand_material`).

// A term's carry onto `2^(−40)`: `v 2^shift`, or `release(v, −shift)`.
__device__ __forceinline__ wide energy_carry(wide v, int32_t shift) {
    return shift >= 0 ? v << shift : rel(v, (uint32_t)(-shift));
}

// `g[r][base + o cols + i] += Σ_(t∈r) carry(sign y_t[o] x_t[i], shift)` (with no `x`, `g[r][base + o] += Σ carry(sign y_t[o],
// shift)`): one thread an entry and a tile of `OUTER_TILE` sites, each region's partial added by the ring's atomic step.
template <typename Y, typename X>
__device__ void energy_outer(const FieldWords &w, wide *g, uint64_t L, uint64_t base, uint32_t rows, uint32_t cols, const Y *y, uint64_t ys, const X *x, uint64_t xs, int32_t shift, int32_t sign) {
    const uint64_t entries = (uint64_t)rows * (x ? cols : 1);
    const uint64_t tiles = ((uint64_t)w.T + OUTER_TILE - 1) / OUTER_TILE;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < entries * tiles; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t entry = c % entries, tile = c / entries;
        const uint64_t o = x ? entry / cols : entry, i = x ? entry % cols : 0;
        const uint64_t from = tile * OUTER_TILE;
        const uint64_t to = from + OUTER_TILE < w.T ? from + OUTER_TILE : w.T;
        uint32_t cur = w.site_region[from];
        wide sum = 0;
        for (uint64_t t = from; t < to; t++) {
            const uint32_t r = w.site_region[t];
            if (r != cur) {
                if (sum != 0) {
                    add_wide(g + (uint64_t)cur * L + base + entry, sum);
                }
                sum = 0;
                cur = r;
            }
            const wide v = (wide)sign * (wide)y[t * ys + o] * (x ? (wide)x[t * xs + i] : (wide)1);
            sum += energy_carry(v, shift);
        }
        if (sum != 0) {
            add_wide(g + (uint64_t)cur * L + base + entry, sum);
        }
    }
}

#define ENERGY_OUTER_ENTRY(NAME, Y, X) \
    extern "C" __global__ void NAME(FieldWords w, wide *g, uint64_t L, uint64_t base, uint32_t rows, uint32_t cols, const Y *y, uint64_t ys, const X *x, uint64_t xs, int32_t shift, int32_t sign) { energy_outer<Y, X>(w, g, L, base, rows, cols, y, ys, x, xs, shift, sign); }
ENERGY_OUTER_ENTRY(field_energy_outer_ll, int64_t, int64_t)
ENERGY_OUTER_ENTRY(field_energy_outer_ls, int64_t, int32_t)
ENERGY_OUTER_ENTRY(field_energy_outer_sl, int32_t, int64_t)

// A site's letter rows and their weights on `2^(−16)` (the host's `weights`): a carried face's shares, else its class's row (the
// unresolved row where it is open) at its whole weight. Calls `each(row, weight)`.
template <typename F>
__device__ __forceinline__ void energy_letter_weights(const FieldWords &w, uint64_t t, F each) {
    const uint32_t from = w.mix_off[t], to = w.mix_off[t + 1];
    if (from == to) {
        each(row_of(w, t), (wide)1 << FACE_BITS);
        return;
    }
    for (uint32_t k = from; k < to; k++) {
        each((uint64_t)w.mix_class[k], (wide)w.mix_share[k]);
    }
}

// `g[r][base + row D + o] += carry(sign wgt src_(t+off)[o], shift)` over each site's letter rows (`off` the strand neighbour
// read, `+1` the before rows', `−1` the after rows', within the region), by the ring's atomic step.
template <typename S>
__device__ void energy_letter_rows(const FieldWords &w, wide *g, uint64_t L, uint64_t base, const S *src, int32_t off, int32_t shift, int32_t sign) {
    const uint64_t cells = (uint64_t)w.T * w.D;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.D, o = c % w.D;
        uint64_t at = t;
        if (off > 0) {
            if (t + 1 >= w.T || w.site_pos[t + 1] == 0) {
                continue;
            }
            at = t + 1;
        } else if (off < 0) {
            if (w.site_pos[t] == 0) {
                continue;
            }
            at = t - 1;
        }
        const wide v = (wide)src[at * w.D + o];
        if (v == 0) {
            continue;
        }
        wide *gr = g + (uint64_t)w.site_region[t] * L + base;
        energy_letter_weights(w, t, [&](uint64_t row, wide wgt) { add_wide(gr + row * w.D + o, energy_carry((wide)sign * wgt * v, shift)); });
    }
}

#define ENERGY_LETTER_ENTRY(NAME, S) \
    extern "C" __global__ void NAME(FieldWords w, wide *g, uint64_t L, uint64_t base, const S *src, int32_t off, int32_t shift, int32_t sign) { energy_letter_rows<S>(w, g, L, base, src, off, shift, sign); }
ENERGY_LETTER_ENTRY(field_energy_letter_rows_l, int64_t)
ENERGY_LETTER_ENTRY(field_energy_letter_rows_s, int32_t)

// The class bias's explicit part: `g[r][read_bias + row] −= wgt 2^24` over each site's letter rows within the alphabet.
extern "C" __global__ void field_energy_letter_bias(FieldWords w, wide *g, uint64_t L) {
    for (uint64_t t = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; t < w.T; t += (uint64_t)gridDim.x * blockDim.x) {
        wide *gr = g + (uint64_t)w.site_region[t] * L + w.read_bias;
        energy_letter_weights(w, t, [&](uint64_t row, wide wgt) {
            if (row < w.A) {
                add_wide(gr + row, -(wgt << MATERIAL_BITS));
            }
        });
    }
}

// The pair's contraction (the host's `energy_material`), one thread a region and a contact pair over the region's sites: the
// explicit part (`ta` null) `g[r][pair_c + e] −= release(Re(a_t b_s), 16) 2^24` and its imaginary part alike, from the cell's
// drives `w.pa`, `w.pb`; a tick's (`ta`, `tb` the drives' tangents along `w`) `+= Re(δa_t b_s + a_t δb_s)` and the imaginary.
extern "C" __global__ void field_energy_pair_material(FieldWords w, wide *g, uint64_t L, uint64_t pair_c, const int64_t *ta, const int64_t *tb) {
    const uint32_t half = w.f / 2;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < (uint64_t)w.R * half; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t r = c / half, e = c % half;
        const uint64_t first = w.region_off[r], end = w.region_off[r + 1];
        wide re = 0, im = 0;
        for (uint64_t t = first; t < end; t++) {
            const uint64_t s = strand_mate(w, t, e);
            if (s == UINT64_MAX) {
                continue;
            }
            const wide ar = w.pa[t * w.f + e], ai = w.pa[t * w.f + half + e];
            const wide br = w.pb[s * w.f + e], bi = w.pb[s * w.f + half + e];
            if (ta == nullptr) {
                re -= rel(ar * br - ai * bi, FACE_BITS) << MATERIAL_BITS;
                im -= rel(ar * bi + ai * br, FACE_BITS) << MATERIAL_BITS;
            } else {
                const wide dar = ta[t * w.f + e], dai = ta[t * w.f + half + e], dbr = tb[s * w.f + e], dbi = tb[s * w.f + half + e];
                re += dar * br - dai * bi + ar * dbr - ai * dbi;
                im += dar * bi + dai * br + ar * dbi + ai * dbr;
            }
        }
        g[(uint64_t)r * L + pair_c + e] += re;
        g[(uint64_t)r * L + pair_c + half + e] += im;
    }
}

// A stood tick's material into each region's: `g[r][e] += release(tick[r][e], h_r)` at the regions whose tick stood.
extern "C" __global__ void field_energy_tick_release(FieldWords w, const wide *tick, wide *g, uint64_t L, const uint32_t *halvings) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < (uint64_t)w.R * L; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint32_t h = halvings[c / L];
        if (h != UINT32_MAX && tick[c] != 0) {
            g[c] += rel(tick[c], h);
        }
    }
}

// The moments' covector back to the strands' moment encodings (the host's `moments_return` and `strand_return`) into each
// region's material, carried from `2^(−24)` to `2^(−40)`: a class's row takes `d`, a carried face's rows `release(w d, 16)`,
// a silent open site nothing.
extern "C" __global__ void field_energy_strand_material(FieldWords w, uint64_t base_before, uint64_t base_after, uint32_t tm, const wide *d_before, const wide *d_after, wide *g, uint64_t L) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < (uint64_t)w.T * tm; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c % w.T;
        const uint32_t u = c / w.T;
        const uint32_t from = w.mix_off[t], to = w.mix_off[t + 1];
        wide *gr = g + (uint64_t)w.site_region[t] * L;
        for (uint32_t side = 0; side < 2; side++) {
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
                        add_wide(gr + base + row_of(w, t) * 2 * tm + col, v << FACE_BITS);
                    }
                } else {
                    for (uint32_t k = from; k < to; k++) {
                        add_wide(gr + base + (uint64_t)w.mix_class[k] * 2 * tm + col, rel((wide)w.mix_share[k] * v, FACE_BITS) << FACE_BITS);
                    }
                }
            }
        }
    }
}

// `x = −x` on 128 bits (the material's moment covector is the face's negated).
extern "C" __global__ void field_energy_negate_wide(FieldWords w, wide *x, uint64_t cells) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        x[c] = -x[c];
    }
}

// -------------------------------------------------------------------------------------------
// the skinless heads' pair products on the tensor cores (Brandon, November 7, 05:59)
//
// [definition; agent-inferred, November 7] **A skinless head's pairs past the near field are a resonance class's blocks, and
// their bilinear terms are products.** In a still or depth head the skin is the exact `1` and the grain `g = 0`
// (`skinless`), and every definite receiver `i` probing class `c` meets every definite member `j` of `c` past its near field
// (`support_at`; the probers' lists `pmem` are its transpose): past the near field the pairs are the blocks `R_c × S_c`, and a
// term bilinear in a receiver's word and a source's is a product over each block, its tiles limb by limb on the tensor cores
// (`field_mma.cuh`). A turned head weighs each mode by its skin `D_l(|i − j|)`, a factor of neither the receiver nor the
// source: its pairs stay scalar. [measurement, November 7, the line's training read on the RTX 4080 SUPER, the card's clock]
// Of the skinless pair products only the score tangent pays (below: `field_energy_tangent_rows` at heads 0 and 1 4.61 s
// scalar against 3.84 s with the tiles' 0.35 s, 151 sections), and most of that was the scalar form computing it twice a
// pair: with each pair's tangent formed once (`field_energy_tangent_rows`) the scalar heads take 4.24 s against the tiles'
// 3.83 s and 0.36 s, 167 and 166 sections. The lock score (`2⟨p̂, k̂⟩ − |k̂|²`, the exposure) and the probe force (`Σ_j δs_ij k̂_j`, `field_energy_rows_back`)
// were moved too and lost: their kernels' time is the rows' crowds, releases, stores and atomics and the turned heads, not
// the skinless products (exposure 4.72 s with the tiles' 0.83 s against 5.02 s; the skinless rows' probe role 1.66 s with
// the tiles' 1.16 s against 1.67 s): a row meets about a hundred sources over several small class blocks. They stay scalar.

// A lane's 64-bit words of a tile row or column at `k = 16 kt + 4t … 4t + 3` (`row` null for no site), zero past the span.
template <int KT>
__device__ __forceinline__ void tile_words64(const int64_t *row, uint32_t S, uint32_t t, int64_t (&out)[KT][4]) {
#pragma unroll
    for (int kt = 0; kt < KT; kt++) {
#pragma unroll
        for (int k = 0; k < 4; k++) {
            const uint32_t idx = 16 * kt + 4 * t + k;
            out[kt][k] = row != nullptr && idx < S ? row[idx] : 0;
        }
    }
}

// [definition; agent-inferred, November 7] **A skinless head's score tangents past the near field, on the tensor cores**
// (`energy_pair_dz` at a class's block, `field_energy_tangent_rows`'s pairs): at a skinless head the skin is `1` and `g = 0`,
// so a source's score tangent is `δz_ij = release(T Σ_m (δp̂_i·k̂_j + p̂_i·δk̂_j − k̂_j·δk̂_j), 24)`, the products of the receivers'
// rows `(δp̂_i, p̂_i)` by the sources' `(k̂_j, δk̂_j)` less each source's own `k̂_j·δk̂_j`. One block a region and a class of head
// `h`, its warps the probers 16 at a time over the members 8 at a time, both products' limbs (`δp̂`, `δk̂` 64-bit, up to eight
// limbs; `p̂`, `k̂` the unit words' 32-bit values, up to four) accumulated by shift in one set of accumulators: at most `4 + 4`
// limb pairs a shift over `K = 16 KT ≤ 32` terms, `8 · 32 · 65 025 < 2^31`. No check of `energy_pair_dz` can fail at a skinless
// head on the carriers (`|δ| < 2^63`, `|p̂|, |k̂| < 2^31`: each mode's sum below `2^97`, the row's below `2^101`), and the last
// product `T · acc` is the scalar's own expression, so `δz` is the scalar's integer for every word of the carriers. Each
// `δz_ij` is written at the pair's dense address in `tds`, which the rows read in both of their passes in its place (and
// overwrite with the share's tangent in their second).
template <int KT>
__device__ void still_dz_body(const FieldWords &w, uint32_t h, const int64_t *uq, const int64_t *up, wide *tds) {
    const uint32_t warp = threadIdx.x >> 5, lane = threadIdx.x & 31, gq = lane >> 2, tq = lane & 3;
    const uint32_t warps = blockDim.x >> 5;
    const uint32_t S = w.span, classes = w.nclasses, pstride = probe_stride(w);
    const uint64_t units = (uint64_t)w.R * classes;
    if (!skinless(w, h)) {
        return;
    }
    for (uint64_t u = blockIdx.x; u < units; u += gridDim.x) {
        const uint32_t c = u % classes;
        const uint32_t r = u / classes;
        const uint64_t first = w.region_off[r];
        const uint32_t sites = w.region_off[r + 1] - (uint32_t)first;
        const uint32_t *off = w.class_off + ((uint64_t)h * w.R + r) * (2 * classes + 1);
        const uint32_t *poff = w.poff + ((uint64_t)h * w.R + r) * (classes + 1);
        const uint32_t *members = members_of(w, h, first);
        const uint32_t *pmem = w.pmem + ((uint64_t)h * w.T + first) * pstride;
        const uint32_t s0 = off[2 * c], ns = off[2 * c + 1] - s0;
        const uint32_t r0 = poff[c], nr = poff[c + 1] - r0;
        if (ns == 0 || nr == 0) {
            continue;
        }
        const wide temper = temper_of(w, h, false);
        wide *tblock = tds + w.region_eoff[r];
        for (uint32_t m0 = warp * 16; m0 < nr; m0 += warps * 16) {
            uint32_t ri[2];
            int64_t rt[KT][2][4], rp[KT][2][4];
#pragma unroll
            for (int q = 0; q < 2; q++) {
                const uint32_t at = m0 + gq + 8 * q;
                uint32_t i = at < nr ? pmem[r0 + at] : UINT32_MAX;
                if (i != UINT32_MAX && (skipped_row(w, first + i) || !definite_site(w, first + i))) {
                    i = UINT32_MAX;
                }
                ri[q] = i;
                const uint64_t hg = (uint64_t)h * w.T + first + i;
                int64_t vt[KT][4], vp[KT][4];
                tile_words64<KT>(i == UINT32_MAX ? nullptr : up + hg * S, S, tq, vt);
                tile_words64<KT>(i == UINT32_MAX ? nullptr : w.pq + hg * S, S, tq, vp);
#pragma unroll
                for (int kt = 0; kt < KT; kt++) {
#pragma unroll
                    for (int k = 0; k < 4; k++) {
                        rt[kt][q][k] = vt[kt][k];
                        rp[kt][q][k] = vp[kt][k];
                    }
                }
            }
            const uint32_t lt = limbs_of(words_bound<KT, 2>(rt), 8), lp = limbs_of(words_bound<KT, 2>(rp), 4);
            for (uint32_t n0 = 0; n0 < ns; n0 += 8) {
                const uint32_t jat = n0 + gq;
                const uint32_t j = jat < ns ? members[s0 + jat] : UINT32_MAX;
                const uint64_t hj = (uint64_t)h * w.T + first + j;
                int64_t ck[KT][4], ct[KT][4];
                tile_words64<KT>(j == UINT32_MAX ? nullptr : w.qf + hj * S, S, tq, ck);
                tile_words64<KT>(j == UINT32_MAX ? nullptr : uq + hj * S, S, tq, ct);
                // The source's own `k̂·δk̂`, summed over its group's lanes.
                uwide own = 0;
#pragma unroll
                for (int kt = 0; kt < KT; kt++) {
#pragma unroll
                    for (int k = 0; k < 4; k++) {
                        own += (uwide)((wide)ck[kt][k] * (wide)ct[kt][k]);
                    }
                }
                own += shfl_wide(own, 1);
                own += shfl_wide(own, 2);
                const uint32_t lk = limbs_of(words_bound<KT>(ck), 4), lu = limbs_of(words_bound<KT>(ct), 8);
                int32_t acc[11][4];
#pragma unroll
                for (int s = 0; s < 11; s++) {
                    acc[s][0] = acc[s][1] = acc[s][2] = acc[s][3] = 0;
                }
                tile_accumulate<8, 4, KT>(acc, rt, ck, lt, lk);
                tile_accumulate<4, 8, KT>(acc, rp, ct, lp, lu);
                wide dot[4];
                tile_combine<11>(acc, dot);
#pragma unroll
                for (int q = 0; q < 4; q++) {
                    const int from = (int)(2 * tq + (q & 1)) * 4;
                    const uint32_t jq = __shfl_sync(0xffffffffu, j, from);
                    const uint64_t olo = __shfl_sync(0xffffffffu, (uint64_t)own, from), ohi = __shfl_sync(0xffffffffu, (uint64_t)(own >> 64), from);
                    const wide ownq = (wide)(((uwide)ohi << 64) | olo);
                    const uint32_t i = ri[q >> 1];
                    if (i == UINT32_MAX || jq == UINT32_MAX) {
                        continue;
                    }
                    const uint32_t gap = jq > i ? jq - i : i - jq;
                    if (gap < NEAR) {
                        continue;
                    }
                    tblock[(uint64_t)i * sites + jq] = rel(temper * (dot[q] - ownq), MATERIAL_BITS);
                }
            }
        }
    }
}

extern "C" __global__ void __launch_bounds__(128) field_energy_still_dz_k1(FieldWords w, uint32_t h, const int64_t *uq, const int64_t *up, wide *tds) { still_dz_body<1>(w, h, uq, up, tds); }
extern "C" __global__ void __launch_bounds__(128) field_energy_still_dz_k2(FieldWords w, uint32_t h, const int64_t *uq, const int64_t *up, wide *tds) { still_dz_body<2>(w, h, uq, up, tds); }

// [measurement; agent-inferred, November 7] **The tensor cores' score tangent against the scalar one** (`energy_pair_dz` at a
// skinless head, `T = 2^24`), on words the caller chose: receivers' `(δp̂, p̂)` (`tp`, `p`, `[na][S]`) and sources' `(k̂, δk̂)`
// (`k`, `tk`, `[nb][S]`), 64-bit words with `p`, `k` in 32 bits; `[na][nb]` both.
template <int KT>
__device__ void dz_check_body(const int64_t *tp, const int64_t *p, const int64_t *k, const int64_t *tk, uint32_t na, uint32_t nb, uint32_t S, wide *dz_mma, wide *dz_scalar, uint32_t *status) {
    const uint32_t lane = threadIdx.x & 31, gq = lane >> 2, tq = lane & 3;
    const uint64_t warps = (uint64_t)gridDim.x * (blockDim.x >> 5);
    const uint32_t n = S / 2;
    const wide temper = (wide)1 << MATERIAL_BITS;
    for (uint64_t m0 = (((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) >> 5) * 16; m0 < na; m0 += warps * 16) {
        uint32_t ri[2];
        int64_t rt[KT][2][4], rp[KT][2][4];
#pragma unroll
        for (int q = 0; q < 2; q++) {
            const uint64_t i = m0 + gq + 8 * q;
            ri[q] = i < na ? (uint32_t)i : UINT32_MAX;
            int64_t vt[KT][4], vp[KT][4];
            tile_words64<KT>(i < na ? tp + i * S : nullptr, S, tq, vt);
            tile_words64<KT>(i < na ? p + i * S : nullptr, S, tq, vp);
#pragma unroll
            for (int kt = 0; kt < KT; kt++) {
#pragma unroll
                for (int x = 0; x < 4; x++) {
                    rt[kt][q][x] = vt[kt][x];
                    rp[kt][q][x] = vp[kt][x];
                }
            }
        }
        const uint32_t lt = limbs_of(words_bound<KT, 2>(rt), 8), lp = limbs_of(words_bound<KT, 2>(rp), 4);
        for (uint32_t n0 = 0; n0 < nb; n0 += 8) {
            const uint32_t j = n0 + gq < nb ? n0 + gq : UINT32_MAX;
            int64_t ck[KT][4], ct[KT][4];
            tile_words64<KT>(j == UINT32_MAX ? nullptr : k + (uint64_t)j * S, S, tq, ck);
            tile_words64<KT>(j == UINT32_MAX ? nullptr : tk + (uint64_t)j * S, S, tq, ct);
            uwide own = 0;
#pragma unroll
            for (int kt = 0; kt < KT; kt++) {
#pragma unroll
                for (int x = 0; x < 4; x++) {
                    own += (uwide)((wide)ck[kt][x] * (wide)ct[kt][x]);
                }
            }
            own += shfl_wide(own, 1);
            own += shfl_wide(own, 2);
            const uint32_t lk = limbs_of(words_bound<KT>(ck), 4), lu = limbs_of(words_bound<KT>(ct), 8);
            int32_t acc[11][4];
#pragma unroll
            for (int s = 0; s < 11; s++) {
                acc[s][0] = acc[s][1] = acc[s][2] = acc[s][3] = 0;
            }
            tile_accumulate<8, 4, KT>(acc, rt, ck, lt, lk);
            tile_accumulate<4, 8, KT>(acc, rp, ct, lp, lu);
            wide dot[4];
            tile_combine<11>(acc, dot);
#pragma unroll
            for (int q = 0; q < 4; q++) {
                const int from = (int)(2 * tq + (q & 1)) * 4;
                const uint32_t jq = __shfl_sync(0xffffffffu, j, from);
                const uint64_t olo = __shfl_sync(0xffffffffu, (uint64_t)own, from), ohi = __shfl_sync(0xffffffffu, (uint64_t)(own >> 64), from);
                const wide ownq = (wide)(((uwide)ohi << 64) | olo);
                const uint32_t i = ri[q >> 1];
                if (i == UINT32_MAX || jq == UINT32_MAX) {
                    continue;
                }
                dz_mma[(uint64_t)i * nb + jq] = rel(temper * (dot[q] - ownq), MATERIAL_BITS);
                // The scalar tangent, mode by mode, as `energy_pair_dz` reads it at a skinless head (`D = 1`, `g = 0`).
                const int64_t *pi = p + (uint64_t)i * S, *tpi = tp + (uint64_t)i * S, *qj = k + (uint64_t)jq * S, *tkj = tk + (uint64_t)jq * S;
                wide a = 0;
                bool refused = false;
                for (uint32_t l = 0; l < n; l++) {
                    wide pair = 0, power = 0;
                    for (uint32_t x = l; x < S; x += n) {
                        pair += (wide)tpi[x] * (wide)qj[x] + (wide)pi[x] * (wide)tkj[x];
                        power += (wide)qj[x] * (wide)tkj[x];
                    }
                    wide lifted, next;
                    if (!mul_fits(pair, 1, &lifted) || !add_fits(a, lifted - power, &next)) {
                        refused = true;
                        break;
                    }
                    a = next;
                }
                if (refused) {
                    atomicOr(status, REFUSED_KEY);
                }
                dz_scalar[(uint64_t)i * nb + jq] = refused ? 0 : rel(temper * rel(a, 0), MATERIAL_BITS);
            }
        }
    }
}

// [measurement; agent-inferred, November 8] **The row's crowd tangents against the one-lane chain they replace**
// (`CardField::crowds_check`, a reading): one warp a row of the caller's crowds at a skinless head (`D = 1`, `g = 0`): each
// slot's prefix rows `2 slot` and `2 slot + 1` of `sw` and `tsw` (`[row][64][span]`), its count (zero where the slot holds no
// crowd) and share (`ce`, `[row][32]`), the receiver's `p̂`, `δp̂` (`[row][span]`) and the temperature (`temper_lo`,
// `temper_hi`): each crowd's `δz` and the row's `Σ p δz` over its crowds (`[row][33]`), by `energy_crowds_dz` into `fresh` and
// by `energy_crowd_dz` into `before`, the status bits of each into `status[0]` and `status[1]`.
extern "C" __global__ void field_crowds_check(uint32_t n, uint32_t span, uint32_t rows, uint64_t temper_lo, uint64_t temper_hi, const int64_t *p, const int64_t *tp, const wide *sw, const wide *tsw, const uint64_t *counts, uint64_t *ce, wide *fresh, wide *before, uint32_t *status) {
    __shared__ uint64_t cnt[32];
    __shared__ uint32_t clo[32], chi[32], clv[32];
    __shared__ Divisor cdv[32];
    __shared__ wide held[32];
    const uint32_t lane = threadIdx.x & 31;
    const wide temper = (wide)(((uwide)temper_hi << 64) | (uwide)temper_lo);
    FieldWords w = {};
    w.span = span;
    w.n = n;
    w.frames = 1;
    w.still = 1;
    w.status = status;
    w.ce = ce;
    w.slots = 32;
    for (uint32_t row = blockIdx.x; row < rows; row += gridDim.x) {
        const uint64_t count = counts[(uint64_t)row * 32 + lane];
        cnt[lane] = count;
        clo[lane] = 2 * lane;
        chi[lane] = 2 * lane;
        clv[lane] = 2;
        if (count != 0) {
            cdv[lane] = divisor_of(count);
        }
        held[lane] = 0;
        __syncwarp();
        const int64_t *pi = p + (uint64_t)row * span, *tpi = tp + (uint64_t)row * span;
        const wide *swp = sw + (uint64_t)row * 64 * span, *tswp = tsw + (uint64_t)row * 64 * span;
        const wide total = warp_sum(energy_crowds_dz(w, 0, row, pi, tpi, swp, tswp, cnt, clo, chi, clv, cdv, 0, 0, temper, held, lane));
        fresh[(uint64_t)row * 33 + lane] = held[lane];
        wide dz = 0;
        if (count != 0) {
            const uint64_t lo = 2 * lane;
            dz = energy_crowd_dz(w, 0, pi, tpi, swp + lo * span, swp + (lo + 1) * span, tswp + lo * span, tswp + (lo + 1) * span, count, 2, 0, lo > 0, temper, status + 1);
        }
        const wide btotal = warp_sum(count != 0 ? (wide)ce[(uint64_t)row * 32 + lane] * dz : 0);
        before[(uint64_t)row * 33 + lane] = dz;
        if (lane == 0) {
            fresh[(uint64_t)row * 33 + 32] = total;
            before[(uint64_t)row * 33 + 32] = btotal;
        }
        __syncwarp();
    }
}

extern "C" __global__ void field_dz_check_k1(const int64_t *tp, const int64_t *p, const int64_t *k, const int64_t *tk, uint32_t na, uint32_t nb, uint32_t S, wide *dz_mma, wide *dz_scalar, uint32_t *status) { dz_check_body<1>(tp, p, k, tk, na, nb, S, dz_mma, dz_scalar, status); }
extern "C" __global__ void field_dz_check_k2(const int64_t *tp, const int64_t *p, const int64_t *k, const int64_t *tk, uint32_t na, uint32_t nb, uint32_t S, wide *dz_mma, wide *dz_scalar, uint32_t *status) { dz_check_body<2>(tp, p, k, tk, na, nb, S, dz_mma, dz_scalar, status); }
