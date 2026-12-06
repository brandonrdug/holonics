// Level 0 on the card (docs/THE_LEVEL.md; the CPU reference is crates/hnn/src/level.rs, whose layout and arithmetic this follows
// line for line). One warp reads one stream place by place; a lane holds two contacts. The warps of a block are one walker: they
// share the block's copy of the exponents and their met powers, stepped by shared atomics; the walkers are merged by the host after
// the section by their information. The site stores are shared by every warp and charged by global atomics, in any order.

#define MAXC 64
#define DIGITS 3
#define LAGS 8
#define BUCKETS 8
#define WINDOW 4
#define PRIOR 8u
#define FILL 255u
#define FB 16
#define NW (MAXC * DIGITS * BUCKETS)
// the face's own exponents, one a ring and reach (level.rs `REACH` = MOST_SOURCES + 1), kept past the contacts' in the same arrays
#define REACH (6 * DIGITS + 1)
#define NWF (NW + DIGITS * REACH)
// the section's activity, a histogram a ring: the place's reach, then how many standing contacts hold the place (main.rs TRACE)
// the activity's histograms (level.rs `TRACE_W`): reach and holding a ring, then the tension each unit left behind
#define TRACE_LM (DIGITS * REACH + DIGITS * (MAXC + 1))
#define TRACE_W (TRACE_LM + 256)
#define DELAYS 512
#define COPY (1u << (LAGS * DIGITS))
#define UNIT1 (COPY << 1)
#define UNIT2 (COPY << 2)
#define OPENU (COPY << 3)
#define INTENT (COPY << 4)
#define NAME1 (COPY << 5)
#define NAME2 (COPY << 6)
#define NAV (COPY << 7)
#define NAVS 16
#define FUTURE_UID 31u
#define UNKNOWN 0x9B05688C2B3E6C1Full
#define D1 5
#define MAXC1 4
#define NW1 (MAXC1 * D1 * BUCKETS)
#define UNIT_SEED 0x6A09E667F3BCC908ull
// The logarithm's and the power's tables: an entry each 1024th of the unit and the unit's own (word.rs `TABLE` and one).
#define TABN 1025
// A place's input word (level.rs `START`, `NONE`): the unit in its low octet, a passage's start above it, no unit at the top.
#define START (1u << 8)
#define NONE (1u << 15)

typedef unsigned long long u64;
typedef long long i64;
typedef unsigned int u32;

// A unit's three digits packed one octet apart, as the rings behind keep them (read back by `(h >> (8 * k)) & 0xFF`).
__device__ __forceinline__ u32 pack_digits(u32 a, u32 b, u32 c) {
    u32 h = 0;
    const u32 d[3] = {a, b, c};
    for (int k = 0; k < 3; k++) h |= d[k] << (8 * k);
    return h;
}

__constant__ int RING[3] = {5, 7, 9};
// the writer's clocks' turns (level.rs `TURNS`): the inverse powers of the root of x^4 = x + 1 on 2^-64 of a turn
__constant__ u64 TURNS[DIGITS] = {0xd1b54a32d192ed03ull, 0xabc98388fb8fac02ull, 0x8cb92ba72f3d8dd7ull};
__constant__ int SLOTW[3] = {4, 5, 6};
__constant__ int RING1[D1] = {5, 7, 9, 11, 13};
__constant__ int SLOTW1[D1] = {4, 5, 6, 7, 8};

struct Tables {
    u32* t[3];
    u32 room[3];
};

// A row's own charge (main.rs `cycle=R`): each stream's sites of the row it reads, `2^room` a ring, charged by each place's arrived
// unit where the read does not deposit (the held rows, the field's probe, a prompt and her own writes) and emptied where a row
// starts. A read adds them to the stores' counts: the deposit a learning read makes at every place, held for the row's cycle and
// released with it, without a step.
struct Cycle {
    u32* t[3];
    u32 room;
    u32 on;
    u32 owed;  // the writer releases by the balance owed at the row's site (main.rs `release=owed`)
};

struct Contacts {
    u32 uid[MAXC];
    u32 mask[MAXC];
    u64 seed[MAXC];
    u32 standing[MAXC];
    u32 n;
    u32 reach;  // the face's exponent is read and stepped: 1 by reach, 2 one a ring (level.rs `by_reach`, `face_alone`)
    u32 refi[MAXC];  // the contact each contact extends, by index, 255 for none (level.rs `Level::references`)
    u32 gain;        // each contact read by what it adds over the contact it extends (level.rs `by_gain`)
    u32 transport;   // a fill's release passes up and a new site is seeded from the site above (level.rs `transport`)
    u32 navs[NAVS];  // the navigators the level's contacts read, each once (level.rs `navigators_read`), 0 for an empty place
    u32 nslot[MAXC]; // each contact's navigators as places in `navs`, one more, an octet apart (0: none)
    u32 whole;       // a trial's saving measured on the whole section, not its second half (level.rs `arena`)
    u32 popen[DIGITS];  // the parent's opening mass on each ring, on 2^-16 (level.rs `parent_g`), 0 for the uniform opening
    u32 plearn;         // the opening's mass stepped by the face's code (level.rs `parent_learn`)
    u32 pcount;         // the opening's mass read from the counts (level.rs `parent_counts`)
    // a site's claim at contention faded by its idle laps (level.rs `fade`, `Sites::make_at`): on, the lap (mod 256) each deposit
    // stamps, and the fade over n laps (level.rs `site_fades`) on 2^-16
    u32 fade;
    u32 lap;
    u32 fades[256];
    u32 nodep;  // a section that learns with no deposit (the still read's, level.rs `Level::still`)
    u32 logface;  // the face's exponent by reach stepped on its logarithm (level.rs `log_face`, `step_ratio`)
    u32 group;    // founding's credit shared by a place's reading tips (level.rs `group`, `group_shares`)
};

// A ring's index as a type, so a ring's body is compiled for its own count of sites.
template <int K>
struct RingK {
    static constexpr int value = K;
};

// Each contact's ratio less the ratio of the contact it extends, where both hold the place (level.rs `by_gain`): the warp's lanes
// hand each other the ratios, so every lane takes part.
template <typename T>
__device__ __forceinline__ void gains(const Contacts* cs, u32 nc, int lane, T ell[2][9], const int slot[2]) {
    T base[2][9];
    int bslot[2];
    for (int q = 0; q < 2; q++) {
        const int c = lane + 32 * q;
        const u32 rf = c < (int)nc ? cs->refi[c] : 255u;
        const int src = (int)(rf & 31), sq = (int)((rf >> 5) & 1);
        const int s0 = __shfl_sync(0xffffffffu, slot[0], src), s1 = __shfl_sync(0xffffffffu, slot[1], src);
        bslot[q] = rf == 255u ? -1 : (sq ? s1 : s0);
        for (int r = 0; r < 9; r++) {
            const T v0 = __shfl_sync(0xffffffffu, ell[0][r], src), v1 = __shfl_sync(0xffffffffu, ell[1][r], src);
            base[q][r] = sq ? v1 : v0;
        }
    }
    for (int q = 0; q < 2; q++)
        if (slot[q] >= 0 && bslot[q] >= 0)
            for (int r = 0; r < 9; r++) ell[q][r] -= base[q][r];
}

__device__ __forceinline__ u64 mix(u64 h, u64 v) {
    u64 x = (h ^ v) * 0x9E3779B97F4A7C15ull;
    x ^= x >> 32;
    x *= 0xD6E8FEB86659FD93ull;
    x ^= x >> 29;
    return x;
}

__device__ __forceinline__ i64 lgq(u64 c, const u64* __restrict__ T) {
    int k = 63 - __clzll((i64)c);
    u64 m = c << (63 - k);
    u32 i = (u32)((m >> 53) & 1023);
    u64 rest = (m >> 21) & 0xFFFFFFFFull;
    u64 a = T[i], b = T[i + 1];
    u64 frac = a + (((b - a) * rest) >> 32);
    return ((i64)k << FB) + (i64)((frac + (1ull << 13)) >> 14);
}

__device__ __forceinline__ u64 exq(i64 z, const u64* __restrict__ E) {
    u64 d = (u64)(-z);
    u64 n = d >> FB;
    if (n >= 30) return 0;
    u64 f = d & 0xFFFF;
    u32 i = (u32)(f >> 6);
    u64 rest = f & 63;
    u64 a = E[i], b = E[i + 1];
    u64 v = a - (((a - b) * rest) >> 6);
    return v >> n;
}

__device__ __forceinline__ u64 face(const i64* z, int m, u32 open, u64* e, const u64* E) {
    i64 zm = 0;
    bool any = false;
    for (int r = 0; r < m; r++)
        if ((open >> r) & 1) {
            if (!any || z[r] > zm) zm = z[r];
            any = true;
        }
    u64 s = 0;
    for (int r = 0; r < m; r++) {
        u64 x = ((open >> r) & 1) ? exq(z[r] - zm, E) : 0;
        if (((open >> r) & 1) && x == 0) x = 1;
        e[r] = x;
        s += x;
    }
    return s;
}

__device__ __forceinline__ i64 codeq(u64 s, u64 e, const u64* T) { return lgq(s, T) - lgq(e ? e : 1, T); }

// The face's expected code over its open digits (its entropy), in 2^-16 of a bit: each digit's code at its own share (the field's ruler).
// [0..9) the code, entropy, deepest holder and holders; [9..18) tension, flow and loudness by ring; [18..22) the two contacts in
// most tension over the three rings, each with its share
#define FIELD_WORDS 22
__device__ __forceinline__ i64 entq(u64 s, const u64* e, int m, u32 open, const u64* T) {
    i64 h = 0;
    for (int r = 0; r < m; r++)
        if ((open >> r) & 1) h += (i64)(((e[r] << FB) / s) * (u64)codeq(s, e[r], T)) >> FB;
    return h;
}

__device__ __forceinline__ int bucketq(u32 c) {
    return c == 0 ? 0 : c == 1 ? 1 : c == 2 ? 2 : c <= 4 ? 3 : c <= 8 ? 4 : c <= 16 ? 5 : c <= 32 ? 6 : 7;
}

// The floor of a square root, digit by digit in base 4 (level.rs `step` reads `u64::isqrt`, the same floor): no division.
__device__ __forceinline__ u64 isqrt64(u64 n) {
    if (n == 0) return 0;
    u64 bit = 1ull << ((63 - __clzll((i64)n)) & ~1), x = 0;
    while (bit) {
        const bool take = n >= x + bit;
        n -= take ? x + bit : 0;
        x = (x >> 1) + (take ? bit : 0);
        bit >>= 2;
    }
    return x;
}

// A divisor's reciprocal for exact floor quotients of many numerators by one divisor: one division for all of them. With
// inv = floor((2^64 - 1) / d), umulhi(n, inv) is the quotient or one under it, and one comparison of the remainder settles it.
struct Recip {
    u64 d, inv;
};
__device__ __forceinline__ Recip recip(u64 d) { return Recip{d, ~0ull / d}; }
__device__ __forceinline__ u64 quot(u64 n, const Recip& r) {
    u64 q = __umul64hi(n, r.inv);
    return q + (n - q * r.d >= r.d ? 1 : 0);
}

// The face's step on one exponent (level.rs `step`): the receipt moment over the running root square of that moment, at 2^-8, the
// square leaking 2^-12 a use. The block's warps share the exponent: its square is the last writer's, its step is added atomically.
// The root square's move for the receipt moment `g`, its running square leaked into `g2` (level.rs `root_square`).
__device__ __forceinline__ i64 root_square(u64* g2, i64 g) {
    i64 gq = g >> 4;
    u64 v = *g2;
    v = v - (v >> 12) + (u64)(gq * gq);
    *g2 = v;
    i64 sq = (i64)isqrt64(v) + 16;
    return ((g << 12) / sq) >> 2;
}

__device__ __forceinline__ void step_exponent(int* w, u64* g2, i64 g) {
    const i64 dw = root_square(g2, g);
    int old = atomicAdd(w, (int)dw);
    i64 now = (i64)old + dw;
    if (now > 16 * (1ll << FB)) atomicMin(w, 16 * (1 << FB));
    if (now < -16 * (1ll << FB)) atomicMax(w, -16 * (1 << FB));
}

// The same step on a ratio's logarithm (level.rs `step_ratio`): F moves to F (2 + dphi)/(2 - dphi), its covector F g, so it never
// crosses zero.
// The block's warps step one F at once, so the ratio is applied in one exchange to F as it stands: a sum of moves each read
// against an earlier F could carry it across zero.
__device__ __forceinline__ void step_ratio(int* w, u64* g2, i64 g) {
    const i64 one = 1ll << FB;
    const i64 dp = root_square(g2, ((i64)*w * g) >> FB);
    int cur = *w, seen;
    do {
        seen = cur;
        const i64 nf = min(max((i64)seen * (2 * one + dp) / (2 * one - dp), -16 * one), 16 * one);
        cur = atomicCAS(w, seen, (int)nf);
    } while (cur != seen);
}

// The collision's constants (hnn level.rs `Leak`): ln 2 in 2^-64, the leak's powers lambda^(2^i) in 2^-64, and whether the
// level's step is the collision (`fuse`).
#define LEAK_POWERS 20
struct Leak {
    u64 ln2;
    u64 pow[LEAK_POWERS];
    u32 on;
    u32 pad;
};

// lambda^k in 2^-64 (level.rs `Leak::lambda`), k at least one: the powers of k's set digits multiplied from the lowest.
__device__ __forceinline__ u64 lambda_of(const Leak& lk, u32 k) {
    if (k >> LEAK_POWERS) return 0;
    u64 f = 0;
    bool first = true;
    for (int i = 0; i < LEAK_POWERS; i++)
        if ((k >> i) & 1) {
            f = first ? lk.pow[i] : __umul64hi(f, lk.pow[i]);
            first = false;
        }
    return f;
}

// The collision of one reading with an exponent's store (level.rs `collide`): mass m = ln 2 g^2, charge m theta + g, both leaked to
// the section's end by f, added to the store's words (a sum of words, the same in any order); the place read from them. The
// block's warps share the store: its words are added atomically, the place is the last writer's.
__device__ __forceinline__ void collide(int* w, u64* M, i64* P, i64 g, u64 f, u64 ln2) {
    const u64 mq = __umul64hi((u64)(g * g), ln2);
    const i64 dp = (i64)(((__int128)mq * (__int128)(*w)) >> FB) + (g << FB);
    const u64 dm = __umul64hi(mq, f);
    const u64 ap = __umul64hi(dp < 0 ? (u64)(-dp) : (u64)dp, f);
    const i64 dpl = dp < 0 ? -(i64)ap : (i64)ap;
    const u64 nm = atomicAdd((unsigned long long*)M, (unsigned long long)dm) + dm;
    const i64 np = (i64)atomicAdd((unsigned long long*)P, (unsigned long long)dpl) + dpl;
    const __int128 bound = (__int128)16 << FB;
    __int128 q = ((__int128)np << FB) / (__int128)(nm ? nm : 1);
    if (q > bound) q = bound;
    if (q < -bound) q = -bound;
    *w = (int)q;
}

__device__ __forceinline__ int wmax(int v) {
    for (int o = 16; o > 0; o >>= 1) v = max(v, __shfl_xor_sync(0xffffffffu, v, o));
    return v;
}

__device__ __forceinline__ i64 wmax64(i64 v) {
    for (int o = 16; o > 0; o >>= 1) v = max(v, (i64)__shfl_xor_sync(0xffffffffu, (long long)v, o));
    return v;
}

__device__ __forceinline__ u32 wor(u32 v) {
    for (int o = 16; o > 0; o >>= 1) v |= __shfl_xor_sync(0xffffffffu, v, o);
    return v;
}

// The floor of a quotient by a positive divisor (level.rs `group_shares` reads `div_euclid`).
__device__ __forceinline__ i64 floordiv(i64 a, i64 b) {
    const i64 q = a / b;
    return q - (a % b < 0 ? 1 : 0);
}

__device__ __forceinline__ i64 wsum(i64 v) {
    for (int o = 16; o > 0; o >>= 1) v += __shfl_xor_sync(0xffffffffu, v, o);
    return v;
}

__device__ __forceinline__ u32 count_of(const u32* slot, int r) { return (slot[1 + r / 2] >> (16 * (r % 2))) & 0xFFFF; }

// A site's head word: its key's top sixteen places (never zero) above its contact's id (level.rs `Sites::head`).
__device__ __forceinline__ u32 site_head(u64 key, u32 uid) { return ((((u32)(key >> 48)) | 1u) << 16) | uid; }

// The stores, for a ring whose slots are `sw` words and whose sites are `m` (level.rs `Sites`).
__device__ int find_slot(const u32* t, u32 room, int sw, u64 key, u32 uid) {
    u32 head = site_head(key, uid);
    u64 mask = (1ull << room) - 1;
    for (int j = 0; j < WINDOW; j++) {
        u64 s = ((u64)key + j) & mask;
        if (t[s * sw] == head) return (int)s;
    }
    return -1;
}

// A count word halved, two counts each; the last word holds one count, its high half the site's stamp, kept.
__device__ __forceinline__ u32 halve_word(u32 seen, bool last) {
    return last ? (seen & 0xFFFF0000u) | ((seen & 0xFFFFu) >> 1) : (seen >> 1) & 0x7FFF7FFFu;
}

// Returns whether the deposit filled the site and halved it.
__device__ bool deposit_slot(u32* t, int sw, u64 s, int r) {
    u32* slot = t + s * sw;
    u32 old = atomicAdd(slot + 1 + r / 2, 1u << (16 * (r % 2)));
    u32 c = ((old >> (16 * (r % 2))) & 0xFFFF) + 1;
    if (c == FILL) {
        for (int w = 1; w < sw; w++) {
            u32 cur = slot[w], seen;
            do {
                seen = cur;
                cur = atomicCAS(slot + w, seen, halve_word(seen, w == sw - 1));
            } while (cur != seen);
        }
        return true;
    }
    return false;
}

// A slot for a new site (level.rs `Sites::make`): an empty one in the window, else the one of least charge, whose site is displaced.
// Where another warp takes the chosen slot first, the window is read again.
// A founding's change to the census (`delta`, by contact id; level 1's stores pass none): the founder gains a slot, the displaced
// site's contact loses one.
__device__ __forceinline__ void census_moved(int* delta, u32 head, u32 seen) {
    if (!delta) return;
    atomicAdd(delta + (head & 0xFFFF), 1);
    if (seen) atomicSub(delta + (seen & 0xFFFF), 1);
}

// Returns whether the new site displaced a standing one. Where `cs` fades, a site's claim is its charge faded by its idle laps
// since its stamp, and the new site is stamped with the lap (level.rs `Sites::make_at`).
__device__ __noinline__ bool make_slot(u32* t, u32 room, int sw, int m, u64 key, u32 uid, int r, int* delta, const Contacts* cs = nullptr) {
    const bool fade = cs && cs->fade;
    u32 head = site_head(key, uid);
    u64 mask = (1ull << room) - 1;
    for (int attempt = 0; attempt < WINDOW; attempt++) {
        u64 best = 0;
        u32 least = 0xFFFFFFFFu, seen = 0;
        for (int j = 0; j < WINDOW; j++) {
            u64 s = ((u64)key + j) & mask;
            u32 h = t[s * sw];
            if (h == head) {  // another warp founded this very site meanwhile
                deposit_slot(t, sw, s, r);
                return false;
            }
            if (h == 0) {
                best = s;
                least = 0xFFFFFFFFu;
                seen = 0;
                break;
            }
            u32 c = 0;
            for (int q = 0; q < m; q++) c += count_of(t + s * sw, q);
            if (fade) {
                const u32 st = t[s * sw + sw - 1] >> (16 + 8);
                c = (u32)(((u64)c * cs->fades[(cs->lap - st) & 0xFFu]) >> FB);
            }
            if (c < least) {
                least = c;
                best = s;
                seen = h;
            }
        }
        u32* slot = t + best * sw;
        if (atomicCAS(slot, seen, head) != seen) continue;
        census_moved(delta, head, seen);
        for (int w = 1; w < sw; w++) slot[w] = 0;
        if (fade) slot[sw - 1] = cs->lap << (16 + 8);
        __threadfence();
        atomicAdd(slot + 1 + r / 2, 1u << (16 * (r % 2)));
        return seen != 0;
    }
    return false;
}

// A count takes half of a slot's 32-bit word, two counts a word (`count_of`); a site's head is its key's top half and its contact.
#define HALF (32 / 2)

// Transport (level.rs `Sites::deposit_released`, `add_capped`, `take`). A deposit whose count reaches the fill halves the site and
// returns what each count gave up (c - c/2) in `rel`.
__device__ bool deposit_released(u32* t, int k, u64 s, int r, u32 rel[9]) {
    u32* slot = t + s * SLOTW[k];
    u32 old = atomicAdd(slot + 1 + r / 2, 1u << (16 * (r % 2)));
    u32 c = ((old >> (16 * (r % 2))) & 0xFFFF) + 1;
    if (c != FILL) return false;
    for (int q = 0; q < 9; q++) rel[q] = 0;
    for (int w = 1; w < SLOTW[k]; w++) {
        u32 cur = slot[w], seen;
        do {
            seen = cur;
            cur = atomicCAS(slot + w, seen, halve_word(seen, w == SLOTW[k] - 1));
        } while (cur != seen);
        const int q0 = 2 * (w - 1), q1 = q0 + 1;
        const u32 lo = seen & 0xFFFF, hi = seen >> HALF;
        if (q0 < RING[k]) rel[q0] = lo - lo / 2;
        if (q1 < RING[k]) rel[q1] = hi - hi / 2;
    }
    return true;
}

// Add to a site, each count held under the fill; returns what the fill refused. Capped adds in any order end alike.
__device__ u64 add_capped(u32* t, int k, u64 s, const u32 add[9]) {
    u32* slot = t + s * SLOTW[k];
    u64 over = 0;
    for (int w = 1; w < SLOTW[k]; w++) {
        const int q0 = 2 * (w - 1), q1 = q0 + 1;
        const u32 a0 = q0 < RING[k] ? add[q0] : 0, a1 = q1 < RING[k] ? add[q1] : 0;
        if (a0 == 0 && a1 == 0) continue;
        u32 cur = slot[w], seen, t0, t1;
        do {
            seen = cur;
            const u32 lo = seen & 0xFFFF, hi = seen >> HALF;
            t0 = min(a0, lo < FILL - 1 ? FILL - 1 - lo : 0u);
            t1 = min(a1, hi < FILL - 1 ? FILL - 1 - hi : 0u);
            cur = atomicCAS(slot + w, seen, ((hi + t1) << HALF) | (lo + t0));
        } while (cur != seen);
        over += (u64)(a0 - t0) + (a1 - t1);
    }
    return over;
}

// Take up to `want` at each count of a site, no count under zero; `got` is what was taken.
__device__ void take_counts(u32* t, int k, u64 s, const u32 want[9], u32 got[9]) {
    u32* slot = t + s * SLOTW[k];
    for (int q = 0; q < 9; q++) got[q] = 0;
    for (int w = 1; w < SLOTW[k]; w++) {
        const int q0 = 2 * (w - 1), q1 = q0 + 1;
        const u32 a0 = q0 < RING[k] ? want[q0] : 0, a1 = q1 < RING[k] ? want[q1] : 0;
        if (a0 == 0 && a1 == 0) continue;
        u32 cur = slot[w], seen, t0, t1;
        do {
            seen = cur;
            const u32 lo = seen & 0xFFFF, hi = seen >> HALF;
            t0 = min(a0, lo);
            t1 = min(a1, hi);
            cur = atomicCAS(slot + w, seen, ((hi - t1) << HALF) | (lo - t0));
        } while (cur != seen);
        if (q0 < RING[k]) got[q0] = t0;
        if (q1 < RING[k]) got[q1] = t1;
    }
}

// A slot for a new site with no deposit yet (make_slot without its arrival): the slot, and whether this warp founded it.
__device__ int make_slot_open(u32* t, u32 room, int k, u64 key, u32 uid, bool* fresh, int* delta) {
    const int sw = SLOTW[k], m = RING[k];
    const u32 head = ((((u32)(key >> (64 - HALF))) | 1u) << HALF) | uid;
    u64 mask = (1ull << room) - 1;
    for (int attempt = 0; attempt < WINDOW; attempt++) {
        u64 best = 0;
        u32 least = 0xFFFFFFFFu, seen = 0;
        bool found = false;
        for (int j = 0; j < WINDOW; j++) {
            u64 s = ((u64)key + j) & mask;
            u32 h = t[s * sw];
            if (h == head) { *fresh = false; return (int)s; }
            if (h == 0) { best = s; seen = 0; found = true; break; }
            u32 c = 0;
            for (int q = 0; q < m; q++) c += count_of(t + s * sw, q);
            if (c < least) { least = c; best = s; seen = h; found = true; }
        }
        if (!found) continue;
        u32* slot = t + best * sw;
        if (atomicCAS(slot, seen, head) != seen) continue;
        census_moved(delta, head, seen);
        for (int w = 1; w < sw; w++) slot[w] = 0;
        __threadfence();
        *fresh = true;
        return (int)best;
    }
    *fresh = false;
    return -1;
}

// Each contact's extended contact's slot and its counts before this place's deposits, taken from the lane that holds them.
__device__ __forceinline__ void parents(const Contacts* cs, u32 nc, int lane, const int slot[2], u32 cn[2][9], int pslot[2], u32 pcn[2][9]) {
    for (int q = 0; q < 2; q++) {
        const int c = lane + 32 * q;
        const u32 rf = c < (int)nc ? cs->refi[c] : 255u;
        const int src = (int)(rf & 31), sq = (int)((rf >> 5) & 1);
        const int s0 = __shfl_sync(0xffffffffu, slot[0], src), s1 = __shfl_sync(0xffffffffu, slot[1], src);
        pslot[q] = rf == 255u ? -1 : (sq ? s1 : s0);
        for (int r = 0; r < 9; r++) {
            const u32 v0 = __shfl_sync(0xffffffffu, cn[0][r], src), v1 = __shfl_sync(0xffffffffu, cn[1][r], src);
            pcn[q][r] = sq ? v1 : v0;
        }
    }
}

// Where a contact extends another that holds the place, its site opens at the parent's law (level.rs `parent_opened`): every lane
// takes part, as in `parents`.
template <typename T>
__device__ __forceinline__ void parent_open(const Contacts* cs, u32 nc, int lane, int m, u32 g, const int slot[2], u32 cn[2][9],
                                            T ell[2][9], const u64* LG, int pslot[2], u32 pcn[2][9]) {
    pslot[0] = pslot[1] = -1;
    if (!g) return;
    parents(cs, nc, lane, slot, cn, pslot, pcn);
    for (int q = 0; q < 2; q++) {
        if (slot[q] < 0 || pslot[q] < 0) continue;
        u64 w = 0, wp = 0;
        for (int r = 0; r < m; r++) {
            w += cn[q][r];
            wp += pcn[q][r];
        }
        const u64 dp = PRIOR * wp + m;
        const i64 den = lgq(((w << FB) + g) * dp, LG);
        for (int r = 0; r < m; r++) ell[q][r] = (T)(lgq((((u64)cn[q][r] * dp) << FB) + (u64)g * (PRIOR * pcn[q][r] + 1), LG) - den);
    }
}

__device__ __forceinline__ int find_site(const u32* t, u32 room, int k, u64 key, u32 uid) { return find_slot(t, room, SLOTW[k], key, uid); }
__device__ __forceinline__ bool deposit_site(u32* t, int k, u64 s, int r) { return deposit_slot(t, SLOTW[k], s, r); }
__device__ __forceinline__ bool make_site(u32* t, u32 room, int k, u64 key, u32 uid, int r, int* delta, const Contacts* cs) {
    return make_slot(t, room, SLOTW[k], RING[k], key, uid, r, delta, cs);
}

// The row's own charge of a stream on ring k (`Cycle`).
__device__ __forceinline__ u32* cycle_of(const Cycle& cy, int k, u64 stream) { return cy.t[k] + ((stream * (u64)SLOTW[k]) << cy.room); }

// A contact's site in the row's own charge, its counts added to `cn` (the ring's `m`); where the stores hold none, its slot is
// counted past the stores' room (`2^room_k` and its slot in the row's table), so the place reads it as held.
__device__ __forceinline__ void cycle_read(const Cycle& cy, int k, u64 stream, u32 room_k, u64 key, u32 uid, int m, u32* cn, int* slot) {
    if (!cy.on) return;
    const u32* t = cycle_of(cy, k, stream);
    const int f = find_site(t, cy.room, k, key, uid);
    if (f < 0) return;
    for (int r = 0; r < m; r++) cn[r] += count_of(t + (u64)f * SLOTW[k], r);
    if (*slot < 0) *slot = (1 << room_k) + f;
}

// The arrived unit's residue `r` deposited at a contact's site in the row's own charge, the site founded there where it stands nowhere.
__device__ __forceinline__ void cycle_charge(const Cycle& cy, int k, u64 stream, u64 key, u32 uid, int r) {
    u32* t = cycle_of(cy, k, stream);
    const int f = find_site(t, cy.room, k, key, uid);
    if (f >= 0)
        deposit_slot(t, SLOTW[k], (u64)f, r);
    else
        make_slot(t, cy.room, SLOTW[k], RING[k], key, uid, r, nullptr);
}

// A row starts: the stream's own charge is released whole.
__device__ __forceinline__ void cycle_clear(const Cycle& cy, u64 stream, int lane) {
    if (!cy.on) return;
    for (int k = 0; k < DIGITS; k++) {
        u32* t = cycle_of(cy, k, stream);
        const u64 n = (u64)SLOTW[k] << cy.room;
        for (u64 i = lane; i < n; i += 32) t[i] = 0;
    }
    __syncwarp();
}

// The delay rings and the closure of a warp's stream (level.rs `History`, `push`, `locked`): each lane holds the rings of lengths
// lane + 1 + 32 i; lane 0 keeps the closure.
struct Delays {
    u64 open;
    u64 closed[5];
    u64 names[5];
    u64 iname;
    i64 news0;
    i64 news1;
    u32 t;
    u32 since;
    u32 ibits;
    u32 closed_now;
    u32 first;
    u32 pad;
    unsigned char ring[DELAYS];
    unsigned char charge[DELAYS];
};

__device__ __forceinline__ u64 open_word(const Delays* d) {
    return d->t == 0 ? d->open : mix(d->open, (u64)d->ring[(d->t - 1) % DELAYS] + 1);
}

// A navigator (level.rs `Navigator`), kept place by place for each contact a lane holds: [0] the trigger's last arrival, [1] the
// anchor it was set at, [2] the anchor unit's last arrival, each a place in the stream's count (`Delays::t`), NAV_NONE for none.
#define NAV_NONE 0xFFFFFFFFu
// a navigator's word holds its trigger, its anchor and its direction an octet apart (level.rs `Navigator::code`)
#define OCTET 8
#define NAV_WORDS 3
// The unit `u` arrives at place `p`: a trigger sets the navigator at the anchor's last arrival before it (at its own place where
// the anchor is the trigger and it walks back); the anchor's last arrival moves after.
__device__ __forceinline__ void nav_push(u32* st, u32 code, u32 u, u32 p) {
    if (!code) return;
    const u32 T = code & 0xFF, A = (code >> OCTET) & 0xFF;
    const bool back = (code >> (2 * OCTET)) & 1;
    if (u == T) {
        st[1] = (back && A == T) ? p : st[2];
        st[0] = p;
    }
    if (u == A) st[2] = p;
}
// At a section's start (or a passage's): the navigator replayed over the delay rings' window, as its pushes would have left it;
// what lay before the window is past its reach either way.
__device__ __forceinline__ void nav_set(u32* st, u32 code, const Delays* d) {
    st[0] = st[1] = st[2] = NAV_NONE;
    if (!code) return;
    const u32 t = d->t, reach = min(t, (u32)DELAYS);
    for (u32 k = reach; k >= 1; k--) nav_push(st, code, d->ring[(t - k) % DELAYS], t - k);
}
// The unit the navigator stands on at the stream's next place, or -1 where its trigger, its anchor or its place lies past reach.
__device__ __forceinline__ int nav_unit(const u32* st, u32 code, const Delays* d) {
    if (!code) return -1;
    const bool back = (code >> (2 * OCTET)) & 1;
    const u32 t = d->t, pt = st[0], an = st[1];
    if (pt == NAV_NONE || an == NAV_NONE || t - pt > DELAYS || t - an > DELAYS) return -1;
    const u32 steps = t - pt;
    if (back && an < steps) return -1;
    const u32 pos = back ? an - steps : an + steps;
    if (pos >= t || t - pos > DELAYS) return -1;
    return d->ring[pos % DELAYS];
}

// The units a contact's navigators stand on, from the bank's (`units`, -1 where a navigator stands on nothing): its first, or -1
// where it reads none or one it reads stands on nothing; its second, or -2 where it reads one navigator.
__device__ __forceinline__ void nav_units(u32 slots, const int* units, int* n1, int* n2) {
    const int s1 = (int)(slots & 0xFF) - 1, s2 = (int)((slots >> OCTET) & 0xFF) - 1;
    *n1 = s1 >= 0 ? units[s1] : -1;
    *n2 = s2 >= 0 ? units[s2] : -2;
    if (s2 >= 0 && *n2 < 0) *n1 = -1;
}

__device__ __forceinline__ u64 contact_hash(u64 seed, u32 mask, const u32* hist, u32 lock, const Delays* d, int nav, int nav2) {
    u64 h = seed;
    u32 m = mask & ~(COPY | UNIT1 | UNIT2 | OPENU | INTENT | NAME1 | NAME2 | NAV);
    while (m) {
        int b = __ffs(m) - 1;
        m &= m - 1;
        u32 x = (hist[b / DIGITS] >> (8 * (b % DIGITS))) & 0xFF;
        h = mix(h, (u64)x + 1);
    }
    if (mask & COPY) h = mix(h, (u64)lock + 1);
    if (mask & UNIT1) h = mix(h, d->closed[0] ^ 0x11ull);
    if (mask & UNIT2) h = mix(h, d->closed[1] ^ 0x22ull);
    if (mask & OPENU) h = mix(h, open_word(d) ^ 0x33ull);
    if (mask & INTENT) h = mix(h, mix(d->iname, (((u64)min(d->since, 15u) << 4) | (u64)d->ibits) + 0x55));
    if (mask & NAME1) h = mix(h, d->names[0] ^ 0x66ull);
    if (mask & NAME2) h = mix(h, d->names[1] ^ 0x77ull);
    if (mask & NAV) h = mix(h, ((u64)nav + 1) ^ 0x99);
    if ((mask & NAV) && nav2 >= 0) h = mix(h, ((u64)nav2 + 1) ^ 0xAA);
    return h;
}

// The locked ring: the most charge, the nearest on a tie. Returns (unit << 8 | octave) + (1 << 16) when locked, else 0.
__device__ __forceinline__ u32 lock_of(const Delays* d, int lane) {
    u32 best = 0, n = 0;
    for (int i = 0; i < DELAYS / 32; i++) {
        u32 len = lane + 1 + 32 * i, c = d->charge[len - 1];
        if (c > best) { best = c; n = len; }
    }
    for (int o = 16; o > 0; o >>= 1) {
        u32 b2 = __shfl_xor_sync(0xffffffffu, best, o), n2 = __shfl_xor_sync(0xffffffffu, n, o);
        if (b2 > best || (b2 == best && b2 > 0 && n2 < n)) { best = b2; n = n2; }
    }
    if (best == 0) return 0;
    u32 unit = d->ring[(d->t - n) % DELAYS];
    u32 oct = min(31 - __clz(best), 5);
    return (1u << 16) | (unit << 8) | oct;
}

__device__ __forceinline__ void push_delays(Delays* d, int lane, u32 u, i64 news) {
    const u32 t = d->t;
    for (int i = 0; i < DELAYS / 32; i++) {
        u32 len = lane + 1 + 32 * i;
        unsigned char c = d->charge[len - 1];
        d->charge[len - 1] = (len <= t && d->ring[(t - len) % DELAYS] == u) ? (unsigned char)min((u32)c + 1, 255u) : 0;
    }
    __syncwarp();
    if (lane == 0) {
        d->closed_now = 0;
        if (t >= 1) {
            u64 before = (u64)d->ring[(t - 1) % DELAYS] + 1;
            if (t >= 2 && d->since >= 1 && d->news0 > d->news1 && d->news0 >= news) {
                for (int i = 4; i > 0; i--) d->closed[i] = d->closed[i - 1];
                d->closed[0] = d->open;
                d->closed_now = 1;
                d->first = d->ring[(t - 1) % DELAYS];
                d->open = mix(UNIT_SEED, before);
                d->since = 1;
            } else {
                d->open = mix(d->open, before);
                d->since += 1;
            }
        }
        d->news1 = d->news0;
        d->news0 = news;
        d->ring[t % DELAYS] = (unsigned char)u;
        d->t = t + 1;
    }
    __syncwarp();
}

__device__ __forceinline__ void reset_delays(Delays* d, int lane) {
    for (int i = lane; i < DELAYS; i += 32) d->charge[i] = 0;
    if (lane == 0) {
        d->t = 0;
        d->since = 0;
        d->news0 = d->news1 = 0;
        d->open = UNIT_SEED;
        for (int i = 0; i < 5; i++) d->closed[i] = d->names[i] = 0;
        d->closed_now = 0;
        d->first = 0;
        d->iname = 0;
        d->ibits = 15;
    }
    __syncwarp();
}

__device__ __forceinline__ void load_delays(Delays* d, const Delays* g, int lane) {
    for (int i = lane; i < DELAYS; i += 32) {
        d->ring[i] = g->ring[i];
        d->charge[i] = g->charge[i];
    }
    if (lane == 0) {
        d->t = g->t;
        d->since = g->since;
        d->news0 = g->news0;
        d->news1 = g->news1;
        d->open = g->open;
        for (int i = 0; i < 5; i++) {
            d->closed[i] = g->closed[i];
            d->names[i] = g->names[i];
        }
        d->closed_now = g->closed_now;
        d->first = g->first;
        d->iname = g->iname;
        d->ibits = g->ibits;
    }
    __syncwarp();
}

__device__ __forceinline__ void store_delays(Delays* g, const Delays* d, int lane) {
    __syncwarp();
    for (int i = lane; i < DELAYS; i += 32) {
        g->ring[i] = d->ring[i];
        g->charge[i] = d->charge[i];
    }
    if (lane == 0) {
        g->t = d->t;
        g->since = d->since;
        g->news0 = d->news0;
        g->news1 = d->news1;
        g->open = d->open;
        for (int i = 0; i < 5; i++) {
            g->closed[i] = d->closed[i];
            g->names[i] = d->names[i];
        }
        g->closed_now = d->closed_now;
        g->first = d->first;
        g->iname = d->iname;
        g->ibits = d->ibits;
    }
}

// Level 1 (upper.rs): its stores, a ring each, and its contacts, each reading the particles `order` behind.
struct Tables1 {
    u32* t[D1];
    u32* f[3];
    u32 room;
    u32 by_futures;
};

__device__ __forceinline__ u64 future_key(u64 spelling, u64 pre, int k) {
    return mix(mix(spelling, 0x1F83D9ABFB41BD6Bull), mix(pre, (u64)k + 277));
}

// The particle `spelling` was followed by a particle that opened with `first` (upper.rs `Upper::charge_future`). One lane charges.
__device__ __noinline__ void charge_future(const Tables1& t1, u64 spelling, u32 first) {
    const int d[3] = {(int)(first % 5), (int)(first % 7), (int)(first % 9)};
    u64 pre = 0x5151;
    for (int k = 0; k < 3; k++) {
        u64 key = future_key(spelling, pre, k);
        int s = find_slot(t1.f[k], t1.room, SLOTW[k], key, FUTURE_UID);
        if (s >= 0) deposit_slot(t1.f[k], SLOTW[k], (u64)s, d[k]);
        else make_slot(t1.f[k], t1.room, SLOTW[k], RING[k], key, FUTURE_UID, d[k], nullptr);
        pre = mix(pre, (u64)d[k] + 1);
    }
}

// A particle's name by its future (upper.rs `Upper::name_of`): the octet its future store releases ring by ring.
__device__ __noinline__ u64 name_of(const Tables1& t1, u64 spelling, const unsigned char* octet_of) {
    int d[3];
    u64 pre = 0x5151;
    for (int k = 0; k < 3; k++) {
        int s = find_slot(t1.f[k], t1.room, SLOTW[k], future_key(spelling, pre, k), FUTURE_UID);
        if (s < 0) return UNKNOWN;
        const u32* sl = t1.f[k] + (u64)s * SLOTW[k];
        int r = 0;
        u32 best = count_of(sl, 0);
        for (int q = 1; q < RING[k]; q++) {
            u32 c = count_of(sl, q);
            if (c > best) { best = c; r = q; }
        }
        d[k] = r;
        pre = mix(pre, (u64)r + 1);
    }
    u32 b = octet_of[(d[0] * 7 + d[1]) * 9 + d[2]];
    u64 o = b == 255 && !((d[0] == 255 % 5) && (d[1] == 255 % 7) && (d[2] == 255 % 9)) ? 0x1FFull : (u64)b;
    return mix(0x7137449FD1E2A5C3ull, o);
}

struct Contacts1 {
    u32 uid[MAXC1];
    u32 order[MAXC1];
    u64 seed[MAXC1];
    u32 n;
};

__device__ __forceinline__ u64 word_name(const int* d) {
    u64 h = 0x3C6EF372FE94F82Bull;
    for (int j = 0; j < D1; j++) h = mix(h, (u64)d[j] + 1);
    return h;
}

// One pass of level 1's face over the next particle's word (upper.rs `Upper::pass`): `ctx` the particles behind it, newest first.
// With `target` each ring is read at the target's site (and stepped and charged where `learn`), else each releases its most likely
// site into `released`. Returns the word's code. Lane q < n holds contact q; the block's warps share its exponents.
__device__ __noinline__ i64 upper_pass(const Tables1& t1, const Contacts1* c1, int* w1, u64* g1, const u64* ctx, const int* target, bool learn,
                          int* released, const u64* LG, const u64* EX, int lane) {
    const int n = (int)c1->n;
    u64 key = 0;
    if (lane < n) {
        key = c1->seed[lane];
        for (u32 i = 0; i < c1->order[lane]; i++) key = mix(key, ctx[i] ^ 0x77ull);
    }
    u64 pre = 0x2545F4914F6CDD1Dull;
    i64 news = 0;
    for (int j = 0; j < D1; j++) {
        const int m = RING1[j];
        const u32 open = (1u << m) - 1;
        i64 ell[16], zp[16];
        for (int r = 0; r < 16; r++) zp[r] = 0;
        int slot = -1, bk = 0;
        u64 kj = 0;
        if (lane < n) {
            kj = mix(key, mix(pre, (u64)j + 177));
            slot = find_slot(t1.t[j], t1.room, SLOTW1[j], kj, c1->uid[lane]);
            if (slot >= 0) {
                const u32* sl = t1.t[j] + (u64)slot * SLOTW1[j];
                u32 cnt[16], tot = 0;
                for (int r = 0; r < m; r++) {
                    cnt[r] = count_of(sl, r);
                    tot += cnt[r];
                }
                i64 lt = lgq((u64)(PRIOR * tot + m), LG);
                for (int r = 0; r < m; r++) ell[r] = lgq((u64)(PRIOR * cnt[r] + 1), LG) - lt;
                bk = bucketq(tot);
                i64 w = w1[(lane * D1 + j) * BUCKETS + bk];
                for (int r = 0; r < m; r++) zp[r] = w * ell[r];
            }
        }
        i64 z[16];
        u64 e[16];
        for (int r = 0; r < m; r++) z[r] = wsum(zp[r]) >> FB;
        u64 s = face(z, m, open, e, EX);
        int d = 0;
        if (target) {
            d = target[j];
        } else {
            for (int r = 1; r < m; r++)
                if (e[r] > e[d]) d = r;
        }
        news += codeq(s, e[d], LG);
        if (learn && lane < n) {
            if (slot >= 0) {
                i64 g = 0;
                for (int r = 0; r < m; r++) g += ((r == d ? (1ll << FB) : 0) - (i64)((e[r] << FB) / s)) * ell[r];
                const int wi = (lane * D1 + j) * BUCKETS + bk;
                step_exponent(&w1[wi], &g1[wi], g >> FB);
                deposit_slot(t1.t[j], SLOTW1[j], (u64)slot, d);
            } else {
                make_slot(t1.t[j], t1.room, SLOTW1[j], m, kj, c1->uid[lane], d, nullptr);
            }
        }
        released[j] = d;
        pre = mix(pre, (u64)d + 1);
    }
    return news;
}

// A particle closed (upper.rs `Upper::close`): level 1 reads it against the particles before it, steps and charges where `learn`,
// then gives the particle now open, whose name and code level 0 reads. Returns the closed particle's code at level 1.
__device__ __noinline__ i64 upper_close(Delays* dw, const Tables1& t1, const Contacts1* c1, int* w1, u64* g1, bool learn, const u64* LG,
                           const u64* EX, const unsigned char* octet_of, int lane) {
    if (lane == 0) {
        if (learn && t1.by_futures) charge_future(t1, dw->closed[0], dw->first);
        for (int i = 4; i > 0; i--) dw->names[i] = dw->names[i - 1];
        dw->names[0] = t1.by_futures ? name_of(t1, dw->closed[0], octet_of) : dw->closed[0];
    }
    __syncwarp();
    int target[D1], word[D1];
    for (int j = 0; j < D1; j++) target[j] = (int)(dw->names[0] % (u64)RING1[j]);
    i64 news = upper_pass(t1, c1, w1, g1, dw->names + 1, target, learn, word, LG, EX, lane);
    i64 bits = upper_pass(t1, c1, w1, g1, dw->names, nullptr, false, word, LG, EX, lane);
    __syncwarp();
    if (lane == 0) {
        dw->iname = word_name(word);
        dw->ibits = (u32)min(max(bits >> FB, 0ll), 15ll);
    }
    __syncwarp();
    return news;
}

// One section: warp w of block b reads stream b * warps + w, `places` units of `in` (low octet: the unit; bit 8: a passage starts
// here, the units behind are forgotten; bit 15: no unit, the place is passed over). `learn` deposits and steps; else the standing
// face reads alone. Each place's news is written to `code`.
extern "C" __global__ void __launch_bounds__(768, 1) level_section(const unsigned short* __restrict__ in, u32 places, u32* hist_all, Delays* dl, Tables tab,
                                         const Contacts* __restrict__ cs_g, const int* __restrict__ w0, const u64* __restrict__ h0,
                                         int* out_w, u64* out_h, i64* out_save, i64* out_loo, int* code, const u64* __restrict__ LG_g,
                                         const u64* __restrict__ EX_g, const unsigned short* __restrict__ open2, u32 learn,
                                         Tables1 t1, const Contacts1* __restrict__ c1, const int* __restrict__ w10,
                                         const u64* __restrict__ g10, int* out_w1, u64* out_g1, i64* out_news1,
                                         const unsigned char* __restrict__ octet_of, u32* out_trace, unsigned long long* out_flow,
                                         unsigned long long* out_cycles, int* census_delta, const i64* __restrict__ p0, i64* out_p, Leak leak, long long* out_gp, Cycle cy) {
    // the warps' clock cycles by phase (main.rs TRACE `cycles`): the contacts' keys, the sites' lookups, the face and its steps,
    // the deposits, and the rest of a place (its rings behind, its closure)
    __shared__ unsigned long long scyc[5];
    __shared__ u32 strace[TRACE_W];
    // the flow of charge (transport's five), then the stores' turnover: the sites halved at their fill and the sites displaced
    __shared__ unsigned long long sflow[7];
    // the opening's mass: the section's covector by its logarithm and its square, a ring each (level.rs `g_sum`, `g_sq`)
    __shared__ long long sgp[DIGITS];
    __shared__ unsigned long long sgq[DIGITS];
    __shared__ unsigned long long sgc[DIGITS][3];
    __shared__ int sw[NWF];
    __shared__ u64 sh[NWF];
    __shared__ i64 ssave[MAXC], sloo[MAXC];
    __shared__ u32 shist[32][LAGS];
    __shared__ int sw1[NW1];
    __shared__ u64 sg1[NW1];
    __shared__ i64 snews1[2];
    // the contacts and the logarithm's and power's tables, read at every place by every lane, held in the block's shared memory
    __shared__ Contacts scs;
    __shared__ u64 LG[TABN], EX[TABN];
    extern __shared__ unsigned char dyn[];
    Delays* sdl = (Delays*)dyn;
    const int lane = threadIdx.x & 31, warp = threadIdx.x >> 5, warps = blockDim.x >> 5;
    for (int i = threadIdx.x; i < (int)(sizeof(Contacts) / sizeof(u32)); i += blockDim.x) ((u32*)&scs)[i] = ((const u32*)cs_g)[i];
    for (int i = threadIdx.x; i < TABN; i += blockDim.x) {
        LG[i] = LG_g[i];
        EX[i] = EX_g[i];
    }
    const Contacts* cs = &scs;
    // each exponent's charge (where the step is the collision), after the warps' delay rings and navigator banks in the dynamic
    // shared memory; its mass is `sh`
    i64* sp = (i64*)(dyn + warps * (sizeof(Delays) + NAVS * (NAV_WORDS + 1) * sizeof(u32)));
    // each warp's row of the opening's coefficients (`plearn`), after the charges
    int* skap = (int*)(sp + NWF);
    for (int i = threadIdx.x; i < NWF; i += blockDim.x) {
        sw[i] = w0[i];
        sh[i] = h0[i];
        sp[i] = p0[i];
    }
    for (int i = threadIdx.x; i < NW1; i += blockDim.x) {
        sw1[i] = w10[i];
        sg1[i] = g10[i];
    }
    if (threadIdx.x < 2) snews1[threadIdx.x] = 0;
    for (int i = threadIdx.x; i < MAXC; i += blockDim.x) ssave[i] = sloo[i] = 0;
    for (int i = threadIdx.x; i < TRACE_W; i += blockDim.x) strace[i] = 0;
    if (threadIdx.x < 5) scyc[threadIdx.x] = 0;
    if (threadIdx.x < 7) sflow[threadIdx.x] = 0;
    if (threadIdx.x < DIGITS) sgp[threadIdx.x] = sgq[threadIdx.x] = sgc[threadIdx.x][0] = sgc[threadIdx.x][1] = sgc[threadIdx.x][2] = 0;
    unsigned long long cyc[5] = {0, 0, 0, 0, 0};
    const u64 stream = (u64)blockIdx.x * warps + warp;
    if (lane < LAGS) shist[warp][lane] = hist_all[stream * LAGS + lane];
    Delays* dw = &sdl[warp];
    load_delays(dw, dl + stream, lane);
    __syncthreads();
    const u32 nc = cs->n;
    u32* hist = shist[warp];
    // the navigators of the warp's contacts, after the delay rings in the dynamic shared memory
    u32* snw = (u32*)(dyn + warps * sizeof(Delays)) + warp * NAVS * (NAV_WORDS + 1);
    int* sun = (int*)(snw + NAVS * NAV_WORDS);
    if (lane < NAVS) nav_set(snw + lane * NAV_WORDS, cs->navs[lane], dw);
    __syncwarp();
    for (u32 j = 0; j < places; j++) {
        const unsigned short x = in[stream * places + j];
        // the shared clock: this place's readings leaked to the section's end (level.rs `Level::place`)
        const u64 lf = leak.on ? lambda_of(leak, places - j) : 0;
        if (x & NONE) {  // no unit here (a stream shorter than the section)
            if (lane == 0) code[stream * places + j] = 0;
            continue;
        }
        if (x & START) {
            if (lane < LAGS) hist[lane] = 0xFFFFFFu;
            reset_delays(dw, lane);
            if (lane < NAVS) nav_set(snw + lane * NAV_WORDS, cs->navs[lane], dw);
            if (!learn) cycle_clear(cy, stream, lane);
        }
        long long ck = clock64();
        const u32 u = x & 0xFF;
        const int dg[3] = {(int)(u % 5), (int)(u % 7), (int)(u % 9)};
        const bool measure = cs->whole || j >= places / 2, loo = (j & 3) == 0;
        const u32 lk = lock_of(dw, lane);
        u64 hr[2];
        bool act[2];
        // the bank's units at this place, a lane each, read by every contact that reads them (none where the bank is empty)
        if (cs->navs[0]) {
            if (lane < NAVS) sun[lane] = nav_unit(snw + lane * NAV_WORDS, cs->navs[lane], dw);
            __syncwarp();
        }
        for (int q = 0; q < 2; q++) {
            int c = lane + 32 * q;
            int nv = -1, nv2 = -2;
            if (c < (int)nc) nav_units(cs->nslot[c], sun, &nv, &nv2);
            act[q] = c < (int)nc && (learn || cs->standing[c]) && (!(cs->mask[c] & COPY) || lk) && (!(cs->mask[c] & NAV) || nv >= 0);
            hr[q] = act[q] ? contact_hash(cs->seed[c], cs->mask[c], hist, lk & 0xFFFF, dw, nv, nv2) : 0;
        }
        i64 news = 0;
        u64 pre = 0x5151;
        {
            const long long now = clock64();
            cyc[0] += now - ck;
            ck = now;
        }
        // each ring's body compiled for its own ring (its sites' count `m` fixed), so every array a place keeps is indexed by a
        // constant and may stay in registers; the rings run in order, as the loop over them did
        auto ring = [&](auto kc) {
            constexpr int k = decltype(kc)::value;
            constexpr int m = k == 0 ? 5 : k == 1 ? 7 : 9;  // RING[k]
            const u32 open = k < 2 ? (1u << m) - 1 : open2[dg[0] * 7 + dg[1]];
            const int tk = dg[k];
            // a contact's log ratio on each site, under 2^22 in 2^-16 of a bit (its counts are under 2^16), held in 32 bits
            int ell[2][9];
            u32 cn[2][9];
            int slot[2], bk[2];
            u64 key[2];
            i64 zp[9];
            for (int r = 0; r < 9; r++) {
                zp[r] = ell[0][r] = ell[1][r] = 0;
                cn[0][r] = cn[1][r] = 0;
            }
            for (int q = 0; q < 2; q++) {
                int c = lane + 32 * q;
                slot[q] = -1;
                bk[q] = 0;
                if (!act[q]) continue;
                key[q] = mix(hr[q], mix(pre, (u64)k + 77));
                // the window's first slot read whole, head and counts at once (find_slot's first step): where the site stands
                // there, its counts come with the one read; else the window's other slots are read as find_slot reads them
                constexpr int sw_k = m / 2 + 2;  // SLOTW[k]: the head, then two counts a word
                const u64 s0 = key[q] & ((1ull << tab.room[k]) - 1);
                const u32* p0 = tab.t[k] + s0 * sw_k;
                u32 wd[sw_k];
                for (int i = 0; i < sw_k; i++) wd[i] = p0[i];
                const u32 head = site_head(key[q], cs->uid[c]);
                int s = (int)s0;
                if (wd[0] != head) {
                    s = -1;
                    for (int jj = 1; jj < WINDOW; jj++) {
                        const u64 sj = (key[q] + jj) & ((1ull << tab.room[k]) - 1);
                        if (tab.t[k][sj * sw_k] == head) {
                            s = (int)sj;
                            break;
                        }
                    }
                    if (s >= 0)
                        for (int i = 1; i < sw_k; i++) wd[i] = tab.t[k][(u64)s * sw_k + i];
                }
                slot[q] = s;
                u32 cnt[9];
                for (int r = 0; r < m; r++) cnt[r] = s >= 0 ? (wd[1 + r / 2] >> (16 * (r % 2))) & 0xFFFF : 0;  // count_of
                if (!learn) cycle_read(cy, k, stream, tab.room[k], key[q], cs->uid[c], m, cnt, &slot[q]);
                if (slot[q] >= 0) {
                    u32 tot = 0;
                    for (int r = 0; r < m; r++) tot += cnt[r];
                    i64 lt = lgq((u64)(PRIOR * tot + m), LG);
                    for (int r = 0; r < m; r++) {
                        ell[q][r] = (int)(lgq((u64)(PRIOR * cnt[r] + 1), LG) - lt);
                        cn[q][r] = cnt[r];
                    }
                    bk[q] = bucketq(tot);
                }
            }
            int pslot[2];
            u32 pcn[2][9];
            parent_open(cs, nc, lane, m, cs->popen[k], slot, cn, ell, LG, pslot, pcn);
            if (cs->gain) gains(cs, nc, lane, ell, slot);
            for (int q = 0; q < 2; q++) {
                int c = lane + 32 * q;
                if (slot[q] >= 0 && cs->standing[c]) {
                    i64 w = sw[(c * DIGITS + k) * BUCKETS + bk[q]];
                    for (int r = 0; r < m; r++) zp[r] += w * ell[q][r];
                }
            }
            {
                const long long now = clock64();
                cyc[1] += now - ck;
                ck = now;
            }
            // the place's reach on this ring: the sources of the deepest standing contact with a site; the face's exponent there
            int dep = 0;
            for (int q = 0; q < 2; q++) {
                int c = lane + 32 * q;
                if (slot[q] >= 0 && cs->standing[c]) dep = max(dep, __popc(cs->mask[c]));
            }
            const int reach_here = min(wmax(dep), REACH - 1);
            const int reach = cs->reach == 2 ? 0 : reach_here;
            {
                // the activity: this place's reach on the ring, and how many standing contacts hold it
                const int holding = __popc(__ballot_sync(0xffffffffu, slot[0] >= 0 && cs->standing[lane])) +
                                    __popc(__ballot_sync(0xffffffffu, slot[1] >= 0 && cs->standing[lane + 32]));
                if (lane == 0) {
                    atomicAdd(&strace[k * REACH + reach_here], 1u);
                    atomicAdd(&strace[DIGITS * REACH + k * (MAXC + 1) + holding], 1u);
                }
            }
            const bool on = cs->reach != 0;
            const int fi = NW + k * REACH + reach;
            const i64 f = sw[fi];
            i64 zraw[9], z[9];
            u64 e[9];
            for (int r = 0; r < m; r++) {
                zraw[r] = wsum(zp[r]);
                z[r] = on ? ((zraw[r] >> FB) * f) >> FB : zraw[r] >> FB;
            }
            u64 s = face(z, m, open, e, EX);
            i64 here = codeq(s, e[tk], LG);
            news += here;
            if (learn) {
                i64 t[9];
                const Recip rs = recip(s);
                for (int r = 0; r < m; r++) t[r] = (r == tk ? (1ll << FB) : 0) - (i64)quot(e[r] << FB, rs);
                // the opening's mass: the face's covector by ln G at this place (level.rs `place`). A standing parent-opened site
                // enters through its own term and, where `gain`, through each standing child's that holds the place, subtracted: its
                // coefficient is its exponent less its children's, gathered in the warp's own row of shared memory
                // the opening's mass read from the counts: each standing parent-opened site as it passes 16 and 64 counts
                // (level.rs `spread_read`)
                if (cs->pcount)
                    for (int q = 0; q < 2; q++) {
                        const int c = lane + 32 * q;
                        if (c >= (int)nc || !cs->standing[c] || slot[q] < 0 || pslot[q] < 0) continue;
                        u64 w = 0, wp = 0;
                        for (int r = 0; r < m; r++) {
                            w += cn[q][r];
                            wp += pcn[q][r];
                        }
                        if (w != 16 && w != 64) continue;
                        const u64 d = PRIOR * wp + m;
                        u64 x = 0;
                        for (int r = 0; r < m; r++) {
                            const u64 a = PRIOR * pcn[q][r] + 1;
                            const i64 df = (i64)cn[q][r] * (i64)d - (i64)w * (i64)a;
                            const u64 ad = (u64)(df < 0 ? -df : df);
                            x += ((ad * ad) << FB) / (w * w * d * a);
                        }
                        atomicAdd(&sgc[k][0], x / (u64)(m - 1));
                        atomicAdd(&sgc[k][1], (1ull << FB) / w);
                        atomicAdd(&sgc[k][2], 1ull << FB);
                    }
                if (cs->plearn) {
                    int* kap = skap + warp * MAXC;
                    i64 th[2];
                    for (int q = 0; q < 2; q++) {
                        const int c = lane + 32 * q;
                        th[q] = 0;
                        if (c < (int)nc && cs->standing[c] && slot[q] >= 0) {
                            const i64 w = sw[(c * DIGITS + k) * BUCKETS + bk[q]];
                            th[q] = on ? (w * f) >> FB : w;
                        }
                        kap[c] = (int)th[q];
                    }
                    __syncwarp();
                    if (cs->gain)
                        for (int q = 0; q < 2; q++) {
                            const int c = lane + 32 * q;
                            if (th[q] != 0 && pslot[q] >= 0) atomicSub(&kap[cs->refi[c]], (int)th[q]);
                        }
                    __syncwarp();
                    i64 acc = 0;
                    for (int q = 0; q < 2; q++) {
                        const int c = lane + 32 * q;
                        if (c >= (int)nc || !cs->standing[c] || slot[q] < 0 || pslot[q] < 0) continue;
                        u64 wp = 0;
                        for (int r = 0; r < m; r++) wp += pcn[q][r];
                        const u64 dp = PRIOR * wp + m;
                        const u64 gk = cs->popen[k];
                        i64 pi[9], mean = 0;
                        for (int r = 0; r < m; r++) {
                            const u64 a = gk * (PRIOR * pcn[q][r] + 1);
                            const u64 d = (((u64)cn[q][r] * dp) << FB) + a;
                            pi[r] = (i64)((a << FB) / (d ? d : 1));
                            mean += ((r == tk ? (1ll << FB) : 0) - t[r]) * pi[r];
                        }
                        mean >>= FB;
                        acc -= ((i64)kap[c] * (pi[tk] - mean)) >> FB;
                    }
                    const i64 gg = wsum(acc);
                    if (lane == 0) {
                        atomicAdd((unsigned long long*)&sgp[k], (unsigned long long)gg);
                        atomicAdd(&sgq[k], (unsigned long long)(gg * gg));
                    }
                    __syncwarp();
                }
                // founding's group credit (level.rs `group`, the formal record's §4k): the standing holders none of whose
                // descendants holds the place are its tips; a standing tip's credit at a place of leave-one-out, and a trial's at
                // such a place in the measured half, is the two-point Shapley share of what the tips save together (level.rs
                // `group_shares`); a trial takes no credit at the measured half's other places
                i64 gcr[2] = {0, 0};
                bool gon[2] = {false, false};
                if (cs->group && loo) {
                    auto rc = [&](const i64* zv) -> i64 {
                        i64 zz[9];
                        u64 ee[9];
                        for (int r = 0; r < m; r++) {
                            zz[r] = zv[r] >> FB;
                            if (on) zz[r] = (zz[r] * f) >> FB;
                        }
                        const u64 ss = face(zz, m, open, ee, EX);
                        return codeq(ss, ee[tk], LG);
                    };
                    // the warp's contacts as two halves of 32 lanes, a bit a contact: the standing holders, their ancestors, the tips
                    bool hq[2];
                    i64 wq[2];
                    u32 an[2] = {0, 0};
                    for (int q = 0; q < 2; q++) {
                        const int c = lane + 32 * q;
                        hq[q] = c < (int)nc && cs->standing[c] && slot[q] >= 0;
                        wq[q] = slot[q] >= 0 ? sw[(c * DIGITS + k) * BUCKETS + bk[q]] : 0;
                        if (hq[q])
                            for (u32 a = cs->refi[c]; a != 255u; a = cs->refi[a]) an[a / 32] |= 1u << (a % 32);
                    }
                    u32 hold[2], tips[2];
                    for (int h = 0; h < 2; h++) {
                        hold[h] = __ballot_sync(0xffffffffu, hq[h]);
                        tips[h] = hold[h] & ~wor(an[h]);
                    }
                    const int mt = __popc(tips[0]) + __popc(tips[1]);
                    const bool tq[2] = {((tips[0] >> lane) & 1) != 0, ((tips[1] >> lane) & 1) != 0};
                    // a contact's bit, and how many tips stand before it
                    auto bit = [](const u32* v, u32 c) { return ((v[c / 32] >> (c % 32)) & 1) != 0; };
                    i64 zn[9];
                    for (int r = 0; r < m; r++) {
                        i64 v = 0;
                        for (int q = 0; q < 2; q++)
                            if (tq[q]) v += wq[q] * ell[q][r];
                        zn[r] = zraw[r] - wsum(v);
                    }
                    // each standing tip's share, where two or more read the place (one tip's share is its saving left out)
                    if (mt >= 2) {
                        const i64 none = rc(zn);
                        i64 x[2] = {0, 0};
                        for (int q = 0; q < 2; q++)
                            if (tq[q]) {
                                i64 zl[9], za[9];
                                for (int r = 0; r < m; r++) {
                                    const i64 tv = wq[q] * ell[q][r];
                                    zl[r] = zraw[r] - tv;
                                    za[r] = zn[r] + tv;
                                }
                                x[q] = (rc(zl) - here) + (none - rc(za));
                            }
                        const i64 sx = wsum(x[0] + x[1]), jg = none - here;
                        i64 fl[2] = {0, 0};
                        for (int q = 0; q < 2; q++)
                            if (tq[q]) fl[q] = floordiv((i64)mt * x[q] + 2 * jg - sx, 2 * (i64)mt);
                        const i64 rem = jg - wsum(fl[0] + fl[1]);
                        for (int q = 0; q < 2; q++)
                            if (tq[q]) {
                                const int rank = q == 0 ? __popc(tips[0] & ((1u << lane) - 1)) : __popc(tips[0]) + __popc(tips[1] & ((1u << lane) - 1));
                                gcr[q] = fl[q] + (rank < rem ? 1 : 0);
                                gon[q] = true;
                            }
                    }
                    // the trials among the tips: each takes the place of its nearest holding ancestor where that is a tip, and its
                    // share is read on the face with it put in; the standing tips' terms are handed lane to lane
                    if (measure)
                        for (int q = 0; q < 2; q++) {
                            const int c = lane + 32 * q;
                            const bool tr = c < (int)nc && !cs->standing[c] && slot[q] >= 0;
                            if (!__any_sync(0xffffffffu, tr)) continue;
                            int a = -1;
                            if (tr) {
                                u32 jj = cs->refi[c];
                                while (jj != 255u && !bit(hold, jj)) jj = cs->refi[jj];
                                if (jj != 255u && bit(tips, jj)) a = (int)jj;
                            }
                            i64 znt[9], zat[9], za[9];
                            for (int r = 0; r < m; r++) {
                                const int src = a < 0 ? lane : (a % 32);
                                const i64 v0 = __shfl_sync(0xffffffffu, (long long)(wq[0] * ell[0][r]), src);
                                const i64 v1 = __shfl_sync(0xffffffffu, (long long)(wq[1] * ell[1][r]), src);
                                const i64 tva = a < 0 ? 0 : (a / 32 ? v1 : v0);
                                const i64 tvt = wq[q] * ell[q][r];
                                znt[r] = zn[r] + tva;
                                zat[r] = zraw[r] + tvt;
                                za[r] = znt[r] + tvt;
                            }
                            i64 here_t = 0, none = 0, x = 0, sx = 0, mm = 1;
                            if (tr) {
                                here_t = rc(zat);
                                none = rc(znt);
                                x = (here - here_t) + (none - rc(za));
                                sx = x;
                            }
                            for (int h = 0; h < 2; h++)
                                for (u32 rest = tips[h]; rest; rest &= rest - 1) {
                                    const int dl = __ffs(rest) - 1, d = dl + 32 * h;
                                    i64 tvd[9];
                                    for (int r = 0; r < m; r++) tvd[r] = __shfl_sync(0xffffffffu, (long long)(wq[h] * ell[h][r]), dl);
                                    if (tr && d != a) {
                                        i64 zl[9], zb[9];
                                        for (int r = 0; r < m; r++) {
                                            zl[r] = zat[r] - tvd[r];
                                            zb[r] = znt[r] + tvd[r];
                                        }
                                        sx += (rc(zl) - here_t) + (none - rc(zb));
                                        mm++;
                                    }
                                }
                            if (tr) {
                                gcr[q] = floordiv(mm * x + 2 * (none - here_t) - sx, 2 * mm);
                                gon[q] = true;
                            }
                        }
                }
                for (int q = 0; q < 2; q++) {
                    int c = lane + 32 * q;
                    if (slot[q] < 0) continue;
                    const int wi = (c * DIGITS + k) * BUCKETS + bk[q];
                    const i64 w = sw[wi];

                    i64 z2[9];
                    u64 e2[9];
                    i64 g = 0;
                    // the face without a standing contact (its leave-one-out, every fourth place) or with a contact on trial: one
                    // face read either way, the contact's own sum taken out or put in
                    const bool standing = cs->standing[c];
                    if (standing && gon[q]) {
                        atomicAdd((unsigned long long*)&sloo[c], (unsigned long long)gcr[q]);
                    } else if (!standing || (loo && w != 0)) {
                        const i64 wq = standing ? -w : w;
                        for (int r = 0; r < m; r++) {
                            z2[r] = (zraw[r] + wq * ell[q][r]) >> FB;
                            if (on) z2[r] = (z2[r] * f) >> FB;
                        }
                        const u64 s2 = face(z2, m, open, e2, EX);
                        const i64 c2 = codeq(s2, e2[tk], LG);
                        if (standing) {
                            atomicAdd((unsigned long long*)&sloo[c], (unsigned long long)(c2 - here));
                        } else {
                            if (measure && !cs->group) atomicAdd((unsigned long long*)&ssave[c], (unsigned long long)(here - c2));
                            if (gon[q]) atomicAdd((unsigned long long*)&ssave[c], (unsigned long long)gcr[q]);
                            const Recip rs2 = recip(s2);
                            for (int r = 0; r < m; r++) g += ((r == tk ? (1ll << FB) : 0) - (i64)quot(e2[r] << FB, rs2)) * ell[q][r];
                        }
                    }
                    if (standing)
                        for (int r = 0; r < m; r++) g += t[r] * ell[q][r];
                    const i64 gs = on ? ((g >> FB) * f) >> FB : g >> FB;
                    if (leak.on)
                        collide(&sw[wi], &sh[wi], &sp[wi], gs, lf, leak.ln2);
                    else
                        step_exponent(&sw[wi], &sh[wi], gs);
                }
                // the face's own exponent at this reach: its receipt moment over the contacts' sum (one lane steps it)
                if (on && lane == 0) {
                    i64 gf = 0;
                    for (int r = 0; r < m; r++) gf += t[r] * (zraw[r] >> FB);
                    if (leak.on)
                        collide(&sw[fi], &sh[fi], &sp[fi], gf >> FB, lf, leak.ln2);
                    else
                        if (cs->logface) step_ratio(&sw[fi], &sh[fi], gf >> FB);
                        else step_exponent(&sw[fi], &sh[fi], gf >> FB);
                }
                {
                    const long long now = clock64();
                    cyc[2] += now - ck;
                    ck = now;
                }
                // deposition at every store the place reached; a site not held is founded here
                if (cs->nodep) {
                } else if (!cs->transport) {
                    for (int q = 0; q < 2; q++) {
                        int c = lane + 32 * q;
                        if (!act[q]) continue;
                        if (slot[q] >= 0) {
                            if (deposit_site(tab.t[k], k, (u64)slot[q], tk)) atomicAdd(&sflow[5], 1ull);
                            // the site's stamp: a byte store, every writer in a lap writing the same lap (level.rs `Sites::stamp`)
                            if (cs->fade) ((unsigned char*)(tab.t[k] + (u64)slot[q] * SLOTW[k] + SLOTW[k] - 1))[3] = (unsigned char)cs->lap;
                        } else if (make_site(tab.t[k], tab.room[k], k, key[q], cs->uid[c], tk, census_delta, cs)) {
                            atomicAdd(&sflow[6], 1ull);
                        }
                    }
                } else {
                    // transport (level.rs `place`): the sites held deposit, what a fill releases passes to the extended contact's
                    // site, and a site founded here is seeded from that site's counts before this place, an eighth, taken from it
                    int pslot[2];
                    u32 pcn[2][9];
                    parents(cs, nc, lane, slot, cn, pslot, pcn);
                    u32 rel[2][9];
                    bool fell[2] = {false, false};
                    for (int q = 0; q < 2; q++) {
                        if (!act[q] || slot[q] < 0) continue;
                        fell[q] = deposit_released(tab.t[k], k, (u64)slot[q], tk, rel[q]);
                        atomicAdd(&sflow[0], 1ull);
                    }
                    __syncwarp();  // every lane's deposits stand before any release passes up (level.rs's order)
                    for (int q = 0; q < 2; q++) {
                        if (!fell[q]) continue;
                        u64 total = 0;
                        for (int r = 0; r < m; r++) total += rel[q][r];
                        if (pslot[q] >= 0) {
                            const u64 over = add_capped(tab.t[k], k, (u64)pslot[q], rel[q]);
                            atomicAdd(&sflow[1], (unsigned long long)(total - over));
                            atomicAdd(&sflow[3], (unsigned long long)over);
                        } else {
                            atomicAdd(&sflow[2], (unsigned long long)total);
                        }
                    }
                    __syncwarp();  // and every release stands before a site is founded and seeded
                    for (int q = 0; q < 2; q++) {
                        int c = lane + 32 * q;
                        if (!act[q] || slot[q] >= 0) continue;
                        bool fresh = false;
                        const int o = make_slot_open(tab.t[k], tab.room[k], k, key[q], cs->uid[c], &fresh, census_delta);
                        if (o < 0) continue;
                        if (fresh && pslot[q] >= 0) {
                            u32 want[9], got[9];
                            for (int r = 0; r < 9; r++) want[r] = r < m ? pcn[q][r] / PRIOR : 0;
                            take_counts(tab.t[k], k, (u64)pslot[q], want, got);
                            add_capped(tab.t[k], k, (u64)o, got);
                            u64 g = 0;
                            for (int r = 0; r < m; r++) g += got[r];
                            atomicAdd(&sflow[4], (unsigned long long)g);
                        }
                        deposit_site(tab.t[k], k, (u64)o, tk);
                        atomicAdd(&sflow[0], 1ull);
                    }
                }
            } else if (cy.on) {
                for (int q = 0; q < 2; q++)
                    if (act[q]) cycle_charge(cy, k, stream, key[q], cs->uid[lane + 32 * q], tk);
            }
            {
                const long long now = clock64();
                cyc[learn ? 3 : 2] += now - ck;
                ck = now;
            }
            pre = mix(pre, (u64)dg[k] + 1);
        };
        ring(RingK<0>{});
        ring(RingK<1>{});
        ring(RingK<2>{});
        if (lane == 0) code[stream * places + j] = (int)news;
        __syncwarp();
        if (lane == 0) {
            for (int l = LAGS - 1; l > 0; l--) hist[l] = hist[l - 1];
            hist[0] = pack_digits((u32)dg[0], (u32)dg[1], (u32)dg[2]);
        }
        // the tension each unit leaves behind: the place's news, in whole bits, charged to each of the four units before it (the
        // landmarks the founding draws navigators at, main.rs `landmarks`)
        if (lane == 0 && news > 0)
            for (u32 l = 1; l <= 4 && l <= dw->t; l++) atomicAdd(&strace[TRACE_LM + dw->ring[(dw->t - l) % DELAYS]], (u32)(news >> FB));
        {
            const u32 tp = dw->t;
            if (lane < NAVS && cs->navs[0]) nav_push(snw + lane * NAV_WORDS, cs->navs[lane], u, tp);
        }
        push_delays(dw, lane, u, news);
        if (dw->closed_now && c1->n > 0) {
            i64 n1 = upper_close(dw, t1, c1, sw1, sg1, learn, LG, EX, octet_of, lane);
            if (lane == 0) {
                atomicAdd((unsigned long long*)&snews1[0], (unsigned long long)n1);
                atomicAdd((unsigned long long*)&snews1[1], 1ull);
            }
        }
        cyc[4] += clock64() - ck;
    }
    if (lane < LAGS) hist_all[stream * LAGS + lane] = hist[lane];
    store_delays(dl + stream, dw, lane);
    if (lane == 0)
        for (int i = 0; i < 5; i++) atomicAdd(&scyc[i], cyc[i]);
    __syncthreads();
    for (int i = threadIdx.x; i < NW1; i += blockDim.x) {
        out_w1[(u64)blockIdx.x * NW1 + i] = sw1[i];
        out_g1[(u64)blockIdx.x * NW1 + i] = sg1[i];
    }
    if (threadIdx.x < 2) out_news1[(u64)blockIdx.x * 2 + threadIdx.x] = snews1[threadIdx.x];
    for (int i = threadIdx.x; i < NWF; i += blockDim.x) {
        out_w[(u64)blockIdx.x * NWF + i] = sw[i];
        out_h[(u64)blockIdx.x * NWF + i] = sh[i];
        out_p[(u64)blockIdx.x * NWF + i] = sp[i];
    }
    for (int i = threadIdx.x; i < MAXC; i += blockDim.x) {
        out_save[(u64)blockIdx.x * MAXC + i] = ssave[i];
        out_loo[(u64)blockIdx.x * MAXC + i] = sloo[i];
    }
    for (int i = threadIdx.x; i < TRACE_W; i += blockDim.x) out_trace[(u64)blockIdx.x * TRACE_W + i] = strace[i];
    if (threadIdx.x < 7) out_flow[(u64)blockIdx.x * 7 + threadIdx.x] = sflow[threadIdx.x];
    if (threadIdx.x < DIGITS) {
        out_gp[(u64)blockIdx.x * 5 * DIGITS + threadIdx.x] = sgp[threadIdx.x];
        out_gp[(u64)blockIdx.x * 5 * DIGITS + DIGITS + threadIdx.x] = (long long)sgq[threadIdx.x];
        for (int i = 0; i < 3; i++) out_gp[(u64)blockIdx.x * 5 * DIGITS + (2 + i) * DIGITS + threadIdx.x] = (long long)sgc[threadIdx.x][i];
    }
    if (threadIdx.x < 5) out_cycles[(u64)blockIdx.x * 5 + threadIdx.x] = scyc[threadIdx.x];
}

// The slots each contact holds (level.rs `Sites::held`): `idx_of[uid]` the contact's index in the section's list (255: none), the counts
// summed into `out` a block at a time.
extern "C" __global__ void census(const u32* __restrict__ t, u64 slots, int sw, const unsigned char* __restrict__ idx_of,
                                  unsigned long long* out) {
    __shared__ unsigned long long h[MAXC];
    for (int i = threadIdx.x; i < MAXC; i += blockDim.x) h[i] = 0;
    __syncthreads();
    for (u64 s = (u64)blockIdx.x * blockDim.x + threadIdx.x; s < slots; s += (u64)gridDim.x * blockDim.x) {
        u32 head = t[s * sw];
        if (head != 0) {
            unsigned char i = __ldg(idx_of + (head & 0xFFFF));
            if (i < MAXC) atomicAdd(&h[i], 1ull);
        }
    }
    __syncthreads();
    for (int i = threadIdx.x; i < MAXC; i += blockDim.x)
        if (h[i]) atomicAdd(out + i, h[i]);
}

// Empty every slot whose contact is marked in `dead` (a bit per contact id), and count the slots that stay by contact (`idx_of`, as
// `census` reads them): the sweep that purges is the census the next laps' foundings move.
extern "C" __global__ void purge(u32* t, u64 slots, int k, const u32* __restrict__ dead, const unsigned char* __restrict__ idx_of,
                                 unsigned long long* out) {
    __shared__ unsigned long long hc[MAXC];
    for (int i = threadIdx.x; i < MAXC; i += blockDim.x) hc[i] = 0;
    __syncthreads();
    for (u64 s = (u64)blockIdx.x * blockDim.x + threadIdx.x; s < slots; s += (u64)gridDim.x * blockDim.x) {
        u32* sl = t + s * SLOTW[k];
        u32 h = sl[0];
        if (h != 0) {
            u32 uid = h & 0xFFFF;
            if ((dead[uid >> 5] >> (uid & 31)) & 1) {
                for (int w = 0; w < SLOTW[k]; w++) sl[w] = 0;
            } else {
                const unsigned char i = __ldg(idx_of + uid);
                if (i < MAXC) atomicAdd(&hc[i], 1ull);
            }
        }
    }
    __syncthreads();
    for (int i = threadIdx.x; i < MAXC; i += blockDim.x)
        if (hc[i]) atomicAdd(out + i, hc[i]);
}

// Writing: the same face run forward. Warp w continues stream w from the units behind it (`hist_all`, left there by a section that
// read its prompt), releasing `n` units: each ring's site drawn from the face given the sites already released, the unit named by
// its word (`octet_of`, 315 words, 255 where a word names no octet), pushed behind, and written to `out`. Nothing is deposited.
extern "C" __global__ void __launch_bounds__(768, 1) level_release(u32* hist_all, Delays* dl, Tables tab, const Contacts* __restrict__ cs,
                                         const int* __restrict__ w0, const u64* __restrict__ LG, const u64* __restrict__ EX,
                                         const unsigned short* __restrict__ open2, const unsigned char* __restrict__ octet_of,
                                         u32 n, unsigned char* out, Tables1 t1, const Contacts1* __restrict__ c1,
                                         const int* __restrict__ w10, const u64* __restrict__ g10, Cycle cy, int* out_pick) {
    __shared__ u32 shist[32][LAGS];
    __shared__ int sw1[NW1];
    __shared__ u64 sg1[NW1];
    extern __shared__ unsigned char dyn[];
    Delays* sdl = (Delays*)dyn;
    const int lane = threadIdx.x & 31, warp = threadIdx.x >> 5, warps = blockDim.x >> 5;
    for (int i = threadIdx.x; i < NW1; i += blockDim.x) {
        sw1[i] = w10[i];
        sg1[i] = g10[i];
    }
    __syncthreads();
    const u64 stream = (u64)blockIdx.x * warps + warp;
    u32* hist = shist[warp];
    if (lane < LAGS) hist[lane] = hist_all[stream * LAGS + lane];
    Delays* dw = &sdl[warp];
    load_delays(dw, dl + stream, lane);
    __syncwarp();
    // the writer's clocks (level.rs `Clocks`): one a ring, turned by its own step as its digit is released; stream s starts at turn s + 1
    u64 clk[DIGITS];
    for (int k = 0; k < DIGITS; k++) clk[k] = (stream + 1) * TURNS[k];
    const u32 nc = cs->n;
    u32* snw = (u32*)(dyn + warps * sizeof(Delays)) + warp * NAVS * (NAV_WORDS + 1);
    int* sun = (int*)(snw + NAVS * NAV_WORDS);
    if (lane < NAVS) nav_set(snw + lane * NAV_WORDS, cs->navs[lane], dw);
    __syncwarp();
    for (u32 j = 0; j < n; j++) {
        const u32 lk = lock_of(dw, lane);
        u64 hr[2];
        bool act[2];
        // the bank's units at this place, a lane each, read by every contact that reads them (none where the bank is empty)
        if (cs->navs[0]) {
            if (lane < NAVS) sun[lane] = nav_unit(snw + lane * NAV_WORDS, cs->navs[lane], dw);
            __syncwarp();
        }
        for (int q = 0; q < 2; q++) {
            int c = lane + 32 * q;
            int nv = -1, nv2 = -2;
            if (c < (int)nc) nav_units(cs->nslot[c], sun, &nv, &nv2);
            act[q] = c < (int)nc && cs->standing[c] && (!(cs->mask[c] & COPY) || lk) && (!(cs->mask[c] & NAV) || nv >= 0);
            hr[q] = act[q] ? contact_hash(cs->seed[c], cs->mask[c], hist, lk & 0xFFFF, dw, nv, nv2) : 0;
        }
        int dg[3] = {0, 0, 0};
        u64 pre = 0x5151;
        i64 drawn = 0;
        for (int k = 0; k < DIGITS; k++) {
            const int m = RING[k];
            const u32 open = k < 2 ? (1u << m) - 1 : open2[dg[0] * 7 + dg[1]];
            i64 zp[9], ell[2][9], wq[2];
            int slot[2];
            u32 cn[2][9];
            for (int r = 0; r < 9; r++) {
                zp[r] = ell[0][r] = ell[1][r] = 0;
                cn[0][r] = cn[1][r] = 0;
            }
            int dep = 0;
            u32 deepest = 0;
            u64 kq[2] = {0, 0};
            for (int q = 0; q < 2; q++) {
                int c = lane + 32 * q;
                slot[q] = -1;
                wq[q] = 0;
                if (!act[q]) continue;
                u64 key = mix(hr[q], mix(pre, (u64)k + 77));
                kq[q] = key;
                int s = find_site(tab.t[k], tab.room[k], k, key, cs->uid[c]);
                u32 tot = 0, cnt[9];
                for (int r = 0; r < m; r++) cnt[r] = s >= 0 ? count_of(tab.t[k] + (u64)s * SLOTW[k], r) : 0;
                slot[q] = s;
                cycle_read(cy, k, stream, tab.room[k], key, cs->uid[c], m, cnt, &slot[q]);
                if (slot[q] < 0) continue;
                // the deepest contact holding the place, the lowest index among equals (`release=owed`)
                deepest = max(deepest, ((u32)__popc(cs->mask[c]) << 8) | (u32)(255 - c));
                dep = max(dep, __popc(cs->mask[c]));
                for (int r = 0; r < m; r++) tot += cnt[r];
                i64 lt = lgq((u64)(PRIOR * tot + m), LG);
                wq[q] = w0[(c * DIGITS + k) * BUCKETS + bucketq(tot)];
                for (int r = 0; r < m; r++) {
                    ell[q][r] = lgq((u64)(PRIOR * cnt[r] + 1), LG) - lt;
                    cn[q][r] = cnt[r];
                }
            }
            int pslot[2];
            u32 pcn[2][9];
            parent_open(cs, nc, lane, m, cs->popen[k], slot, cn, ell, LG, pslot, pcn);
            if (cs->gain) gains(cs, nc, lane, ell, slot);
            for (int q = 0; q < 2; q++)
                if (slot[q] >= 0)
                    for (int r = 0; r < m; r++) zp[r] += wq[q] * ell[q][r];
            i64 z[9];
            u64 e[9];
            const int rr = min(wmax(dep), REACH - 1);
            const i64 f = w0[NW + k * REACH + (cs->reach == 2 ? 0 : rr)];
            for (int r = 0; r < m; r++) {
                z[r] = wsum(zp[r]) >> FB;
                if (cs->reach) z[r] = (z[r] * f) >> FB;
            }
            u64 s = face(z, m, open, e, EX);
            int pick = 0;
            if (cy.owed) {
                // the release by the balance owed at the row's site (level.rs `Level::owed_pick`): at the site of the deepest
                // contact holding the place, the row has released or read `n_r` of each residue over `N` visits; residue r is owed
                // `(N + 1) e_r / s - n_r`, and the most owed is released (the lowest residue among equals). No clock: the same state
                // writes the same, and a residue her face holds at `2^-b` is released at a site only past about `2^(b-1)` visits.
                deepest = __reduce_max_sync(0xffffffffu, deepest);
                const int cb = deepest ? 255 - (int)(deepest & 255) : -1;
                u32 nv[9];
                for (int r = 0; r < 9; r++) nv[r] = 0;
                if (cy.on && cb >= 0 && (cb & 31) == lane) {
                    const u32* t = cycle_of(cy, k, stream);
                    const int f = find_site(t, cy.room, k, kq[cb >> 5], cs->uid[cb]);
                    if (f >= 0)
                        for (int r = 0; r < m; r++) nv[r] = count_of(t + (u64)f * SLOTW[k], r);
                }
                u64 nn = 0;
                for (int r = 0; r < m; r++) {
                    nv[r] = __shfl_sync(0xffffffffu, nv[r], cb >= 0 ? (cb & 31) : 0);
                    nn += nv[r];
                }
                bool first = true;
                __int128 most = 0;
                for (int r = 0; r < m; r++) {
                    if (!((open >> r) & 1)) continue;
                    const __int128 ow = (__int128)(nn + 1) * (__int128)e[r] - (__int128)nv[r] * (__int128)s;
                    if (first || ow > most) {
                        most = ow;
                        pick = r;
                        first = false;
                    }
                }
            } else {
                clk[k] += TURNS[k];
                u64 x = __umul64hi(clk[k], s);
                for (int r = 0; r < m; r++) {
                    if ((open >> r) & 1) {
                        pick = r;
                        if (x < e[r]) break;
                        x -= e[r];
                    }
                }
            }
            dg[k] = pick;
            drawn += codeq(s, e[pick], LG);
            // where `out_pick` is given (main.rs `field=1`): on each ring the code of her release and of her face's most held digit,
            // at her own face, in 2^-16 of a bit
            if (out_pick && lane == 0) {
                u64 most = 0;
                for (int r = 0; r < m; r++)
                    if ((open >> r) & 1) most = max(most, e[r]);
                int* op = out_pick + ((stream * n + j) * DIGITS + k) * 2;
                op[0] = (int)codeq(s, e[pick], LG);
                op[1] = (int)codeq(s, most, LG);
            }
            // she reads her own release: it charges the row's own sites as an arrived unit would
            if (cy.on)
                for (int q = 0; q < 2; q++)
                    if (act[q]) cycle_charge(cy, k, stream, kq[q], cs->uid[lane + 32 * q], pick);
            pre = mix(pre, (u64)pick + 1);
        }
        unsigned char u = octet_of[(dg[0] * 7 + dg[1]) * 9 + dg[2]];
        if (lane == 0) out[stream * n + j] = u;
        __syncwarp();
        if (lane == 0) {
            for (int l = LAGS - 1; l > 0; l--) hist[l] = hist[l - 1];
            hist[0] = pack_digits(u % 5, u % 7, u % 9);
        }
        {
            const u32 tp = dw->t;
            if (lane < NAVS && cs->navs[0]) nav_push(snw + lane * NAV_WORDS, cs->navs[lane], u, tp);
        }
        push_delays(dw, lane, u, drawn);
        if (dw->closed_now && c1->n > 0) upper_close(dw, t1, c1, sw1, sg1, false, LG, EX, octet_of, lane);
    }
    if (lane < LAGS) hist_all[stream * LAGS + lane] = hist[lane];
    store_delays(dl + stream, dw, lane);
}

// The face of ring k after the digits chained into `pre`, over the standing contacts that hold the place (the writer's face, as
// level_release reads it): each open residue's mass in `e` and their sum returned; `dep` the sources of the deepest one there.
// The face's exponent on a ring from its holders' counts (the law `probe_face` reads, taken out so the field's ruler reads it again
// after one deposit of the arrived unit): each holder's code from its counts, opened at its parent's law, by gain, weighed and
// summed over the warp. Where `vq` is given it takes each of this lane's holders' push, its weighed term of the exponent unit by
// unit (zero where it holds no site), and `vs` their sum over the warp.
__device__ __forceinline__ void face_exponent(const Contacts* cs, const int* w0, const u64* LG, u32 nc, int lane, int k, int m,
                                              const int slot[2], u32 cn[2][9], int rr, i64 z[9], i64 (*vq)[9] = nullptr,
                                              i64* vs = nullptr) {
    i64 zp[9], ell[2][9], wq[2];
    for (int r = 0; r < 9; r++) zp[r] = ell[0][r] = ell[1][r] = 0;
    for (int q = 0; q < 2; q++) {
        const int c = lane + 32 * q;
        wq[q] = 0;
        if (slot[q] < 0) continue;
        u32 tot = 0;
        for (int r = 0; r < m; r++) tot += cn[q][r];
        const i64 lt = lgq((u64)(PRIOR * tot + m), LG);
        wq[q] = w0[(c * DIGITS + k) * BUCKETS + bucketq(tot)];
        for (int r = 0; r < m; r++) ell[q][r] = lgq((u64)(PRIOR * cn[q][r] + 1), LG) - lt;
    }
    int pslot[2];
    u32 pcn[2][9];
    parent_open(cs, nc, lane, m, cs->popen[k], slot, cn, ell, LG, pslot, pcn);
    if (cs->gain) gains(cs, nc, lane, ell, slot);
    for (int q = 0; q < 2; q++)
        if (slot[q] >= 0)
            for (int r = 0; r < m; r++) zp[r] += wq[q] * ell[q][r];
    if (vq)
        for (int q = 0; q < 2; q++)
            for (int r = 0; r < 9; r++) vq[q][r] = slot[q] >= 0 && r < m ? (wq[q] * ell[q][r]) >> FB : 0;
    const i64 f = w0[NW + k * REACH + (cs->reach == 2 ? 0 : rr)];
    for (int r = 0; r < m; r++) {
        z[r] = wsum(zp[r]) >> FB;
        if (vs) vs[r] = z[r];
        if (cs->reach) z[r] = (z[r] * f) >> FB;
    }
}

// The field's measures on a ring beyond the code (main.rs `field=1`), written where `fx` is given: [0] the place's tension, the push
// of its holders that cancels in their sum, `Σ_c |v_c|² − |Σ_c v_c|²` in the face's own measure over the open units, each push
// centred there (positive where the holders' pushes oppose, negative where they cohere; atlas `receiver.half-is-incoherence`,
// `receiver.two-receivers-meet-keep-heat`); [1] the flow, the code the arrived unit sheds when every holder takes one deposit of it
// (the port's flow beside the news, its effort: atlas `wave.emanation-infall-split`); [2] the loudness, the count the deepest holder
// has heard; [3], [4] this lane's two contacts' shares of the tension, `⟨v_c, v_c − Σ_d v_d⟩`. Squares in 2^-16 of a bit squared.
// Where `hflow` is given, each of this lane's holders' own flow is added to it: the code the arrived unit sheds when that holder alone
// takes one deposit of it (the motion's weight, main.rs `field=1`'s motion.tsv); where `slot_out` is given, this lane's holders' sites.
#define FX_WORDS 5
__device__ u64 probe_face(const Tables& tab, const Contacts* cs, const int* w0, const u64* LG, const u64* EX, u32 nc, int lane,
                          const u64 hr[2], const bool act[2], int k, u64 pre, u32 open, u64 e[9], int* dep_out,
                          u32* hold_out = nullptr, int* deep_out = nullptr, int unit = -1, i64* fx = nullptr, i64* hflow = nullptr,
                          int* slot_out = nullptr, const Cycle* cy = nullptr, u64 stream = 0) {
    const int m = RING[k];
    int slot[2];
    u32 cn[2][9];
    for (int r = 0; r < 9; r++) cn[0][r] = cn[1][r] = 0;
    int dep = 0;
    for (int q = 0; q < 2; q++) {
        int c = lane + 32 * q;
        slot[q] = -1;
        if (!act[q]) continue;
        u64 key = mix(hr[q], mix(pre, (u64)k + 77));
        int s = find_site(tab.t[k], tab.room[k], k, key, cs->uid[c]);
        if (s >= 0)
            for (int r = 0; r < m; r++) cn[q][r] = count_of(tab.t[k] + (u64)s * SLOTW[k], r);
        slot[q] = s;
        if (cy) cycle_read(*cy, k, stream, tab.room[k], key, cs->uid[c], m, cn[q], &slot[q]);
        if (slot[q] < 0) continue;
        dep = max(dep, __popc(cs->mask[c]));
    }
    if (slot_out) slot_out[0] = slot[0], slot_out[1] = slot[1];
    // the field's ruler (main.rs `field=1`): the contacts with a site here, a bit each, and the deepest of them (most sources, the
    // first in the level's order among equals)
    int mine = -1, mc = 64;
    for (int q = 0; q < 2; q++) {
        const int c = lane + 32 * q, p = __popc(cs->mask[c]);
        if (slot[q] >= 0 && (p > mine || (p == mine && c < mc))) mine = p, mc = c;
    }
    const int top = wmax(mine);
    const int dc = top < 0 ? -1 : -wmax(-(mine == top ? mc : 64));
    if (hold_out) {
        hold_out[0] = __ballot_sync(0xffffffffu, slot[0] >= 0);
        hold_out[1] = __ballot_sync(0xffffffffu, slot[1] >= 0);
        *deep_out = dc;
    }
    const int rr = min(wmax(dep), REACH - 1);
    i64 z[9], vq[2][9], vs[9];
    if (fx)
        face_exponent(cs, w0, LG, nc, lane, k, m, slot, cn, rr, z, vq, vs);
    else
        face_exponent(cs, w0, LG, nc, lane, k, m, slot, cn, rr, z);
    *dep_out = rr;
    const u64 s = face(z, m, open, e, EX);
    if (fx && unit >= 0) {
        // the tension: each push centred in the face's measure, then its square less its pairing with the sum
        i64 mq[9], vbar = 0, cq[2] = {0, 0};
        for (int r = 0; r < 9; r++) {
            mq[r] = r < m ? (i64)((e[r] << FB) / s) : 0;
            vbar += (mq[r] * vs[r]) >> FB;
        }
        for (int q = 0; q < 2; q++) {
            i64 cbar = 0;
            for (int r = 0; r < m; r++) cbar += (mq[r] * vq[q][r]) >> FB;
            for (int r = 0; r < m; r++) {
                const i64 d = vq[q][r] - cbar;
                cq[q] += (((mq[r] * d) >> FB) * (d - (vs[r] - vbar))) >> FB;
            }
            if (slot[q] < 0) cq[q] = 0;
        }
        // the flow
        u32 tq[2] = {0, 0}, cn2[2][9];
        for (int q = 0; q < 2; q++)
            for (int r = 0; r < 9; r++) {
                cn2[q][r] = cn[q][r];
                tq[q] += cn[q][r];
            }
        for (int q = 0; q < 2; q++)
            if (slot[q] >= 0 && cn2[q][unit] < 0xFFFFu) cn2[q][unit]++;
        i64 z2[9];
        u64 e2[9];
        face_exponent(cs, w0, LG, nc, lane, k, m, slot, cn2, rr, z2);
        const u64 s2 = face(z2, m, open, e2, EX);
        const int src = dc < 0 ? 0 : dc % 32;
        const u32 l0 = __shfl_sync(0xffffffffu, tq[0], src), l1 = __shfl_sync(0xffffffffu, tq[1], src);
        // each holder's own flow: the same deposit at that holder alone, every other holder as it stands
        if (hflow)
            for (int h = 0; h < 2; h++)
                for (u32 rest = __ballot_sync(0xffffffffu, slot[h] >= 0); rest; rest &= rest - 1) {
                    const int dl = __ffs(rest) - 1;
                    u32 cn3[2][9];
                    for (int q = 0; q < 2; q++)
                        for (int r = 0; r < 9; r++) cn3[q][r] = cn[q][r];
                    if (lane == dl && cn3[h][unit] < 0xFFFFu) cn3[h][unit]++;
                    i64 z3[9];
                    u64 e3[9];
                    face_exponent(cs, w0, LG, nc, lane, k, m, slot, cn3, rr, z3);
                    const u64 s3 = face(z3, m, open, e3, EX);
                    if (lane == dl) hflow[h] += codeq(s, e[unit], LG) - codeq(s3, e3[unit], LG);
                }
        fx[0] = wsum(cq[0] + cq[1]);
        fx[1] = codeq(s, e[unit], LG) - codeq(s2, e2[unit], LG);
        fx[2] = dc < 0 ? 0 : (dc < 32 ? l0 : l1);
        fx[3] = cq[0];
        fx[4] = cq[1];
    }
    return s;
}

// A probe of her rows with no deposit (main.rs `observe … probe=1`): at every place the arrived octet's code at the writer's face,
// the face's mass on the octets that are no text (past 0x7F, and control octets but tab, newline and return) over its whole word,
// in 2^-48, and the place's reach on the first ring. The rows' units then pass behind as the section's do.
extern "C" __global__ void __launch_bounds__(768, 1) level_probe(const unsigned short* __restrict__ in, u32 places, u32* hist_all,
                                         Delays* dl, Tables tab, const Contacts* __restrict__ cs, const int* __restrict__ w0,
                                         const u64* __restrict__ LG, const u64* __restrict__ EX,
                                         const unsigned short* __restrict__ open2, const unsigned char* __restrict__ octet_of,
                                         int* out_code, u64* out_foreign, unsigned char* out_reach, int* out_field,
                                         int* out_motion, Cycle cy) {
    __shared__ u32 shist[32][LAGS];
    extern __shared__ unsigned char dyn[];
    Delays* sdl = (Delays*)dyn;
    const int lane = threadIdx.x & 31, warp = threadIdx.x >> 5, warps = blockDim.x >> 5;
    const u64 stream = (u64)blockIdx.x * warps + warp;
    u32* hist = shist[warp];
    if (lane < LAGS) hist[lane] = hist_all[stream * LAGS + lane];
    Delays* dw = &sdl[warp];
    load_delays(dw, dl + stream, lane);
    __syncwarp();
    const u32 nc = cs->n;
    u32* snw = (u32*)(dyn + warps * sizeof(Delays)) + warp * NAVS * (NAV_WORDS + 1);
    int* sun = (int*)(snw + NAVS * NAV_WORDS);
    if (lane < NAVS) nav_set(snw + lane * NAV_WORDS, cs->navs[lane], dw);
    __syncwarp();
    for (u32 j = 0; j < places; j++) {
        const unsigned short x = in[stream * places + j];
        if (x & NONE) {
            if (lane == 0) {
                out_code[stream * places + j] = 0;
                out_foreign[stream * places + j] = 0;
                out_reach[stream * places + j] = 0;
                for (int k = 0; k < FIELD_WORDS; k++) out_field[(stream * places + j) * FIELD_WORDS + k] = 0;
            }
            if (out_motion)
                for (int q = 0; q < 2; q++) {
                    out_motion[(stream * places + j) * (2 * MAXC) + lane + 32 * q] = -1;
                    out_motion[(stream * places + j) * (2 * MAXC) + MAXC + lane + 32 * q] = 0;
                }
            continue;
        }
        if (x & START) {
            if (lane < LAGS) hist[lane] = 0xFFFFFFu;
            reset_delays(dw, lane);
            if (lane < NAVS) nav_set(snw + lane * NAV_WORDS, cs->navs[lane], dw);
            cycle_clear(cy, stream, lane);
            __syncwarp();
        }
        const u32 u = x & 0xFF;
        const u32 lk = lock_of(dw, lane);
        u64 hr[2];
        bool act[2];
        // the bank's units at this place, a lane each, read by every contact that reads them (none where the bank is empty)
        if (cs->navs[0]) {
            if (lane < NAVS) sun[lane] = nav_unit(snw + lane * NAV_WORDS, cs->navs[lane], dw);
            __syncwarp();
        }
        for (int q = 0; q < 2; q++) {
            int c = lane + 32 * q;
            int nv = -1, nv2 = -2;
            if (c < (int)nc) nav_units(cs->nslot[c], sun, &nv, &nv2);
            act[q] = c < (int)nc && cs->standing[c] && (!(cs->mask[c] & COPY) || lk) && (!(cs->mask[c] & NAV) || nv >= 0);
            hr[q] = act[q] ? contact_hash(cs->seed[c], cs->mask[c], hist, lk & 0xFFFF, dw, nv, nv2) : 0;
        }
        const int dg[3] = {(int)(u % 5), (int)(u % 7), (int)(u % 9)};
        // the arrived octet's code, ring by ring along its word
        i64 news = 0;
        u64 e0[9], e[9];
        int dep0 = 0, dep = 0;
        // the field: each ring's code and the face's own expected code (its entropy) there, along the arrived word, in 2^-16 of a bit;
        // the deepest contact with a site on the first ring, and every contact with one
        int fc[3], fh[3], deep = -1;
        u32 hold[2] = {0, 0};
        i64 fx[3][FX_WORDS];
        // the motion (where `out_motion` is given): each holder's site on the first ring and its own flow over the three rings
        i64 hf[2] = {0, 0};
        int s0q[2] = {-1, -1};
        i64* hfp = out_motion ? hf : nullptr;
        const Cycle* cyp = cy.on ? &cy : nullptr;
        const u64 s0 = probe_face(tab, cs, w0, LG, EX, nc, lane, hr, act, 0, 0x5151, (1u << RING[0]) - 1, e0, &dep0, hold, &deep, dg[0],
                                  fx[0], hfp, s0q, cyp, stream);
        fc[0] = (int)codeq(s0, e0[dg[0]], LG);
        fh[0] = (int)entq(s0, e0, RING[0], (1u << RING[0]) - 1, LG);
        news += fc[0];
        {
            u64 pre = mix(0x5151, (u64)dg[0] + 1);
            u64 s1 = probe_face(tab, cs, w0, LG, EX, nc, lane, hr, act, 1, pre, (1u << RING[1]) - 1, e, &dep, nullptr, nullptr, dg[1],
                                fx[1], hfp, nullptr, cyp, stream);
            fc[1] = (int)codeq(s1, e[dg[1]], LG);
            fh[1] = (int)entq(s1, e, RING[1], (1u << RING[1]) - 1, LG);
            news += fc[1];
            pre = mix(pre, (u64)dg[1] + 1);
            const u32 op2 = open2[dg[0] * 7 + dg[1]];
            u64 s2 = probe_face(tab, cs, w0, LG, EX, nc, lane, hr, act, 2, pre, op2, e, &dep, nullptr, nullptr, dg[2], fx[2], hfp, nullptr,
                                cyp, stream);
            fc[2] = (int)codeq(s2, e[dg[2]], LG);
            fh[2] = (int)entq(s2, e, RING[2], op2, LG);
            news += fc[2];
        }
        if (out_motion)
            for (int q = 0; q < 2; q++) {
                int* mo = out_motion + (stream * places + j) * (2 * MAXC);
                mo[lane + 32 * q] = s0q[q];
                mo[MAXC + lane + 32 * q] = (int)hf[q];
            }
        // the face's mass on the octets that are no text, over its whole word
        u64 foreign = 0;
        for (int r0 = 0; r0 < RING[0]; r0++) {
            const u64 p0 = (e0[r0] << FB) / s0;
            const u64 pre1 = mix(0x5151, (u64)r0 + 1);
            u64 e1[9];
            const u64 s1 = probe_face(tab, cs, w0, LG, EX, nc, lane, hr, act, 1, pre1, (1u << RING[1]) - 1, e1, &dep, nullptr, nullptr, -1,
                                      nullptr, nullptr, nullptr, cyp, stream);
            for (int r1 = 0; r1 < RING[1]; r1++) {
                const u64 p1 = (e1[r1] << FB) / s1;
                const u32 open = open2[r0 * 7 + r1];
                u64 e2[9];
                const u64 s2 = probe_face(tab, cs, w0, LG, EX, nc, lane, hr, act, 2, mix(pre1, (u64)r1 + 1), open, e2, &dep, nullptr, nullptr,
                                          -1, nullptr, nullptr, nullptr, cyp, stream);
                for (int r2 = 0; r2 < RING[2]; r2++) {
                    if (!((open >> r2) & 1)) continue;
                    const unsigned char o = octet_of[(r0 * 7 + r1) * 9 + r2];
                    const bool plain = (o >= 0x20 && o < 0x7F) || o == 9 || o == 10 || o == 13;
                    if (!plain) foreign += p0 * p1 * ((e2[r2] << FB) / s2);
                }
            }
        }
        if (lane == 0) {
            out_code[stream * places + j] = (int)news;
            out_foreign[stream * places + j] = foreign;
            out_reach[stream * places + j] = (unsigned char)dep0;
            int* f = out_field + (stream * places + j) * FIELD_WORDS;
            for (int k = 0; k < 3; k++) {
                f[k] = fc[k];
                f[3 + k] = fh[k];
            }
            f[6] = deep;
            f[7] = (int)hold[0];
            f[8] = (int)hold[1];
            for (int k = 0; k < 3; k++)
                for (int v = 0; v < 3; v++) f[9 + 3 * v + k] = (int)fx[k][v];
        }
        // the two contacts whose pushes the others cancel most over the three rings (the lowest index among equals)
        {
            i64 key[2];
            for (int q = 0; q < 2; q++) {
                const int c = lane + 32 * q;
                const i64 h = fx[0][3 + q] + fx[1][3 + q] + fx[2][3 + q];
                key[q] = c < (int)nc && h > 0 ? h * MAXC + (MAXC - 1 - c) : -1;
            }
            const i64 k1 = wmax64(max(key[0], key[1]));
            const i64 k2 = wmax64(max(key[0] == k1 ? -1 : key[0], key[1] == k1 ? -1 : key[1]));
            if (lane == 0) {
                int* f = out_field + (stream * places + j) * FIELD_WORDS;
                f[18] = k1 < 0 ? -1 : (int)(MAXC - 1 - k1 % MAXC);
                f[19] = k1 < 0 ? 0 : (int)(k1 / MAXC);
                f[20] = k2 < 0 ? -1 : (int)(MAXC - 1 - k2 % MAXC);
                f[21] = k2 < 0 ? 0 : (int)(k2 / MAXC);
            }
        }
        // the arrived unit charges the row's own sites of every contact that read it
        if (cy.on) {
            u64 pre = 0x5151;
            for (int k = 0; k < DIGITS; k++) {
                for (int q = 0; q < 2; q++)
                    if (act[q]) cycle_charge(cy, k, stream, mix(hr[q], mix(pre, (u64)k + 77)), cs->uid[lane + 32 * q], dg[k]);
                pre = mix(pre, (u64)dg[k] + 1);
            }
        }
        __syncwarp();
        if (lane == 0) {
            for (int l = LAGS - 1; l > 0; l--) hist[l] = hist[l - 1];
            hist[0] = pack_digits((u32)dg[0], (u32)dg[1], (u32)dg[2]);
        }
        {
            const u32 tp = dw->t;
            if (lane < NAVS && cs->navs[0]) nav_push(snw + lane * NAV_WORDS, cs->navs[lane], u, tp);
        }
        push_delays(dw, lane, u, news);
        __syncwarp();
    }
}
