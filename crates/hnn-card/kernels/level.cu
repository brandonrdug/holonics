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
#define DELAYS 512
#define COPY (1u << (LAGS * DIGITS))
#define UNIT1 (COPY << 1)
#define UNIT2 (COPY << 2)
#define OPENU (COPY << 3)
#define UNIT_SEED 0x6A09E667F3BCC908ull

typedef unsigned long long u64;
typedef long long i64;
typedef unsigned int u32;

__constant__ int RING[3] = {5, 7, 9};
__constant__ int SLOTW[3] = {4, 5, 6};

struct Tables {
    u32* t[3];
    u32 room[3];
};

struct Contacts {
    u32 uid[MAXC];
    u32 mask[MAXC];
    u64 seed[MAXC];
    u32 standing[MAXC];
    u32 n;
};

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
    u64 a = __ldg(T + i), b = __ldg(T + i + 1);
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
    u64 a = __ldg(E + i), b = __ldg(E + i + 1);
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

__device__ __forceinline__ int bucketq(u32 c) {
    return c == 0 ? 0 : c == 1 ? 1 : c == 2 ? 2 : c <= 4 ? 3 : c <= 8 ? 4 : c <= 16 ? 5 : c <= 32 ? 6 : 7;
}

__device__ __forceinline__ u64 isqrt64(u64 n) {
    if (n == 0) return 0;
    u64 x = 1ull << ((64 - __clzll((i64)n) + 1) / 2);
    for (;;) {
        u64 y = (x + n / x) >> 1;
        if (y >= x) return x;
        x = y;
    }
}

// The face's step on one exponent (level.rs `step`): the receipt moment over the running root square of that moment, at 2^-8, the
// square leaking 2^-12 a use. The block's warps share the exponent: its square is the last writer's, its step is added atomically.
__device__ __forceinline__ void step_exponent(int* w, u64* g2, i64 g) {
    i64 gq = g >> 4;
    u64 v = *g2;
    v = v - (v >> 12) + (u64)(gq * gq);
    *g2 = v;
    i64 sq = (i64)isqrt64(v) + 16;
    i64 dw = ((g << 12) / sq) >> 2;
    int old = atomicAdd(w, (int)dw);
    i64 now = (i64)old + dw;
    if (now > 16 * (1ll << FB)) atomicMin(w, 16 * (1 << FB));
    if (now < -16 * (1ll << FB)) atomicMax(w, -16 * (1 << FB));
}

__device__ __forceinline__ i64 wsum(i64 v) {
    for (int o = 16; o > 0; o >>= 1) v += __shfl_xor_sync(0xffffffffu, v, o);
    return v;
}

__device__ __forceinline__ u32 count_of(const u32* slot, int r) { return (slot[1 + r / 2] >> (16 * (r % 2))) & 0xFFFF; }

__device__ int find_site(const u32* t, u32 room, int k, u64 key, u32 uid) {
    u32 head = ((((u32)(key >> 48)) | 1u) << 16) | uid;
    u64 mask = (1ull << room) - 1;
    for (int j = 0; j < WINDOW; j++) {
        u64 s = ((u64)key + j) & mask;
        if (t[s * SLOTW[k]] == head) return (int)s;
    }
    return -1;
}

__device__ void deposit_site(u32* t, int k, u64 s, int r) {
    u32* slot = t + s * SLOTW[k];
    u32 old = atomicAdd(slot + 1 + r / 2, 1u << (16 * (r % 2)));
    u32 c = ((old >> (16 * (r % 2))) & 0xFFFF) + 1;
    if (c == FILL) {
        for (int w = 1; w < SLOTW[k]; w++) {
            u32 cur = slot[w], seen;
            do {
                seen = cur;
                cur = atomicCAS(slot + w, seen, (seen >> 1) & 0x7FFF7FFFu);
            } while (cur != seen);
        }
    }
}

// A slot for a new site (level.rs `Sites::make`): an empty one in the window, else the one of least charge, whose site is displaced.
// Where another warp takes the chosen slot first, the window is read again.
__device__ void make_site(u32* t, u32 room, int k, u64 key, u32 uid, int r) {
    u32 head = ((((u32)(key >> 48)) | 1u) << 16) | uid;
    u64 mask = (1ull << room) - 1;
    for (int attempt = 0; attempt < WINDOW; attempt++) {
        u64 best = 0;
        u32 least = 0xFFFFFFFFu, seen = 0;
        for (int j = 0; j < WINDOW; j++) {
            u64 s = ((u64)key + j) & mask;
            u32 h = t[s * SLOTW[k]];
            if (h == head) {  // another warp founded this very site meanwhile
                deposit_site(t, k, s, r);
                return;
            }
            if (h == 0) {
                best = s;
                least = 0xFFFFFFFFu;
                seen = 0;
                break;
            }
            u32 c = 0;
            for (int q = 0; q < RING[k]; q++) c += count_of(t + s * SLOTW[k], q);
            if (c < least) {
                least = c;
                best = s;
                seen = h;
            }
        }
        u32* slot = t + best * SLOTW[k];
        if (atomicCAS(slot, seen, head) != seen) continue;
        for (int w = 1; w < SLOTW[k]; w++) slot[w] = 0;
        __threadfence();
        atomicAdd(slot + 1 + r / 2, 1u << (16 * (r % 2)));
        return;
    }
}

// The delay rings and the closure of a warp's stream (level.rs `History`, `push`, `locked`): each lane holds the rings of lengths
// lane + 1 + 32 i; lane 0 keeps the closure.
struct Delays {
    u64 open;
    u64 closed0;
    u64 closed1;
    i64 news0;
    i64 news1;
    u32 t;
    u32 since;
    unsigned char ring[DELAYS];
    unsigned char charge[DELAYS];
};

__device__ __forceinline__ u64 open_word(const Delays* d) {
    return d->t == 0 ? d->open : mix(d->open, (u64)d->ring[(d->t - 1) % DELAYS] + 1);
}

__device__ __forceinline__ u64 contact_hash(u64 seed, u32 mask, const u32* hist, u32 lock, const Delays* d) {
    u64 h = seed;
    u32 m = mask & ~(COPY | UNIT1 | UNIT2 | OPENU);
    while (m) {
        int b = __ffs(m) - 1;
        m &= m - 1;
        u32 x = (hist[b / DIGITS] >> (8 * (b % DIGITS))) & 0xFF;
        h = mix(h, (u64)x + 1);
    }
    if (mask & COPY) h = mix(h, (u64)lock + 1);
    if (mask & UNIT1) h = mix(h, d->closed0 ^ 0x11ull);
    if (mask & UNIT2) h = mix(h, d->closed1 ^ 0x22ull);
    if (mask & OPENU) h = mix(h, open_word(d) ^ 0x33ull);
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
        if (t >= 1) {
            u64 before = (u64)d->ring[(t - 1) % DELAYS] + 1;
            if (t >= 2 && d->since >= 1 && d->news0 > d->news1 && d->news0 >= news) {
                d->closed1 = d->closed0;
                d->closed0 = d->open;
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
        d->closed0 = d->closed1 = 0;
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
        d->closed0 = g->closed0;
        d->closed1 = g->closed1;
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
        g->closed0 = d->closed0;
        g->closed1 = d->closed1;
    }
}

// One section: warp w of block b reads stream b * warps + w, `places` units of `in` (low octet: the unit; bit 8: a passage starts
// here, the units behind are forgotten; bit 15: no unit, the place is passed over). `learn` deposits and steps; else the standing
// face reads alone. Each place's news is written to `code`.
extern "C" __global__ void level_section(const unsigned short* __restrict__ in, u32 places, u32* hist_all, Delays* dl, Tables tab,
                                         const Contacts* __restrict__ cs, const int* __restrict__ w0, const u64* __restrict__ h0,
                                         int* out_w, u64* out_h, i64* out_save, i64* out_loo, int* code, const u64* __restrict__ LG,
                                         const u64* __restrict__ EX, const unsigned short* __restrict__ open2, u32 learn) {
    __shared__ int sw[NW];
    __shared__ u64 sh[NW];
    __shared__ i64 ssave[MAXC], sloo[MAXC];
    __shared__ u32 shist[32][LAGS];
    __shared__ Delays sdl[24];
    const int lane = threadIdx.x & 31, warp = threadIdx.x >> 5, warps = blockDim.x >> 5;
    for (int i = threadIdx.x; i < NW; i += blockDim.x) {
        sw[i] = w0[i];
        sh[i] = h0[i];
    }
    for (int i = threadIdx.x; i < MAXC; i += blockDim.x) ssave[i] = sloo[i] = 0;
    const u64 stream = (u64)blockIdx.x * warps + warp;
    if (lane < LAGS) shist[warp][lane] = hist_all[stream * LAGS + lane];
    Delays* dw = &sdl[warp];
    load_delays(dw, dl + stream, lane);
    __syncthreads();
    const u32 nc = cs->n;
    u32* hist = shist[warp];
    for (u32 j = 0; j < places; j++) {
        const unsigned short x = in[stream * places + j];
        if ((x >> 15) & 1) {  // no unit here (a stream shorter than the section)
            if (lane == 0) code[stream * places + j] = 0;
            continue;
        }
        if ((x >> 8) & 1) {
            if (lane < LAGS) hist[lane] = 0xFFFFFFu;
            reset_delays(dw, lane);
        }
        const u32 u = x & 0xFF;
        const int dg[3] = {(int)(u % 5), (int)(u % 7), (int)(u % 9)};
        const bool measure = j >= places / 2, loo = (j & 3) == 0;
        const u32 lk = lock_of(dw, lane);
        u64 hr[2];
        bool act[2];
        for (int q = 0; q < 2; q++) {
            int c = lane + 32 * q;
            act[q] = c < (int)nc && (learn || cs->standing[c]) && (!(cs->mask[c] & COPY) || lk);
            hr[q] = act[q] ? contact_hash(cs->seed[c], cs->mask[c], hist, lk & 0xFFFF, dw) : 0;
        }
        i64 news = 0;
        u64 pre = 0x5151;
        for (int k = 0; k < DIGITS; k++) {
            const int m = RING[k];
            const u32 open = k < 2 ? (1u << m) - 1 : open2[dg[0] * 7 + dg[1]];
            const int tk = dg[k];
            i64 ell[2][9];
            int slot[2], bk[2];
            u64 key[2];
            i64 zp[9];
            for (int r = 0; r < 9; r++) zp[r] = 0;
            for (int q = 0; q < 2; q++) {
                int c = lane + 32 * q;
                slot[q] = -1;
                bk[q] = 0;
                if (!act[q]) continue;
                key[q] = mix(hr[q], mix(pre, (u64)k + 77));
                int s = find_site(tab.t[k], tab.room[k], k, key[q], cs->uid[c]);
                slot[q] = s;
                if (s >= 0) {
                    const u32* sl = tab.t[k] + (u64)s * SLOTW[k];
                    u32 tot = 0, cnt[9];
                    for (int r = 0; r < m; r++) {
                        cnt[r] = count_of(sl, r);
                        tot += cnt[r];
                    }
                    i64 lt = lgq((u64)(PRIOR * tot + m), LG);
                    for (int r = 0; r < m; r++) ell[q][r] = lgq((u64)(PRIOR * cnt[r] + 1), LG) - lt;
                    bk[q] = bucketq(tot);
                    if (cs->standing[c]) {
                        i64 w = sw[(c * DIGITS + k) * BUCKETS + bk[q]];
                        for (int r = 0; r < m; r++) zp[r] += w * ell[q][r];
                    }
                }
            }
            i64 zraw[9], z[9];
            u64 e[9];
            for (int r = 0; r < m; r++) {
                zraw[r] = wsum(zp[r]);
                z[r] = zraw[r] >> FB;
            }
            u64 s = face(z, m, open, e, EX);
            i64 here = codeq(s, e[tk], LG);
            news += here;
            if (learn) {
                i64 t[9];
                for (int r = 0; r < m; r++) t[r] = (r == tk ? (1ll << FB) : 0) - (i64)((e[r] << FB) / s);
                for (int q = 0; q < 2; q++) {
                    int c = lane + 32 * q;
                    if (slot[q] < 0) continue;
                    const int wi = (c * DIGITS + k) * BUCKETS + bk[q];
                    const i64 w = sw[wi];
                    i64 z2[9];
                    u64 e2[9];
                    i64 g = 0;
                    if (cs->standing[c]) {
                        if (loo && w != 0) {
                            for (int r = 0; r < m; r++) z2[r] = (zraw[r] - w * ell[q][r]) >> FB;
                            u64 s2 = face(z2, m, open, e2, EX);
                            atomicAdd((unsigned long long*)&sloo[c], (unsigned long long)(codeq(s2, e2[tk], LG) - here));
                        }
                        for (int r = 0; r < m; r++) g += t[r] * ell[q][r];
                    } else {
                        for (int r = 0; r < m; r++) z2[r] = (zraw[r] + w * ell[q][r]) >> FB;
                        u64 s2 = face(z2, m, open, e2, EX);
                        if (measure) atomicAdd((unsigned long long*)&ssave[c], (unsigned long long)(here - codeq(s2, e2[tk], LG)));
                        for (int r = 0; r < m; r++) g += ((r == tk ? (1ll << FB) : 0) - (i64)((e2[r] << FB) / s2)) * ell[q][r];
                    }
                    step_exponent(&sw[wi], &sh[wi], g >> FB);
                }
                // deposition at every store the place reached; a site not held is founded here
                for (int q = 0; q < 2; q++) {
                    int c = lane + 32 * q;
                    if (!act[q]) continue;
                    if (slot[q] >= 0) deposit_site(tab.t[k], k, (u64)slot[q], tk);
                    else make_site(tab.t[k], tab.room[k], k, key[q], cs->uid[c], tk);
                }
            }
            pre = mix(pre, (u64)dg[k] + 1);
        }
        if (lane == 0) code[stream * places + j] = (int)news;
        __syncwarp();
        if (lane == 0) {
            for (int l = LAGS - 1; l > 0; l--) hist[l] = hist[l - 1];
            hist[0] = (u32)dg[0] | ((u32)dg[1] << 8) | ((u32)dg[2] << 16);
        }
        push_delays(dw, lane, u, news);
    }
    if (lane < LAGS) hist_all[stream * LAGS + lane] = hist[lane];
    store_delays(dl + stream, dw, lane);
    __syncthreads();
    for (int i = threadIdx.x; i < NW; i += blockDim.x) {
        out_w[(u64)blockIdx.x * NW + i] = sw[i];
        out_h[(u64)blockIdx.x * NW + i] = sh[i];
    }
    for (int i = threadIdx.x; i < MAXC; i += blockDim.x) {
        out_save[(u64)blockIdx.x * MAXC + i] = ssave[i];
        out_loo[(u64)blockIdx.x * MAXC + i] = sloo[i];
    }
}

// Empty every slot whose contact is marked in `dead` (a bit per contact id).
extern "C" __global__ void purge(u32* t, u64 slots, int k, const u32* __restrict__ dead) {
    for (u64 s = (u64)blockIdx.x * blockDim.x + threadIdx.x; s < slots; s += (u64)gridDim.x * blockDim.x) {
        u32* sl = t + s * SLOTW[k];
        u32 h = sl[0];
        if (h != 0) {
            u32 uid = h & 0xFFFF;
            if ((dead[uid >> 5] >> (uid & 31)) & 1)
                for (int w = 0; w < SLOTW[k]; w++) sl[w] = 0;
        }
    }
}

// Writing: the same face run forward. Warp w continues stream w from the units behind it (`hist_all`, left there by a section that
// read its prompt), releasing `n` units: each ring's site drawn from the face given the sites already released, the unit named by
// its word (`octet_of`, 315 words, 255 where a word names no octet), pushed behind, and written to `out`. Nothing is deposited.
extern "C" __global__ void level_release(u32* hist_all, Delays* dl, Tables tab, const Contacts* __restrict__ cs, const int* __restrict__ w0,
                                         const u64* __restrict__ LG, const u64* __restrict__ EX,
                                         const unsigned short* __restrict__ open2, const unsigned char* __restrict__ octet_of,
                                         u64 seed, u32 n, unsigned char* out) {
    __shared__ u32 shist[32][LAGS];
    __shared__ Delays sdl[24];
    const int lane = threadIdx.x & 31, warp = threadIdx.x >> 5, warps = blockDim.x >> 5;
    const u64 stream = (u64)blockIdx.x * warps + warp;
    u32* hist = shist[warp];
    if (lane < LAGS) hist[lane] = hist_all[stream * LAGS + lane];
    Delays* dw = &sdl[warp];
    load_delays(dw, dl + stream, lane);
    __syncwarp();
    u64 rng = mix(seed, stream + 1);
    const u32 nc = cs->n;
    for (u32 j = 0; j < n; j++) {
        const u32 lk = lock_of(dw, lane);
        u64 hr[2];
        bool act[2];
        for (int q = 0; q < 2; q++) {
            int c = lane + 32 * q;
            act[q] = c < (int)nc && cs->standing[c] && (!(cs->mask[c] & COPY) || lk);
            hr[q] = act[q] ? contact_hash(cs->seed[c], cs->mask[c], hist, lk & 0xFFFF, dw) : 0;
        }
        int dg[3] = {0, 0, 0};
        u64 pre = 0x5151;
        i64 drawn = 0;
        for (int k = 0; k < DIGITS; k++) {
            const int m = RING[k];
            const u32 open = k < 2 ? (1u << m) - 1 : open2[dg[0] * 7 + dg[1]];
            i64 zp[9];
            for (int r = 0; r < 9; r++) zp[r] = 0;
            for (int q = 0; q < 2; q++) {
                int c = lane + 32 * q;
                if (!act[q]) continue;
                u64 key = mix(hr[q], mix(pre, (u64)k + 77));
                int s = find_site(tab.t[k], tab.room[k], k, key, cs->uid[c]);
                if (s < 0) continue;
                const u32* sl = tab.t[k] + (u64)s * SLOTW[k];
                u32 tot = 0, cnt[9];
                for (int r = 0; r < m; r++) {
                    cnt[r] = count_of(sl, r);
                    tot += cnt[r];
                }
                i64 lt = lgq((u64)(PRIOR * tot + m), LG);
                i64 w = w0[(c * DIGITS + k) * BUCKETS + bucketq(tot)];
                for (int r = 0; r < m; r++) zp[r] += w * (lgq((u64)(PRIOR * cnt[r] + 1), LG) - lt);
            }
            i64 z[9];
            u64 e[9];
            for (int r = 0; r < m; r++) z[r] = wsum(zp[r]) >> FB;
            u64 s = face(z, m, open, e, EX);
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            u64 x = (rng * 0x2545F4914F6CDD1Dull) % s;
            int pick = 0;
            for (int r = 0; r < m; r++) {
                if ((open >> r) & 1) {
                    pick = r;
                    if (x < e[r]) break;
                    x -= e[r];
                }
            }
            dg[k] = pick;
            drawn += codeq(s, e[pick], LG);
            pre = mix(pre, (u64)pick + 1);
        }
        unsigned char u = octet_of[(dg[0] * 7 + dg[1]) * 9 + dg[2]];
        if (lane == 0) out[stream * n + j] = u;
        __syncwarp();
        if (lane == 0) {
            for (int l = LAGS - 1; l > 0; l--) hist[l] = hist[l - 1];
            hist[0] = (u32)(u % 5) | ((u32)(u % 7) << 8) | ((u32)(u % 9) << 16);
        }
        push_delays(dw, lane, u, drawn);
    }
    if (lane < LAGS) hist_all[stream * LAGS + lane] = hist[lane];
    store_delays(dl + stream, dw, lane);
}
