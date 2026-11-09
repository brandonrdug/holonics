// [definition; theory, November 9 18:05; built agent-inferred, November 9] **A turned band is a resonator at its port**
// (the host's `holonics::hnn::tower::field::resonator`, Lean `HNN/Ring`): each turned band (a turned head's `n` complex modes
// at a site) keeps its amount in `Q = diag(K, C)` on `(u, w)`, realified (the real part the in-phase side, the imaginary the
// quadrature); the current `y` is the wave `β` at its port; one Cayley tick a field tick,
//
//   M ω = 2C w + h β − h K_t u,   M = 2C + h/Y + hD + (h²/2) K_t,   K_t = K ∓ 2p (a standing pump on the in-phase axis)
//   u′ = u + hω,  w′ = 2ω − w,  s′ = β − (2/Y) ω,   h = Y = 1
//
// the rate carried on `2^(−16)` with its remainder (ties upward), and the balance `E′ − E = port − dissipation + chart`
// (a standing pump does no work) checked to close with `|chart| ≤ ‖ω‖₁ ‖M‖∞ 2^(−16)` on `2^(−57)`; a still head's band
// passes its current through. One thread a site and head; every term the host's integer, every sum an integer sum.

// A resonator's material outside its certificate, or a tick that does not close within its bound.
#define REFUSED_RESONATOR 128u

// The bits of `|v|`.
__device__ __forceinline__ unsigned res_bits(wide v) {
    const uwide m = v < 0 ? (uwide)0 - (uwide)v : (uwide)v;
    const uint64_t hi = (uint64_t)(m >> 64), lo = (uint64_t)m;
    if (hi != 0) {
        return 128u - (unsigned)__clzll((long long)hi);
    }
    return lo != 0 ? 64u - (unsigned)__clzll((long long)lo) : 0u;
}

// A product refused where its factors' bits pass 126 (the host's `resonator::mul`).
__device__ __forceinline__ wide res_mul(wide a, wide b, bool *bad) {
    if (a != 0 && b != 0 && res_bits(a) + res_bits(b) > 126u) {
        *bad = true;
        return 0;
    }
    return a * b;
}

// A sum refused past the carrier (the host's `checked_add`).
__device__ __forceinline__ wide res_add(wide a, wide b, bool *bad) {
    const wide s = (wide)((uwide)a + (uwide)b);
    if ((a > 0 && b > 0 && s < 0) || (a < 0 && b < 0 && s >= 0)) {
        *bad = true;
    }
    return s;
}

// `⌊n/d⌋`, `d > 0`.
__device__ __forceinline__ wide res_floor(wide n, wide d) {
    wide q = n / d;
    if (n % d != 0 && n < 0) {
        q -= 1;
    }
    return q;
}

// Turned head `h`'s band among the turned heads (the host's `moment_index(h) / n`).
__device__ __forceinline__ uint32_t res_band(const FieldWords &w, uint32_t h) {
    return (h / w.frames) * (w.frames - w.still) + (h % w.frames - w.still);
}

struct ResMode {
    wide c, k, d, p;
};

__device__ __forceinline__ ResMode res_mode(const FieldWords &w, uint64_t res, uint64_t rl, uint64_t at) {
    ResMode m;
    m.c = w.theta[res + at];
    m.k = w.theta[res + rl + at];
    m.d = w.theta[res + 2 * rl + at];
    m.p = w.theta[res + 3 * rl + at];
    return m;
}

// `K_t` on one side on `2^(−24)`: the in-phase `K − 2p`, the quadrature `K + 2p`.
__device__ __forceinline__ wide res_stiffness(const ResMode &m, int side) {
    return m.k + (side == 0 ? -2 * m.p : 2 * m.p);
}

// The band's tick (the host's `Field::bands_tick`): `y`, `emit`, `rate`, `u_in`, `w_in`, `su`, `sw`, `srem` all `[t][2M]`;
// `u_in`, `w_in` and `rate` kept where given (a return reads them); each turned band's balance added into
// `balance[band][7]` (before, after, pump, port, dissipation, chart, bound on `2^(−57)`) where given.
extern "C" __global__ void field_resonator(FieldWords w, uint64_t res, uint64_t rl, const int64_t *y, int64_t *emit, int64_t *rate, int64_t *u_in, int64_t *w_in, int64_t *su, int64_t *sw, int64_t *srem, wide *balance) {
    const uint64_t cells = (uint64_t)w.T * w.H;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.H;
        const uint32_t h = c % w.H;
        if (h % w.frames < w.still) {
            for (uint32_t l = 0; l < w.n; l++) {
                const uint64_t re = t * w.M2 + h * w.n + l, im = re + w.M;
                emit[re] = y[re];
                emit[im] = y[im];
            }
            continue;
        }
        const uint32_t band = res_band(w, h);
        bool bad = false;
        wide before = 0, after = 0, port = 0, diss = 0, chart = 0, norm = 0, top = 0;
        for (uint32_t l = 0; l < w.n; l++) {
            const ResMode m = res_mode(w, res, rl, (uint64_t)band * w.n + l);
            if (m.c < 0 || m.d < 0 || m.p < 0 || 4 * m.c + 2 * m.d + m.k - 2 * m.p < 0) {
                bad = true;
            }
            for (int side = 0; side < 2; side++) {
                const uint64_t at = t * w.M2 + (side ? w.M : 0) + h * w.n + l;
                const wide kt = res_stiffness(m, side);
                const wide b = y[at], u0 = su[at], w0 = sw[at];
                // `M` on 2^(−25), the port's `h/Y` there `2^25`.
                const wide op = 4 * m.c + ((wide)2 << MATERIAL_BITS) + 2 * m.d + kt;
                if (op <= 0) {
                    bad = true;
                    continue;
                }
                const wide r = res_add(res_add(res_mul(2 * m.c, w0, &bad), b << MATERIAL_BITS, &bad), -res_mul(kt, u0, &bad), &bad);
                const wide total = res_add(res_mul(2, r, &bad), (wide)srem[at], &bad);
                const wide o = res_floor(res_add(res_mul(2, total, &bad), op, &bad), 2 * op);
                const wide rem = total - o * op;
                const int64_t o64 = fit64(o, w.status);
                const wide oo = res_mul((wide)o64, (wide)o64, &bad);
                const int64_t u1 = fit64((wide)u0 + (wide)o64, w.status);
                const int64_t w1 = fit64(2 * (wide)o64 - w0, w.status);
                if (u_in) {
                    u_in[at] = (int64_t)u0;
                    w_in[at] = (int64_t)w0;
                }
                if (rate) {
                    rate[at] = o64;
                }
                emit[at] = fit64(b - 2 * (wide)o64, w.status);
                su[at] = u1;
                sw[at] = w1;
                srem[at] = fit64(rem, w.status);
                before = res_add(before, res_add(res_mul(m.c, res_mul(w0, w0, &bad), &bad), res_mul(kt, res_mul(u0, u0, &bad), &bad), &bad), &bad);
                after = res_add(after, res_add(res_mul(m.c, res_mul((wide)w1, (wide)w1, &bad), &bad), res_mul(kt, res_mul((wide)u1, (wide)u1, &bad), &bad), &bad), &bad);
                port = res_add(port, res_add(res_mul((wide)o64, b, &bad) << (MATERIAL_BITS + 1), -res_mul((wide)2 << MATERIAL_BITS, oo, &bad), &bad), &bad);
                diss = res_add(diss, res_mul(2 * m.d, oo, &bad), &bad);
                chart = res_add(chart, res_mul((wide)o64, res_add(res_mul(op, (wide)o64, &bad), -res_mul(2, r, &bad), &bad), &bad), &bad);
                norm += o64 < 0 ? -(wide)o64 : (wide)o64;
                top = op > top ? op : top;
            }
        }
        const wide bound = res_mul(norm, top, &bad);
        const wide abs_chart = chart < 0 ? -chart : chart;
        if (bad || after - before != port - diss + chart || abs_chart > bound) {
            atomicOr(w.status, REFUSED_RESONATOR);
            continue;
        }
        if (balance) {
            wide *at = balance + (uint64_t)band * 7;
            add_wide(at + 0, before);
            add_wide(at + 1, after);
            add_wide(at + 3, port);
            add_wide(at + 4, diss);
            add_wide(at + 5, chart);
            add_wide(at + 6, bound);
        }
    }
}

// The band's return at one tick (the host's `Field::bands_return`): `dy` holds the emission's covector and is returned as
// the current's in place (a still head's unchanged); `du`, `dw` the next state's covectors, returned as the producing
// state's in place; the four material covectors added into `g` at `res`, `res + rl`, `res + 2rl`, `res + 3rl`.
extern "C" __global__ void field_resonator_back(FieldWords w, uint64_t res, uint64_t rl, int64_t *dy, int64_t *du, int64_t *dw, const int64_t *u_in, const int64_t *w_in, const int64_t *rate, wide *g) {
    const uint64_t cells = (uint64_t)w.T * w.H;
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        const uint64_t t = c / w.H;
        const uint32_t h = c % w.H;
        if (h % w.frames < w.still) {
            continue;
        }
        const uint32_t band = res_band(w, h);
        bool bad = false;
        for (uint32_t l = 0; l < w.n; l++) {
            const uint64_t mode = (uint64_t)band * w.n + l;
            const ResMode m = res_mode(w, res, rl, mode);
            wide gc = 0, gk = 0, gd = 0, gp = 0;
            for (int side = 0; side < 2; side++) {
                const uint64_t at = t * w.M2 + (side ? w.M : 0) + h * w.n + l;
                const wide kt = res_stiffness(m, side);
                const wide op = 4 * m.c + ((wide)2 << MATERIAL_BITS) + 2 * m.d + kt;
                const wide ds = dy[at];
                // z̄ = ū′ + 2w̄′ − 2(h/Y) s̄′ and r̄ = z̄ / M on the covectors' grain.
                const wide port_back = rel(res_mul((wide)2 << MATERIAL_BITS, ds, &bad), MATERIAL_BITS);
                const wide zbar = res_add(res_add((wide)du[at], 2 * (wide)dw[at], &bad), -port_back, &bad);
                const wide rbar = div_nearest(res_mul(zbar, (wide)1 << (MATERIAL_BITS + 1), &bad), op);
                const wide u = u_in[at], wv = w_in[at], o = rate[at];
                dy[at] = fit64(ds + rbar, w.status);
                du[at] = fit64((wide)du[at] - rel(res_mul(kt, rbar, &bad), MATERIAL_BITS), w.status);
                dw[at] = fit64(-(wide)dw[at] + rel(res_mul(2 * m.c, rbar, &bad), MATERIAL_BITS), w.status);
                const wide twice = res_add(2 * u, o, &bad);
                gc += res_mul(2 * rbar, wv - o, &bad);
                gk += -rel(res_mul(rbar, twice, &bad), 1);
                gd += -res_mul(rbar, o, &bad);
                gp += (side == 0 ? 1 : -1) * res_mul(rbar, twice, &bad);
            }
            add_wide(g + res + mode, gc);
            add_wide(g + res + rl + mode, gk);
            add_wide(g + res + 2 * rl + mode, gd);
            add_wide(g + res + 3 * rl + mode, gp);
        }
        if (bad) {
            atomicOr(w.status, REFUSED_RESONATOR);
        }
    }
}

// `dst[i] = src[i]` over `cells` words (the faces' standing part into the faces).
extern "C" __global__ void field_copy64(int64_t *dst, const int64_t *src, uint64_t cells) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        dst[c] = src[c];
    }
}

// `acc[i] += src[i]` over `cells` words, checked (the standing part's covector summed over the ticks).
extern "C" __global__ void field_accumulate64(FieldWords w, int64_t *acc, const int64_t *src, uint64_t cells) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        acc[c] = fit64((wide)acc[c] + (wide)src[c], w.status);
    }
}

// `out[i] = a[i] − b[i]` over `cells` words, checked.
extern "C" __global__ void field_difference64(FieldWords w, int64_t *out, const int64_t *a, const int64_t *b, uint64_t cells) {
    for (uint64_t c = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x; c < cells; c += (uint64_t)gridDim.x * blockDim.x) {
        out[c] = fit64((wide)a[c] - (wide)b[c], w.status);
    }
}
